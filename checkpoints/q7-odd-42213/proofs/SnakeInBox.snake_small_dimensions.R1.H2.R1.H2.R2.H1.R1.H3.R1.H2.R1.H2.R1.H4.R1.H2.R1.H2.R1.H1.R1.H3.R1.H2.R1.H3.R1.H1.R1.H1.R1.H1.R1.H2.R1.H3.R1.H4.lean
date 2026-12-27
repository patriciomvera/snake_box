import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1562894 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 13490512007) (lf 6510321745)) (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417379) (lf 6376005711) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 138548129792016) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 102762974726246480931749908) (lf 1728691)) (node (node (lf 10404369013426501156891) (lf 15302156388) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996946589) (lf 1810525) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 138554572243056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12101532526851584983048) (lf 55531981545509)) (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 53331750412361) (lf 132507191861423)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (lf 101716973740197) (lf 12618104422856248672326) (lf 2056315)) (node (node (lf 6241361933) (lf 125355600674856) (lf 6241361933) (lf 6241361933)) (lf 105015844126878) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (lf 2751782919) (lf 876621) (lf 15235342503)) (node (node (lf 927837191354310790) (lf 3539315) (lf 927837191354310790) (lf 927837191354310790)) (lf 91277957943850287122137102) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 5838725143) (lf 138548935098396) (lf 5838725143) (lf 5838725143)) (lf 11437512784544167936022) (lf 999917328870719638) (lf 14020088513050675216444)) (node (node (lf 122606218076311) (lf 14227767363) (lf 122606218076311) (lf 122606218076311)) (lf 46734412161093) (lf 9298167940976811344028) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (lf 101716168335525) (lf 6241787981) (lf 1941739)) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 6107619411) (lf 1007735)) (node (node (lf 1677910037) (lf 11275624488) (lf 1677910037) (lf 1677910037)) (lf 16845856923) (lf 1794139) (lf 17248805055)) (node (node (lf 2080579601) (lf 117661166649416) (lf 2080579601) (lf 2080579601)) (lf 117111747289221) (lf 123710025162911) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 15033262176) (lf 1466531) (lf 1466531)) (lf 14430036103) (lf 123709890961617)) (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 7449862223) (lf 139104127590573)) (node (node (lf 83417800140907063963435012) (lf 10939990040) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 417811) (lf 121510599237829) (lf 8389566517)) (node (node (lf 120407194837147) (lf 1925283) (lf 120407194837147) (lf 120407194837147)) (lf 851282596235411612) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 119310502125765) (lf 107598678076773038304280644)) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 62128917192781) (lf 16040714415)) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (lf 101716973625493) (lf 12618104422856248573974) (lf 2072827)) (node (node (lf 121508719730837) (lf 12080144436) (lf 121508719730837) (lf 121508719730837)) (lf 499761) (lf 123709890928845) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3539273) (lf 2617319431) (lf 2617319431)) (lf 11745435815) (lf 876635) (lf 15168225446)) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (lf 16040468655) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 14564384969) (lf 139105067180253)) (node (node (lf 122606218043535) (lf 15033172035) (lf 122606218043535) (lf 122606218043535)) (lf 55530236715013) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3539285) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222821) (lf 14027432133) (lf 1941613)) (node (node (lf 12013756563) (lf 92368640737296) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 14295916691) (lf 1007715)) (node (node (lf 101715094462601) (lf 1597475) (lf 101715094462601) (lf 101715094462601)) (lf 8389107771) (lf 6376087579) (lf 140754267521246)) (node (node (lf 237593) (lf 131954818023496) (lf 237593) (lf 237593)) (lf 8412634141899923931268) (lf 14967070935) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 15301697636) (lf 55528357437477) (lf 55528357437477)) (lf 57729259987013) (lf 1153045214564942032)) (node (node (lf 92918464454789) (lf 3342691) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 837768498751226002) (lf 990910679573217428) (lf 974935)) (node (node (lf 981871590655615122) (lf 16912769148) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022027194524) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 119311039013061) (lf 107598678076773038304034852)) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 62128917192721) (lf 62129722695729)) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846776247694688404) (lf 122609976631495) (lf 2056379)) (node (node (lf 990895282651873428) (lf 117659824472116) (lf 990895282651873428) (lf 990895282651873428)) (lf 581699) (lf 123709890863261) (lf 3358995))) (node (node (node (lf 4764917767) (lf 3260747) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 1794253) (lf 62129454227497)) (node (node (lf 936845489248256136) (lf 3391869) (lf 936845489248256136) (lf 936845489248256136)) (lf 16040583343) (lf 132505178546321) (lf 1153054011731837104)) (node (node (lf 118208171532435) (lf 116558836432926) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 123709622493337) (lf 1153060609606779068)) (node (node (lf 999886538786652302) (lf 876611) (lf 999886538786652302) (lf 999886538786652302)) (lf 97926681115943859833552900) (lf 52232641437727) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 40133852209157) (lf 40133852209157)) (lf 792726454291169416) (lf 15906480325) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 109960827043856) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849681) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 828746454143238280) (lf 13423108168) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389107765) (lf 16846135515) (lf 137454927200446)) (node (node (lf 204817) (lf 125358553464916) (lf 204817) (lf 204817)) (lf 47834058006599) (lf 122609976598687) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 16107044971) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 13060772240729089523746)) (node (node (lf 110512261111941) (lf 3457381) (lf 110512261111941) (lf 110512261111941)) (lf 90673421238059478307602444) (lf 16040845519) (lf 16175194319)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 11363716799950764785700) (lf 1761367) (lf 17181638840)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 516127) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 972888033719779464) (lf 125909249589412)) (node (node (lf 87420906365063) (lf 3539313) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 114912858284177) (lf 111225344864161882050265136)) (node (node (lf 1677910023) (lf 123155772080156) (lf 1677910023) (lf 1677910023)) (lf 1396180759832051750) (lf 999917878962176198) (lf 68727731888189)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 139103053717661) (lf 3277077))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 1794243) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 1728595) (lf 974965)) (node (node (lf 963853893275631750) (lf 10604077086) (lf 963853893275631750) (lf 963853893275631750)) (lf 16845873339) (lf 15101272265) (lf 17249034463)) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377215173) (lf 123710025195735) (lf 3211553))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 29139004497941) (lf 125353990062096) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 12544308438262509879364) (lf 2056403)) (node (node (lf 972878684850667656) (lf 14362632278) (lf 972878684850667656) (lf 972878684850667656)) (lf 68723570810909) (lf 14967070875) (lf 2105585)) (node (node (lf 10625756948515482959888) (lf 138552693194836) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 118211393167559) (lf 1843297) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 548869) (lf 548869)) (node (lf 811043) (lf 131955757547606) (lf 811043) (lf 811043)) (lf 14430101703) (lf 1585320401457348688)) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 7449747535) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 85772107743256) (lf 29139004465157) (lf 29139004465157)) (lf 3959857203) (lf 12544308438262509764628) (lf 137454121795762)) (node (node (lf 10404369013426501148690) (lf 876579) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 53332555817045) (lf 141304224686305))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 12101532530700077023240) (lf 59930430971941)) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992677) (lf 62127843434569) (lf 1958095)) (node (node (lf 117108257235077) (lf 138548666662936) (lf 117108257235077) (lf 117108257235077)) (lf 101716973740181) (lf 12617996332616565440534) (lf 8389615707)) (node (node (lf 85837127663780156267462668) (lf 11275165736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228358193) (lf 139103053766869) (lf 3522821))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436103) (lf 647235) (lf 16040648871)) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (lf 11879702695) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 5838659591) (lf 10603487262) (lf 5838659591) (lf 5838659591)) (lf 101716973658265) (lf 14564384981) (lf 14020088513050138345532)) (node (node (lf 122606218076303) (lf 14228676692) (lf 122606218076303) (lf 122606218076303)) (lf 55530505183301) (lf 9298167940976811278492) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 7315529805) (lf 1958123)) (node (node (lf 10403111059) (lf 86871082516496) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 5839151123) (lf 974947)) (node (node (lf 1677893641) (lf 12080021539) (lf 1677893641) (lf 1677893641)) (lf 9224227824150620029082) (lf 6376104027) (lf 16846282975)) (node (node (lf 253977) (lf 123158724870216) (lf 253977) (lf 253977)) (lf 125907840311429) (lf 15101321423) (lf 3326245)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1859747) (lf 15772418144) (lf 1859747) (lf 1859747)) (lf 7896134315035445444742) (lf 141302345474257)) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (lf 1532067) (lf 100949364644900102929432590) (lf 130307497500845)) (node (node (lf 83418980732527781374738436) (lf 92369177608216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 121510599237781) (lf 7852564565)) (node (node (lf 102814874558611) (lf 16107044899) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429913260) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (lf 125906229469349) (lf 110514274869385) (lf 107598678076773038304280612)) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 62128917192777) (lf 1974385)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571364) (lf 119311441748167) (lf 16980599003)) (node (node (lf 121508719730829) (lf 13087703092) (lf 121508719730829) (lf 121508719730829)) (lf 175926021685296) (lf 139103322218709) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (lf 11342766215) (lf 12175328519692063703106) (lf 15973531814)) (node (node (lf 936828446616682632) (lf 3244411) (lf 936828446616682632) (lf 936828446616682632)) (lf 12819226791) (lf 132505178579089) (lf 141303419347153)) (node (node (lf 87421443301511) (lf 10603749406) (lf 87421443301511) (lf 87421443301511)) (lf 101716906541208) (lf 119311441666201) (lf 141304224653501)) (node (node (lf 122608365592727) (lf 15033983072) (lf 122608365592727) (lf 122608365592727)) (lf 55531042086981) (lf 53332690001999) (lf 3522841))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 40133852209159) (lf 40133852209159)) (lf 101716168319113) (lf 14832771277) (lf 68727060930661)) (node (node (lf 14161240211) (lf 98965710602256) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 14698602707) (lf 1007699)) (node (node (lf 119307280507017) (lf 1335363) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860085) (lf 8255135771) (lf 140754267521214)) (node (node (lf 6509797401) (lf 138551887888456) (lf 6509797401) (lf 6509797401)) (lf 8412670170696942895236) (lf 122610245099679) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 29139809902597) (lf 15772450916) (lf 29139809902597) (lf 29139809902597)) (lf 40136939708425) (lf 1153045214564909264)) (node (node (lf 110510650499205) (lf 3375461) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 14966972615) (lf 1957999)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 972894631594852500) (lf 17248755897)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 68725987057693) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 101553901350691461298487312) (lf 62129722499121)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 122609976631447) (lf 16846119099)) (node (node (lf 990895282651873420) (lf 123157382692916) (lf 990895282651873420) (lf 990895282651873420)) (lf 680003) (lf 139103322218653) (lf 3391763))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 1695939) (lf 57731139051561)) (node (node (lf 936845489248239752) (lf 3416479) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040452239) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 118208171532423) (lf 117658348077086) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 14564368585) (lf 1139548160517701820)) (node (node (lf 999903581552459926) (lf 1925187) (lf 999903581552459926) (lf 999903581552459926)) (lf 117111747322053) (lf 12913153249393756520478) (lf 3293467))) (node (node (node (lf 40134925950981) (lf 3539287) (lf 40134925950981) (lf 40134925950981)) (lf 828755251310133384) (lf 13758931085) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 116557896908816) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 1744981) (lf 679987)) (node (node (lf 972861642219094152) (lf 14227767331) (lf 972861642219094152) (lf 972861642219094152)) (lf 8389107757) (lf 14832853147) (lf 2105597)) (node (node (lf 6509764625) (lf 14227955796) (lf 6509764625) (lf 6509764625)) (lf 47833655336967) (lf 14967038111) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 16108052592) (lf 55528894275589) (lf 55528894275589)) (lf 12101532530700077023300) (lf 1876195)) (node (node (lf 92919001391241) (lf 3506533) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 16040714383) (lf 16175194287)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 11363716799950764785684) (lf 52232641470487) (lf 1769656)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 972891882211819656) (lf 1062975421309026468)) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (lf 3154436111) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 5838675991) (lf 125354795368476) (lf 5838675991) (lf 5838675991)) (lf 1396180759832051734) (lf 999917878962176150) (lf 68726792364093)) (node (node (lf 52231030431771) (lf 138550545711156) (lf 52231030431771) (lf 52231030431771)) (lf 1728707) (lf 139103053652125) (lf 3293461))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 909419)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 5839167571) (lf 1007733)) (node (node (lf 963857191877664902) (lf 131951999451166) (lf 963857191877664902) (lf 963857191877664902)) (lf 12819325107) (lf 15101272217) (lf 17249034431)) (node (node (lf 2080612377) (lf 16912449603) (lf 2080612377) (lf 2080612377)) (lf 117111478853765) (lf 15101321435) (lf 3293473))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 8707854109071898083468) (lf 139104396091621)) (node (node (lf 46731190542357) (lf 9664552976) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 972878684850651272) (lf 15033172003) (lf 972878684850651272) (lf 972878684850651272)) (lf 103916399665309) (lf 14698569883) (lf 2105569)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 13893181639) (lf 53332690051153) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 118211393151111) (lf 123710025212121)) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 6375989319) (lf 132507057627309)) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 119311307530437) (lf 8389566565)) (node (node (lf 87421711769747) (lf 1925155) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 68725987057755) (lf 17248952545))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 12101532530700077006856) (lf 57731139018789)) (node (node (lf 24740957888517) (lf 3309933) (lf 24740957888517) (lf 24740957888517)) (lf 11611185293) (lf 62128917192783) (lf 1958063)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 12618104422856248672278) (lf 8389615675)) (node (node (lf 86322065875085) (lf 131952670539816) (lf 86322065875085) (lf 86322065875085)) (lf 516157) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (lf 10846892702916925472774) (lf 745551) (lf 15973761222)) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (lf 12819243183) (lf 114912724066449) (lf 132507192107185)) (node (node (lf 84023517438318590189256710) (lf 10940039198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416622761) (lf 119311441764505) (lf 114852565098911132447113276)) (node (node (lf 122608365592731) (lf 14362001475) (lf 122608365592731) (lf 122608365592731)) (lf 55531042054213) (lf 9298167940976408625308) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222823) (lf 6241755205) (lf 1925347)) (node (node (lf 12013723795) (lf 9663963152) (lf 12013723795) (lf 12013723795)) (lf 3288670225) (lf 14430150867) (lf 974931)) (node (node (lf 1261021641035644936) (lf 12080930868) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 8255152219) (lf 16846282943)) (node (node (lf 6509813785) (lf 125357748158536) (lf 6509813785) (lf 6509813785)) (lf 125908377182341) (lf 123710025097375) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 1013431976714764496)) (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 83418980840616371454885892) (lf 98966247473176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 119311307415701) (lf 7852564533)) (node (node (lf 120407060603027) (lf 16107462768) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913244) (lf 68725987057749) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 119311039013063) (lf 107598678058756990325784612)) (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 53331750363153) (lf 62129856946281)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163571348) (lf 122610110881991) (lf 16980598971)) (node (node (lf 846763051944411276) (lf 109963242962996) (lf 846763051944411276) (lf 846763051944411276)) (lf 1597507) (lf 123709890928797) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (lf 11745419399) (lf 1695949) (lf 130857051930790)) (node (node (lf 7674638247921714299016) (lf 3342715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 118208171548823) (lf 13087522846) (lf 118208171548823) (lf 118208171548823)) (lf 8254890043) (lf 14564384921) (lf 1153060609606910172)) (node (node (lf 122608365592719) (lf 15301640259) (lf 122608365592719) (lf 122608365592719)) (lf 55531042021381) (lf 53332690001951) (lf 3195163))) (node (node (node (lf 40134925950983) (lf 3408215) (lf 40134925950983) (lf 40134925950983)) (lf 6789194545579406164104) (lf 15906513101) (lf 62129722662989)) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 14430134419) (lf 1007667)) (node (node (lf 119309428007063) (lf 1597603) (lf 119309428007063) (lf 119309428007063)) (lf 4094074925) (lf 14967087323) (lf 140754267390142)) (node (node (lf 237585) (lf 117661971955796) (lf 237585) (lf 237585)) (lf 8412670172895966150788) (lf 14967070879) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 131956697071716) (lf 55528894308389) (lf 55528894308389)) (lf 44535120453641) (lf 1153045214430691536)) (node (node (lf 92919001325701) (lf 3391845) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 16040714439) (lf 1648378493627121710)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 990909030104334484) (lf 2097368)) (node (node (lf 981886983818403986) (lf 11274838056) (lf 981886983818403986) (lf 981886983818403986)) (lf 516155) (lf 68725718556749) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 972891882211819716) (lf 129757741859012)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 123709085573321) (lf 13577312605488510992464)) (node (node (lf 1677910035) (lf 116558702215196) (lf 1677910035) (lf 1677910035)) (lf 4228177943) (lf 118211661586583) (lf 2072701)) (node (node (lf 8117414155484147122316) (lf 125356405981236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 811075) (lf 139103053717709) (lf 3490067))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (lf 22542605918217) (lf 1794255) (lf 62129453998121)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 8855446076609906966728) (lf 1153054011731607728)) (node (node (lf 711652314142883974) (lf 123155906297886) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107379) (lf 119311307448473) (lf 1153060608667254972)) (node (node (lf 999903581552459918) (lf 1597547) (lf 999903581552459918) (lf 999903581552459918)) (lf 125907840344261) (lf 12913153249393756454942) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173576) (lf 15906611405) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 117657408552976) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 46734814781461) (lf 111830139851395718072385586)) (node (node (lf 972878684850667668) (lf 14228414548) (lf 972878684850667668) (lf 972878684850667668)) (lf 8389107741) (lf 14967070931) (lf 17249050865)) (node (node (lf 794649) (lf 15772319828) (lf 794649) (lf 794649)) (lf 12027628456416746422278) (lf 14966972575) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 16912449643) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 110511187435657) (lf 3539301) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 8781650092566125265038) (lf 16175194319)) (node (node (lf 99516339658901) (lf 10201423896) (lf 99516339658901) (lf 99516339658901)) (lf 11363716796102272647188) (lf 65427317907527) (lf 17181638840)) (node (node (lf 51129237069845) (lf 117659019165736) (lf 51129237069845) (lf 51129237069845)) (lf 12819325087) (lf 105181121531399715726917660) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 972891882211803272) (lf 129757741613220)) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 123709085573265) (lf 13577312605488242360368)) (node (node (lf 5838659603) (lf 10469859356) (lf 5838659603) (lf 5838659603)) (lf 1396180759026647062) (lf 972895731106496662) (lf 14020088513050675347548)) (node (node (lf 87421577519247) (lf 13422362691) (lf 87421577519247) (lf 87421577519247)) (lf 1859779) (lf 9298167940976811344076) (lf 3326229))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 1679437) (lf 876643)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 6107603027) (lf 958547)) (node (node (lf 963857191810515078) (lf 138549069316126) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325083) (lf 14564270233) (lf 17248936159)) (node (node (lf 253981) (lf 16913031292) (lf 253981) (lf 253981)) (lf 125907571875973) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 79790579942186610048679940) (lf 3293535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736881380318609442) (lf 1695823) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 15771762704) (lf 29138736029701) (lf 29138736029701)) (lf 1080961229026328720) (lf 12544308438262509879316) (lf 1859795)) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 16846119067) (lf 17248952545)) (node (node (lf 303139) (lf 125358687682646) (lf 303139) (lf 303139)) (lf 14430052551) (lf 6510338141) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (lf 13893165191) (lf 123710025179345)) (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 7449731143) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 10200834072) (lf 46732801122309) (lf 46732801122309)) (lf 483379) (lf 119311307530389) (lf 8389566549)) (node (node (lf 102815008792731) (lf 1335403) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 9887797121271134814221) (lf 3211631) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906218149) (lf 62127843418185) (lf 16040714415)) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447573) (lf 12618104419007622332438) (lf 13946297033705294348346)) (node (node (lf 121508719730843) (lf 138549740404776) (lf 121508719730843) (lf 121508719730843)) (lf 516145) (lf 139103053766813) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3490121) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 745539) (lf 15973761190)) (node (node (lf 114910844559501) (lf 3187075) (lf 114910844559501) (lf 114910844559501)) (lf 11879702671) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 87421443301523) (lf 92369580261406) (lf 87421443301523) (lf 87421443301523)) (lf 12416622745) (lf 15101272279) (lf 14020088509751603462204)) (node (node (lf 105014031999119) (lf 14362894422) (lf 105014031999119) (lf 105014031999119)) (lf 46734143692805) (lf 1826911) (lf 3473689))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 7315628109) (lf 2056427)) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 14698586323) (lf 974899)) (node (node (lf 101715094462613) (lf 548899) (lf 101715094462613) (lf 101715094462613)) (lf 4094124085) (lf 6376087635) (lf 16040845503)) (node (node (lf 794655) (lf 13422649416) (lf 794655) (lf 794655)) (lf 7822338331541218279556) (lf 15101321375) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 138553498501216) (lf 29140078370853) (lf 29140078370853)) (lf 44535120453701) (lf 1153045214564942040)) (node (node (lf 84122371432581) (lf 3309923) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 990910679573217476) (lf 7852433461)) (node (node (lf 120407194820755) (lf 16912449571) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429847708) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 119310502125705) (lf 107598678076771388835266596)) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 62127843385361) (lf 62129722695761)) (node (node (lf 6641530511650192507012) (lf 10469531676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828761849185206420) (lf 119311441649815) (lf 2056411)) (node (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (lf 565315) (lf 139103322218701) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3244363) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 1679555) (lf 62129454227529)) (node (node (lf 936845489248256140) (lf 3375485) (lf 936845489248256140) (lf 936845489248256140)) (lf 16040452263) (lf 123709085524113) (lf 1153054011731837136)) (node (node (lf 118207768879239) (lf 109961766567966) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 15101272277) (lf 1153060609606910140)) (node (node (lf 855771350710796430) (lf 15302418532) (lf 855771350710796430) (lf 855771350710796430)) (lf 97926681079912863791333380) (lf 52232909938719) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 3473751) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173604) (lf 14832738501) (lf 62129722662957)) (node (node (lf 1220629) (lf 13087408144) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 14698569875) (lf 811091)) (node (node (lf 119307280490633) (lf 13422362659) (lf 119307280490633) (lf 119307280490633)) (lf 4094074909) (lf 14832853203) (lf 140753462083774)) (node (node (lf 794653) (lf 123159530176596) (lf 794653) (lf 794653)) (lf 1630279) (lf 14967038159) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 57729259986953) (lf 1859683)) (node (node (lf 110511187370117) (lf 3424613) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 13893165199) (lf 1974511)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 2097336)) (node (node (lf 981886983952621714) (lf 13087604776) (lf 981886983952621714) (lf 981886983952621714)) (lf 516143) (lf 68725718556701) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 936859236700815496) (lf 129757741858980)) (node (node (lf 918828892453707908) (lf 3506545) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 132505178595529) (lf 13577312605488510992432)) (node (node (lf 47830836387863) (lf 117658213859356) (lf 47830836387863) (lf 47830836387863)) (lf 1396149972701069334) (lf 122609976533143) (lf 68727732019261)) (node (node (lf 990895282651824268) (lf 12080472116) (lf 990895282651824268) (lf 990895282651824268)) (lf 1614019) (lf 121510330736797) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 1925327) (lf 1621353596925313064)) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 8855446076609906966672) (lf 1153054011597390000)) (node (node (lf 963857191877664914) (lf 125354929586206) (lf 963857191877664914) (lf 963857191877664914)) (lf 12685107355) (lf 14564368537) (lf 17249034479)) (node (node (lf 999903581552427150) (lf 16107044931) (lf 999903581552427150) (lf 999903581552427150)) (lf 112713432342661) (lf 12913148743045081579550) (lf 3490077))) (node (node (node (lf 40133852274697) (lf 3244381) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802157192) (lf 14832738445) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 123154966773776) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 51132995510293) (lf 2056419)) (node (node (lf 7969822186296669536392) (lf 14362001443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570810925) (lf 16846151899) (lf 17249050849)) (node (node (lf 794641) (lf 131955623329876) (lf 794641) (lf 794641)) (lf 12027664488512300269574) (lf 8265145767599913156766) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 16913358972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135754491495030974873608) (lf 59930162520101)) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 1712209) (lf 16175194287)) (node (node (lf 117108525703317) (lf 15771828248) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447603) (lf 52232641372183) (lf 17181638840)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 12819226783) (lf 139103322218715) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (lf 3154452519) (lf 745549) (lf 16040878247)) (node (node (lf 927837190414786694) (lf 3506547) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 132505178595473) (lf 13577312604388730732592)) (node (node (lf 47830836371463) (lf 131951865233436) (lf 47830836371463) (lf 47830836371463)) (lf 1396180759831953430) (lf 999917878962077846) (lf 14020088513050675347516)) (node (node (lf 105014032031895) (lf 13423370312) (lf 105014032031895) (lf 105014032031895)) (lf 1613893) (lf 8265136760400524181660) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 5436448837) (lf 1007723)) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 5704933395) (lf 958515)) (node (node (lf 1253401) (lf 11274616867) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 8265118743802991411352) (lf 17248936127)) (node (node (lf 6509813789) (lf 116561655005256) (lf 6509813789) (lf 6509813789)) (lf 125908377247941) (lf 15101321431) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 5436465223) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 131951059927056) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 12544308434414017740820) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 15301640227) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 9224371956933029675162) (lf 17249050865)) (node (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 118210990497927) (lf 6510338129) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a393c65f0e4d 0xcca511c13d0286 0x8be093822f0702 0x289609382290665) (w 0x6b2513c4db0a49 0x13e2514c2a3054a 0x2194515c73d0dd6 0x22643ce879f11aa)) (q (w 0xf143278631112e 0x25c00f4a2d8cd6 0x234c44a4a2f8116 0x148a519c8af1463) (w 0xc6a291c5290dca 0xc0438785298202 0x28de2f78538946b 0x20fc51cc8dd10d5))) (q (q (w 0x204a51ec5231477 0x234c4684a3f91ba 0x290e39e88831483 0x116a522c2d3017d) (w 0x6b40d884770ada 0x291e37f864688ef 0x6bc0db8357032d 0x292e51c87c29493)) (q (w 0x1492526c6ed0675 0x7a527c6e70de6 0x143c288803f022e 0x294e180833a94a3) (w 0x1ca43a64a558282 0x296626d84fc94af 0x7a52dc14d0a75 0x6b252ec1110242)))) (q (q (q (w 0x7a52fc185022a 0x149a530c1470296 0x136c3888a638282 0x299e52088ae94cb) (w 0xc6a534c6b50e7a 0x1dcc52b4a6b81f2 0x1c6a537c9bb14db 0x8ac1394a71868a)) (q (w 0x26b42a989ae94e7 0x155c2ae89de94eb 0x244c2a9891494ef 0x156c4f14a7994ee) (w 0x156448c4a7b8aba 0x217a53eca7b1226 0x209253fc86b11ba 0x1ca43a84a8191a6))) (q (q (w 0x2a1646e88809507 0x1bd2543ca7f09fd 0xa3245dc7a71176 0x1dcc38a4a89873e) (w 0x202a546ca0f1517 0x23243fc4a8f918a 0x2a4e51f88069523 0x218254ac6ef0c59)) (q (w 0x2a664418a9791a6 0x1922542ca8510d5 0x222c4444a9b87fa 0x2022415c82b1113) (w 0xd3c0c14a819502 0xff429e41838ad6 0x15ae4628862869f 0x264a2f0c5e10a75))))) (q (q (q (q (w 0x1d3a54ec3470692 0x92c0324a9f8e52 0x2a8e46e88229543 0x1f32552c7771505) (w 0xd2449547cd9192 0x2aa6111828c954f 0x2aae49681251269 0x26b23dfc7bf0289)) (q (w 0xaec19c4aad8aba 0xf4c28b42bb857e 0xc5e1808316857f 0x1f5a557c67b0ea9) (w 0x28cc35f47d78f42 0x1ff443f88529563 0xcb2559c27d0896 0x46400f4ab5861a))) (q (q (w 0x13ec36e8502956f 0x9f43cc87fe89f7 0x2ae6378862c8fff 0x296a55dc3850ea1) (w 0x47c4d74a5b8be6 0x1442555caab023a 0x16dc22d4abd8b72 0x11a421d4abf8b4a)) (q (w 0x234c4044ac18872 0x16ec34087549587 0x219c445880e958b 0x13fc564c31d158f) (w 0x2b3638783011597 0x2b3e2ae854d13c1 0x2b4644c88b510c9 0x246a569c62d09fe)))) (q (q (q (w 0x222c4334ad58cd6 0x2b663878aca95af 0x1c5a56dc7730e2d 0x11c422d4add868a) (w 0x814103827295bf 0x2b8e2c0875095c3 0x9f2572c6f309fd 0x179c30947fd8ffa)) (q (w 0x2ba61a4899e95cf 0x2aea575c24b04e9 0x11bc22d4aed8b66 0x6342bf4aef8ada) (w 0x52400f418d89de 0x253400f4af1829e 0x53c0a48945928a 0x29844a9494d829a))) (q (q (w 0x25364a68979138e 0x270c4ba8a6112a1 0x2a3e54788d495e7 0x2afc5284af58636) (w 0x2bde46288d4957f 0x2ada57cca8f0e81 0xd41984ab7825a 0x16d4235838f087a)) (q (w 0x116c00f83d30a2e 0x2bee38084e709d2 0xc3457ec5710e05 0xf6c1e9801f08b6) (w 0x2adc57d85130a22 0xf4c094851695f7 0x13a422d801f0b6e 0xafa57fcabf09ce)))))) (q (q (q (q (q (w 0x139c22d82bf8b6e 0x2c0e08f8abf1603 0xf4c21e846b0a2d 0x139c274845b145e) (w 0x15b42b88770960b 0x144c28883d308b6 0x7a582c3b9160a 0x2c14583c1230226)) (q (w 0x2740b94b058772 0x79c47a894d1613 0x1de45014b0b83ee 0x10f2586c7470cd6) (w 0x5a40eb4b0f80ce 0x79c47a895301a2 0x15c42e14b1183ee 0x144c2888abf07c2))) (q (q (w 0x144c57785109627 0x139429d8aef960e 0x296c37c8770960f 0xd1c4d74b158be6) (w 0x2c4c5784b17922a 0x2482589c4e502ce 0x43c00f4b198ef2 0x18dc48d4b1b8236)) (q (w 0x240a58ec6690cd6 0x247c55f8b1f83de 0x1fb2590c4e5040e 0x964591c80911a6) (w 0x85417386510632 0x2c9e08d817a964b 0x23cc49a81a50191 0x7bc4a881cf02e6)))) (q (q (q (w 0xe64099806703ee 0x1fb419c833d04ae 0x20243d3879b1026 0x2ca61808319100e) (w 0x2c12595c4710d1d 0x190c031820707f6 0x1edc46387f6960b 0x18e23fbc10b04fa)) (q (w 0x1ccc3814b2d87b2 0x2cc63d288da965f 0x2c02599c1f711bd 0xa1c57d8abf0256) (w 0x2bee1a2824f04fe 0xde42c98af90631 0x1dcc4914af98e12 0x1c6c1038afa9603))) (q (q (w 0x2bfc58f4afb8aa6 0x81c1dc83fb0aa6 0x1dc259ac91f00c6 0x2ce619c8b378726) (w 0x2c6259dc7111026 0x1d1c1068b3d963a 0x1e9c40388cf0632 0x248c38485931676)) (q (w 0x8f418087150ee6 0x2d06180831a967f 0x3bc46a879d1016 0x1c242c985110e82) (w 0x1c8454589230b86 0x11542498b3f0df2 0x17e41dc85190816 0x2cfe1b7819900c6))))) (q (q (q (q (w 0x2cfc48b84031641 0x190432180630772 0x102a59fc90d166a 0xee459f844d1642) (w 0x2412590cb3500c6 0xcf41cc813303ae 0x1d6c3d388130672 0xc041b88741119e)) (q (w 0x1c24390823d0e22 0x2c7259fc90d1246 0x195412c86bf041a 0x24125a1c4ab05ce) (w 0x2cfc48b4b4583ce 0x100c24985810b72 0x1be455f8a51092e 0x247c03182070772))) (q (q (w 0x294659089030e2a 0xee420584e5157d 0x1c6a55fc063040e 0x2d1e1288b3f8696) (w 0xeac17580d111bd 0xce440987a71046 0x248c490839306e2 0x1c443b987790ee2)) (q (w 0x242c13382650602 0x100c2498917168e 0x294455f8497091a 0x8f44868b211206) (w 0x1c6c59a891f0c86 0x22cc5a14a518e2a 0x20a43ce879f0fde 0x16042874b21904e)))) (q (q (q (w 0x106c38283bf0e7a 0x18dc46888431236 0x8343cd879d163a 0x2d0c12c88af1162) (w 0x2d0e32a82e70956 0x2c741df83290a25 0x22c442386bf0836 0x1fbc3f9879d0f42)) (q (w 0x1dc437c87211686 0xfbc22684930d1e 0xb9c2558923123e 0x2c7a5a1c9210caa) (w 0x1dcc3bc8b43157e 0x1c54489891f047a 0x93c165827f1216 0x18c103871b068a))) (q (q (w 0x2cd4320864314a2 0x2d0e462884294a3 0x2cc640d8b310e7d 0xc044908339163a) (w 0x243436a870906e2 0x1c441a2826504c2 0xe4c1658923049e 0x1da43b787210e52)) (q (w 0x1da25a3c23d040e 0x1c4c5a34b498e52 0x2d2e03c88de968f 0x2b525a6c8c30f1d) (w 0x18d448d4ad58c6a 0x18e4153868e969f 0xa9c13b4b518c6a 0xa325a9c68f0542))))))) (q (q (q (q (q (q (w 0x23143f74b558706 0x2d525abc8b10fdf 0x2d344274b5586fa 0x2d66225800b169b) (w 0x2d6e48789071445 0x2d763d388cf0e79 0x1644521ca430c05 0x2d7e37586dd0ce2)) (q (w 0x1d6c38180e903a1 0x7c0a0890503ae 0x1e443c78b5b0042 0x146c5af844b109e) (w 0x1364487891d0266 0x7441d0451b89c2 0x1c0c165835b01d2 0x75c5a24b5f8ee2))) (q (q (w 0x13645af8b618eb6 0x1e9c467873e96bf 0x2c74199881306ca 0xc441148341156e) (w 0xe4c165835b049e 0x7c5b087710e06 0x136411e820716be 0x1bcc37586e50dba)) (q (w 0x2aa6554832e8683 0x2d7e3d388130679 0x38c381875b03a9 0x2d860ad815901ca) (w 0xd025b1c3e516a1 0xee426c851b16c2 0x19043218063040e 0x24842558923122e)))) (q (q (q (w 0x146e18083188683 0x8ac486870906e2 0x242c5a98637041a 0x106c20e865500ce) (w 0x24844918807107e 0x2d8648f8b51077e 0xa3418087311675 0x247c1158227121a)) (q (w 0x1c84468873e96cb 0xc044208b3b0f36 0x243420e870906e2 0xaac5a9833300ce) (w 0x2d9458e86370d1e 0x248c11e82070492 0x1e9c48f8b51077e 0x2cee49084ab16c2))) (q (q (w 0x1e8410687f304b1 0x106c34788470c6e 0x93c32a82e704fe 0xefc2868b3b1216) (w 0x8f410383ef16a2 0x247c320864300c6 0x213a59dc9210956 0x2d342254b619186)) (q (w 0x148429385c916b6 0x2d36388890f123a 0x288c13e8395067d 0x229c3c6878b0ff2) (w 0x1ad417182dd0d2a 0x1e8445688190d7e 0x2d3443588710f4e 0x247448383c30792))))) (q (q (q (q (w 0x1c4432784ab121e 0x1cfc1d183388f1b 0x18a435f86e90de2 0x204c44a88d11162) (w 0x210c3d3879b0f3a 0x1e3420d883f1082 0x1c14327866b0956 0x1ba431543a38e22)) (q (w 0x246c11e83a28f1b 0x248c49083411676 0x2d1c38b87730ef2 0x11f424b848d0926) (w 0x150c48b840b089a 0xee459a891314a2 0x1904321806307de 0xf143348b4e8683))) (q (q (w 0x33459943a3877e 0x10431b868f0542 0x2d441f3803b006e 0x234c42048a7923e) (w 0x13e420d8a5190c2 0x229c48d83c50c9e 0x16343bc89210956 0x10341dc89230e0e)) (q (w 0x1dcc1f7891509b6 0x102c2268497091a 0x190403183b90a32 0xa32453c40d0682) (w 0xe8c35f4b358616 0x242c32a82e70836 0x2cee34386368747 0xa325a3c3010671)))) (q (q (q (w 0x1e5a5a6c37f070e 0x1b3459547978f32 0x18dc13b86390542 0x1c0a366c3450456) (w 0xa0c18887998e5e 0x13ac1f3800f0d1e 0x2cae366845b16a2 0x2d3e18787310e05)) (q (w 0x1c6c295c01f0a56 0xa3431c8261045a 0xee4595868b08e2 0xa325adc063040e) (w 0x89c116871b0a56 0x2d6c31b852b84c2 0x18c10383b90ef2 0x193c58c4b5b923e))) (q (q (w 0x2d962068b5b1236 0x13e43758b3d0e79 0x21043cd886111a2 0x2d940338263083a) (w 0x248c2c6870707de 0x14ac31c4b3d922a 0x14ae1df83c51236 0x18c10383b9167a)) (q (w 0x14aa59ec915123e 0x247c03182070772 0x98c5ad891a8a57 0x1bac39e8b1d0cd6) (w 0x1e6c43088d109f2 0x2484295841b1082 0x1634383840d07de 0x14ae3bc89151246)))))) (q (q (q (q (q (w 0x13e45adc6ef0c51 0x22563cd8861112a 0x2c62295cb3d0a55 0x1904124852b0956) (w 0x14ae1a089170806 0x93a59ec115003d 0x2d9e0318b65840e 0x7c2358033036d)) (q (w 0x2bc52f80c9019e 0x243448188df120a 0xdc41ba81f703ce 0x108a5b4c3ab06ca) (w 0x3243cd80671082 0x240c3a080af11a2 0x7dc0f783a511be 0x1c84397845b16d2))) (q (q (w 0xee41738b210ee2 0x12ac491891f07de 0x180a590c9210caa 0xb0c5904b699112) (w 0x8f410382cd0596 0x100c320864300c6 0x248c2c68707122e 0x242c3bc8341122a)) (q (w 0x2c8645387730a56 0x2dae27c83bf0c69 0x18c1038b21049d 0x229e45387730a56) (w 0x21c256ac66915a9 0x2db640c8b219116 0xe9437083390a42 0x2b5439e87470dda)))) (q (q (q (w 0x217c46784f9077e 0x163438384db07de 0x2dc6049843c96df 0x21ac5b9c7110a41) (w 0x136c5b7cb6f0f4e 0x2d4448d4b7587de 0x213c225845d0796 0x149c511878f0f22)) (q (w 0x13f41df802f0e22 0x1e74435886309f2 0xfbc46788d50f4e 0x2474483891f0c82) (w 0x163438384db121e 0x172c1a089151246 0x244c1fe89170b92 0x8bc59e83329447))) (q (q (w 0x93c14683450446 0x243448182cb073a 0xd941b883750ee2 0x81c39e87470e42) (w 0xc841a54b3d923e 0x984277872f0e06 0xf5438d801f08b6 0x2b5448d84290082)) (q (w 0x288c59e8b1d0cd6 0x16345ba85cd120a 0x81c1dc89230e0e 0x247c3208063047a) (w 0x245c490864307f6 0x2454453891307fa 0x45455a48a78682 0x2c76512801f156b))))) (q (q (q (q (w 0x2cf6328821504b1 0x229e3bc8773114d 0xe8a5bac2151459 0x245432083ef0a56) (w 0x103420585190682 0x210c03184930772 0x1e7c45988850f3a 0x24842558603110e)) (q (w 0x1dcc45385c70ef2 0x14ae31c891a8747 0x8f43b98b6f1245 0x136c45385c70c82) (w 0xe8c48983fd122e 0xd0448a87791242 0x163458043a387de 0xe8e1a089150746))) (q (q (w 0x13f23cfc72b0e05 0x229e387858f020a 0x13e41df83c50a55 0x854329862c8a57) (w 0x2dbe46787409603 0x204c48687a706e2 0xb2c1278339068a 0x1c5c296876f0726)) (q (w 0x1bcc26d89170e2a 0x8f410386e50dd6 0x14aa5bbc58d00c6 0x1d0446a879d10c6) (w 0x14b448987690e42 0x288c290452b87fa 0x1d1c46787a710d6 0x1b5448d89210cd6)))) (q (q (q (w 0x1034214842d0c72 0x14ac48b855f0e22 0x984132890d06e2 0x19042fc83ef068a) (w 0x24545bb858d0e6a 0x1c5c38a86430682 0x2b545ae452b8746 0x1b54290892110d6)) (q (w 0x245c214842d0e22 0x124c29687210816 0xb0c3b7876b0b8e 0xfbc1dc824f0596) (w 0x19042958063040e 0xd0448a8b770b1a 0x14ae1d187150c86 0x21c43d08819168d))) (q (q (w 0x288e1c987110a42 0x136c51183451219 0x171c1658917049e 0x1c5c3b4876b0a5a) (w 0x81c1f787290e2a 0x14aa511c063047a 0xe8c51189230e0e 0xd063218341122a)) (q (w 0xe8e40783711469 0x1cf2295c52d0e29 0x13f4431879d11aa 0x2b5626d8b729447) (w 0x116a1a0c1f50681 0x1b54368848d0d0a 0xa843674b5d8772 0x14ac3b74b738daa)))))))) (q (q (q (q (q (q (q (w 0x14ae295876896ef 0x29525bcc5430e29 0x2dcc3484a558e22 0x9941274b7b8d9e) (w 0x1cc41464b7d8586 0x2e0613282fa96ff 0x1e843f982e704b9 0x19542558423108e)) (q (w 0x2e165b6833c9707 0x2e1e09d83010a46 0x211a5c4c6730e7d 0x2e363f98b8b9116) (w 0x13e23e5c7a50f95 0x3ec4964b8f878a 0x2e4e2b588d49723 0x19a41df873d09f6))) (q (q (w 0x2e5638386370c72 0x219c3a086eb09f9 0x203c3ce87a111aa 0xdc451a87a19016) (w 0x4042c68b978e0e 0x1e443c7800a9733 0x1e461b28a348f1f 0x13f23d0c7070f41)) (q (w 0x2354379879d10c6 0x1c1c3d087410636 0x2e762af87149737 0x2e6a5cfc4750c69) (w 0x11b43484ba186e2 0x10825d1c6d10daa 0xefc5154ba58ca6 0x2ea60c381d2974f)))) (q (q (q (w 0x2eae4f2866b13d1 0x2e925d6c0410469 0xf144da4ba580f6 0x4045d04baf935a) (w 0x2ec625688ea9743 0x206a3fac7a50fe9 0xc3400f481b8f4a 0x2ed61968a251767)) (q (w 0x108a5dbc2490519 0xc725dcc4ab0caa 0x20425ddc1010602 0x11c41f34bbd8f4a) (w 0x1b3431b8639006e 0xa1c1274bbf8456 0x8341df86389783 0x2f163d0831a9787))) (q (q (w 0x2f125cbc101172d 0x13b45a74bc78e0e 0x8b4113801f051a 0x1fee3fd827c969f) (w 0x1b8437687211671 0x1e7440988d50e7a 0x1e7642f88630f4e 0x233c27e86eb0e79)) (q (w 0x288a3d3c70710be 0x218e38386ed0de6 0x285259cc6e90c51 0x213c2254bc98ca6) (w 0xe041bd828c909f 0x2ed61a28bb51797 0xccc19682291765 0x1bec1ac8aa89767))))) (q (q (q (q (w 0x1bac3a043598cce 0x1e6c43088d109f2 0x22ce45a88b29553 0x2f361e2864f0835) (w 0x2f3e3b987791441 0xcc2295c7290a55 0x6242bf4bd18df6 0x2f5639785ed17a7)) (q (w 0xa345ebc68b0c6d 0x1cbc398826108b6 0x14b41658769049e 0xee438a871716ee) (w 0x2caa5ecc063040e 0x18e423883e7006e 0x234c3e24b2b8c6e 0x1041f34bdb9012))) (q (q (w 0x2f7e518884097bb 0x8de19282a3046d 0x24ca59ec2e71679 0x28c43f64be181f6) (w 0x1afc3d288b897c7 0xd405147a5905a 0x2f96151832c8147 0x2f9e38781010639)) (q (w 0x1f1c422c8b51089 0x2e460808b9097d3 0x6da074c0e90621 0x13540694beb8152) (w 0x2fbe344863697db 0x1f125f8c2cd049d 0x2fd627f8bf3952e 0x2a5fbc58b09f1)))) (q (q (q (w 0x2c723c3c7890f0e 0x218427e4789868a 0x39c381479b8f36 0x2c7651c880681cf) (w 0x1f1c5fcc8b50fe1 0x2ff65c2852697f7 0x2ffe388813b0602 0x2f9a5bfc66716fd)) (q (w 0x93a5f3c1fd0402 0x2daa5dac207176a 0x1d044fe86690dd6 0x21843838b0d0e8e) (w 0xe6419f486191a2 0x1bcc19e4b0d8e22 0x3006394876a96d7 0xcda5bec20716f9))) (q (q (w 0x149a19bc33f0dce 0x154c205433f8e22 0x30165ed831c9807 0x2d22551caa310d5) (w 0x171c5a44c078926 0x302e272853a9813 0x2bea5c3c711170d 0x190403183b907f6)) (q (w 0x30362a9871a95f7 0xc3428a8037003d 0xa7419782770e02 0x303e55b8bb30446) (w 0x1c0c11484e9003d 0x303c59a8ab7065e 0x115422b8bb50b86 0x150c2a9840b089a)))))) (q (q (q (q (q (w 0xd145d9871b06b2 0x18c55b86410492 0x1dc259ac3b9040e 0x303e1968bb58df6) (w 0x18e25b5cb6b0a4d 0x1bcc2934c1187ca 0x204c4358b6a9827 0x2dae09d886b8e22)) (q (w 0x81c1248bcb0f11 0x1e6627787988f13 0x96a60ac3710e7d 0x21ea60bc2150ca6) (w 0x2bfa548c27d1522 0x81c1dc840b0aa6 0x1bb43a04aff80c6 0x150c55f4c198636))) (q (q (w 0x75a57fcaff07fa 0xe743b84c1b8266 0x307e5bf828d183b 0xee438a8b791805) (w 0x23644078c189807 0x1dcc4dd4c198e12 0x1352611c3471843 0x309606480d1015e)) (q (w 0x2402611cc230681 0x19c03c8c2781a2 0x93c4d382c31706 0x2502614c207047a) (w 0x30a43c48c2b83de 0x27ac03183b907de 0x125c6108773179e 0x15742058457091a)))) (q (q (q (w 0xee4611871b0a9a 0x26ea610c34100c6 0x15741a3840b180e 0x308438a87170a9a) (w 0xd0432180630772 0x30862a6871a980f 0x308e445889b0c61 0x1c0a614c08f0195)) (q (w 0x1e45c14c2d89e2 0x30c62ab871a985f 0x1c6a619c1e712b9 0x23743f54c358aba) (w 0x15345454c379026 0x1b5261dc3411873 0x1dcc5a44c3d8efe 0x30ec2058493187f))) (q (q (w 0x30ee32180630772 0x2a2a620c1890361 0x30ee1a08c3b0aba 0x19c03c8c251201) (w 0x93c4d382cd1706 0x27ac38d834916fa 0x8f41fe854d0806 0x17e403183ef040e)) (q (w 0x30ec1a08779179e 0x2ff63888bfc984b 0x25745178185039d 0x2ff4099814102e6) (w 0xfec58189f909b6 0x2c6c50f83ef047a 0x287e10383b900c6 0x30bc2468067184d))))) (q (q (q (q (w 0x287c4f5840b1706 0x93c4d382cd0596 0x8f438d834916fa 0x18c1dc83ef040e) (w 0x301c1a08bcf0602 0x287e61d8c25140a 0x3a40c2875b1859 0x25740e881d7030e)) (q (w 0x125c5fe81330282 0x102c26d84550926 0x287c2ab855d13f2 0xee41f78207047a) (w 0xd04180831300c6 0x30945028c070c82 0x1d6e61d8c2b1876 0x75c50fc14112b9))) (q (q (w 0xb2c26d849317fa 0x28144fc840b059a 0x155c2ae816d049e 0x1c5c38a83490a9a) (w 0x8f461d83010eb6 0x18c1dc83ef040e 0x2f123adcc070682 0x2c0e3848379020a)) (q (w 0x2d1a5e2c0dd03a1 0x19ac39e4c078732 0x309e2ae840a984b 0x2c1a616c3491861) (w 0x30d2583c3b90806 0x2a143014c3b8692 0x219c4458c189887 0x311e1808bfc988b)))) (q (q (q (w 0x93c624c2cd0191 0x2a40bd834916fa 0x2b3c4f08b0b013a 0x23d40f78937040e) (w 0x2a46144b0b83ee 0x27f45a883e71897 0x2f34226848d092e 0x2c2c20684ab0816)) (q (w 0x7dc49b88f51636 0x2184469884103de 0x81c5008a0306e2 0x1cd403183b907de) (w 0xe2a430c58d09e6 0x6bc14e8b0b86ae 0x39a626c0cf036e 0xa345bf8171061e))) (q (q (w 0x81c16180c51702 0x81c5e040c58ef2 0x255c5ba894681cf 0x39c1c581b1030a) (w 0x18d406280d10136 0xf9c62680ad0d1e 0x81c58d8c4b003e 0x1de438483130e6a)) (q (w 0x24aa062c40d09e6 0x2dd6033809b1706 0x32c161829f183d 0x3144928b7501a2) (w 0x7bc2c68207047a 0x2dd63988c1c818b 0x6145c0c095003d 0x4cc0e88bc182e2))))))) (q (q (q (q (q (q (w 0x93c1a4830117fa 0x2c6c1f7823d0596 0x307610383b900c6 0x30740eb8133188d) (w 0x16f406288e311c2 0x1154249848d092e 0x10342058457089a 0x18c1dc83ef047a)) (q (w 0x136c27987350bf2 0x7dc0f7877910c2 0xb3460d886a818b 0xd24467824f11ba) (w 0x1dc4390871b0e82 0x307260dc207047a 0xfbc60d82cb017e 0x2fe1b8870900c6))) (q (q (w 0x15741a480a102f5 0x5cc0c28a2e9837 0x2ff41c5813308ee 0x93c180827f050e) (w 0xfec2ae80bf1836 0x238c47088f11636 0xfbc103823d11fa 0xd0432180630772)) (q (w 0x7bc189875b0e6a 0x2c6c0d840bf83ee 0x17b42b68579124a 0x131422d872f0ee2) (w 0xb34165838b01a2 0x9fc14382890586 0x93a47ec09d040e 0x81c58d8a2f9836)))) (q (q (q (w 0x28ba60ec0630772 0x311427e4a2f840e 0xfec47e8a2f01de 0xd0432180630772) (w 0x163438483130e6a 0x6140e84a2f8eb6 0x125c625801f14c2 0x24cc530c493091a)) (q (w 0x2fc517840b129e 0x18c1dc8207018a 0x218426d858d0c86 0x19041a0877903ce) (w 0x2fe0f7875b06e2 0x3072062c3b914c1 0x23fc062840b11fa 0x7dc05f893f12b6))) (q (q (w 0x18c1dc820703de 0x1d6c39a83410c86 0x2fe0f387790626 0x342430cb1b1781) (w 0x2e0c4718a2f80ce 0x1034205848d185e 0x29864ad83b907de 0x251c5308b05129d)) (q (w 0x1c4c12782890596 0x81c11e834916fa 0x25443bc834100c6 0x30c41a48bf1017e) (w 0xd04031820712a2 0x3144794a61817e 0x2c6e0f781f7126a 0x30c438d855d0816))))) (q (q (q (q (w 0x2f0603183b9040e 0x18e420583d508b5 0x2ca44f88b1b041a 0x27dc4cd82e7164a) (w 0xdc438483b9047a 0x93c16582890602 0x2dba58dc063040e 0x21ac28888dd0b02)) (q (w 0x2c6c0eb813302ce 0x1c8439781e714c2 0xb3416587710df2 0xd245be8713049e) (w 0x18c1f78207047a 0x1c241a086430c82 0x1d6c1b880bf0ef2 0x79c5304b1b8e22))) (q (q (w 0x2fc1a08b1b1782 0x102c2468b109637 0x93c16682cb160a 0x155c618834916fa) (w 0x81c58d89ed1402 0x2fc1a080630772 0x18dc56f86389623 0x29844f8820d0bda)) (q (w 0x79c1738b251652 0x27dc4cd83010e22 0xa241668b0513da 0x8f41a48b7d049e) (w 0x1de43848641040e 0x1d843ad8371017e 0x2c44249840b0aba 0x2fe1a080630772)))) (q (q (q (w 0x1fc439f88b511ad 0x1c245928b3d0dda 0x1c6a3f8c66b06e2 0x124c205855d017e) (w 0xd0403183b91622 0x2c540f38950817f 0xd2438d4a618a9a 0x2984165824f15bf)) (q (w 0x2986031854d040e 0xe6449280b30359 0x65c4698815066e 0x4cc0a48af111a2) (w 0x1cbc29d874108b6 0x2c543b886f90e42 0x9fc14482cb0716 0x8f41a480e7049e))) (q (q (w 0x1c6c2a68735040e 0xc045e38b0301de 0xdc42a687090626 0x11dc49240b38b1a) (w 0xa24074838b03ce 0x93c381827f050e 0x2c0c077871b0692 0x1cd41038301178e)) (q (w 0x1d642c683710626 0xee405985f30a62 0x1dc2059c54d00c6 0xb2c5838aef1626) (w 0x13941a4824f0512 0x18c1dc82071862 0x1d6c39a85f90c86 0x39e20183410a9a)))))) (q (q (q (q (q (w 0x100c07380b314c1 0xd043218641017e 0xd1c38d40b38eb6 0x39e0f38948817f) (w 0xd2412782cb162a 0x153405f82070e36 0x2cc1a0864300c6 0x2e0c51788ea88ef)) (q (w 0x102c4d6848d185e 0x23f2298c3b907de 0x7dc47581ef03ce 0x1de44dc853107f6) (w 0x2a745be824f059a 0x81c11e83470692 0xd0432180630772 0x11dc059875b0e6a))) (q (q (w 0x264c61a85308eb3 0x8f416182cd0492 0x1d643bc89b900c6 0x14c605984770682) (w 0x23ac60e80c50815 0x7bc0fb8949125a 0x18c1dc820703ce 0x23f646c8c24818b)) (q (w 0x312430c86103a1 0x2cc23b83410a62 0x9dc1868b808167 0x28bc47940c5865e) (w 0x1de44fb8c2f1706 0x8f416182491336 0x2f2c0f789348a63 0x123424b89df0a62)))) (q (q (q (w 0x1574205845707de 0x18c23b83b9017e 0x1d6461882070166 0xb2c60745318682) (w 0x28be1038bb3049e 0x2b3c5018a2d13f9 0x4cc0b84a618e0e 0x298426d87110a4e)) (q (w 0x1d0446888d310da 0xd411987210ef2 0x30c400f84f10e06 0x834383858d017e) (w 0x2d42530ca5d065e 0x3c1f382390ef2 0x9245da832f14c2 0x19041f7827f0596))) (q (q (w 0x14c41b284551862 0x115c2268493145e 0x11dc05f855d0816 0x2cc1a0820714ba) (w 0x18c32187350eb2 0x312298c75b0772 0xd4c14682a3053a 0x14c412783590ee2)) (q (w 0x102c22b8493145e 0x2cc52e80bf0aba 0xee410384770eb2 0x2ce1a0864300c6) (w 0x3161c682830721 0x93c1acc3490e2d 0xd040318207071b 0x155c38a43918166))))) (q (q (q (q (w 0x14c65ee863688ef 0x1dbc2498c270e29 0xb2c3acc3b916ee 0x18c1a080b30722) (w 0x156c38a40b38c86 0x1d64165838c8683 0x1cfa1c6c063040e 0xe46383866b074a)) (q (w 0x33412b807511ed 0x18d431c8479041a 0xcdc1c88a070eb3 0x233c3f5881905ce) (w 0x21ac43888dd1116 0x1b5409d8ad5141a 0x267c4f78a0f13f6 0x10b4214842f1232))) (q (q (w 0x116c601840b0ab2 0x1cbc2e384930e2a 0x2ddc3b5876f0e42 0xa2416682cb1802) (w 0xfbc103823d049e 0xa260318b7d0772 0x19a43358637140d 0x21ac46e88cf0e7e)) (q (w 0x26cc09d870906e2 0x2ffa3adc91913f6 0x27f44f889b509b6 0x2e844754a2f9236) (w 0x1844068858111e6 0x2cc45a34a6183e2 0x1c44530890d06e2 0x2e842c0861094c3)))) (q (q (q (w 0x298448b89ed1362 0x2bbe335870514c3 0x29843838709135d 0x2bbc51786370cd2) (w 0x123424b876f0726 0x153c2ac840b0926 0x1c541dc83ef0eb6 0x2ffc26d89f6945f)) (q (w 0x28344dc8a030a9e 0x136c4fc4a619242 0x26ec502854f17fe 0x29845178923141e) (w 0x1ca45bf871516ba 0x8f433387210e5e 0x28be03183ef040e 0x1c52530ca930635))) (q (q (w 0x124c2058aef8ab2 0x99c1308a2f0ed2 0x2df41448add0492 0xee432186410166) (w 0x2e1c4d94af180c6 0x171c578891913f6 0xfbc11e8a2f0ed2 0x92456e806316fa)) (q (w 0x2cc144826104ce 0x2552130c6410c86 0x17cc2ef8a2f83c6 0x2bd657a873e95e3) (w 0xc04080870f06e2 0x27bc5078a070cd6 0x2d742a38a0d1366 0x1cbc5bf8bd90e2a))))))))) (q (q (q (q (q (q (q (q (w 0x2bc43b486670e42 0x14ae2958b79040e 0x2464578c5470e29 0x92413084030a56) (w 0x18c5be828915ba 0x1c5c05986430c82 0x95a130c643071a 0x1bac27f4289961e)) (q (w 0x11c431b438d8e7e 0x2eb431b452b8c72 0x2fa582c68f16a2 0x2e342104b078ab6) (w 0x2c3e03d83c504ba 0x4ec3f588dd10d5 0x2e4c27c4b1184ba 0x2c6e1e287471627))) (q (q (w 0x11345a8868f0a61 0x15342ab855d0816 0x25c21e45318772 0x18d411a846d164b) (w 0x18da594c3d50c72 0x1b84106873f0cd2 0x20244688b470632 0x209446e88d31026)) (q (w 0x25541cc83ab1046 0x1134594840b162a 0xc045038531160a 0x26cc38483710fe2) (w 0x18c1dc8207047a 0xb9c1288a0f1416 0x1fd412c47f1941a 0x1cfc10688db1027)))) (q (q (q (w 0xd9437d8721065e 0x124c3358c0f0ee2 0x102c32a8a070e0e 0x157453d853113de) (w 0x2fc1a3854d0aae 0x9fc16587f114ba 0xee4103823d049e 0x282c321864100c6)) (q (w 0xb9c1288773141e 0x1dec0598779141a 0x1954588453184c2 0xfec4fd89e300f6) (w 0xb9c1f7823d0806 0x14c448c8779141a 0x1fc605982610ef6 0x40449c8aff13dd))) (q (q (w 0x23460598a0b01f2 0x14b429781d712a9 0x2dac1d589fb0732 0x201c46988dd104a) (w 0xd2c18d871b1012 0x1c241b8830111a2 0x246417383ef0626 0xb2c16687f10a62)) (q (w 0x28343b98a0f049e 0x2cc130877b0ef2 0x18c1038251047a 0x28c23c80cc8a5f) (w 0x18e431a88f71013 0x108c1df849f095e 0x1fcc44588470842 0x2c3c12e845b140e))))) (q (q (q (q (w 0x27bc03d86550e5e 0x14b42a189e30ee2 0x282c1dc83ef07fa 0x2d4252ec91904a2) (w 0xcdc1c88a070eb2 0x1bb4438888b1032 0x1fac26d8bfd0a4e 0x10a446e89ef119e)) (q (w 0x2dac57d842f085a 0x27ec20587110276 0x19041dc83ef14ba 0x24641738a0b0c86) (w 0xb3416187f10a62 0x1dcc507824f0596 0x94411e8779141a 0x14bc4d98063040e))) (q (q (w 0x1d6605982610ef6 0x18d4106846d0511 0x7a144cb510c72 0xf541ee845b0f32) (w 0xcdc1c88a070512 0x1bb4438888b1032 0x136c5fe852705fe 0x23744f788cf0fd6)) (q (w 0x1c4409d8b6b15f6 0xfbc10389fb0816 0x282c32080630772 0x1fc4298891905ce) (w 0x1de45068773141e 0x1dec29789b3047a 0xa263ac80b304c2 0x2d4431c88090c69)))) (q (q (q (w 0x2adc27285128723 0xe4450383c513de 0xefc24f84af11ee 0x222c42384210846) (w 0x1ec32a825d0fe6 0x1d6414483fd13c6 0x282c32083b907de 0xb0c298891905ce)) (q (w 0x28343b9824f059a 0x81c128823d0ef2 0x1dec29789b300c6 0xcf2127c0b304c2) (w 0xdc418088d114c2 0x1dcc507823d0e12 0xa26130877b0166 0x1e24166c1e91271))) (q (q (w 0xee409d82891366 0x267c3888a0b00c6 0x9843bd80b3049e 0x29f4574871a8513) (w 0x10341fd82891232 0x93c130877b0166 0xe462cb8b028513 0x5044aa88611272)) (q (w 0x8f41808bfd0266 0x13e2297c4db040e 0x165c33583c50f3a 0x1e245df8939140e) (w 0x1c1c26d852f1366 0x8f45748c3113de 0x2834321864107de 0x1dcc5078a0b0ef2)))))) (q (q (q (q (q (w 0x124c4f1824f133e 0x27ec144840b092e 0xee405982610ef6 0x8343ad452f80c6) (w 0xc045ff83190dd6 0x201c4d9870906e2 0x246409d886b11ba 0x157c38d453193f6)) (q (w 0x14c459a83450eb3 0x8f44fd82890a5e 0x1de4506864107de 0x93c4cf8773141e) (w 0xa2605982610ef6 0x19ac1e2879d0a05 0x1c1c07d85970a5a 0x27bc49c871b140e))) (q (q (w 0x2cd43c48345177e 0x190403183b9047a 0x282c3bc8a0d0c86 0x93c4cf8773141e) (w 0x1dec14483fd13c6 0xe32281c0b304c2 0x2caa1c6c66b078a 0x27bc1c68a07169e)) (q (w 0x283c5058779141a 0xe363bd89e30ee6 0xe342a18abf0599 0x282c03183b9040e) (w 0x222c46a88670ef6 0xc6c405880f118a 0x1c241b8830111a2 0x283c32085031366)))) (q (q (q (w 0x93c4cf82490ee6 0x1dec14483fd0806 0x30821c6c0b304c2 0xa241c6891915d2) (w 0x93c130877b0166 0x986378862a849f 0x204444b8289863a 0x236c46a882f118a)) (q (w 0x1b5423686d0871b 0x14be2a1871a8a07 0x14c620183fb0abd 0x1954320c07b04b9) (w 0x3ec2cb8a588c87 0x1e262cb84fc8eb7 0x19223ccc7850e2d 0x2b40db479d8c36))) (q (q (w 0x2026352828c8fe3 0x225a405ca510849 0x18c439f881195ee 0x289c53f84fc908f) (w 0x1ec03a88f090c3 0x1d6e383875a80eb 0x1db2435c6971371 0x1c2c27f48718bce)) (q (w 0x29462ac871a91a3 0xa0c18582390655 0x2ade106833294bb 0x108255fcbdf0841) (w 0x151c38d4ae99476 0x2bee46288b095ef 0x2bfe3158a330d6d 0x18a244bc8c5112d))))) (q (q (q (q (w 0x19a43a748c595a2 0x136c5d784fe9607 0x16843074b05881a 0x25c59345d98bb2) (w 0x2c46335873e961f 0x211e1e2866b108d 0x1402433cc2310cd 0x156c38c4b15958e)) (q (w 0x226645a88989653 0x2cae0bc803302e9 0x1c72598c1230a21 0x4741994b358f0a) (w 0x210e57d8842969f 0x1e425784250d7e 0x1d4437d832c95f7 0x13e427f858101de))) (q (q (w 0x1bec581863096d7 0x2c0e199832d041a 0x2dbe11e83ef0c91 0x1d3a1b1c18706c5) (w 0x1643244b778cf6 0x1cf453386be9703 0x2e1e37b876a9707 0x10925d0c6ff0655)) (q (w 0x1bfc1974bad895e 0x2ed623686149767 0x10923cbc7970015 0x1a5c3b54bbf80f2) (w 0x2f66200843a9783 0x1af25eecbe5065d 0xd9455b4be59086 0xb9c17288fe956f)))) (q (q (q (w 0x20b6417882c97e3 0xbea5ffc4af0d7d 0x2f424e4c0f8536 0x24041748a20983b) (w 0x15c02d80c8983f 0x56c00a81569847 0x56e3cc892082af 0x10a423c707108d)) (q (w 0x4143c44c27877e 0x186c3224c2f8e1e 0x218626d8860988b 0x2cd2623c0370a25) (w 0x219c27c4b358ab6 0x1db434f8b7e90cf 0xdd44994c4d8ede 0xe4c3b64c4f93d6))) (q (q (w 0x314637687210676 0xf3c2258b611065 0x314e335867116c3 0x1a5c5ba8a891899) (w 0xa341ce876c9513 0xf1450b4b7596fe 0xa9411c4c5593d6 0x126c5224c578072)) (q (w 0x315e1028c56948b 0x102a188c2090621 0xeec278440b8772 0xfb61db83ec89e3) (w 0xfa21f3c3b707cd 0xedc1f543e9876e 0x1a36330868c87d7 0x1a42347c6610d1d))))))) (q (q (q (q (q (q (w 0x81411c46918cc2 0x8d610282348473 0x8da11dc2050475 0xd7c0744237840a) (w 0x19e632c867881d3 0xf42122c1ff0489 0xebc1e743d1875e 0xfde1d883f6879f)) (q (w 0x8721fac3b107e9 0x196c34a421d83fa 0x186632e86188d2b 0x88210fc1fd043d) (w 0x234575422183fa 0x2eee3878bba98b3 0x2c0262dc5490e35 0x5045864b018e1a))) (q (q (w 0x1e263838788961b 0x2d4a142c28516b9 0x1c341c646618cc2 0x29761458a5c871b) (w 0x288a516c7051459 0xba457d4a238e0e 0x211e327884685d3 0x314257dc65918a5)) (q (w 0x1e540054b538dc2 0x1e2e3c5800a8f2b 0xc2005c7930015 0x1ec406c40318f46) (w 0x1e8e3d980d88f27 0x9f206cc7b501b1 0x200414c427d8ff2 0x1ec640282c08533)))) (q (q (q (w 0xd42160c8030581 0x207c1a847b3903a 0x1ed6425844a86a3 0x112a3fcc84d0895) (w 0x214c225480190a2 0x112e42a844a9007 0x1862245c8570915 0x223c30c48059122)) (q (w 0x207645e86f48c33 0x1bd240fc8c10de9 0x233439346f5917e 0x1c9e46587269097) (w 0x1eca3c9c8dd0f25 0x237424547b391ba 0x1e8e46987a28917 0xa6240ec8d31039))) (q (q (w 0x22d43d84299916a 0x1f2644587c88f63 0xc206cc88b01b1 0x20bc1a84031905e) (w 0x1ed646387b486a3 0x1e2a3d7c8c90f5d 0x232413e478b9192 0x1fe646487f884fb)) (q (w 0x1f7a3d5c8c30f55 0x230c41947df9186 0x20ce4618838905f 0x2a41cc8c31141) (w 0x22a4400400b9152 0x1eee43f87ba9003 0x1f6a3e9c87f0fa5 0x21fc41d47db90fe))))) (q (q (q (q (w 0x213643f887c9077 0x200a3cac87f0f29 0x20843f1480390fe 0x1f5641087d48fc7) (w 0x1eb23f4c8210fd1 0x20843de47ad9042 0x114e229801e8f7b 0x7a1ddc3bb003d)) (q (w 0x25a400f43b7876e 0x21464ea801e9043 0x7a1d6c3ad003d 0xef400f43b98772) (w 0x113e227801e877b 0x7a22cc459003d 0x273c00f4853932e 0x215e4df801e90ab))) (q (q (w 0x7a43ec9c3003d 0x276400f487f93ba 0x223e4e3801e9117 0x7a448c911003d) (w 0x26ac00f48a19396 0x22d6477801e9153 0x116a00fc931003d 0x25b422d401d803a)) (q (w 0x4e009845a917b 0x22f200cc01908b5 0x824074445b9312 0x7ee0fd882081d3) (w 0xeb2410c98710a1 0x82c1de43ad92d6 0x20161018804877b 0x214a30cc2030c31)))) (q (q (q (w 0x260442a485192c2 0x21564b8885690a7 0x21fa42bc97510f9 0x2634445487d9322) (w 0x222e4bc888e90ff 0x2282447c9091121 0x2594454489192fa 0x22a647388b49143)) (q (w 0xba200fc929003d 0xebc57d42e98caa 0xa2610a8288916b 0x1bf43a386690c75) (w 0x22f628b85130b02 0x22fe10a8ab90631 0x23061b783711281 0xcbc5ee80350471))) (q (q (w 0x2b0c51888be9187 0x28c431548bf8e1a 0x225c1308318918f 0x1cfc46d88d5177a) (w 0x1c2410a86510cd6 0xe640a0833a9193 0x23363828b109197 0xe3a469c81b0675)) (q (w 0xcbc31b830b0cfe 0x23761158bb30666 0x239e2ed85e30031 0x1a34477c2ab0ea1) (w 0x9cc14d823a9223 0xcba11dc24b18b2 0x2ffa498c22b061a 0xe824b4c2eb0cd6)))))) (q (q (q (q (q (w 0x1ca45a4876d05a2 0x138c1f9878e92db 0x200a4c4c5250a46 0x24b24cbc5d10b9e) (w 0x1d324d5c37106ea 0xe644a749119222 0xc045308a54937f 0x226431549c38732)) (q (w 0x1ba44e5c80d138f 0x1c3432888c90632 0x14524e7c66b042a 0x1bb44e749d5877e) (w 0xf419548c99192 0x277652e830b13b3 0xccc52ecc57036d 0x18ac374873c9573))) (q (q (w 0x2bee3828a311482 0x2c4626f84dd16b1 0x10925acc0fb09f5 0x8343164b5d8956) (w 0x13e407786ef0666 0x2a5c518870b09f6 0x2a5c572831a97ff 0x1bb45e34ae59586)) (q (w 0x1ca43b64b9b9736 0xc2c4ee832c98a3 0x314e09a878e93bb 0x112a62ec5bb0365) (w 0xd8a62fc4a50952 0x196c35b4c618616 0x7f412c4c638cb2 0x5440764c6583fe)))) (q (q (q (w 0x4540c2830d09da 0x31a6184833a98cf 0x1cb43a84c6b826a 0x1ee600587b898db) (w 0x14e205bc473016d 0x4b41d64c6f8be6 0x11d43a84c718232 0x31d61fc8a3698e7)) (q (w 0x144263bc8430849 0xf142124c79825a 0x90419e4c7b80f6 0x2a404980d298fb) (w 0x2e405680c898ff 0x320e05580d29903 0x14e2629c13918a5 0x19ac3144c8587fa))) (q (q (w 0xebc1da89cd13b6 0x197c39f8a1c990f 0x163457d4c898cb2 0xec1f44c8b8cd6) (w 0x4ac0db851508e6 0x323e32f873c991b 0x13e2648c7250e81 0x18c2649c3b3075e)) (q (w 0x1ed442c4c95805e 0x325e3ba8b4890b3 0xce264cc65d0c55 0x196464742b5856a) (w 0x19d41e58894991f 0x32461b48c909937 0x19d422f8b390e79 0x4363dc810c993b))))) (q (q (q (q (w 0x1b523dcc6f10675 0x85c64a4c9f8d2e 0xcc437d8750992b 0x328e37886289943) (w 0x1d32652c3fd0c89 0x1ec2114ca78cd2 0x326632c8c989953 0x108a655cb390e7d)) (q (w 0x1041db4cad8942 0x7400c8852995f 0x1bc12f4cb18026 0x1a5c3254cb3842e) (w 0x32be1028cae996b 0x225265bc20d0c61 0x18a2231c45f08c6 0x2d2265cc6590cba))) (q (q (w 0x1a0c54f4cbb8d3a 0x1dd45414cbd8706 0x330600e83b8997f 0x19e640188a50cf1) (w 0xb6616c82df0ff9 0x222a452c7751979 0x280400e80130032 0x280626e84f89117)) (q (w 0x1cf4408c8110c51 0x32f6382867508be 0x192432282cf0519 0x1d4434186f70e5a) (w 0x11bc1f442cf8eaa 0x464661c5110a26 0xa143224cc5801e 0xbdc3b486f70e5e)))) (q (q (q (w 0x2a263bc8a890d2e 0x1082663c69b0c95 0x646574cc9877e 0x333637b86469997) (w 0x333e3bc86970ed2 0x2cc3b486f70c89 0x333e3bc8ccf0d2e 0x18b2668c83d07ed)) (q (w 0x150c2884cd397c6 0x17cc4a54cd589ca 0x1dfc1c28ac499af 0x33663b98a9e958b) (w 0x31425e4c6551791 0x160444a4cdb8ee6 0x1ca466c87510cd2 0x337e24a877099bb))) (q (q (w 0xcaa670c48d09a9 0xfda671c209040a 0x1bf43244ce5906e 0x102429e4ce78a82) (w 0x2ffc1b28aa899d3 0x1634335889499d7 0x28c43144ced8e16 0x33763858cdc99df)) (q (w 0x33061fc83ff1981 0x33c61988c570359 0x21fa679c2f1019d 0x33d650d801d0032) (w 0x10f267bc75d0c95 0x33ee2628cf987ae 0x1cf267ec6a516c9 0xff429f4cff8e46)))))))) (q (q (q (q (q (q (q (w 0x340e043843a9a03 0x341656083ed0871 0x33f63248cfd0c89 0x24c67d4d078dfa) (w 0x342654c84fa99f7 0x342e21d8ac109ad 0x343621d80370869 0x144a687c3ed0869)) (q (w 0x27641964d118232 0x31ce6398cd893b3 0x303a689c4ed0775 0x1daa68ac0cb058e) (w 0xbc45bf828d073a 0x1a745bd4d1785ee 0x1a042da8a569a33 0x1a7c1cf876a8b6b))) (q (q (w 0x4ac5e5832c9a37 0x347e2e38cce9a3b 0xcc268bcd170da9 0x1272690cc570e02) (w 0x1de438a4d238d46 0x349e2a987149a4b 0x28b2694c56f0e05 0x19d43144d2b8b1a)) (q (w 0x2702696c7050786 0x11c41f44d2f9926 0x226c56b84f89a63 0x19d41e58a2a9a67) (w 0x34d65208a970e0a 0xec41d7841b1379 0x33ae3828cea9a6f 0x87269cc5e90a71)))) (q (q (q (w 0x93c3234d3b852a 0x102a69ec645049f 0x14de03084930a6e 0x170269fc54d0e31) (w 0x8e22e0c5c508a2 0x47419645c587b2 0x179425a86129a83 0x350e3c08718896b)) (q (w 0x1c0a6a2c77b0e31 0x156c6a14d4789e2 0x352e33d874c9a93 0x353643788b30d69) (w 0x31de2578c7712d1 0x1c6a6a7c66b1955 0x12342054d518ab6 0x2e0602b8b809aa7))) (q (q (w 0x353e38683711a9d 0x1d1a6aac6eb0a49 0x1c341b8866b1022 0x3566047817a9aaf) (w 0xeea6adc4b10d7d 0x52c0bc4d5d8116 0x1540bd4d5f8106 0xf6c2e24d6182ea)) (q (w 0x358e5d986388b8b 0x35963c38831079d 0x2f761978bdd0471 0x219a621cc430a49) (w 0x2cc3234867878a 0x1a4c3234d678c8a 0x1c2c5c74d69847a 0x35ae1cf876c971f))))) (q (q (q (q (w 0x18da6b6c77f0e2d 0x1de438b4d6f8c36 0x46c04781709ae3 0x35d630d86349ae7) (w 0xb0c0644d778cd2 0x145a6bccb650176 0x2d622e2c5530b8a 0x186c6b34b59878a)) (q (w 0x10d26bec6931af7 0x302a6bfc54907fa 0x231427f4c0b8a86 0x360e2e38a269b03) (w 0x184a6c2c3c509f5 0x159c27e4d87899a 0x80419c45678ac6 0x4ec2934d8983fe))) (q (q (w 0x107403b88ec9b17 0xebc1d8849f09a6 0x363e30d87029b1b 0x6246c8c1e9125d) (w 0x14ec4878d9382aa 0x23226cac57b0af2 0x276c4eb8d9786e2 0x183c4e687810f0a)) (q (w 0x252c0f389c91b1e 0xd244ca853b029a 0x15e42bd857d1b2a 0x365618980e90ae6) (w 0xd941b8875113b5 0x13fc4348bbd146a 0x243c4e0870f0202 0xecc2a685430e26)))) (q (q (q (w 0x38c6ca4d99875e 0x15ec2be8d990a76 0x252a6cac5730af2 0x6340c7892f03b6) (w 0x76e2b985790afa 0x3666287803f0a21 0x15e42bd8d930a75 0x26a41a3890f03b6)) (q (w 0x7d44e441db9b2a 0x243c0ed85471b27 0x76e6ca89a9068e 0x27240c481e51295) (w 0x36562a6890f0a8e 0x243c6ca81eb125d 0x36562a3854d1392 0x1c6a6cdc77b0c1d))) (q (q (w 0x2c9a0edc1db1b2a 0x7d44874b27812a 0x16343838c929b2b 0xd9451a89a89927) (w 0xcb41868cae9b3b 0x6244a54d9f8666 0x36860f281eb125e 0x9ca6cfcd9f0a29)) (q (w 0x31c42884da3847a 0x127c20e4c718a9e 0x265403d860d1b4b 0x15e41d78d45068a) (w 0x362c43788450ae6 0x351638883b10766 0x265403d8da50c21 0xebc1d883450e26)))))) (q (q (q (q (q (w 0x18443c289d69b4b 0x1074210849f0caa 0x369e1d783b100f6 0x107424f877b0c21) (w 0x29ca6d4c3af0762 0x1c2c5fe89cd047a 0x19c0b184ff0dbe 0xebc6d389951b52)) (q (w 0x21144368a970276 0xec41d98d8b10de 0x27046a28da50e22 0x15cc2bc857b18e2) (w 0xecc6c5886f108a 0x31c64e487110762 0x4044e0854f0a21 0x1c3c27f4d4581de))) (q (q (w 0x35146cd854f1382 0x36844e48c711352 0x26f46c5886d152e 0x15ec1d783b30762) (w 0x271438885730af2 0x15cc2ac8d9a98e3 0x154c6cc4d458af2 0x3ec2c784fa9b37)) (q (w 0x369e06e83ac9b43 0x15ec2a98d9b0a22 0x2aec6ce4d9b8ae6 0x276c49787730ea2) (w 0x366c4e08c931b42 0x21cc4368bbd152e 0x31c46a289c91b16 0x15f41d783b30762)))) (q (q (q (w 0x31c64e287110ae6 0x252a6a2c55d0e29 0xe2418081891196 0xd5c38883471352) (w 0xaac439881b0e2e 0x15f42b987510e9a 0x5046b5894a9b37 0xa346cd8d6b8a4e)) (q (w 0x1d343a882ab06ae 0xecc4e9896b0762 0x1c442b985790afa 0xecc1d88d6a9b37) (w 0x11dc4e04d6b8e22 0x21b454b8c931b3b 0x27042ab8b309b43 0x63c49783ad0722))) (q (q (w 0x149c0a0894b0312 0xd1c4d483011b42 0x15ec1d983b10e2e 0x366c4ed87110ae6) (w 0x76c4e28c71121e 0x366e0f7892e9663 0x149c0a0894b0312 0xec4649885f1472)) (q (w 0x369a6d0c7110766 0x15ec2ab85111b32 0x1dcc4ed4da78ae6 0x27226d0cda11b53) (w 0x15cc2bc8b310c1e 0x1dec6d089c88af3 0x369c4e089c50af2 0x15e60ed8c71121e))))) (q (q (q (q (w 0x156c4e48da11661 0x243c6d389c1138a 0x76e2bc81db18e2 0x1c441d983b11b15) (w 0x2cc62ad860e8af3 0x2b1c18d4c718f02 0x1dbc16981d69b43 0x36ae6c589c49b4f)) (q (w 0x36b609483db0a2d 0x1e0c6d7c4d30c21 0x133626689bc9b63 0x298e1d983b114c5) (w 0x1a8c6d9c3fb0c89 0xd0c11583329b6b 0x36e634b87689b6f 0x36ee272854514b5))) (q (q (w 0xc6a6dec5e30edd 0xa9c11a4dbf820a 0x5de05081769b83 0x24ba6e1c6a30c99) (w 0x18cc28a4dc5830a 0x37261ec85129b8f 0x343a6e5c3fd0871 0x4a41d64d0f9a1a)) (q (w 0x36342664dcd81ba 0x36363948aec899b 0x252a6e7c8d310e5 0x1a946004dc59b8a) (w 0x2d340cb8dd1873e 0x25ac2dc875106ae 0x374e394877313a6 0x2dd463985f50025)))) (q (q (q (w 0x644141828706ae 0x1dcc4e9896b032a 0xeb46e981918e52 0x204e409889c9ba7) (w 0x2c0466c86891399 0x35ac4ca828d169a 0x252c2e38349030e 0x22644658ad50e2e)) (q (w 0x2194388881b1472 0x27144de886910be 0x1c542a6855d09f2 0x25ac1d883010e1e) (w 0xed41d783b313a6 0x27626b5c7290ee6 0x35ac4d48385068e 0x1d424ecc1911b2a))) (q (q (w 0x37563948d6b8ee6 0x7dc0db80a911d9 0x37663948d1a9baf 0x2d340cb87731ba1) (w 0x27642c08dd506ae 0xeb44e9896b0322 0x27660ed8dd31382 0x1e04394839f10e1)) (q (w 0x179423680129bab 0x1e042ad8c710c2a 0x203c56b84fe98e3 0xebc1d98101146a) (w 0x31c452b4ddb8e1e 0xe144d48ddb121e 0xd5c0cb81950b66 0x31c63c089d306ca))))))) (q (q (q (q (q (w 0x31c663885b31549 0x376e2ad81e9121d 0x27644e48c710321 0xeb40ed8dd31382) (w 0x27663c08aec8323 0x17d4638c6a30ed1 0x37761a387169ba7 0x374c0094ddf921e)) (q (w 0x1dcc4e98abb0b76 0xd7c0cb81950df6 0xeb40ed819101d2 0xd7e25e86128323) (w 0x1c726e9cbbd1139 0x124c29e4de18aae 0xec419f4de38a76 0x11d466c433f8766))) (q (q (w 0xd1c1964de59ad6 0x79c0f78dc49bcf 0x23b42f2835e9b8b 0x24bc0ee81ed1296) (w 0x37144e487810b66 0x37144e4435f9ad6 0x16cc6ed892e9ad7 0xd7c6b587810ea2)) (q (w 0xd7e4e98de5003a 0x17826b5caf11389 0x1ca41af45e18a8e 0x376e04d817086bf) (w 0x1c3c0828b150635 0x367458ac3af0766 0x1dcc394874d0b02 0x26a41c483010556)))) (q (q (q (w 0x6144978adb068e 0x298a1c4c35706ca 0xc0446588191642 0x252c0c983851352) (w 0x64e1ab87110712 0x27121abc1b919ad 0x64e1af81931872 0x36440c281e31295)) (q (w 0xe262c78b1486bf 0x6440c9835f121d 0x11bc289419183b6 0x2e7c28b41938a22) (w 0x273c4e68b6307ca 0x276c4e9877913ae 0x273e6cd89c886bf 0x2c5604781f711d9))) (q (q (w 0x5740e081bf0ed9 0x26a4180837106be 0x5cc1a48347132a 0x6444ed8b1502f6) (w 0x1be42ab83ad1b9a 0xc620e0c4e50dfa 0xdc410a8b011ba6 0xd1c4ca89a90602)) (q (w 0x26f40bd87050692 0xf941ed8037139a 0xebc2ab81c10a26 0x37340c889db076a) (w 0x34944eb41c1875a 0x273c0e08d9486bf 0x100c51b41c19392 0x27246e281c0962b))))) (q (q (q (q (w 0x17bc20185408383 0x2e7e2a48c748a83 0x272461cc54d1b29 0xd841ae877099af) (w 0x76c6ca8a5b032e 0x14dc24a89c901c6 0x15045cf8cd7146e 0x14de351877086c3)) (q (w 0x14da2a0c155037e 0x15040a6819706ba 0x13b437c81db0a66 0x30e429f419786c2) (w 0x27240cb85ef0806 0x7ac4874197938a 0x61429d892f0a9a 0x152467d436181d6))) (q (q (w 0x12ac25889bd11da 0x26f42a48d008a67 0x14de1d889cd179a 0xf4119838b1bad) (w 0x18d431c84750d16 0x30e41f1853b0dfa 0x219442285330a6e 0x275a299c9db1926)) (q (w 0x61c2998537999e 0x4c4e089c9139e 0x27244e98361075a 0xd840a68d9486c3) (w 0x252a1b0c9c9138a 0x27241b0853383ce 0xd5c29989c886c3 0x5ca1abc9c506c2)))) (q (q (w 0xff4560436181de 0x76c0cb83568a67 0xe220cbc1910382 0x2fc4d4830106f2) (w 0x25c1d68185125e 0x298c4a58579121e 0x324c42f8a390e22 0x23b454489d686af)) (q (w 0x26f420e84ad0956 0x274c4b5806706ae 0x171c4328845075e 0x1c44531894b15aa) (w 0xec4649885f1472 0x6af 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,130868728892618215167950853),(58,900799093062967305),(81,7379454324941129851014),(89,13356032097),(91,887303695062114436),(95,14496997529),(98,138551150149788),(108,129660319644891343849947155),(115,98966650495028),(116,12081062043),(134,1703885830509216145507382959587332),(171,117658348617879),(173,1013411081429581848),(187,65289410679062857111486612),(193,1270082716897075218),(198,9224371956933029240979),(200,139098623885379),(201,972894631594926228),(203,1008891537675436099),(224,1008923424922320963),(237,120406926213187),(253,80273342496803),(270,10773132750418941878276),(271,10773348923201055662084),(272,10773348927599370608644),(279,828761848849604741),(282,810742502202318980),(283,1026924631305814181),(284,1026915284316102788),(285,564561413225781600445931774084),(290,1324083581899038726),(295,15973761223),(304,107598678076773038303895588),(318,14499618255385133416482),(322,77380144857956366622785709),(324,7221300425027028199148616788811796),(332,128452353101016640017170444),(346,11437512777947031134246),(349,1396180759026720783),(351,7969952819276588228756),(352,125732343802867218601263118),(358,123155772080153),(359,633901773564589932844028493986),(364,14905446625006944854050),(372,4169450589554852831249),(392,102266662445202),(395,1387141674136010772),(411,170428463366166),(415,188022327369750),(416,17181712537),(423,972895731106521238),(424,130870721258093759498174490),(427,4381384277211592891673913974235203),(428,17181253785),(431,14496432195),(432,972861642218995733),(433,75564874335441879278280861),(454,115154169283443240294711316),(456,562996686222671901),(465,1927609365695995929),(470,80273342496835),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(487,11953940561512800755716),(488,11953940565911115702276),(499,954875284611965060),(500,1026932878649892996),(501,1026937276696404100),(502,1026937276964839556),(506,1468216364308684806),(507,1468220762757849094),(517,963883583378350214),(549,15053020595190753755202),(551,923326993851793540),(553,932334193106534532),(556,986377388634980484),(557,119860593524899),(561,1032477055450153654989127032909),(571,17181614233),(581,124825649582289029129879566),(602,9445746394416597770399),(614,12102149603572746575897),(632,981902380739747986),(637,1531274456545656852),(641,1153054011731583152),(653,1387172460931489828),(657,1540282755446259734),(660,93091568137790504300855321),(661,125909249663140),(663,14430150840),(664,8265118742703144231064),(665,972895730770976904),(667,122053307670595),(691,12544308439912179998740),(693,3449173),(700,188022327369753),(730,1153060609002741965),(736,1135030266232471708),(738,66498779297098099254927508),(748,9445746396066469306525),(752,1013428127752511638),(780,222108060508226),(800,89464347903039054343880729),(801,89464679944432381115809817),(816,76171182140342292813521032),(828,2271899778577775274351287710793772),(838,1080994217999302828),(839,1135039063399170220),(840,1135037413527748780),(842,201218077605934),(870,636377351153428858003856367752),(890,129359564235807841105625138),(915,1783493630414766138),(940,8265105231903792234648),(941,12544348967910376710169),(963,14351864145614343290884),(964,12544348966810663755796),(965,14499438098204019703812),(966,107598936367221066481573924),(967,14647012050793696116740),(968,1387212594783625241),(969,124824616366432827151122451),(970,14942159955973048942596),(971,15089733908562725355524),(972,16175079608),(973,15385107025613780828180),(974,15369552038),(975,1139534965237235890),(976,11400650838089163833364),(977,126033542186047456325828627),(978,11843318661460032880688),(979,15200680126069894455316),(981,3252489),(982,3350793),(983,3219725),(984,128452426897000134244352014),(985,124826092160020613624643610),(986,14352044320389790793794),(988,1396180762315178006),(989,3318037),(990,3350805),(991,118477903297335521668382726),(996,3514649),(997,3547417),(998,3219739),(1001,3318043),(1002,3350811),(1003,3514653),(1005,3318049),(1007,3252517),(1009,3350821),(1012,3350823),(1015,3449129),(1016,8117414164280441471121),(1018,3547433),(1019,144293681644927310919985983571352245911556),(1020,14499618272979467206722),(1021,14610298719827390726178),(1022,14905446625006743552034),(1023,15089914065743839068194),(1024,14794766178158820032578),(1025,14942340130748496445506),(1026,224307083763778),(1028,1076488966285656226),(1029,12581147876616525348872),(1032,115154464449364470646194244),(1033,13171443669380897226788),(1037,3547447),(1038,126035018231867610875183154),(1039,130568490055422470280331314),(1040,80273342496875),(1045,2892097),(1046,3547457),(1047,3252549),(1049,3252551),(1052,3252585),(1053,3318087),(1057,3023177),(1058,3481929),(1059,309521886228262385869476298788),(1061,1837536825943212090),(1062,3318111),(1063,14610298737421724516418),(1064,756685010740740136),(1065,1026900988382969956),(1066,900800198816596040),(1067,954843394345042004),(1068,12433582936723997425730),(1072,292188911588520833979833827348),(1073,4612172457770383466516),(1075,2353026940507877377978407697588260),(1077,131403720032308),(1080,1153058958661370015),(1086,1134987379439861884),(1087,1080944183911415920),(1092,3514721),(1093,981902380337037398),(1095,684627416702812184),(1096,1008886589873487968),(1098,1032477055597741123325957677124),(1099,3449189),(1100,3481957),(1104,810728206269186100),(1106,139104395632813),(1107,12544222866021097578525),(1108,657604719426961424),(1113,3481969),(1114,309519165997544756919897989124),(1117,124826092412252981700476978),(1118,63142975006437219698499025649118642236),(1119,126034354072493372836585513),(1120,138548934582325),(1121,68915560935102388437680265),(1122,103065206253218178899132484),(1123,126034796825896133218549796),(1124,4612194980714644938793),(1125,1396180761509773343),(1126,14020088513050473963580),(1128,12544240880419607183380),(1129,1950123513998622742),(1134,623994626029900987564490457236),(1139,1053966022829768839),(1143,9445872513899875238061),(1150,129359674934286682879205468),(1160,77380587633869427754893516),(1176,8449437547607555735699),(1186,711649014467035166),(1190,689133764974657566),(1204,111225787599528250736975889),(1206,1153060607727452318),(1220,65969876167093161302309371872576454660),(1227,122407650373614628820762655),(1237,98966516506685),(1247,109961766567999),(1249,4280036471257103065108),(1251,128452648465125391567962148),(1253,93393799696301145501483044),(1258,990909030103941189),(1260,1139548159779184797),(1262,8412562077158187901096),(1280,12544308438262912557124),(1295,1134993975838171159),(1297,37783433354950489835978772),(1298,6936804533563372576901),(1299,12618104422856248696854),(1300,779213455781740692),(1301,940937193163764747767149928516),(1302,37783101282031965672382500),(1303,123155906297881),(1304,3416421),(1305,3023205),(1306,1387155418501259289),(1307,972895731106570438),(1308,3383639),(1309,2810185),(1310,1481735960290443286),(1311,3383607),(1312,3416445),(1313,309521886338974382107604516944),(1314,131401304367238),(1315,15973376166),(1316,66498963570875804693971084),(1317,2810137),(1318,1396183512369315862),(1319,1540282755446104086),(1320,15101141176),(1321,1396180759832076310),(1322,1396163717401845791),(1323,140754468831452),(1324,12544308438262644121620),(1325,972895731106177177),(1326,68916889132195395157598356),(1327,6936791010669057171596),(1328,11474397264393022095380),(1330,1540278907021344799),(1331,3121521),(1332,2535603292889062664220725840937040),(1333,93091568025196665124397081),(1334,16980476124),(1335,1062970470419103796),(1336,14496997545),(1337,8449437547607555883144),(1338,977380080823631924),(1339,119307279958088),(1340,119302649348120),(1341,119307280056392),(1342,119303454654488),(1343,2810197),(1344,2629941),(1345,140754468700348),(1346,2892119),(1347,12654988898856275050516),(1349,2072792),(1350,123159798841440),(1351,3121461),(1352,12950091753193531080738),(1353,2548021),(1354,107598678058756989319151652),(1355,3416405),(1356,2892117),(1357,124259243991206),(1358,101715093651496),(1359,140754468831420),(1360,7305671843998910709895),(1361,2810177),(1362,139103322210492),(1363,833251703238492188),(1364,126035128903311658865688636),(1365,689132662241525788),(1366,977380085454143540),(1367,9445872508951536042172),(1368,13171484234767120597040),(1369,2150158270771006118241827568320546),(1370,846777897163399315),(1371,828761847171096613),(1372,564567155771016743521914953876),(1373,9445872513898734067869),(1374,9335025395928627650708),(1375,13171443683126738976776),(1376,972890232944377992),(1377,3416373),(1378,1139543210634682525),(1379,2793781),(1380,12581201904967103053844),(1381,287227781813447336650000859156),(1382,3136315825087020564500),(1383,119307279974472),(1384,2924885),(1385,2353017036080758018233946767392788),(1386,1540282755446382662),(1387,3514709),(1388,25692699239112873404039188),(1389,2072760),(1390,17181352105),(1391,14496899225),(1392,101166412488840),(1393,1153060609606516829),(1394,126034796722293547827896340),(1395,1153045214162190495),(1396,12654934849062871531528),(1397,828759099801927815),(1398,9445872513899069612189),(1399,17181712585),(1400,17181712599),(1401,7822108621017824526366),(1402,309521886338974361763887595540),(1403,15101255864),(1404,37783433305389451108974621),(1405,126035128867289459990429732),(1406,1017935026519163058),(1407,2353039321721917269672125079617572),(1408,107598124629397786098835497),(1409,484604630923196640075688373274931949772868),(1410,6896583820305423996690734640431124),(1411,15100977305),(1412,7969898747490334834833),(1413,1135011022027194523),(1414,170430141087775),(1415,7969898764533234868357),(1416,2150145892881844370974053398265860),(1417,14056941452306693111876),(1418,118761685926095),(1419,954864831465685016),(1420,141297445634072),(1421,2535588435190296797492960519856188),(1422,2810165),(1423,85772108308504),(1424,3514711),(1425,2531625),(1426,7969930299079092543621),(1427,7969822195093232361605),(1428,140752589357209),(1429,972878684850667653),(1430,1031448573777617060),(1431,1017933926403367090),(1432,1153045214564941977),(1433,83572548182040),(1434,132506252148889),(1435,137454927200319),(1436,107598936367221066481573956),(1437,1139536614974398628),(1438,10920981453922841731110),(1439,118759336771736),(1440,1387172460931489812),(1441,3449161),(1442,86871619936280),(1443,1396180759832076326),(1444,140754468847838),(1445,5608458756888971116553),(1446,9335106447525364908189),(1447,6936804533563037032601),(1448,76171182126845240645615812),(1449,1396256636872384534),(1450,9335106447525834768546),(1451,3023145),(1452,102762421323924269040902169),(1453,107598678076773038304157764),(1454,99136086640987943144554504),(1455,1860051520645808150),(1456,2150183033198643116711202311913476),(1457,623994323983116211369488777349),(1458,95668787273862),(1459,109413085282471),(1460,1932097572764876880),(1461,56497382744171945607181671663460302916),(1462,2810167),(1463,15167184935),(1464,7969930299079092478085),(1465,1153054011731607725),(1466,77379886531457549583270047),(1467,9445872513900143747260),(1468,17181630677),(1469,633901471333153051283839123660),(1470,101716705206406),(1471,138000387637410),(1472,15167725703),(1473,2535603292889062655211326757535792),(1474,1544799546729873430),(1475,140753462124734),(1476,114852565098911132782395437),(1477,3514697),(1478,2695465),(1479,12544240884268099321929),(1480,810733700538114069),(1481,3121493),(1482,567044848352607465658708041748),(1483,563000536660877337),(1484,563003285439946777),(1485,4612100396326377136148),(1486,9445741889717794308248),(1488,1022420481855627428),(1489,633901471333153051283838861484),(1490,99135643779503741924089881),(1491,940937195820136431177092005973),(1492,8191210155471250104470),(1493,8855464086055177527368),(1494,99136086640974748669059080),(1495,8412616116498780954676),(1496,6641476438213530296372),(1497,1022418282630906004),(1498,9445800442560801079501),(1499,8633913990596103823522),(1500,99136086609449551411879944),(1501,1387155418031357977),(1502,3547445),(1503,99135754491495030840434705),(1504,140754267545790),(1505,125909248548901),(1506,8191070523541165334670),(1507,37782326446705681499570196),(1508,1080989261941514281),(1509,8633927506343123763357),(1510,99136086627470547662479430),(1511,17247993968),(1512,1130506872711053460),(1513,75566055071195379098968221),(1514,990912328638914717),(1515,1031448573240516772),(1516,972891882211311751),(1517,2531609),(1518,68915560935102388437680260),(1519,2924873),(1520,7379400237759766667285),(1521,2924841),(1522,12138466567738897334320),(1523,1387155418031349785),(1524,2695449),(1525,8117414155483744444549),(1526,4868332964281207634662663339999368),(1527,1139536614974136484),(1528,131951059410985),(1529,2793753),(1530,10367592633716290650132),(1531,102762974748764479068676164),(1532,3481897),(1533,2433305),(1534,3210102802481169088534),(1535,8458230325794783761826883509592132),(1536,140754468847806),(1537,1153038616421261446),(1538,10367592616121956859924),(1539,1396180759227973663),(1540,140754468847711),(1541,122060220833942),(1542,14295834808),(1543,1080961229026295973),(1544,1031448573777313925),(1545,12618104419006816870422),(1546,14020088513050675347509),(1547,89464237222577360865640456),(1548,15790975927630359339028),(1549,110512261243028),(1550,71939277558301698171330705),(1551,9298239956233342033961),(1552,14429913241),(1553,792725353370058887),(1554,114852565098911132782731356),(1555,6051198665896525602885),(1556,7674534665130284777605),(1557,138548935098465),(1558,14295572633),(1559,12544348966810663952413),(1560,14295695513),(1561,138549069316193),(1562,13490389145),(1563,2548009),(1564,119311440814147),(1565,13490266265),(1566,1139543212849496240),(1567,16980492510),(1568,8117553784115361456276),(1569,292183169190877664491053121558),(1570,15973785798),(1571,7969952822021810364549),(1572,6494042135699504857224),(1573,7674552683927042113669),(1574,9445818455308029493410),(1575,1135017067729715261),(1576,140754468716734),(1577,14647012050794166018052),(1578,9298185943824139460677),(1579,125355601207437),(1580,905324691983769735),(1581,14430052536),(1582,9334975842585274433676),(1583,123314603042287727034376258),(1584,75564874335441879479607453),(1585,1657386792460812336),(1586,1333122667527872547),(1587,968373436358566035),(1588,1396180759831822355),(1589,1396180759831846931),(1590,1153060607593251003),(1591,972895731106496671),(1592,140754267390159),(1593,1153060609606656188),(1594,972895731106570441),(1595,309519165813126853029655617544),(1596,8117540287063797440645),(1597,812120101569144593535388164121),(1598,11437512777946494058503),(1599,7674750854955835465861),(1600,53199119352651849338519687),(1601,7674768869353539567749),(1602,999917878962176201),(1603,107603696131599640461901891),(1604,1711506404651393084),(1605,1032479775865302696979031826468),(1606,564567156693471051244407005341),(1607,1711436585663029340),(1608,1711436585662906427),(1609,1531292599292960835),(1610,881448370804924729784841445381),(1611,139104396099806),(1612,13134604256868827963428),(1613,1032479775975983161420953591885),(1614,7708197100478817927867838749089869),(1615,140753663295664),(1616,77380587498732848476881044),(1617,107598678076773038304034867),(1618,130857052070089),(1619,1153060609606778989),(1620,99135754491495030974652441),(1621,7708197100478817945883887129886780),(1622,99135754568059523376398344),(1623,108312969494662),(1624,8634103167071704154212),(1625,89464348029139843910148101),(1626,16174858406),(1627,107600485893723258083909700),(1628,13134604256868827963460),(1629,1153060609002815695),(1630,309521885896220999690805190733),(1631,139104395952316),(1632,579421832775745762476176982148),(1633,68916741670855888258367620),(1634,68916741670855888258637971),(1635,132504440135846),(1636,12101951378659562012680),(1637,70730204155725630730969234),(1638,16846274726),(1639,16175054945),(1640,1837515932202229766),(1641,89767022219441209998868516),(1642,120960709206164),(1643,123159866695747),(1644,16980476092),(1645,16980361406),(1646,1032519373351361720741412905028),(1647,1126021966526472382),(1648,8855446076609772716231),(1649,103366442524835),(1650,1765458338164301830),(1651,999917328065151126),(1652,972895731106103431),(1653,8458220421365709078737456965787716),(1654,1032479775865302696979031826500),(1655,126034796825896133218549828),(1656,564557484106178380711255556244),(1657,8892267488467496321164),(1658,8855419053362740494448),(1659,141302211068070),(1660,7969930301278451204229),(1661,972890232943943813),(1662,124258102870150),(1663,14020088509751603462235),(1665,7969930299079226695815),(1666,68916741666347340694356100),(1667,116011765661830),(1668,1589821251701473300),(1669,594278926672802243065335120008),(1670,972891882211819653),(1671,68916741666351189388239046),(1672,7969952822025031950483),(1673,968389929234120836),(1674,594274089530506590218685087880),(1675,633898146676450617914761142417),(1676,633901471333135033585452572876),(1677,1153058959734988959),(1678,579420320474669516182225436829),(1679,16174030943),(1680,68916557090809215412502669),(1681,999913480378695822),(1682,1974488),(1683,17181614281),(1684,1126024166489415858),(1685,37783101282034714451451940),(1686,107599010100150317097787465),(1687,1531340429323894851),(1688,1067478469435760772),(1689,13171497736768634634308),(1690,15385147562958699274317),(1691,1477290635920277571),(1692,986407080080064710),(1693,10773389459995748507652),(1694,1949922),(1695,140751918268569),(1696,6936804533563976556697),(1697,139103322177720),(1698,17181515929),(1699,75566202636138020875944082),(1700,139103321915545),(1701,9445872513900143747292),(1702,12654975401803033411664),(1703,940942028867029693286547226677),(1704,15101001881),(1705,963885232645791878),(1706,12618126954048994861078),(1707,309519165813126866775161995317),(1708,7969822186296535294085),(1709,111225344855152483302244369),(1710,63778253305456582278062212),(1711,7969822189595405721735),(1712,972878684850651271),(1713,8449491592453157060756),(1714,2028429149014349121198275170451460),(1715,15973761121),(1716,15167512615),(1717,140752588554307),(1718,16980517048),(1719,15839568036),(1720,1974456),(1721,6789108968389319204997),(1722,15839568068),(1723,15369535597),(1724,50781046352487109069176966),(1725,15973785697),(1726,15368839265),(1727,118211460276420),(1728,2353026940507877405000005461770260),(1729,12618577314011262132246),(1730,12544240884268099248148),(1731,9445818456959444779209),(1732,170432221659171),(1733,12618104419007622332441),(1734,1153060607928737949),(1735,137454323122354),(1737,15032934425),(1738,10201342019),(1739,563012082606710825),(1740,990910679573217413),(1743,544758000333941088814342766726),(1744,12581201908815595192340),(1745,828755251175686183),(1746,54502911919054248784409317694564229145),(1747,9445732869321916670102),(1748,17247993923),(1749,103371053314984182830096409),(1750,8117540287063193264261),(1751,9445818456959444811921),(1752,9335137992517187502225),(1753,130857052004553),(1754,15168299209),(1755,8449455562006065258644),(1756,140754267545822),(1757,118211795476633),(1758,1153052361591742654),(1759,93091568137790504300855325),(1760,1067452079008948356),(1761,124258707095718),(1763,71637304411861567680061588),(1764,8449581680390569533588),(1765,972895730502500488),(1767,1544799547535278102),(1768,140754468331679),(1769,2924853),(1770,139103321841823),(1772,1153060609002430623),(1773,6789163011584847675537),(1774,17181352089),(1775,140749635608600),(1776,140751784050841),(1777,972895731106570390),(1779,846776247694598292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562894,get4 s1562894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30621c4c3491329 0xd8405f89a906e2 0x243c56b858d06ae 0x28e419f81330af2) (w 0xd5e4ed8c9310be 0x3a41b0c4f11b1d 0x5c4366875701ba 0x186c6bd83490e2e)) (q (w 0x10744e6899500ce 0x275c255864f0caa 0x76c1d789d3199e 0x171c43288450a32) (w 0xec419f813315aa 0x243c1ab855d137a 0x324c42f8a390af2 0x27040c889db1392))) (q (q (w 0x14da0edc1970382 0x26f40ed8d370956 0x243c2e383570aba 0x28e4422857915aa) (w 0x65c649885f10ca 0xec44e481c11382 0x1c520cbc19113b6 0x76e2ad81c18ef6)) (q (w 0x2c8437a4357832e 0xec42a38daa8a6f 0x16046d245418766 0x153c2ac8d2f137a) (w 0x273e0e08196925f 0x27042bc8101150d 0xecc2a3854f138a 0x26a438489cf075e)))) (q (q (q (w 0xd5c487819113b6 0x179c4a549cf832e 0x2a5c422892f03c6 0x2704436886f0e0e) (w 0x1c5438b854f0a82 0x273c6b587110ef6 0x65c1ab890f0ef6 0x14ea0c8c19113b6)) (q (w 0x335a0cbc53900c2 0x150c0cb43578a8e 0x1cdc314454189ca 0x24be125879c8e6f) (w 0x273e38a875d0a7d 0x14fc24784eb0031 0x152421d8ac10a7a 0x1912531c05700be))) (q (q (w 0x33da543c61b0d2e 0x1c5429e819700be 0x65e37e840906ae 0x273a544c5470381) (w 0x1924322805f06ae 0x65e0c88409032e 0x2fc4ca8d971351 0xd5e4e68d950692)) (q (w 0x1a2c11a49cf93b6 0xf7c31a8639173f 0x1c0c2bd84f10032 0x243c1a480bf01d2) (w 0x35ec351875703ea 0x274c38d89cf0c36 0x65c0c8800d002a 0x30663b981c11392))))) (q (q (q (q (w 0x275a66bca7f1925 0x306638a8d251832 0x1ec2108a3b1b15 0xd1c4ca890f0caa) (w 0xebc1d983b1068a 0x40427f4d018e22 0x34be1d783b30e1e 0x23b434b84cd1a2d)) (q (w 0x78c0f889d71296 0x21144e9896b1a02 0xec41d98d8b10de 0x1c5c2ac89bd0e22) (w 0x377c4e28d93099b 0x106c2fd84f892d7 0x28e45c58ad715aa 0x2c0432988931136))) (q (q (w 0xed41d783b30762 0x2f9420d4d6b8e1e 0x275c255865505ce 0x27346bd86930d2e) (w 0x1c5c1a489951ad6 0x156c4e089bd1392 0xebc1d885570aba 0x35ae37b8d3c97cb)) (q (w 0x153c6c94d918ed6 0x21b454b8d2f1382 0x26a45f2890f1b16 0x1c441d983b112d6) (w 0x2f7c643496b938a 0xec44e6864f0836 0x155c6ca4c87875e 0x363c2bd84f11b37)))) (q (q (q (w 0x1c246438d7b0eae 0x1dcc4eb89db0956 0x3a44b580150ef2 0x6440cb8c190626) (w 0x26541258a729b3b 0x193c32a8067139a 0x243a20ec41b083a 0x366c4e04a738aae)) (q (w 0x14844368a971926 0x10726d2c3b30762 0x270220ec3af0762 0x28e46498d8b14e6) (w 0x1074420883f152e 0x1dcc4eb89db0956 0xec46ce89a90ef2 0x1c4c4e287110766))) (q (q (w 0x30640c8819712d6 0x362c66b89da8323 0x154c48789c10ee6 0xec40c889bd0aba) (w 0x25ac4e287110766 0x27220c8c1971832 0x30644b581910ef6 0xc9431b4191832e)) (q (w 0x107656f8d94832f 0x30ec487496b8aa6 0x324c42f8a390af2 0x2af24b5c96b1382) (w 0x10044974a73823e 0x2af65da8754925f 0x144260cc3011039 0xab43474cd789d2)))))) (q (q (q (q (q (w 0x36ae30d86389b3b 0x3716099806702e5 0xc6a6d0cda109fd 0xd1c38c4dcd963a) (w 0x377e05781b29baf 0x1af25c4c3731711 0x32126f2c2eb095e 0x182c38a4de989d6)) (q (w 0x37ae3c087148c17 0x34046f6c77b0e2d 0x34bc4d48559137a 0xecc6c5886d152e) (w 0x151c4e287110762 0x153c4e0855b121e 0x275c3c284cc9bdf 0x2a5c69789a91bde))) (q (q (w 0xec41d98d8b10da 0x243c2a389c50e22 0x7042a789c10ab6 0x1c5c1a48d94899b) (w 0x364a697c4cd1392 0x35144878d93899a 0x34045f289a89bdf 0x15e448787170e2a)) (q (w 0x195469b883f1472 0x26546f789bd0956 0x340626689c91a5e 0x1c52697c2e70d79) (w 0x272468089c51872 0xb9c4ca4d01899a 0x3845c083ac9bdf 0x1714287843d007a)))) (q (q (q (w 0x2d44153847508da 0x27041ec8b2d1aea 0x1aac4e98c9312d6 0x1c6c4e7861b13b6) (w 0x34043b984cd1392 0x17161b88318875b 0xeb64368a970759 0x34dc48786550711)) (q (w 0xeb44de84ab03ea 0x272438d886f108a 0x36942908389899a 0x272438883b30762) (w 0x34043b989db099a 0x324c53f8578875b 0x30342ae89c1121e 0x25ae26689c90e36))) (q (q (w 0x64419f813303a5 0xeb42e6894b0b8e 0xe244e78d7b0ebe 0x1dcc4ed896b0e26) (w 0x25ae26689c91a02 0x20b41d5839303a5 0xdc432a8d371092 0x2fc1a489a9132a)) (q (w 0x35ea4e7c9bd0e36 0x1c1c64381d30ebe 0x34043b989db0322 0xeb42e6894b0b8e) (w 0x27244b589bd0956 0x37bc4e749d3899a 0x27042ab8c310692 0xcfc487813313a6))))) (q (q (q (q (w 0x171c4ed81910af2 0x12ac1d685cd1296 0x25ac26689c9137a 0xe220c8cd010ee6) (w 0x2a5c64989c11b36 0x1dcc4ed819110da 0x64668084cd1392 0xe541cb820f0fed)) (q (w 0xc6418d8c9303de 0x20b45de8a970756 0x195469b88491082 0x1c6c1a4899505ce) (w 0x26a4180870906e2 0x30e46c9890f017e 0x2400189d112ce 0x6444e284cd1392))) (q (q (w 0x59c1a74003937a 0x262a484e51b92 0xe5c2eb820f1521 0x180c18c8c9103ce) (w 0x220c5de88d90756 0x2aa44348ad7104a 0x244e0858d1926 0x110c4ca834b05ce)) (q (w 0x111c1d789d112ce 0x13340c889c51392 0xc1b883010626 0x152426689c9083a) (w 0x260018191138a 0xcfe2a480bf1b29 0xcfc4d487090011 0x27142a4871b1392)))) (q (q (q (w 0xd5c26680030322 0x152426689c90e36 0xe0c889c50006 0xff421d809d1b29) (w 0x12ac47689bd0a92 0x2724001849f0962 0xe0c889c5099a 0xff467e8a630c91)) (q (w 0x1d2c01f83328013 0x18e431b8b3b07ce 0x6461a2822b0a5e 0xe68080031b51) (w 0xd7a19fc61b0011 0x152469243578006 0xe263bf871486bf 0x15344e2877917c9))) (q (q (w 0x26a41ab800313ae 0x275c3bc8717068e 0x13344e48d950006 0xd5e5f981648007) (w 0x1b521d6c77915b9 0x1dd46ec441d896e 0x111e106863c8887 0x9ca266c3fb0875)) (q (w 0x13ac29d45798496 0x18e46e086348e97 0xeaa476c6fd0fef 0x8b431c490f8726) (w 0x1dcc38c494b8c36 0x18a42c08ca68e33 0x26f62d5850e92d7 0x27061158111065d))))))) (q (q (q (q (q (q (w 0x32ea0bcc0a102f1 0xa9411a49cf8bc6 0x113425d8d1893a3 0x293c19e44bb8efa) (w 0x4c00e885693a7 0x31824ebc9f50032 0x2dfc5e589f5873a 0x298e17b82f1051a)) (q (w 0x2a46088812110ad 0x14fc29d84091a25 0x2a8605c8aa097cb 0xbbc3684c398812) (w 0x31863aa8b4d0d36 0x8d2643c54f0e29 0x18d41518c938082 0x2abc3a686f70c6e))) (q (q (w 0x3072653c77f0cf6 0x79c4714c1d8972 0x7d45a24cbb83ee 0x1b7c36c833a9a03) (w 0x3dc08387968db3 0x34662c68aa89a27 0x4c00c801d111d 0x36c5e2491f923e)) (q (w 0x1c44527833a978b 0x34de51c8a3f0276 0x1d3415583530519 0x4c67a4d938ea2) (w 0xc8c1884a1b9436 0x169450d4cf581be 0x13ac69c4d958b6e 0x366e0a581729a73)))) (q (q (q (w 0x24411282f304e1 0x18ee345863a844b 0x1f7c0a18c7d043d 0x36963fe87fb0f2a) (w 0xddc18c82950e8d 0xe2a6d4ca411586 0xfd21c5c27f050e 0x7d44bd4dc188fe)) (q (w 0x157a6f7c77b1bb3 0x13cc28c815f0ef6 0x1edc2e281089be3 0xf042e581ef0f6a) (w 0x13f427c86030e46 0x1c1c2c684ab103e 0x1dcc3bc898f1316 0x206c5618a971112))) (q (q (w 0x410088151032 0x259c10181fd000e 0x626d87111306 0x1e0fe82010b89) (w 0x171640c8b21144d 0x207e3888a550282 0xb9c472809b12bd 0x2c8c003496785d6)) (q (w 0x258c4af870904ae 0x7f40ff83470692 0x7dc04d88e49307 0x20345fc825712be) (w 0x37ce03381fd03fe 0x22404a893103f5 0x22e46be86bc83f7 0x257c12b86550fea))))) (q (q (q (q (w 0x37cc003896303f6 0x1c1c2c68a2d12fe 0x155c4b789730956 0x259c4c1871b0aba) (w 0x3bc0fe81ff00ce 0x1dcc4c787791316 0x5cc38981709263 0x25ea498c0ef1262)) (q (w 0x1c6a498c9310ef6 0x10e24b3c16b02d2 0x1c240034d7d87b6 0x25bc0008972800f) (w 0x5ec0af855d0aae 0x263c0038963068e 0xcf440a8ac30ee6 0x610081ff0e22))) (q (q (w 0x5ec003834712c5 0x25ec2ad8781131e 0xcf440a8ac30002 0x7fc0a689770e22) (w 0x64b381330402 0x2b0c0038773131d 0x7fc1cc8337102a 0x37ce09980011286)) (q (w 0x5ec2ad81e712f5 0x250c6f98963068e 0x3bc49889670002 0x259e1e2862c8003) (w 0x350a6f9c2e718c9 0x2bba6a1c55b068e 0x7a44934df58f02 0x350c483872913b2)))) (q (q (q (w 0x37e609d833c9bef 0x241a6fdc23117dd 0x1c5c1a38dfd83ea 0x30026fbcdf712f6) (w 0x1eb403f4dff8d2e 0x21461c407f9156 0x30e630d8ca48f5b 0x3296483855d017d)) (q (w 0x37f26fbc7731bed 0x1af2700c71b0a9a 0xd1c6104b5796ae 0x25dc6f789071c07) (w 0xd1c69f4e058e22 0xb9c5ab8c649a7f 0x37f25abc6550956 0x1c444bb8e051a7e))) (q (q (w 0x34fc578897a9a7f 0x34fe38889771c0a 0xd1c4838a891bb1 0x381e19f896e9c0b) (w 0x3802704cd711315 0x11c41f34e019c0a 0x2bdc700897a9c17 0x37c44b94af79c0a)) (q (w 0x2c1c38d89070a9e 0x2bdc4bb871714a2 0x1c1c26d881c9be3 0x262a700c2030402) (w 0x95c3b482e70d2e 0x38042e3807b0e42 0x15644b98a2712de 0x7f43bd8715190e)))))) (q (q (q (q (q (w 0xd144af8df7131e 0x2c8440b8bf9102a 0x241c09d833d1032 0x37c457b8977068e) (w 0x95e10081ff1a7e 0x1fb26f8cdf9120d 0x7f46f9866b118e 0x37dc4c787050406)) (q (w 0x37861a38de0918f 0x34ac4b98c311be1 0x25dc69f820103fe 0x206c12b897b15ee) (w 0x80c335862b113a 0x37dc4c7870503fa 0x25bc61d8df09c03 0x18ac44e881b1c02))) (q (q (w 0x8040ff87050cd6 0x25dc69f820303fa 0xd146fb898f15ee 0x3bc1df8d629be3) (w 0x37e26b1c4fd09f2 0x1b326fcc20103fe 0x7dc30d88e50136 0x206c38b8df9120e)) (q (w 0x163426d8d6310d2 0x25dc69f89850e0e 0x25ec6fb898f15ee 0x25fc115834504ae) (w 0x95c6ec48e59be2 0x25cc61889071ac7 0x25ba472c34511ca 0x241c25580bf0aba)))) (q (q (q (w 0x28fc45c8df90d7a 0xb9c6f987eb0fea 0x25ec472895f1a7e 0x2bde57b897704ae) (w 0x1a4c6bd88c712fd 0x25ec472895f15ee 0x5bc0fd48c784ae 0x186c38d86cd120e)) (q (w 0x25fc1a28add1ac6 0x261432a864f12be 0x32920fdc8c71bee 0x25ec0fd896f03ea) (w 0x37f41a38e0904ae 0x376a0fdc25712f6 0x163452c42578686 0x23961248cc6918f))) (q (q (w 0x18dc31c84710cc1 0x329624a840a95ef 0x2b0c0034cc78c8e 0x258a69fc1fb12c6) (w 0x10726b1c1fb000e 0x20546fc441d8d3a 0x7bc4934dd99a7e 0x5cc3bd811f12f6)) (q (w 0xb9c4c180670e2a 0x155c4af8d251316 0x376448389730692 0x34fc40a833d0266) (w 0x10f24c1c20103fe 0x13642884df188da 0x25cc4c18c309bef 0x37666ec89069307))))) (q (q (q (q (w 0x24c438b49839306 0x7ec4b1858d1736 0x25ec3bd88709263 0x4cc45d87211262) (w 0x250c1c9833d100e 0xdc46038b47000e 0x1c24101820103fe 0x260c26d81fb12c6)) (q (w 0x25ec2c687a09263 0x157438a80010ef6 0x2fe46f9865512de 0x257c1b88007101a) (w 0x7ec4b189310692 0x1c845e049319306 0x2f1c40380011176 0x36241c98371000e))) (q (q (w 0x258c38482030402 0x24c44c584db03f6 0x34f2003c9830b1a 0x156c69242038d2e) (w 0x24c44c5800712f6 0x1c69f8814800f 0x2eec5498df8800f 0x24c60fd896303fa)) (q (w 0x2bba003c0071bb1 0x2ef418c49438ef6 0x11e4156868c9307 0x262c3498b569527) (w 0x36241c98dff0ed6 0x262c32a8df296af 0x16045c7897f16ee 0x2fe418c83650ea2)))) (q (q (q (w 0x205440b8ac3152e 0x1c3c0fe820116ae 0x25ea5abc1fb12c6 0x241c38a8b570ab6) (w 0x263c26d87291262 0x35144b74b57800e 0x257c498890716ae 0x1c5c49889070692)) (q (w 0xc7400089069263 0x1c3c0fe820117ce 0x24c2100c1fb12c6 0x24c6003898f0ee6) (w 0x321a4b7c5b30ea1 0x24c44b98b578f02 0x35d25bbc007131e 0x11dc6fe4bc18a12))) (q (q (w 0x2ddc4bd893112e6 0x1e003898f0ee6 0x1852498c5b90ea1 0xefc6ba4b77891e) (w 0x1e3888006978f 0x151c2a68dfd12f5 0x1c540038977180f 0xfbc21c4d3f8ef2)) (q (w 0x7ec5f389629b13 0x1954703897e97cf 0x25dc6f78b7892ff 0x29cc4934dd9800e) (w 0x358c18b898f06de 0x13940fd896303fa 0x25fa0fec00712ee 0x2fe4493cc65167a)))))))) (q (q (q (q (q (q (q (w 0x257c17381fd101a 0x2de461883490002 0x7fc2a18dd9120e 0x25dc0fd8963130a) (w 0x669f898b000e 0x7fc12882e7124d 0x25dc0fd8963130a 0x2fe469f898b000e)) (q (w 0x16345cd41fd901a 0x1dec4c7897b06e2 0xd2448381010ee6 0x7ec4b187150e36) (w 0x7f44af800112e6 0x7ee0038977180e 0x7ec000820112e5 0x45f3897283fb))) (q (q (w 0x7f438a400183f6 0x25dc00089070a9a 0x1041f34001800e 0x7ee2d78abc800f) (w 0x20120fec3b50c31 0x11e46ce41ff876a 0xed63ba8dfe8403 0x14ca092c1251521)) (q (w 0x54c3d645338a92 0x1eb61a189c08c33 0x232a402c3471861 0x193c4b448cb8e22) (w 0x249e2ca8d34920f 0x362a4afc72918e5 0x115c25d49638e22 0x8ee006823a88af)))) (q (q (q (w 0x31ea25dc70f15c9 0x1c1c55449698ca6 0x2256385889492e7 0x118a4bbc7071935) (w 0x118465e44638e16 0xa26386828892f7 0x32724bfc7051955 0x193c63b49858e0a)) (q (w 0x263e38889d29317 0x1eb24e0c77319b9 0x13a466247ad861a 0x257e3b9895e93a7) (w 0x25da11dc08d0475 0x118423149778b2a 0x1186230898488c7 0x261621c803f1a09))) (q (q (w 0x29ce2c1858b0895 0x1d5465086f91b8d 0x4ac1c285b90ea2 0x2aa600e8cca9523) (w 0x9a421886d50d42 0x11c411c868d07d2 0x1454196828d0082 0x1cac10282a70a22)) (q (w 0x199c37c86fb0e5a 0xe1455d8ca10eaa 0x244a333c5b90256 0x6da03ac0751696) (w 0x2af63aa86a19526 0x13e2572c21b0639 0x136c1e2880b9016 0x2f9e0008d649697))))) (q (q (q (q (w 0x36ba603c7771691 0x2b1c18b4c658efa 0x1cac2d38aba98e7 0x28fc51c898e98ef) (w 0x292e5258962931f 0x1e31b846f000d 0x2e3c27f8d1314e5 0x18b263dc0010e1e)) (q (w 0x326e386831d1ba6 0x1bcc3a08b930f11 0x5923c4c7070dda 0x284c6584c9d8276) (w 0x1a0c1c187549957 0x167c2d78caa8707 0xaac6c98c4c9963 0x32ac2ed8b490d3e))) (q (q (w 0x32c4552874d0d02 0x1ca44c08a13139e 0x284e1a18d40939f 0x17563fc887b0ba9) (w 0x18a265eca3b12c5 0x1bbc36e83c30cda 0x4f4184833c8dbb 0x332e15e8694998b)) (q (w 0x43c387b70211 0x2b5424084228213 0x4846ac4cdd87e2 0x52408881749a6b) (w 0x3506352864a9a7f 0x1dc26acc7570e05 0x1e344664d638d4a 0x193433188089acb)))) (q (q (q (w 0x12c425689e89013 0x2dde5bb860e9b17 0x16343018a85144d 0x4f40a18108950b) (w 0x16cc3a94d9d8276 0x131c2d886109b5f 0xacc15e86bc9b8f 0x374e51882888567)) (q (w 0x5126ecc3730e81 0x51619d8339009e 0x14a26f7c83d07e9 0x12f400945298606) (w 0x1bf428a4df38992 0x1e1e00087869bf3 0x1e2a005c0010015 0x4588478b8002))) (q (q (w 0x1e5e00087969623 0x1e523c7c0010f1d 0x43fe47958002 0x1ffe00087fe8ffb) (w 0x9f23fdc0010ff5 0x44c4427d8002 0x2ace0008ab29313 0x43216cc00105b1)) (q (w 0x4629410d8002 0x344e0008d1298a7 0x17da000c0011b49 0x1c6ba4da58ada) (w 0x245a6fec67b0c36 0x24526ffc5430aae 0x27da700c9ed0a9a 0x912702c9210aae)))))) (q (q (q (q (q (w 0x1ff2703c7950fce 0x37fc7004e098f2a 0x38361a48c209c03 0x1f82707cd130895) (w 0x1af2708c21f0f2a 0x644484e138956 0x282e505801d0026 0x247a70ac7970895)) (q (w 0xb6270bc5bb0b4e 0xfc420d4e19872a 0xc72250c4a11c37 0x2644474e1d842a) (w 0x2c6e3828b1a8133 0x387e15682ab036d 0x192c5dbc207176d 0x2afe55f86289c43))) (q (q (w 0x656075857b0329 0x388e3da88750b35 0xc6418d802d1c21 0xfcc68981fe9c23) (w 0x92c20486489c4b 0x35e06b81089c4f 0x38a62e585c9109d 0x36fe387836f1b7d)) (q (w 0x145a715c3c11c29 0x38b61ed81230aaa 0xc04388813b0675 0x38c602c840a9c5f) (w 0xfd2719c21504bd 0x592419c84f1066 0x1f2c0b24e358202 0x38e63398ab29c6f)))) (q (q (q (w 0x18aa71dcb69116d 0x2c8c18c48139026 0x1c3410a830104be 0x263e09d898e9c7b) (w 0x258a6f7c7971bdd 0x18d271fc33d0de6 0x5c2649c6371926 0x4f42924e418236)) (q (w 0x391602e81d69c87 0x16c0eb4e4780c2 0x2d92725c05f1c93 0xd941984e4d80be) (w 0x46c08783b89c9f 0xe5c5594e5182e6 0x2a0654083aa9ca7 0xcac197811d071d))) (q (q (w 0x152c04e843a8657 0x1efe3c587be8a97 0x395608781471bb5 0x6940e7876103a1) (w 0x2e40a580cb02e2 0x1d863ef87fa834b 0x395e39185870e79 0x22aa72cc07b04bd)) (q (w 0x38a43014e5b8ffe 0xf1426d8d809cbb 0x198c69e4e5f8202 0x2f7c20d46638cca) (w 0x1ad25efc6290ccb 0x19b45594e61881e 0x2e4c5c7466d8cde 0xc62731c73d0cdf))))) (q (q (q (q (w 0x13fa732c2150e1a 0xe4c7174e67878a 0x18b469d86289cd3 0xc0e18183189a77) (w 0x12ee08083c50975 0x39ae1e285871401 0xb7e10882df04bd 0x18b242cc8590965)) (q (w 0x1092736c217079a 0x9043c74e6f80f6 0xb9c1d54e718ff6 0x1c8c2b1873c9ce7) (w 0x1c941b5873e9ceb 0xdcc17183aa9cef 0x39ee3d587fa9cf3 0x4ec02580491c7d))) (q (q (w 0x91413e87e49c7f 0x39fe33886b49cfb 0x2547204e8198be 0x50452788ca9c83) (w 0x1e3a742c5cd1d07 0xe543fd4e878286 0xeac1298b469d13 0x51400587c084a7)) (q (w 0x51612087948017 0x1e3a3e0c3c51529 0x120435e4a95820e 0x50c3cb4e8b8912) (w 0x2bb63c18aec9d1b 0x167640088790b39 0x319243ccdc10a41 0x16c40db4e8f8bce)))) (q (q (q (w 0x112c73583f49d23 0x1cfa749c797107a 0xf2c27c4e958cee 0x96a74bca730896) (w 0x1c9439f4e9980a6 0x3a7635a8a189d37 0x1214014841316c1 0x289c2b3852702ca)) (q (w 0x136c27e84ff08ca 0x3a7e1f8844a8053 0x363274ac3731d29 0x240c4918d8d8eee) (w 0x3a6a750c90d1232 0xfc470a4ea386d2 0x19a465b4ea5878e 0x97a65bc7551942))) (q (q (w 0x22ea753c025005a 0x1ad2754c65f0cba 0x7fa755c47f090e 0x192756c7971d26) (w 0xaf435c40658172 0x7f2757c2db04ba 0xb6c3fd4eb19006 0x161c42742db85c2)) (q (w 0x16cc49d4eb38b2a 0x16cc4994eb5940e 0xdac1814eb793c6 0x15941a6884a8607) (w 0x212e376873c8acb 0x3a9275cc3350755 0x344a75dc3c107e6 0x3aec2258527027e))))))) (q (q (q (q (q (q (w 0x3af607b84db0782 0x96a74cc04b1d31 0x3a64293804f008e 0x243e1b2890e9d33) (w 0x36201cc03913a1 0x4f429340d9827a 0x3afe34b864693a3 0x1b42104ec18c36)) (q (w 0x1bdc31a4ec387e6 0x3b1e3528c069d8b 0x26e2634c13d18d1 0x8d2764c9b51d82) (w 0x198c1464ecb8d12 0x2d8e3318b62851b 0x2e8a366c6630d99 0x198c5a64ba38cc6))) (q (q (w 0x2f2e3318bca969b 0x2dea5a8c66316a1 0x198c5aa4b7b8cc6 0x2dd63318b7496ab) (w 0x62009c6630025 0x198c00e40198cc6 0x239e33188e6803b 0x3472167c663059d)) (q (w 0x198c68b4d1d8cc6 0x33063318cc09a2f 0x226c9c6631b25 0x198c63040098cc6) (w 0xcfe331833e98c3 0x37ca531c66314c5 0x198c5544df38cc6 0x38863318e209553)))) (q (q (q (w 0x22ea331c663176d 0xa541104bb7860e 0x2604760898c8443 0x51c43e4ecd840e) (w 0x2ede3928bb69d9f 0x1afa768c0131141 0xe5c3fe4ed385ce 0x2acc1cd85d49dab)) (q (w 0x3b5e00e887c8737 0x247a76cc6f70ed1 0x2a5c5c74edb8b42 0x1214240841a9dbb) (w 0x7400c8ed09dbf 0x89c33f86369dc3 0x3b966d48e109dc7 0x3b9e113867f0c79))) (q (q (w 0x3ba6009801d10a1 0xa32775cd1b16e9 0xdc43a34eed873e 0x3bc637683189ddf) (w 0x3b5a779c7ff03fd 0xeaa76bc0130032 0xa4618c8e110522 0x3bd61b3836d0ff9)) (q (w 0x3bde48c81011365 0x247a778cef10e81 0x1a943518d930b5e 0x1ca44848c0718a2) (w 0xfcc2934ef98eee 0x824102832e9df7 0x369e1cf8da69dfb 0x26e277fc6890e9d))))) (q (q (q (q (w 0x2432780c9210202 0x3c0e5c88903020a 0x3c164da81011235 0xe640f18a551219) (w 0x5b46c485269e0f 0xe7c6b14d898266 0x3c266d38b749ac7 0x282a785c1431df5)) (q (w 0x19ac3184f0d8b4e 0x3c461158daa9e1f 0x3c4e3bb8b4d1505 0xf141e6804b0101) (w 0xa4293816503c2 0x3acc2ea87ab026e 0x13fc2ca858d0ac6 0x46c448408189b6))) (q (q (w 0xbd41464137821e 0x4fc77d41e185de 0x300424c85f6827f 0x6445047ab98a2) (w 0x7400c801e9df7 0x2d543a84f158026 0x3c6623684369e2f 0x240c08a8127111d)) (q (w 0x23e43d688a89e37 0x3c76044809b012a 0x3c7e2f685f51415 0x3c861b682190631) (w 0x2d1a791cec71e25 0x3c9634a8ccb072e 0xbd634b82f50da1 0x3ba2791c5b31e45)))) (q (q (q (w 0xae41224ee98032 0x3ca66628c691e4f 0x3cae044814b02e1 0x1e5a715c3c71c55) (w 0xa2796c0f301fe 0x2152797c4ff078a 0x3bc0b84f319e56 0x3cd63c78eb29e67)) (q (w 0x13fc27c80f7020e 0x3ce67558dee9e6f 0x10a663ccc70c91 0x31543164f3b8402) (w 0x3ec48c4f3d942e 0x19ac4dc4f3f9272 0x249407d89049e83 0x3d16232859c9e87))) (q (q (w 0x1de1e280771315 0x9d24b7c78112dd 0x15740bc498b9c62 0x3d261138bee9e8f) (w 0x13fa7a5c69b0c8d 0x2dfc4fa4f4d86ae 0x1a9466649f5851a 0xa32666c2491ac6)) (q (w 0x22cc4374f4f8316 0x12246a689629ea3 0x12062ea84850902 0x3536177824704e9) (w 0x1e0c7a9c4d30c29 0x1d3423686109eab 0x1ca43bb85e71222 0x1f2459080289eaf)))))) (q (q (q (q (q (w 0x3d6640a8819152e 0x2d3a640c0851901 0x1a241464b4f870a 0x19be33787409eb7) (w 0x34f259ccb391849 0x3d7e5d98f5d8d4a 0x3bf47b0c3331796 0xbb413a4f63823a)) (q (w 0x241c47b82490136 0x283408e8efd1796 0x3d741464f659ae2 0xcb437f8f678616) (w 0x3c3c51888af1eca 0x47477e8d71141a 0x3d9c1964f65878a 0x1ba430b866f06ca))) (q (q (w 0x2e3c43288990c5a 0x136c1e28f650b1a 0x253a7b2c11d1dfa 0x289c5e589f50b9a) (w 0xf3430b8d9d1eba 0x15ac44b84f90c56 0x136c6128a2311aa 0x21b42c681990e22)) (q (w 0x3cac4a74f679916 0x289c18685cd10aa 0xf341b28d9d065a 0x235c27e84f90e8e) (w 0x18ac44d889915ae 0x322c4368f670dd2 0x35c42c689e91756 0x88c1148f6513c6)))) (q (q (q (w 0x47477e8f63041a 0x187400184db0332 0x2ce27b2c711160e 0x219456b889911b2) (w 0x165c5068b8f0cd6 0x3d9e1e289391ae2 0x9dc044809b1151 0x840138b4b095a)) (q (w 0x1f8c146821d053a 0x18b4559844b0562 0x1c8c39286770cea 0xc343378b1b0dd2) (w 0xccc19783650616 0x226400182511dfa 0x128426d8b8f10ca 0xf142c68ceb1082))) (q (q (w 0x1f8e0448578804f 0x23646128d7110fe 0x21fa675cb8f15ae 0x5bc1398d710496) (w 0x1ba4314866b017e 0x9c088812119d6 0x136c5c788651132 0x24fa013c3c50b1a)) (q (w 0x1ba43378d7106ea 0x9c1068a2d0c5a 0x16345c788651132 0x9e26d83c51ece) (w 0x9c49981ef13c5 0x21f2013cb071eca 0x284a04ac0950112 0x28b65e5828d0616))))) (q (q (q (q (w 0x350479e83ef0cc9 0x28b47ae82490c2e 0x12ac7b0820d0446 0x264408e8d711442) (w 0x283c30e8c5513d6 0x2c1c0138a0f1856 0x214c0a38956804f 0x18dc238868e8ccb)) (q (w 0x281c6b88ceb8c72 0x3d960fb88f89e7b 0x7dc78e4f6785da 0x3c761248f6704ea) (w 0x281a7b3c1e70cc9 0x88c1158a2d1e3a 0x354408e8efd1ec6 0xaac1c74a2d804e))) (q (q (w 0x2ecc19786370616 0x281a1c7c22b1b6e 0x24ec5838f1d83de 0x382c31b4f63871e) (w 0x3c7678e893a9ed3 0x32a3f1c7e31121 0x18f41f380b708d2 0xa743a382fd0cd2)) (q (w 0xef4123805b06ca 0x1b3413b82731742 0x35c405f871702de 0x2b5c46c81210222) (w 0x3c743f1858d09fa 0x3bc0888121160e 0x28b426d84f31ec6 0x354478e40b7804e)))) (q (q (q (w 0x9c51680b70456 0x4745e58332816f 0x4842bc887c8223 0x9cc1618111071e) (w 0x8ac3d6809504ee 0x2dc04ac991142e 0x1c2c04a4027804e 0x9e61d80270e0e)) (q (w 0x1c2c5818ad116d5 0x257c3468cd8812b 0x1c2c699862c816f 0x91e54c8b8e8243) (w 0xcea013cadb004d 0xbb413742c39946 0x1c2c6c0426f8492 0x12ac3358bde85fb))) (q (q (w 0x1d666f68758871f 0x1eb6013851909e6 0x234a3f1cf2d0895 0x37ba469c8690de2) (w 0x38dc4394a2d80a6 0x2b461c280949533 0x18e431b803f1c15 0x2e8652887ac96d7)) (q (w 0x185c7ae8bcb163d 0x1d1c46a88970c56 0xcbc196820d06ca 0x19ac2c6870b1212) (w 0x9da651cd711242 0xccc14e8c590132 0xc347ae828d0446 0x242465186ff0616))))))))) (q (q (q (q (q (q (q (q (w 0x328e04685788133 0x1d1c10683751e36 0x2b5c44c88d90c56 0x288c27e86e910ca) (w 0x1c2c26d809901de 0x35c4490866b0b1a 0x2e8448c87ad1246 0x10da013c0271236)) (q (w 0x1dcc56e409987da 0xa32013c0271a67 0xcb4199830b0446 0xbcc6404d819796) (w 0x7c417688f69903 0x3884705c42f04ea 0xdec1c086a50492 0x7a449c897d1796))) (q (q (w 0x185c3498afe9c43 0xb5c324864b041a 0x92c62c84010af2 0x289455a8891011a) (w 0x19ac0f489391c42 0x1c1c6b8871b141a 0x2e840fa8a0f140e 0x258a013c0270f5a)) (q (w 0x119c17e457987de 0x34cc01344678796 0x2bfe21986cc804f 0x38e25d0c61b1e22) (w 0x2e8456e4c598ce2 0x34cc01387ad0e36 0x1eb60a388a0804f 0x26e25d0cd511365)))) (q (q (q (w 0x359c10186931c26 0x26e2710c27705ae 0x2d2a71bcd2b0406 0x2ec6033809b1762) (w 0x22cc71b820d1c41 0x2ec426d8b8f10ca 0x9c383890d0b1a 0x35c47a086289763)) (q (w 0x219444c8bb10c2e 0x24345d0858d171e 0x26d44d6870709b6 0x368a5d0c027175e) (w 0x16c400e4bb1841a 0x37b44d94da38b42 0x26ec5d081f5004e 0xb7462c4ba1804e))) (q (q (w 0x35ec3498e130d6a 0x12843018c910b92 0x2114459888311b2 0x13e44328a9715ae) (w 0x12ac2c6870709b6 0xd940db89aa9c43 0x290452c874701de 0x11d435a88af152e)) (q (w 0x1a4c5a886690402 0xefc6bd861b1aea 0x35c44dc84ab1c42 0x24346a889b30b1a) (w 0x26b44dd87070006 0x1d625d0c0271742 0x14642798ba102be 0x231646284f88eb3))))) (q (q (q (q (w 0x231456b86e911f9 0x23f6335870709f2 0x23aa5d0cc3b0eb1 0x38de2678e2183e2) (w 0x136c47e85810c19 0x10f404f8e209c73 0x156471b8e39077e 0x1d6652887589c6f)) (q (w 0x26ca528c61b16a1 0x24343ac8e3983ea 0x29ca013c0271742 0x2b6c01347598942) (w 0x1c2c4b584f8804f 0xace1598e0692d7 0x30925d0c345004d 0x21cc467881b149a))) (q (q (w 0x1c2c09d8a271a6e 0x2e3c53f8f0a949b 0x234c3164a7f89b6 0x1cf2469c70b09f2) (w 0x231456b86e911b2 0x1c2c33a83cb09f2 0xfc465e8ede9e83 0x5942098962997b)) (q (w 0x3dae35487709ec7 0x1c4478583f315d1 0x2ba657489629edb 0x3db4796844b07e2) (w 0x161c2ca816309b6 0x179c3064f6f89ee 0x78c4758949099e 0x3dc64d6855903e2)))) (q (q (q (w 0x2a7448680031ede 0x2e844d9802704a2 0x1c479a4f738b02 0x31ac0b28f0b197a) (w 0x206c3e58a391a6e 0xf14582886910be 0x1c2c09d871109b6 0x16047b98f71136a)) (q (w 0x94454e890d0006 0x3cd65d089b3004e 0x234c12282790439 0x22643f087e7066e) (w 0x21a443287951036 0x136c1e28b8f14fe 0x1e144dc48d38e22 0x23ac2678e370c26))) (q (q (w 0x171c71bc55903e2 0x3cc07f88d3135a 0x9c54e890d0276 0x2e844d982510006) (w 0x3dce69289b89ee3 0x26b42ac8f71149a 0xc07980ff11a6 0x2a74486813b0e22)) (q (w 0x2e844d9802704a2 0x59403888d2949b 0x206c3e589ad18d6 0x13f42e388691c6e) (w 0x136c79a8a4d10c2 0x243409d87110006 0x26cc0138251153a 0x29365d089b50e16)))))) (q (q (q (q (q (w 0x38de4dd89651e45 0x26ec4b285c71e45 0x2a745d08f031366 0xb0a791c251004e) (w 0x29bc449881b0cd2 0x1c445138d3710e6 0x26b2161c70b0276 0x3c8c1614f3595de)) (q (w 0x9c54e890d09ee 0x2e8452689b504a2 0x1bc42334f238b02 0x32f440d859d0676) (w 0x7a416188690ac6 0x1c4426d83c5160a 0x16044da870b0276 0x24340018f231e6a))) (q (q (w 0x1e040138251153a 0x2e844d98a4d1376 0x3fc4698f348587 0x243409d825101e6) (w 0x36c47ab44678f02 0x24b447589490b66 0x7a40f881e30b8e 0x26ec161846710c2)) (q (w 0x4ec3888003149a 0x9c1288a9d121a 0x2e844da870b1366 0x1ad47a88a268587) (w 0x1a5c4dc866b0902 0x16542c38611093e 0x4ec38884db0b02 0x26cc4a485e70ef6)))) (q (q (q (w 0x23f443544678d26 0x119c79a84db078a 0x179c66d876f1376 0xe4c1cc89490ef6) (w 0x243400189b50586 0x26cc0138251153a 0x28e42bc42c39742 0x136c27f885f0f3a)) (q (w 0xacc76444678e0e 0x22cc0b2806b0832 0x258c439886f0f96 0x136c23383c71d76) (w 0xcdc11e861d0276 0x1c447b78f5918d6 0x161c383861d0276 0x10664a189ac8567))) (q (q (w 0x2d42159c9b30566 0x13246f9846787ce 0x1cbc240ce211d1e 0x179c30885590dee) (w 0x25243bd81c110e2 0x1cd415983930732 0xace2c089b309e6 0x336c61f82d11b25)) (q (w 0x37545ba45798e52 0x29bc4a486890bce 0x1e042c0896503c6 0x243416182b31376) (w 0x9440018027153a 0x1e72159cba11366 0x258c435c23d07de 0x217c40d8a39066e))))) (q (q (q (q (w 0x3882469c13b10d2 0x2942526c9b909a6 0x29343558e210992 0x29463bd8611149b) (w 0x179c65ec1e31291 0x1a746d18efa9b63 0x18e4134822d0daa 0x29442d085b116a2)) (q (w 0x1c1c27c83bf149a 0x36c4469877b0e6a 0xb44789426989b6 0x26ec6288c070b66) (w 0x3c0c6d8861b04d2 0x94454e890d12ca 0x2c847b142698ef6 0x13ec36c88190f92))) (q (q (w 0x136c469826909fa 0x9c54e890d0276 0xb0c5d089b304a2 0x2e844d984190566) (w 0x10667738c4c84d3 0x179c27984810c21 0x7042ac872f0dee 0x1dec43887290586)) (q (w 0x94454e890d0726 0x9c13483991292 0x3822240cba11366 0x28e446c8f0b1bb2) (w 0x234e388885f15ae 0x13e41df841916a1 0x3fc24085b111a6 0xc26d8f0301e6)))) (q (q (q (w 0x94454e890d12ca 0x179c1cb83950566 0x15644d687210dee 0x26ec38382c30382) (w 0xe644a488710e52 0x9a44d983930ef6 0x2dd220ccba1004e 0x10645ca82271eba)) (q (w 0x1bdc39087291376 0x25243bd88710bce 0xacc13483930732 0x2e844b289b30586) (w 0x2a745d0890d03ea 0x301a013c251004e 0xc2c14642698d46 0xb0e08e8ad08567))) (q (q (w 0x1c7a20cc3c51189 0x198c7a544818aba 0x1bdc396871f851a 0x167c2d78ee091a7) (w 0x344c10d8acc949b 0x1654759844b0f1e 0x3dc7564a518b0e 0x13fc3148eab07e6)) (q (w 0x15ac44b88b30a4e 0x233c46a88d71472 0x1c3c42388cd0436 0x19ac58d8595078a) (w 0xfcc749484789b6 0x2b5c45785271d56 0x224c44d8a311472 0xbf431480f7020e))))))) (q (q (q (q (q (q (w 0x2c6c2ca88470dd2 0x19ac38784db078a 0x2b5c46c8eee908f 0x225e3878c2f0b2e) (w 0x149c5138eab0101 0x28e445987c915ae 0xc6c403880d101e 0x3dc0838f3895a3)) (q (w 0xcf418d852700a6 0x206c5de8a391166 0x233446d88cf11ae 0xc04335870f09b6) (w 0xe5c755839a972b 0xcec7908527144e 0x2ef451c88af1743 0x22744498a311036))) (q (q (w 0x136c6ab86290b2a 0x1ba4180866b0e1e 0xdc44238b950e46 0x28e44598ba0980f) (w 0x233c46b881b177a 0xc0438784db11b6 0x313675585d49743 0x28e44598527144e)) (q (w 0x270c18d8807101a 0xf2c5d08eef09ee 0x211c5ca8723180e 0x19ac1b8870f09b6) (w 0x2e2c5e64b958602 0x294444d84a307e2 0x136c1e28b1b0c52 0x2e8633583710e1e)))) (q (q (q (w 0x149c51381e31899 0x233c46b8a391166 0x1bb45684c0789b6 0x94426d8c07182a) (w 0x165408083710e1e 0x2b460138b970b0e 0x592603c14710fd 0x4ec5684c4d80ce)) (q (w 0x355e0a58ece95a3 0x18f26d8c06110f9 0x20726ecc22d07ba 0xfcc70a4df39d62) (w 0x38865618ee49c2b 0xfc42ea4e93902a 0x28e4755c527144e 0xc6c2ca8587100e))) (q (q (w 0x3ab638784db1736 0x2c84411813f0521 0x205440c8a3f1586 0x270c465839901ee) (w 0xa46180870f09b6 0x12243d48de500f9 0x38ac3c58ad519ba 0x2b5c27f83c71d4a)) (q (w 0x1ea651c88451166 0x266ec4db1d55 0xcec18c8c91072e 0x206c5de8a411b52) (w 0xc041b8887310da 0x2b541718e8a9d4b 0x2ef451c88b71c22 0x106c424883f1716))))) (q (q (q (q (w 0x13dc22584a307e2 0xc0438782511a26 0x1ea44074e11804e 0x384418d8807101a) (w 0x94426d85950b0e 0x9c18083710e1e 0x21b45de8ee48f53 0x3cec6ec4e1190e6)) (q (w 0xa26ecc22d07ba 0x203c51c87c915ae 0x3aae51a8029900e 0x3aaa758c3491aa1) (w 0x12842254eab8276 0x34643918d131082 0x1c3c1e2866f14fe 0x29fe26d858d1e82))) (q (q (w 0x346418c86271ddd 0xdc43878ac31482 0x28b2764c3010b1a 0x149c513833d090a) (w 0x37043014a2d89b6 0x2e526e0ce2915aa 0x3b3e5038a0d0e22 0x3bc53f8c1b13d1)) (q (w 0xc01383711736 0xc045164ee58b1a 0x15ac27e80f71dcf 0x233c46a881b1472) (w 0x23f477783cd11b6 0xc772866b108e 0x9c38783710b1a 0x3c9473f4efb89b6)))) (q (q (q (w 0x22ac2258815115e 0x17242558d131c42 0x289c4f2848507e6 0x3dc7528c1b0a4e) (w 0x3d9c5cd802101de 0x255c50a814b0602 0x79c00182511df6 0x1c3c1b881330b1a)) (q (w 0x3b3c38884db004e 0x9c3bd81330ef2 0x187c39f4e7f8006 0x2b0c520881d0632) (w 0xfc44208bcc8c3f 0x1ba4528861f0946 0x136c5d083c51636 0xc0438883710e1e))) (q (q (w 0x29f40bc461f8cd6 0x4f40a1861f13c6 0x9c5038a0d1d9e 0x3b920bcc15f0006) (w 0x163426d83c511fa 0x2e866ed88f094a3 0x7dc5d0855d02ed 0x23542b584fd01de)) (q (w 0x136c772866b1dde 0x16341a480270e1e 0x376c7b2417794a2 0xdc40bb8b9b01de) (w 0x1c442c68349004e 0xd2473f877902f2 0x233450641778ef6 0xc6c5de877911b6)))))) (q (q (q (q (q (w 0x202373c6e70dc2 0x289c4b18081890a 0x203c51c87c915ae 0x1b9c09d8a35100e) (w 0x27245038919172e 0xc4c12884db1dee 0x9c1b8877b0e1e 0x317c72e46e782ee)) (q (w 0x3b9c0a18d130f1e 0xc6431088bb0e46 0x3bbc46d88cf177a 0x1de4490866b11fa) (w 0x220c07b810714fe 0x3b245cd881510da 0xc1b8870f0602 0x16347a080271732))) (q (q (w 0x2e6448d871109b6 0x5de01381770dce 0x376c310c1f71201 0x1245fe46e781de) (w 0x289a45dc3f31eda 0x29cc71484a11476 0x3dc0838d130f1e 0xe5472948fd8b16)) (q (w 0x206c422833b0942 0x2b3443488650432 0x162c2c188fd09fe 0xc041e288bb0e1e) (w 0x39ec03e48fd89b6 0x3c840108395072e 0x206c5de887d0676 0x21a40fb814b028e)))) (q (q (q (w 0x79c5c7880b12ba 0xf1425588bb11fa 0x276c387825109b6 0x4cc013830102be) (w 0x261408d8db080fb 0x2842ae8c1b01b6 0x27265638dbe930b 0x29461808a3b914e)) (q (w 0x13cc03e898513d5 0x9c5288941142e 0x1e5c3ac407d89b6 0x2b34432821b108a) (w 0x4f40a186e709fe 0x9c4ed870f11fa 0x21f2373c3c509b6 0x106c72a83ef1542))) (q (q (w 0x19c4228e411202 0x202c43281f712ba 0x12ac3738b8f03ce 0x29444a0870f078a) (w 0x27aa373c4db004e 0x2f3c03e86e71e8e 0x5dc50b877b141e 0x248a03ec7110692)) (q (w 0x283c03e86e783ea 0x9da03ec77b02ee 0x8b431b8f3d0542 0x52c0a388910c36) (w 0x278c0b5829112aa 0x9441a48c3b0e36 0x9c388861d06e2 0x2464014831a82ef))))) (q (q (q (q (w 0xc4c09981771dee 0xdc403e861d0e1e 0x1dec18087110006 0x1ea47104177804e) (w 0x210441f8a391e16 0x23dc03384af0846 0x22446ed817101aa 0x57c38784db026e)) (q (w 0x9441b887111c82 0x9c18083911272 0x23f609e87a88eb3 0x2247998b9b1d5a) (w 0xa440af8301008a 0x94401383710e22 0xefc13186388113 0x12bc405861b198e))) (q (q (w 0xfcc47b80670f52 0x1d646ed817101aa 0x390404481371122 0x1de461d8a0d13c6) (w 0x136c28c815f0692 0xe4449c861d0e1e 0xa2044c0270602 0x3bdc48c831b0276)) (q (w 0x1c4418081770112 0x18743bd870f0626 0xc013837100fa 0x32bc2278b508113) (w 0x3cda0bbc14b028e 0x3a9456b8f0b1c56 0x41c40785cb0b92 0x2e6c18c8a8501ee)))) (q (q (q (w 0x256c4a783010956 0x2bdc106822d02ee 0x1c6c0b58ae10c36 0x18741a487791876) (w 0x16340f3800300fa 0x4cc044837109b6 0x3bba131c0270e1e 0x20545208d19116a)) (q (w 0x41c07b870f1dce 0x172c2c683711736 0xcf2148ca270b92 0xa4411e8f0b1d26) (w 0x3a9429383ef0f3a 0x2e6c49080f7020e 0x136c13183010ef2 0x1f430e870f04a2))) (q (q (w 0x2e642c6800306e2 0x1c4409980270112 0x6240c2836084c7 0x23823acc1d301d2) (w 0x376c3ac87a983ee 0x8f419e48b58692 0x38843ce881511c3 0x3a942938f0b07de)) (q (w 0x261618083710c3a 0x180c35a86711c51 0x38843c78883115e 0x261625589850286) (w 0x1d7c45a895b129e 0x35ec349875d0eae 0x2e6c07780f7020e 0x30ec1808a5103ce)))))))) (q (q (q (q (q (q (q (w 0x136c28c84f30ef2 0x1874387831304a2 0x1634001802706e2 0x18744c248b58e22) (w 0x1a4c180871106e2 0x2e444749859af6 0x37640e981d7030a 0x26144898b33013e)) (q (w 0x24846bd875d0ebe 0x3bc07b81070ef2 0x79c5cd8903120a 0x2e6413188b514a2) (w 0xdc400180890b1a 0x9c387825109b6 0xe6440f408980fa 0x257445ac5cd04c7))) (q (q (w 0x186c57b822d02ee 0x26443bc871b02d6 0x1d7c3ac416b8692 0x13cc6bd875d0eae) (w 0x29444a083130a32 0x257403e816b09b6 0x9c3bd8a0f116a 0x22450786e70112)) (q (w 0x206c717407d8ef6 0x16542c38ab28113 0x5de1df8d7682d7 0x2c8475e813f1e6d) (w 0x20642e885cf152e 0xe6452a881f102a 0xdc438784db1386 0x1d664e48c2e827f)))) (q (q (q (w 0x1c3c6d049858602 0x2a861ce8ba8950b 0x1e2c3c788371b81 0x21b44418ee70286) (w 0x136c7648f41102a 0x16345cd810701ee 0x3a941484acd86e2 0x2e6c08380f70e1e)) (q (w 0x180a148c3710b1a 0x130c36b487990f2 0x2cce1a48b3495ef 0x3bc0d882a9035d) (w 0x1cbc0c48a851dd6 0x246c48f83c50b42 0x179c6e3890908ae 0x211470d844a8553))) (q (q (w 0x22ec24f886f1a26 0x161c27b861119ba 0x17e426d85810b2a 0x2a1a45dc3010e22) (w 0x259ac52707de 0x1d141ca8397052a 0x290419d8b530632 0x21cc436881b177a)) (q (w 0x1c3c26d88bb166a 0x18741b883010e22 0xbd214ac10701ee 0xbd66d38b750cfe) (w 0x4cc59a82951b99 0x6e438782a905ea 0xc0438889090006 0x9c4c2890306e2))))) (q (q (q (q (w 0x179c03e8b3309b6 0x244c53e8d86852b 0x2ccc2fc807d052a 0xf1401442958bce) (w 0x4ec154ca35150a 0x1c3c26d87110602 0x361a17ac1010006 0x20427e467f8ab2)) (q (w 0x1f2456b8963144e 0x206403880f1472 0xdc4388813b146a 0xc387825109b6) (w 0xaa23a2c0270202 0x1c44080870f09b6 0xa52154c13b0602 0x360c33f42958e8a))) (q (q (w 0x4fc40c89131642 0x1c4418088cb0282 0x1f40138003120a 0x289a3a2c2951666) (w 0x19fc51c85c70276 0x270c51a894f100e 0xbd438881010e1e 0x185c10148bb86e2)) (q (w 0xa5445d8744966b 0x1e6a14ac07d004e 0x38bc63288150b02 0x136c0f883a51202) (w 0x27ac15481010e1e 0x248c2f389db0cfe 0xc04465467f9666 0x19fc0f1895c8e8b)))) (q (q (q (w 0x9c59982951246 0xd24594429580fa 0x3b6a45dc07d0cff 0x12d4309860f0982) (w 0x24144898a7d0bce 0x2e540a181410c3e 0x240c38880030bf2 0x3b6a25ac4db130a)) (q (w 0x89c31b8e1f0d16 0x3d7469e8b750d46 0x4fc48285e70c36 0x12d448d871514fa) (w 0x17e403e80ef01ee 0x1c4448489210006 0x136c01389851206 0x3ab478588fc827f))) (q (q (w 0x28e43078a7d078a 0x24142c088070bce 0x270c5428b9b0636 0x24843888301027e) (w 0x1c3c26d83711176 0xc2fc807d004e 0x2db4465413f852a 0x19fc49144b594ca)) (q (w 0x27a209fc07d027e 0x179c30744c19286 0x13043358ad08c3f 0xdc400185f905ea) (w 0x6240d742f5804e 0x4043878eaa8983 0xdc400182f51177 0x20217ac711004e)))))) (q (q (q (q (q (w 0x20609d871109b6 0xa5609f829505e9 0x13fc43483a50111 0x1c3c26d83c50552) (w 0xe9471740898202 0x27ac15480891eb2 0x276c388813b1286 0x1c3c09f8101052a)) (q (w 0x29fc5cd413f804e 0x120214ac58d06e2 0x4cc0bc42a98692 0x1c446b88a0d108e) (w 0xc48c89e30692 0x5e630e802706e2 0x136c33786e10529 0x9c1b880030e1e))) (q (q (w 0x1c4456642958b1a 0x9c0bc829505eb 0xbd448c41798006 0x1f40bc840d0552) (w 0x24620bcc0270006 0xd645ce429586b2 0x1f428c84f3081a 0x17247408e288553)) (q (w 0x20f444188af10f2 0x38443cb878f1c42 0x1a4c49082910286 0x246c6bd861b0406) (w 0x3dc08382a906b2 0x163438883011736 0x94426d8179052a 0xdc4001807d0e1e)))) (q (q (q (w 0x20451a4179804e 0x9441b881790202 0xc09f80270e1e 0x5e61ac89228103) (w 0x283c0fa808100fa 0x31ea03ec13f0102 0x2062508bcd07e6 0x5042e685c51195)) (q (w 0xa463d283aa827f 0xa32154c3ef15a9 0x289a17ac2f305da 0x1d8410f44819b9e) (w 0xe541cb8e088b8b 0x1e966898a728ec3 0x3b52175c2eb1ab5 0x16cc7894847872a))) (q (q (w 0x23f63448a9e90f3 0x369c5508b4d051a 0xf54762874c94ff 0x12147a24aa18d0e) (w 0x21cc5de8a34959b 0x1c445138481074a 0x1f2568c13b0602 0x1e6c40a4b298ee6)) (q (w 0x2db645686b48f37 0xb3e4728b4d059d 0x2e72472ca7d0e29 0x2e562fc8519081a) (w 0x25aa1d4c3a90d7d 0x1d424b5ca971462 0x242443c4ba1969a 0x98a5d4cef71e06))))) (q (q (q (q (w 0x375476389050b8e 0x2ea61898ef71752 0x3be4763859f1b25 0x30be484872918a2) (w 0x1d4448283651385 0x246461786050bce 0x1ca41ac87151752 0xd2456d4cdd8e1e)) (q (w 0x35de3518c3e9ab7 0x1d4470b8d838bea 0x240c4828dd1169a 0x1c5c1a489091b0f) (w 0x4fc26d8a510e52 0x1c4403e8b2919ba 0x2dd26d0c0270602 0x385c3418da78bea))) (q (q (w 0x346c5a687510e9e 0x369a6d8c9090e52 0x1d443a78e170d12 0x369e4848729169a) (w 0x17d448f8e171541 0x369c1cf8cdb0bda 0x159c56689629543 0x2a5c59084ff09fa)) (q (w 0xe4c71788151032 0x7a42e381f518a2 0xc6d0810115a2 0x1cd4013870f09b6) (w 0x1e4203ecb2900fa 0x16044398751177a 0x1c3c26d88610a4a 0x1e6a3c8c7110202)))) (q (q (q (w 0x1db41c98e2f0bfa 0x136c39487910b8e 0xf9a3c8c1010e1e 0x36ac59d8cc7001a) (w 0x2eec19e820d047a 0x2b365c285248f37 0x2ca64858d49133d 0x1c3c10a83c51595)) (q (w 0x2b2656484fc970b 0x352612083f317f9 0x2eb2123c2470c05 0x12b45df4bad80f2) (w 0x2efe03c8bb8895b 0x2e1656986f11709 0x1ca43b5849918a1 0xab422a8bec9b43))) (q (q (w 0x1d4405b85bf0542 0x1ca42798a9f12be 0x32966528cfc97db 0x2e1254cca99144d) (w 0x2e163878215078a 0x2c126d3c59f1dd1 0x26b409d807b06ae 0xa221abc70b0c3a)) (q (w 0x21a44328bbd1132 0x1e4609d87908513 0xe826e0c46f1ae9 0x23f45ba4dcd9b06) (w 0x23f6628839f16aa 0x13e25e8cc5717a1 0xf1417e4bc7978e 0x30663878c1885fb))))))) (w 0x2626ecc6990c95 0x59202bc00d00ae 0x9997b6 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,28317910111549298036120025332288463987451904540676),(1,67),(3,71335072983983906331623621),(4,124259243991208),(5,421969742839352174943134184580589344047108),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,6235476935654773530676),(20,420608613980239755888134222412773125701652),(24,130868728892618215167950853),(28,98967322140813),(43,564564738657337360201624641671),(50,59847953106111429574983815),(58,900803498021822473),(59,37783101282028116575985681),(62,761166618121920597),(63,110921600388884028708667396),(64,2084439384639613044599095503946857232960101047869771366453),(68,262473816915562202595668172825),(74,348491184375956306681301282789338605305924),(76,1391626030229389320),(81,7379454324941129851014),(89,13356032097),(91,1139542662422429868),(95,14496997529),(98,138551150149788),(107,163423802254450953630540414980),(108,129660504256460463429287955),(115,98966650495028),(116,12081062043),(132,163423802254450952530827460612),(134,207993875794555023565875363844),(136,55617266207344130883035289),(144,257522057164280582913217036324),(146,815235655193903188),(155,8264848494286016135264),(159,4353868498393769590815),(162,14942159959822749024260),(171,117658348617879),(173,1013411081429581848),(181,2535563671855448907461402672087084),(187,15368822853),(188,1153060054414360600),(193,1270082716897075218),(198,9224371956933029240979),(200,636377653200402804079133630633),(201,972894631594926228),(202,116010960257179),(203,8707894651363075236021),(210,5213094306811276491186447158673543),(224,1843416),(237,1843353),(240,1085469776657326242),(253,9445872500154570481852),(254,27112800355),(255,27381235811),(256,138554573168781),(257,1974498),(270,10773132750418941878276),(271,10773348923201055662084),(272,10773389486384832880644),(274,779215655408902277),(279,828761848849604741),(282,810742502202318980),(283,1026924631305814181),(284,1026915284316102788),(285,8412620622303807742087),(290,1324083581899038726),(291,250093207855174734044971270217),(295,15973761223),(297,792375321247374367257736323109),(299,6678482547142590365841),(304,107598678076773038303895588),(305,423386199433322527),(308,139103322226895),(311,828758550046343313),(318,1769972931565568044),(322,77380144857956366622785709),(324,103064911087296948547690516),(326,102266259734690),(328,34156139369251541321482288),(330,1153044661251342360),(332,128452353101016640017170444),(340,1540340480276619349),(345,815249950523097250),(346,11437512777947031134246),(349,1396180759026720783),(351,7969952819276588228756),(352,125732343802867218601263118),(353,348491184294819233373088438564862252695620),(358,123155772080153),(359,633901773564526870352671031453),(364,1819512527466668073),(365,14610330271413866733609),(367,10920940921525658525704),(372,4169450589554852831249),(373,13577312604388730871825),(378,837766848812695697),(382,267426484283635822124312633364),(385,11363757363134139375652),(392,102266662445202),(395,1387141674136010772),(405,623978001639660807331530440857),(411,170428463366166),(415,125908511432872),(416,17181712537),(423,972895731106521238),(424,130870721258093759498174490),(427,4056927609673063883261184445718548),(428,17181253785),(431,16174997705),(432,75566313316602463133253778),(433,75564874335441879278280861),(449,9445872508950931742893),(452,16980517080),(453,138551150149807),(454,115154169283443240294711316),(455,20771540473459218784380794667799199812),(456,562996686222671901),(461,17614218290707897049534109230584676396),(465,1927609365695995929),(468,13577312604388730732605),(470,16174719145),(474,16980517054),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(487,11953940561512800755716),(488,11953940565911115702276),(499,954875284611965060),(500,1026932878649892996),(501,1026937276696404100),(502,1026937276964839556),(506,1468216364308684806),(507,1468220762757849094),(517,963883583378350214),(524,2353026940507877405003853953908809),(526,1153054009651175600),(545,139104395583647),(547,129757741613093),(549,15053020595190753755202),(551,923326993851793540),(553,932334193106534532),(555,1135039612551176399),(556,986377388634980484),(557,119860593524899),(560,114861087508177387602452557),(561,15385052987366054699085),(563,623994323798635252136325742724),(571,17181614233),(576,35666780058377319036108822),(581,124825649582289029129879566),(592,99135754568063921825587268),(598,99135754568056224505733137),(602,391859901523443743),(605,126034243319974085320417305),(608,8117553768172308562060),(614,972891882614497416),(632,981902380739747986),(637,1531274456545656852),(641,1153054011731583152),(653,1387172460931489828),(657,1540282755446259734),(660,93091568137790504703533081),(661,125909249663140),(663,14430150840),(664,8265118742703144231064),(665,118211258949768),(667,103669890568996971143118898),(672,122060220833927),(677,7933036810931807658129),(690,1837536825943236669),(691,12544308439912179998740),(693,3449173),(700,1153060607727730850),(718,2515281263158786803703400460992540),(730,1153060609002741965),(736,1135030266232471708),(738,262473513614020486333089488900),(746,262472306053458110236139733022),(748,9445746396066469306525),(752,1013428127752511638),(773,123709890953425),(780,968366839288701063),(783,1153045214430691487),(784,138548129792097),(797,8449626711987856973988),(800,89464347903039054343880729),(801,89464679944432381115809817),(816,76171182140342292813521032),(817,102266125492391),(818,68914417101837637952241694),(819,9445872501803636400285),(822,2292182188181463838263381710028846),(823,2535603292888619861285517658759228),(828,2271899778577775274351287710793772),(831,140752589234329),(838,1080994217999302828),(839,1135039063399170220),(840,1135037413527748780),(842,201218077605934),(848,72544293960510362747117716),(870,77682782100701645718757512),(876,170432154550294),(878,107598567378292547061915721),(883,138548666663009),(890,129359564235807841105625138),(908,16980312248),(911,8892348559309915103394),(915,1783493630414766138),(923,7220847341088565082198787138027581),(930,170430141210655),(933,999919528296767638),(940,4612068869479248314397),(941,12544348967910376710169),(944,32038969473756369778688004),(963,1751936540138848260),(964,37782326446705681365180436),(965,1769950938648330244),(966,107598936367221066481573924),(967,1787965337157812228),(968,77380586944734562529746969),(969,124824616366432827151122451),(970,1823994134176776196),(971,1842008532686258180),(972,16175079608),(973,231997676605035534875719526144641210758021904964198422),(974,15369552038),(975,1139534965237235890),(976,11400650838089163833364),(977,126033542186047456325828627),(978,2150175606465360032561456377667590),(979,15200680126069894455316),(980,85771571437596),(981,77380587516763741875585182),(982,54407528636407517608443956),(983,3219725),(984,128452426897000134244352014),(985,124826092160020613624643610),(986,14352044320389790793794),(988,1396180762315178006),(989,3318037),(990,3350805),(991,212945635140021792123253735428),(992,881448370657337257603008897060),(996,3514649),(997,3547417),(998,3219739),(1001,3318043),(1002,3350811),(1003,3514653),(1005,3318049),(1007,3252517),(1009,2150158272886700134584116373004294),(1012,3350823),(1015,3449129),(1016,8117414164280441471121),(1018,3547433),(1019,8449626707038980866180),(1020,14499618272979467206722),(1021,1783483730447679532),(1022,1819512527466643500),(1023,1842030525603495980),(1024,14794766178158820032578),(1025,14942340130748496445506),(1026,14295670937),(1028,8338820136309062156450),(1029,2353017033360195295243216618029064),(1032,115154464449364470646194244),(1033,2353026940507877404979661744947236),(1037,3547447),(1038,126035018231867610875183154),(1039,3468379745758382301215),(1040,80273342496875),(1045,2892097),(1046,3547457),(1047,3252549),(1049,262470492037476336092599304198),(1052,3252585),(1053,3318087),(1057,3023177),(1058,3481929),(1059,222108462866476),(1061,14020088509751603462195),(1062,3318111),(1063,14610298737421724516418),(1064,756685010740740136),(1065,1026900988382969956),(1066,900800198816596040),(1067,954843394345042004),(1068,2271892347914856037619194541916176),(1072,292188911588520833979833827348),(1073,4612172457770383466516),(1075,2353026940507877377978407697588260),(1077,15368511527),(1080,1153058958661370015),(1084,1139534412461129885),(1086,1134987379439861884),(1087,1080944183911415920),(1092,3514721),(1093,981902380337037398),(1095,684627416702812184),(1096,1008886589873487968),(1098,126034501659974905484714052),(1099,4612172453921891459101),(1100,3481957),(1104,810728206269186100),(1106,139104395632813),(1107,12544222866021097578525),(1108,657604719426961424),(1113,3481969),(1114,436896998315434015),(1117,2393586806745581217320865332895769),(1118,63142975006437219698499025649118642236),(1119,126034354072493372836585513),(1120,138548934582325),(1121,68915560935102388437680265),(1122,2353026940507877405003853953908804),(1123,102763306875732796166021140),(1124,4612194980714644938793),(1125,170430141186079),(1126,14020088513050473963580),(1128,12544240880419607183380),(1129,9335183037306198368418),(1134,623994626029900987564490457236),(1136,1396207701625028630),(1138,140743931396120),(1139,123710025072775),(1142,8449559153044570308740),(1143,9445872513899875238061),(1150,77380587539283936820871327),(1155,13577366650332836864017),(1159,175934679785520),(1160,77380587633869427754893516),(1167,981897982155882520),(1171,1878069770868924493),(1175,125907571646599),(1176,9445872513898264363165),(1185,1843401),(1186,711649014467035166),(1189,125907236102277),(1190,689133764974657566),(1199,16980222140),(1201,1540278906820018201),(1203,881448370657337264749968695332),(1204,99135643833552435346219033),(1205,69291202203620496282245491711544016964),(1206,1153060607727452318),(1207,1139548159779242141),(1209,15385147558010427047996),(1211,15385147564608570695757),(1213,37783433336941040001228877),(1215,940942028867007175288410374204),(1217,15975402818378152689700),(1218,562996688168853533),(1220,8052963399303364416785811996065796),(1221,529900603873446858035872211110),(1223,1860038328989302809),(1227,122407650373614628820762655),(1237,98966516506685),(1246,9335065929974743187652),(1247,109961766567999),(1248,126039851594060299825225796),(1249,4280036471257103065108),(1251,128452648465125391567962148),(1252,1535774205734699037),(1253,93393799696301145501483044),(1255,9445872508951468974180),(1256,12618104419007622332435),(1257,8412688192242479177875),(1258,990909030103941189),(1259,981901280825409620),(1260,1139548159779184797),(1262,8412562077158187901096),(1274,56826192026963158104268957),(1280,12544308438262912557124),(1285,1008926177124515936),(1289,6936791021115223023769),(1293,1080983771162443888),(1295,1134993975838171159),(1297,37783433354950489835978772),(1298,6936804533563372576901),(1299,12618104422856248696854),(1300,779213455781740692),(1301,940937193163764747767149928516),(1302,465557787926220243998034546906401687617540),(1303,123155906297881),(1304,3416421),(1305,3023205),(1306,1387155418501259289),(1307,972895731106570438),(1308,3383639),(1309,3579051201351513423901),(1310,1481735960290443286),(1311,3383607),(1312,3416445),(1313,309521886338974382107604516944),(1314,131401304367238),(1315,15973376166),(1316,66498963570875804693971084),(1317,1265559329550417945),(1318,9335065932723052249140),(1319,1540282755446104086),(1320,436895898602479645),(1321,1396180759832076310),(1322,1396163717401845791),(1323,140754468831452),(1324,12544308438262644121620),(1325,972895731106177177),(1326,68916889132195395157598356),(1327,6936791010669057171596),(1328,11474397264393022095380),(1329,72844459150362295791755409),(1330,1540278907021344799),(1331,3121521),(1332,2535603292889062664220725840937040),(1333,93091568025196665124397081),(1334,16980476124),(1335,1062970470419103796),(1336,14496997545),(1337,123314344747336099095494722),(1338,977380080823631924),(1339,119307279958088),(1340,119302649348120),(1341,119307280056392),(1342,119303454654488),(1343,633901773121813999991016104086),(1344,169878707732528),(1345,140754468700348),(1346,25692699239116721896177684),(1347,16175112390),(1348,1843415),(1349,2072792),(1350,123159798841440),(1351,3121461),(1352,9445872502353392214173),(1353,131957302001805),(1354,119989023840511190087385094),(1355,3416405),(1356,292182262238226977200959291400),(1357,124259243991206),(1358,101715093651496),(1359,140754468831420),(1360,633901773121719422749439623192),(1361,2810177),(1362,139103322210492),(1363,833251703238492188),(1364,981897982156251301),(1365,689132662241525788),(1366,977380085454143540),(1367,9445872508951536042172),(1368,13171484234767120597040),(1369,262470492037476332793191841836),(1370,846777897163399315),(1371,828761847171096613),(1372,564567155771016743521914953876),(1373,9445872513898734067869),(1374,633901773527669423098173825172),(1375,2353026940507877404993407586697224),(1376,972890232944377992),(1377,3416373),(1378,1139543210634682525),(1379,2793781),(1380,287229897544375177088097091604),(1381,287227781813447336650000859156),(1382,35666780058375668963262486),(1383,119307279974472),(1384,423386199433322521),(1385,2353017036080758018233946767392788),(1386,1540282755446382662),(1387,3514709),(1388,25692699239112873404039188),(1389,2072760),(1390,17181352105),(1391,14496899225),(1392,101166412488840),(1393,1153060609606516829),(1394,93091568209844249846513669),(1395,1153045214162190495),(1396,257517825333530544712202788872),(1397,828759099801927815),(1398,9335178533710127866013),(1399,17181712585),(1400,17181712599),(1401,7822108621017824526366),(1402,309521886338974361763887595540),(1403,9445818463005617758384),(1404,37783433305389451108974621),(1405,126035128867289459990429732),(1406,1017935026519163058),(1407,5213203259137621209263462988292265),(1408,107598124629397786098835497),(1409,484604630923196640075688373274931949772868),(1410,6896583820305423996690734640431124),(1411,15100977305),(1412,7969898747490334834833),(1413,1135011022027194523),(1414,170430141087775),(1415,7969898764533234868357),(1416,262468981064678267941168398340),(1417,14056941452306693111876),(1418,118761685926095),(1419,954864831465685016),(1420,141297445634072),(1421,309517654545131344502293340220),(1422,2810165),(1423,85772108308504),(1424,3514711),(1425,2531625),(1426,7969930299079092543621),(1427,7969822195093232361605),(1428,9334881255993888800792),(1429,972878684850667653),(1430,1031448573777617060),(1431,1017933926403367090),(1432,1153045214564941977),(1433,132506252026009),(1434,1974371),(1435,137454927200319),(1436,63145550647122476797166260155119796292),(1437,1139536614974398628),(1438,10920981453922841731110),(1439,118759336771736),(1440,1387172460931489812),(1441,3449161),(1442,86871619936280),(1443,1396180759832076326),(1444,140754468847838),(1445,2353017036080536666313911580565512),(1446,1139514621251829917),(1447,9334881263145278742681),(1448,9298240002969432588484),(1449,1396256636872384534),(1450,1139514621721690274),(1451,16980386005),(1452,102762421323924269040902169),(1453,107598678076773038304157764),(1454,99136086640987943144554504),(1455,1860051520645808150),(1456,2150183033198643116711202311913476),(1457,76171182104325592368906373),(1458,95668787273862),(1459,109413085282471),(1460,1932097572764876880),(1461,8449626715836416032917),(1462,15200626083974951534672),(1463,15167184935),(1464,7969930299079092478085),(1465,1153054011731607725),(1466,9445732860525622345887),(1467,1153045214430691535),(1468,17181630677),(1469,77380550699847784177729740),(1470,101716705206406),(1471,138000387637410),(1472,15167725703),(1473,2535603292889062655211326757535792),(1474,257522056684620194401478844436),(1475,140753462124734),(1476,14020088513050675388461),(1477,3514697),(1478,2695465),(1479,12544240884268099321929),(1480,810733700538114069),(1481,3121493),(1482,9445687812429686956105),(1483,563000536660877337),(1484,563003285439946777),(1485,4612100396326377136148),(1486,9445741889717794308248),(1487,71637304344289428509073540),(1488,77380587633858429014261917),(1489,77380550699847784177467564),(1490,99135643779503741924089881),(1491,940937195820136431177092005973),(1492,626443602601714497060211982357),(1493,8855464086055177527368),(1494,99136086640974748669255697),(1495,8412616116498780954676),(1496,828755249295843365),(1497,1022418282630906004),(1498,9445800442560801079501),(1499,124826203092717423957786683),(1500,99136086609449551411879944),(1501,1387155418031357977),(1502,3547445),(1503,99136086609449551411879953),(1504,1062975420973654229),(1505,125909248548901),(1506,999886538451083406),(1507,102767402561834363275354194),(1508,1080989261941514281),(1509,851279847053607069),(1510,99136086627470547662479430),(1511,17247993968),(1512,75868507742891839291818125),(1513,75566055071195379098968221),(1514,990912328638914717),(1515,1031448573240516772),(1516,972891882211311751),(1518,68915560935102388437680260),(1519,2353026940507877404997256078737476),(1520,7379400237759766667285),(1521,2924841),(1522,8191327264454925795460),(1523,247610980104290664207699984388),(1524,2695449),(1525,8117414155483744444549),(1526,348491185430750557792516658872325512429653),(1527,1139536614974136484),(1528,131951059410985),(1529,2793753),(1530,10367592633716290650132),(1531,102762974748764479068676164),(1532,3481897),(1533,2433305),(1534,3210102802481169088534),(1535,8458230325794783761826883509592132),(1536,140754468847806),(1537,1153038616421261446),(1538,10367592616121956859924),(1539,72541415930626955229036656),(1540,140754468847711),(1541,122060220833942),(1542,14295834808),(1543,1080961229026295973),(1544,1031448573777313925),(1545,12618104419006816870422),(1546,14020088513050675347509),(1547,89464237222577360865640456),(1548,126035018231857714398117941),(1549,110512261243028),(1550,71939277553794800009076881),(1551,9298239956233342033961),(1552,14429913241),(1553,792725353370058887),(1554,114852565098911132782731356),(1555,6051198665896525602885),(1556,7674534665130284777605),(1557,138548935098465),(1558,14295572633),(1559,9445872500154972700696),(1560,14295695513),(1561,138549069316193),(1562,13490389145),(1563,2548009),(1564,130857253396681),(1565,13490266265),(1566,1139543212849496240),(1567,16980492510),(1568,8117553784115361456276),(1569,292183169190877664491053121558),(1570,15973785798),(1571,7969952822021810364549),(1572,6494042135699504857224),(1573,7674552683927042113669),(1574,1261083213888143380),(1575,1135017067729715261),(1576,140754468716734),(1577,1787965337627713540),(1578,9298185943824139460677),(1579,125355601207437),(1580,2535581007852476998544656895000622),(1581,14430052536),(1582,9334975842585274433676),(1583,123314603042287727034376258),(1584,633901773564598940041336864925),(1585,1657386792460812336),(1586,1085491220154384529),(1587,968373436358566035),(1588,1396180761509871635),(1589,1396180759831846931),(1590,1153060607593251003),(1591,972895731106496671),(1592,140754267390159),(1593,1535760461839237140),(1594,972895731106570441),(1595,1153060607526084765),(1596,8117540287063797440645),(1597,3791270980257251462960290220463081835398078470),(1598,11437512777946494058503),(1599,7674750854955835465861),(1600,6383334645262242160775),(1601,7674768869353539567749),(1602,999917878962176201),(1603,17181712597),(1604,1711506404651393084),(1605,1032479775865302696979031826468),(1606,564567156693471051244407005341),(1607,1711436585663029340),(1608,1711436585662906427),(1609,8707894651362471149736),(1610,881448370804924729784841445381),(1611,139104396099806),(1612,13134604256868827963428),(1613,257522057164172478927826354196),(1614,1261055726097432584),(1615,140753663295664),(1616,77380587498732848476881044),(1617,905324691513966727),(1618,8818561598410118725766),(1619,9335137994716076212392),(1620,99135754491495030974652441),(1621,1026940575633997924),(1622,99135754568059523376398344),(1623,108312969494662),(1624,9335079445721964462180),(1625,89464348029139843910148101),(1626,16174858406),(1627,484604630923275869447128457227154668429380),(1628,13134604256868827963460),(1629,10604380257),(1630,98966650126361),(1631,139104395952316),(1632,65894390187793823386845316),(1633,68916741670855888258367620),(1634,1396180761509675027),(1635,1017931176953036934),(1636,12101951378659562012680),(1637,201218077605927),(1638,122057536118943),(1639,16175054945),(1640,1837515932202229766),(1641,89767022219441209998868516),(1642,120960709206164),(1643,990910679572709523),(1644,16980476092),(1645,16980361406),(1646,633901770907637216356168278040),(1647,1126021966526472382),(1648,8855446076609772716231),(1649,103366442524835),(1650,1765458338164301830),(1651,999917328065151126),(1652,972895731106103431),(1653,9298240002969432326308),(1654,1032479775865302696979031826500),(1655,126034796825896133218549828),(1656,564557484106178380711255556244),(1657,8892267488467496321164),(1658,102266997989525),(1659,141302211068070),(1660,7969930301278451204229),(1661,972890232943943813),(1662,124258102870150),(1663,14020088509751603462235),(1664,10604445793),(1665,7969930299079226695815),(1666,68916741666347340694356100),(1667,116011765661830),(1668,1589821251701473300),(1669,594278926672802243065335120008),(1670,972891882211819653),(1671,68916741666351189388239046),(1672,7969952822025031950483),(1673,15089819494550180372486),(1674,594274089530506590218685087880),(1675,77380144857950866581479569),(1676,126035128903314407644758076),(1677,1153058959734988959),(1678,64382089111547529435299997),(1679,16174030943),(1680,68916557090809215412502669),(1681,999913480378695822),(1682,1974488),(1683,17181614281),(1684,1126024166489415858),(1685,37783101282034714451451940),(1686,107599010100150317097787465),(1687,13577312605488242360361),(1688,1067478469435760772),(1689,16980025513),(1690,7969822201690033627269),(1691,1860038328989499417),(1692,120411020517574),(1693,59156568563266547544185103954687098884),(1694,1949922),(1695,7969961814929628668051),(1696,13288988838),(1697,139103321890969),(1698,17181515929),(1699,75566202636138020875944082),(1700,26297162171436536256708615),(1701,9445872513900143747292),(1702,8892159402078049992839),(1703,940942028867029693286547226677),(1704,15101001881),(1705,963885232645791878),(1706,12618126954048994861078),(1707,9297875169613139968124),(1708,1157556511042060466),(1709,16979927193),(1710,63778253305456582278062212),(1711,7969822189595405721735),(1712,972878684850651271),(1713,137453853073567),(1714,63145550647122476797166260155119534116),(1715,15973761121),(1716,15167512615),(1717,2056430),(1718,16980517048),(1719,15839568036),(1720,1974456),(1721,6789108968389319204997),(1722,15839568068),(1723,16980361423),(1724,50781046352487109069176966),(1725,15973785697),(1726,7969952817077363474565),(1727,118211460276420),(1728,55617266207346879662104724),(1729,16980238495),(1730,12544240884268099248148),(1731,633901773896307029602958802968),(1732,56828574069463901416803014457846063186),(1733,1080973868241920017),(1734,139103321890973),(1735,137454323122354),(1736,17181819070),(1737,77380587633858430155210914),(1738,8855432568010047725680),(1739,563012082606710825),(1740,990910679573217413),(1741,7969709596305850957959),(1742,26296571781038489540403204),(1743,544758000333941088814342766726),(1744,140754468593854),(1745,1013431426018943123),(1746,8265145769249180598430),(1747,76472860120867245636517928),(1748,126035128903311656718057517),(1749,15369535652),(1750,8117540287063193264261),(1751,9335178530961348853917),(1752,77380587593292496122347544),(1753,130857052004553),(1754,15168299209),(1755,8449455562006065258644),(1756,140754267545822),(1757,118211795476633),(1758,1153052361591742654),(1759,1387155418031472669),(1760,129757741818061),(1761,124258707095718),(1762,972861642083852297),(1763,9445818456959444689053),(1764,8449581680390569533588),(1765,972895730502500488),(1766,1139524517997527214),(1767,1544799547535278102),(1768,140754468331679),(1769,1032535084037082625523725967380),(1770,139103321841823),(1771,140751985352857),(1772,132505044304038),(1774,17181352089),(1775,8117490733720444027025),(1776,140751784026265),(1777,972895731106570390),(1778,13577312605488242302993),(1779,846776247694598292),(1780,999919528296767689),(1781,16980386008),(1782,1843384),(1783,23576710133423741717233668),(1784,8744729581171271827592),(1785,4649871451297158302795414900530197428368326706),(1786,16980385993),(1787,990910679572709459),(1788,1022438075987951764),(1789,1139536614974202029),(1790,9335137994716143583432),(1791,119311306506264),(1792,119302783664152),(1793,14429888665),(1794,1080983215097413656),(1795,19948973304261589440970756),(1797,37222785662573683495227334532046520345),(1798,14429790361),(1799,2150158272886700134584118252052486),(1801,111225344864159682557190192),(1802,17614096576439607659686152916426702852),(1803,9335047910074916995096),(1804,1819512527802212393),(1806,93091568209844249846685716),(1807,1067474069576982676),(1809,2150173130585465956269840052797468),(1810,2028486098790218399601680219283477),(1811,124259243729031),(1812,119687567288493311217205314),(1813,2150158272886700121074969509773318),(1814,990909029500002437),(1815,1396163717401845785),(1816,963883583378350217),(1817,89464348029142593159110664),(1818,10330559516384411435016),(1819,8302034731253158084660),(1820,123157382332441),(1821,1661881595122647120),(1822,31435797822528365793714184),(1823,103374595089849080822702087),(1825,12618104422856248672275),(1826,8191250689517163823239),(1827,999908531435200647),(1828,8191210144476133769351),(1829,999903582089371783),(1830,95668787273879),(1831,815249400095998013),(1832,534850247008262335703962157190),(1834,55616823417928518548480145),(1835,14020088509751603454037),(1836,89464347903039054343864345),(1837,1652879341253935148),(1839,19275996696640531701769053591679967257),(1840,911158025127214137755302420549),(1841,2535603292888878156238794730913865),(1842,11363649245956354228265),(1843,102762974766778877578125332),(1844,1396220893684211737),(1845,102763306875734995457712201),(1846,881448370657337264749968433157),(1847,99135754491495030840434713),(1848,2150098843603384418182525842767876),(1849,1441214007326769193),(1850,14020088509751603486811),(1851,14020088509751603191861),(1852,1441220607819104301),(1854,32038674249289998237229062),(1857,1540401503171960863),(1858,1540401503373287455),(1859,14647106643978392584196),(1860,1783483730783223852),(1861,13577312602189103489072),(1862,15089828501747421822980),(1863,1085491220019667089),(1864,8301958174457539494028),(1866,14020088513050675290157),(1867,555397317357814419137704059915254924689474),(1868,6937316980619277223369842771656711),(1869,14020088509751603200059),(1870,111230030337156604477898832),(1871,1010191111911895880212456988738),(1872,5608368697541545656344),(1873,1711436585663037499),(1875,10920940892388331790341),(1876,15237542093418975084594),(1879,7464659628803211030386869069488136),(1880,15100879001),(1881,119688268305299409180672066),(1882,9335079443514820132892),(1883,9335047906772287815708),(1884,1441184869328936983),(1885,2150158273491421285300415744196626),(1887,16175087782),(1888,16175112358),(1889,99135754523020228232028167),(1891,139103322226863),(1893,76473302878739515617616004),(1894,10939662436),(1896,65894058146388948185825332),(1897,13577312604388730732585),(1899,1135026966690889852),(1900,140753462124766),(1902,15385039471619370270793),(1903,12101532538946816909380),(1904,981897982156111924),(1905,1085493419445690537),(1908,981897982156013608),(1910,860289794953199775),(1911,14020088509751603462197),(1912,940927521757207821935511511076),(1913,3911160158018880258092),(1914,1819512527668027438),(1915,8264952076524132671509),(1918,101167217795220),(1919,9445872513899338105005),(1920,8855247886883912065045),(1921,810733705034899477),(1922,8412526029114077519893),(1923,1396214850732613663),(1924,9445732859425439604886),(1925,12618104419007622356999),(1926,76472823227379098217324640),(1927,881451091183207301929778053156),(1928,125907236200617),(1930,981897982155915292),(1931,77380587633858429484122274),(1932,8744680039376146169992),(1933,6678405983748827086872),(1934,125359359230052),(1935,1008928925768999008),(1936,11363716822490753155117),(1938,13504412842718512398389),(1939,1324092927747874822),(1940,93702598237121689726115846),(1941,6789163014883583885447),(1942,15089819494548301324294),(1943,255945842735248666623579869746929282961425137842438164),(1944,4056937533747773737196252050784328),(1951,8264843990133075779605),(1953,5829873772402676318229),(1955,905324691513876630),(1956,1139536614974136489),(1957,132506319184038),(1958,287227781813447321254958891016),(1959,6420241645857810899091),(1961,9445818456959310561425),(1962,9335137992517053251729),(1963,9335133490567028899999),(1964,423330872915607263595841219272227271393300),(1965,9335119980315284979874),(1966,1851567),(1967,828761848983879828),(1968,6789217060828495454356),(1970,125353990062177),(1972,69219342056131922356371588),(1973,1126021966526398639),(1977,118759336312884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc7ac80290f35 0x404387861b0a32 0x2662014c7110602 0x37ba3cdc90b0aba) (w 0x9045664bdb879a 0x30dc19d4ddb8286 0x18d476586389c13 0xf7411986389c23)) (q (w 0x388602f86489c37 0x2b82720cd131079 0x1a943234ae18142 0x252e1ee894a9ca7) (w 0x215272ec8830c05 0x39ee00e80130032 0x26d273fcc19136d 0x22ee0018a111176))) (q (q (w 0x32da740c6531709 0x2a5c5188b8f0b02 0x376265bc3c50e16 0x198c7294dd987f6) (w 0xd2c38b4e53851a 0x1d42752cd451d27 0x116c1464eab8b4e 0x1cb46b3869b0d32)) (q (w 0x1a0434186f70e56 0x3af63028aa49d5b 0x31ca762c7291b72 0x160475b84fd06de) (w 0x3ade341828c98e7 0xa32764c15f0695 0xed46e88683073a 0x4fc4a78ecb99b2)))) (q (q (q (w 0x3b2453e87110602 0x25c44d687170e2a 0x10b436a4ec99d4a 0x1a0c14e86d0885b) (w 0x29ec09f894e8d07 0xd2c1cf87110602 0xed43418353051a 0x3b244d689710d2e)) (q (w 0x1dfc75287170e2a 0x36ce34c8db294f7 0x1b5a764c34b15b5 0x324c31b84310536) (w 0x1c54003861b1aea 0x8d2003c61b1aea 0x1c6534ecf801a 0x324c14d8636800f))) (q (q (w 0x1e33d80068537 0x219e387821510cd 0x255c68d8b4d1d95 0x1ca452888b51276) (w 0x1dfc26d8e811302 0x219e32988669a37 0x260476588b512ad 0x2b8c4334ed58efe)) (q (w 0x2a7c3bf86691d5a 0x3ab63bf84db1daa 0x146a76ac39d1dd9 0xf14318889d177a) (w 0x18c63878653042a 0x22d45a6844312ad 0xc6276dc9811276 0x29cc5de81210de2))))) (q (q (q (q (w 0x3b0c63d879710d2 0x22fc32c88410942 0x194c10a83c50c62 0x41c387800309b6) (w 0xd9476d812181ee 0x18c67568d1b020a 0x136c32981211709 0x160459a88c48243)) (q (w 0x1ca466c87510cd2 0x26d4385877f09b6 0x2f7a59ac40d175e 0x32d424f866907de) (w 0xb141658c3d0da2 0x185c3418353051a 0x1dfc1018697076a 0x1c2c3298b350d07))) (q (q (w 0x18c44b289b5175e 0x219a318ca7b081a 0x33643a886690b02 0x136c3bf88678e52) (w 0x2e161a08e92966b 0x25f43414bdf8efe 0x2cd45ef83c50e1e 0x29ee53d86530c62)) (q (w 0x29ec503877f139d 0x156c1a549cf8c62 0x2cd63cc871514f7 0x1dfc31889cf1366) (w 0x1e3bf84f3000e 0x2584318c77f1d95 0x2d324e7c8b5128e 0x24ac4b089cf0886)))) (q (q (q (w 0x22d44a384db14a2 0x273c59a899e939f 0x1e00389930efe 0x32ac4e7c6510511) (w 0x2cd661f86a31436 0x2cd45efc66919b1 0x136c29085c7166b 0x2f6a63dc85f1472)) (q (w 0xc1450d862f08fa 0xa2456486510de2 0x13f44328899042a 0x246a182c3b10e1e) (w 0x27945038d4503ea 0x3364334830517b7 0x2cd42e3886100a2 0x1c3c26d84fd18f6))) (q (q (w 0x247c6a28854860b 0x2cd6009801d0032 0x34046a281e7129d 0x346e53e8a8c98f7) (w 0x1a8c61f85f518f6 0x35144904c7b8e6a 0x31ec59a4e9393d2 0x8545ed4ead8202)) (q (w 0x21a41b28bbd062e 0x136c75684fd060a 0xab40d643058e1e 0x169c2dd830497b7) (w 0x2d02756c0070b02 0x1cac1824b4186ca 0x2ef45a0875112be 0x1c3c26d84fd10d2)))))) (q (q (q (q (q (w 0x78c6e8895a860b 0x3a4e4c68e93169a 0x3a4c32886011da5 0x2a0c394874d0cd2) (w 0x78c6e889548c03 0x18044be8d1b169a 0x2a0c5a0880d1166 0x255a300c70f0e6a)) (q (w 0x1d440f18b4d1ba2 0x26046a287291236 0x1c182860113ca 0x7140d743059d5a) (w 0x18066008c3f0bee 0x6c104820b1a8d 0x11e430086a5169a 0x1d443a6891108a2))) (q (q (w 0x14642798c7b0e52 0x3ab4182810101de 0xa22182c711000e 0x24fc3288cd90cd2) (w 0x85418b836506de 0x24ea144c869177a 0xa2478e4a8383de 0x7d46a289028513)) (q (w 0x346a63dc8a71266 0xa2439a8c7b059a 0xa26182800709b6 0x31ee7818d451265) (w 0xa261828289020a 0x26fc4a78a3f14a9 0x21e45a08dd5100e 0x16cc5778971154a)))) (q (q (q (w 0x2cd2182c2890e1e 0x183c30a84c90bba 0x29f44a788f116ee 0x31cc0f481dd03da) (w 0x2bbc4f28933042a 0x136c18285f90e1e 0x2ed448843058512 0x1c2d987290e9a)) (q (w 0x17e4182810114fa 0xc140828c7b0512 0xa2475289988513 0x32c16382fa8513) (w 0x30dc5a3430581a6 0x26fe1cb823f167a 0x2ed63f6886d1d31 0x31ce0998b0911d1))) (q (q (w 0xd2a144c7730511 0x31ee56d87150aba 0x1cb47ad4d1b93d2 0x3a4e0af8ec89a8f) (w 0x2b2409e82131bdd 0xc0456a88611bb6 0x220c30184a50e22 0x13f442f8a971472)) (q (w 0x253a564c70f09b6 0x1c44180813f1ba2 0x163c3a88933169a 0x25c43948ac90b02) (w 0x2b2668d800318f6 0x1a244998b4d19b1 0x336c1cf8b7514a2 0x173463d8971129e))))) (q (q (q (q (w 0x2b2626d8ac90b8e 0x1c5648e9311c9 0x1d32564c7730512 0x39ea68dc6870b76) (w 0x1202749c5ed0bea 0x336c53f83930266 0x24cc4a78d1b1d26 0xc0409f8c7b12e2)) (q (w 0x3a4e39481050e22 0x253c5a68eff16e9 0xb4463d89711266 0x171c2e68c3f19b6) (w 0x239408287291d26 0x1dcc56481010512 0x1e6c3c8899e8513 0x26643b9871515de))) (q (q (w 0xfbc67e42898512 0x1c54556834a8f23 0xa263b9828915b6 0x346c53f85ed1435) (w 0x22d4528895b127e 0x35ec56d816d0d46 0x1ca44c684db0e2a 0x13cc50a8b95116b)) (q (w 0x2962556c4db1d02 0x2ef454b8b4115c6 0x2b2638788b9115e 0x2d042c08b69101d) (w 0x1afc3348cd90e9a 0x195438787291592 0x3292564c4ab05ce 0x2b245564ae3801a)))) (q (q (q (w 0x219c1b28120955b 0x3c0426d88b5142a 0x180c63187a48243 0x220c4578ec30942) (w 0x219c1b288bf1082 0x195400184db078a 0x2d3245ac2e70956 0x2af655e8ac99ba2)) (q (w 0x180c0f3858112ae 0x243c6004b419302 0x243e334869319b2 0x20b445986bf0d7a) (w 0x24ec5a0888d110e 0x195408280ef116a 0x306245ac2e70956 0x3894539865f0e22))) (q (q (w 0x3b0c250841b1a26 0x2d0c444860309ee 0x34bc45788b1116e 0x22d430e8d7b0d26) (w 0x12ac32a800309b6 0x160471d86be916b 0x1ca466c87510cd2 0x2ab445a81209683)) (q (w 0x33643448a148243 0x2dd449f838710ce 0x256c66d839f14a2 0x17342e384db131a) (w 0x2a5c2fe8a58870f 0x30fc3498d2f115e 0x12ac32a85c70e1e 0x1a245ba48b5870e))))))) (q (q (q (q (q (q (w 0x38ac4c38a1112b2 0x13e466c825f00da 0x17f41b28315171e 0x20b43fa8a970756) (w 0xe4c69788b9115e 0x30fc66d86930d4a 0x136c45a80f70006 0x17242e585c70e1e)) (q (w 0xb9c25586550b9a 0x1d42090c121070e 0x16044a383879592 0x1ca44b0860303ce) (w 0x193c1e280808d13 0x220c54b84ab09b6 0x3aaa040c8851686 0x1a8c3528ee9169a))) (q (q (w 0x2044d08d7b1a36 0x26544b089a30d12 0x12ac0f7892b0e52 0x169c3518ee88103) (w 0xb445a68d9312be 0x2042e38c3f19b6 0x269439481ef1256 0x37b2040c12112c2)) (q (w 0x2e1450641218696 0x270c4ab46898102 0x21e44b78dd506ca 0x364a442c9810e52) (w 0x2b5c52c85811baa 0x36fc4ab880f10e2 0x24ec1b783011386 0x1c3c5038981110a)))) (q (q (q (w 0x221626d8e810e52 0x446c783e711d9 0x3aac50548b58412 0x346c45a8879169a) (w 0x34f435286a30e52 0x103c35c48b58c36 0x22cc6ba85210cd2 0x201c40683bf1472)) (q (w 0x1c441808dbf150a 0x29ec26d893906de 0x1c5c69e8693116a 0x13cc44287150c36) (w 0x22161738655081a 0x30044aa839314a9 0x22fc3528dd1102a 0xf144338365169a))) (q (q (w 0x265626d8a0712fa 0x11b45d4855b0c29 0x26542d9874d1222 0x289a4cac1010e52) (w 0x1fb4436825f1b8a 0x219c1b28711117e 0x24e42ad8215078a 0x136c4ca8f031276)) (q (w 0x24e2433c10501de 0x22d445fcf030ab6 0x221408288670e2a 0x1954040840d09e6) (w 0x364a433c68905ce 0x221650389811962 0x364c2cf85af1e29 0x4144ca89391252))))) (q (q (q (q (w 0x1ca426d88851d02 0xc044e48a58932b 0x25f449c8d930b02 0x336c3948a7b0e1e) (w 0x22d438a8c3f0d4a 0x272638b84f3081a 0x22d44e48105117d 0x1a8c35289950e2a)) (q (w 0x219c2e38c3f19b6 0x103427986890caa 0x351c3aa46898102 0x251a433cb4d0ea2) (w 0x25bc6ea83651386 0x22fe394896110f2 0x267c45f81e91255 0xd0448548bf8e1e))) (q (q (w 0x1a24040899f117e 0x4040ed890a917f 0x204344899f117e 0x1a261f38e108103) (w 0x22fe28c84f31739 0x2022b4c5690301 0x243c76940818ee6 0x219441688b31a5e)) (q (w 0x243e3b982e710d2 0x25be30e870b1609 0x2d344cac1ef1259 0x27263b989651682) (w 0x27242e38a7f1329 0x206c51c8e851292 0x34bc0b688b9115a 0x157c34986a50e2e)))) (q (q (q (w 0x259428c87151af6 0x5b62fc877305ce 0x243c0b6896f1369 0x12ac32a840d09e6) (w 0x30fc2488a4c9393 0x1dcc2f38f5715ce 0x17443364a4d8ab6 0xc1c11f85cf05fa)) (q (w 0x232c5868a270de2 0x1c4452689490282 0x206c51c8357121a 0x18744b7886910be) (w 0x26a44db840d09b6 0xbf64d989b90caa 0x24b42ad81e91219 0xbf44da88b50e2a))) (q (q (w 0x103427989c91366 0x2043b989931372 0x180217ec0070512 0x114423c8b4d0d4a) (w 0x1d44488892d089a 0x2e3c2c0858f14de 0x13cc487816d136a 0x259420687350a32)) (q (w 0x17e43b987290caa 0x5b626d89b90956 0x3c0c43c8dd51979 0x25aa1abc965121a) (w 0x289c240886d0de2 0x180638883c509b6 0x26cc3b9834106ad 0x264c17e80ef02da)))))) (q (q (q (q (q (w 0x1e14480070102 0x219a040cb8d16b9 0x83c18c416d8b66 0xbf608d8bea8513) (w 0x13c21abc7f50c85 0x3b4a075c0eb0af6 0x50c6a4457b9166 0x159639c85648cdb)) (q (w 0x331236ec64f0db9 0x1c4463447398e22 0x25ae1a48f46916b 0x4224b7c3b31621) (w 0x1c3457241098006 0x29361d78be69393 0x35a294c70f0a51 0xec46f740d78006))) (q (q (w 0x29ee3858e6c94ab 0x39aa06cc30901b1 0x1c347904a7f8e16 0x2ab63828f0e950b) (w 0x30524facbcb13e9 0x1c247774ac98e12 0x2c163828c2495cb 0x3602588c7111e15)) (q (w 0x19545d64b419dfa 0x2e163838d1896d3 0x2d2a5c6c7091b51 0x165c3c44b4b8e16) (w 0xebe1d78b608f13 0x3aea419c3b11065 0x196462c4b618762 0x2b4e3858ad2972b)))) (q (q (q (w 0x3ca25d4c7111c7d 0x1c2c4624005800a 0x2b363888acc918b 0x36c2240c7110901) (w 0x1c446ed47758eea 0x2f9e0b48d88975b 0x28b2000c7110001 0x35343464a2d8006)) (q (w 0x144423883e90866 0x8e4671830b051a 0x18cc6cf800d054e 0x1bec3a987010a2a) (w 0x4ac19985b9065a 0x2a443334633870a 0x36627180d88ccf 0x4fa002c7110009))) (q (q (w 0x1ddc617413f8e22 0x69604181a48d1b 0x28b23a9c7731541 0x15c5be4a2d8e22) (w 0x12dc1fd841d1bb2 0x157c10586310bee 0x1ca469282031b72 0x283202bc95f0ee6)) (q (w 0x15b402b441d83ea 0x1dcc3948db90ea2 0xb142168cb480af 0x82c02b8b550596) (w 0x1a5c10183b50abe 0x15e1a387731a4a 0x1a8c48285f51691 0x1dcc0fa8b3503ce))))) (q (q (q (q (w 0x1a8c6048860885b 0x282c388813b0e16 0x16042168a071232 0xe1463b8abb12be) (w 0x10b61a387730e52 0x2462318c1f5163d 0x18c4430c93903d2 0x2d546e889049523)) (q (w 0x7d4481890903be 0xd1c2168a9083bf 0x336415380b6885b 0x1c5a550c385169e) (w 0x364a216c773085a 0x244a59acc511d8e 0x276449981e9160e 0x1ca43b9842d15de))) (q (q (w 0xc2c6948a1a885b 0x2d54146895f0ea2 0x80c3b987291d9a 0x30061dc8cfc97d7) (w 0x6400e801308b6 0x302630d8c771a36 0x363c104835b0519 0x16fc2b6856f18a2)) (q (w 0x1dcc394895f0ea2 0x16fe30d8d3d0d4a 0x16fc0ef897d16a9 0xd1c3b98dfb09e6) (w 0x186c69e86a515b6 0x257c2cf8e7a83bf 0x2bbc4b88b55154a 0x1a8c3528c0903be)))) (q (q (q (w 0x186c39487731a7a 0x1ec64e41df885a 0x13cc4ec8b9c885b 0x7a449f45bf881a) (w 0x4ec54c85c71b72 0x3026388872900f6 0x1c2c69286831d89 0x246c49083c50ca6)) (q (w 0x16fc45f8c091212 0x1dcc394840d0a32 0x5be0b78bec8b7f 0x23fc6e88b55012a) (w 0x211474284ad12b6 0x217c432881b1472 0xf1438584ff10d2 0x2a8450a898d141a))) (q (q (w 0x35b438c8d511792 0x103426d85bf068e 0x3b743e240958ee6 0x136c0fa842d140e) (w 0x3614255890e8b7f 0x16042df891b1d42 0x1cd40cc89d91576 0x19543b987290626)) (q (w 0x1b6473345bf812a 0x3b1c3518393110a 0x2a5c51f8c3f18a2 0x2a643e287c30b8e) (w 0x136c03d813b085a 0x1c442fc87730e52 0xe640a086008d07 0x246c2e385e7120a)))))))) (q (q (q (q (q (q (q (w 0x16fc54886830d1a 0x25432a87730e52 0x18061e288d08b7f 0x136c255890f1506) (w 0x5bc58146838caa 0x354438c8773081a 0x1c2c1e283471542 0x25542e38e8282df)) (q (w 0xdf45aa8dd112da 0x22645b488f702de 0x219440d8a39108a 0xf14300886910be) (w 0x2a843418a0712fa 0x19542df83471aa2 0x1dcc26d80950d56 0x258c4358642812b))) (q (q (w 0x1f0c3e38a3917f2 0x2d5475e416f885a 0xb9c0b789090d1a 0x1a8c352855f17d6) (w 0x2b6c6fd8d3d068e 0x25430e861b0e2a 0x136c28c84f30ee6 0x242a04ac1df081a)) (q (w 0xd1c1c985c71a6e 0x1ca46b883b51b72 0x27644cf416f8ee6 0x16fe0f481f51256) (w 0xb0c59481ef1255 0x193c2df890b068e 0x180442f816f134a 0x1dcc39484db078a)))) (q (q (q (w 0x2a944af8da682df 0x1a8c352855f16aa 0x1c5456d8d3d068e 0x1dcc0b789a10c36) (w 0x77c206809512c2 0x256003851909e6 0x35b20b7c5630b39 0x257c78641df868e)) (q (w 0x33343518b4d1b26 0x171c4aa8c3f18a2 0x2b440f187291272 0x7d44d9897d03d2) (w 0x361a161c773012a 0x29443948773027e 0x243448489190602 0x2541a484db0586))) (q (q (w 0xb0e6ea8878827f 0x7a40f18933129e 0x23940e0855912e2 0x2b6c09f85f90f02) (w 0x1d543968eb6827f 0x4fa2cecb4d0ea2 0x2a2a09fc0951a66 0x13cc2fc85bf8abe)) (q (w 0x281a341c15f0a32 0xc4d98a090112 0x105c65c807c8113 0x219451c889912c6) (w 0x1c2c3008f4d10be 0x21ae09d84db078a 0x7a41b28eb51549 0x22638880891176))))) (q (q (q (q (w 0x4ec4d98a090051 0xa2442c6830006 0x21ac001813b081a 0x21e40f4892c8053) (w 0xa44b2861b1eba 0x21ac3418089110a 0xb0c49e4029881a 0x261c0f181e912b2)) (q (w 0x21ac04488850052 0x1f2014c40d0d06 0x17e466e40898c9e 0x24343b987150abe) (w 0x1034161c51909e6 0x25409f80291ab6 0x1d32014c0951a66 0x22c21d409588de))) (q (q (w 0x17d43518c1c8117 0x1a0e72d8694827f 0x6240e9469587e2 0x2cf40a28ef48e9b) (w 0x15c6b64145937e 0x2512435c4f30a32 0x4c00e801916ea 0x2d2434e869f08b6)) (q (w 0x17d422d469f8ee6 0x6e4221869f13ea 0x2b143b98c77114a 0x242407d89288887) (w 0x4c00c8c008d3f 0x1bfc1868b9d1b6a 0x2dc14082a70662 0xe1463b8a9f12be)))) (q (q (q (w 0x1dcc07784f30a32 0x23f2435c63110d6 0x247c0f389050bea 0x31dc68d81f51212) (w 0x21ac31887730e52 0x2772435c0070052 0xa9c199487986fa 0x3bf45aa828d153e)) (q (w 0x1c6ee886a910b 0x15c196486b8ee6 0x206040825e80af 0x22ee2fa839f1ed5) (w 0x15a45fc08f02e5 0x30fc2e3848105fe 0x282c3d5869d0726 0xe1463b8ac50886))) (q (q (w 0x146448c8f3f0276 0x77c3b980ef09e6 0xa0c6e68da080af 0x257c05b8a0b04fe) (w 0x1dcc79f838518ee 0x37440ee895483bf 0x21e455088851272 0x3bc02b81df068e)) (q (w 0x1c43587730052 0x186c3518d3c80af 0x31dc68d8a0b03bf 0x37743b987291e7e) (w 0x1dcc014800700ae 0x2974650405790d6 0x244a221c5b3070a 0x1ee4462448197c2)))))) (q (q (q (q (q (w 0x32dc2c08669102a 0x1d3e1e287510e9e 0x1eae48580fb1255 0x37541c98b550e9d) (w 0x1d3e394878110e2 0x194c3a781e31e85 0x136c07d813b1276 0x1ca44ec869f01de)) (q (w 0x7747a1474f8e22 0x1d3c750868d0bce 0x276418985f90e6a 0x1eac6fa84810e52) (w 0x120639489d91a86 0x167c381801d09e1 0xa34552895f0616 0x34f46fd86a516aa))) (q (q (w 0x1a7c394861b03be 0x1ca44ec84f30a32 0xa40038b070902 0x2f446d7400780ae) (w 0xe142d986a1036e 0x205a02bc4430f06 0x7d43ba44439166 0x12060148ef71e06)) (q (w 0x2af470b8531027d 0x7dc0fa890911be 0x3bdc78180ef09e6 0x1dcc38a80290902) (w 0x244c08089ac8903 0x3c02240c0290902 0x9c298c64f0712 0x1a360038029136e)))) (q (q (q (w 0x40448e853100f9 0x1204206855f0d1a 0xa427985191e0a 0x169c00e4481800e) (w 0x77c6e888a110ce 0x346c4b2894b125e 0x4040038f030e52 0x3c0c3a987730052)) (q (w 0x146424085bf0052 0x340477b448189e6 0x37d4240c0290902 0x30f43038e368a63) (w 0x3c042ce82ef0d36 0x1cd4782868d0c9e 0x9c4b28f030b66 0x12043c08007136e))) (q (q (w 0xa40808531135a 0x239c00e8ed08a63 0x25b434385e30bb6 0x1e0439a8a6f1baa) (w 0x2594298816d050e 0x12042d987810202 0xb0a014c0291e06 0xa424080071286)) (q (w 0x1c69980071ab6 0x7841428e52800f 0x5b608e8b408053 0xa165aa8c6d0519) (w 0xb0e103820b1d7d 0x6400e80130779 0x14c60a587ac8903 0x16fe4ef8c8713c5))))) (q (q (q (q (w 0xe1a303cac31ba5 0x33221c3c7290ee6 0xf428b468d87de 0x295a34fc3e51822) (w 0xb62350c72911de 0x24c4481474f86ce 0x2a409481b68ea7 0x167c2d789d68eeb)) (q (w 0x1eae30d8b2c8f07 0x3042162c2c50519 0x24d23d6c61b045a 0x213a3dcc5ab0b66) (w 0x14944c484e10dba 0x1ddc2f38b348dbb 0x45c45047778e52 0x25d43bb8950909f))) (q (q (w 0x78c0f487b916ae 0x16e41c347b9800e 0x24e44f7897d12aa 0x1c0f181e903ea) (w 0x2d5c71c43878f72 0x1c3470e47b9935e 0x21ae4558f2490cf 0x21c60038b571229)) (q (w 0x1d4e1b2836f0ea5 0x14143a883551b1d 0x2fbc6d58e530a12 0x834386891b0c36) (w 0xc0448483170636 0x2a2c39487730ea6 0x14162dc8ba0862f 0x232c4828dd1163e)))) (q (q (q (w 0x24544848807147e 0x3b223a9c729000e 0x24341808753062e 0x246400389150ee6) (w 0x192a18bc38710e2 0x741db43879c62 0xf941ef845b0032 0x21c61df8df88ea7)) (q (w 0x109421183c31c29 0x231641883d0910b 0x6dc054818510ad 0x83c00048d18362) (w 0x3460148e7842a 0x30f46fc848d07d2 0xbbc7a586810cf6 0x27a432889e485df))) (q (q (w 0x116c1dc46819792 0xf6c1e984e909ce 0x10f428883fb0802 0xeea22dc5530876) (w 0x13a43248b81040e 0x145c01b842b0dfa 0x116e2a9845b0a22 0x3184167824905dd)) (q (w 0x167434d83890aa6 0xb3e1a5877f0b72 0x39ba177ceab13ad 0xc04473459d8caa) (w 0x374428248e78006 0xb3c6b648ef8e52 0x24e44be88ee859f 0x81c1058cc691fb))))))) (q (q (q (q (q (q (w 0x7d447e490f802e 0x23f607c8b570ee6 0x24a649c81e51249 0x17de22684510bed) (w 0x14143318017198d 0x35ec38b86a50696 0xdfc3508d270c36 0x1ca43b985b90ea2)) (q (w 0x244416182ce8cc7 0x25b451785f70cc6 0x24a42dc875106fe 0x2d5c394877311fa) (w 0xc5c07c80ef0a32 0x2d344af82ee86ff 0x1ca44ba8dd11b06 0x78c4a842ef8ee6))) (q (q (w 0x1c1bf893505de 0x1ad2177c31701f2 0x1c3dc437f8c9e 0xdc06547b985de) (w 0x24a61f488fd8076 0xc3c387b70215 0x24c62718e428f6f 0x25b24a2c7531235)) (q (w 0xa1c488896d8bee 0x16e447785050cc6 0x146458f87730e52 0x24545ab89191212) (w 0x2c7a282c7b9000e 0x24644848505059e 0x245418b80ef16ae 0x2242167c7b9000e)))) (q (q (q (w 0x32a18bc1130246 0x124400c45058172 0x50c63e466388d2 0x23be07789d48f73) (w 0x39924b8ca811cc9 0x8e419849878602 0x2766089887e93ab 0xe824eec4e70e05)) (q (w 0xc421d0c27f0506 0x2946381851501be 0x14243a9872b1a95 0x19ec6bd8d750d32) (w 0x238432445098712 0x142c00689d491c3 0xb2c5aa828516ca 0x34c41938df88597))) (q (q (w 0x168c0068a57197e 0x32d4249891f0816 0xed428486ff0596 0x333c6b882030712) (w 0x242445285b50a32 0xb2e0fa8de11a4e 0x18b2193c5db1b71 0xed632982170792)) (q (w 0x39a2284c4b70875 0x2984717450b9036 0x16d6602842c8b47 0x65a316c5b90599) (w 0x35b45578ca70dee 0x2f040cbc67b1a96 0x1d412f467b8cf6 0x178c13448a597e2))))) (q (q (q (q (w 0xe0e1c1828484d3 0x14440b984e91ab9 0xeda4eac5551c5a 0x275428b814b028e) (w 0x240a4eace2d0aaa 0x15540454a578256 0x1556178828c8117 0xec61d883b30a41)) (q (w 0xbea1d9c9310f6d 0x34840db4a5d853a 0x20c0b84a61991a 0xec44988e8c94df) (w 0x2a46476850e9503 0x276242ac08f10a9 0xfc436e49d98246 0x2a6609e8e868dbb))) (q (q (w 0x2a7e32c865b1d39 0x23861f7851f11c1 0x1f9a266c4b90999 0x11a431a483b9076) (w 0x2412550c4d508da 0x23b2552c76f0bce 0x139c5ea4aaf8246 0xc5c66b88909577)) (q (w 0x1b7636e8522862f 0x9d2018c2170061 0x2182138c271064a 0x11dc16786670596) (w 0x199c31842cb8efe 0x37441424861859e 0x24443a8837d12da 0x246431687290d42)))) (q (q (q (w 0x1464167886112fa 0x7bc3d442cb8596 0xb2e23b82ca86fb 0xb2a316c477059d) (w 0x23c60342cb8ee6 0x357c4ec817b02ea 0xb2e5ab82ca8d43 0x86c13e83670631)) (q (w 0x1c341228e070fca 0x22d419d8143150a 0xc0440d8bbd168e 0x193c1e28cec8f53) (w 0xbb4624826c90c3 0x4405482290222 0x16f2136c3430136 0x11ac30489118ae6))) (q (q (w 0x25b606981b7035a 0x276650c84ab153d 0x2b4a54fc2e70d6d 0x194c1e28c9b0de6) (w 0x153438c4abd842a 0x2b462a38dea8e33 0x3112581c3c51971 0xf646ba4b298d32)) (q (w 0x7bc3bd89b2965b 0x39c259ac347125a 0x1abc2454b57847e 0x1442e9825d0d5a) (w 0x1e3c43d8047009a 0x122e3fd827d172a 0x13412e86ad0f61 0x1c4424587bf008e)))))) (q (q (q (q (q (w 0x1ecc5ab8339066e 0x2b243a08589033a 0x208c51f88290006 0x83c41387ef1482) (w 0xc6c07a83190426 0x209456183010e12 0x2d1a023c2e70756 0x11c370872516ae)) (q (w 0x208c51f800301ea 0xc64109820f0636 0x209456183010e12 0x24e2023c2e70756) (w 0x3224023804d8ef6 0xeac4128a410e12 0x283a023c8c105ce 0x2cd40af80470ef6))) (q (q (w 0x11c0ee804c808f 0x1dec3bc8a0c808f 0x1dec4cf4047808e 0x267a023c349008e) (w 0x239c18c419d8382 0x122e180881b177a 0x211c339819f0e8d 0x1c4418087b90f2a)) (q (w 0x3d4081848b11b6 0x174e1cb83950e12 0x2acc32a84a3083d 0x19c44f1806d07e6) (w 0xefc1ec87950e46 0x22f442387410e8e 0xc64106820f033e 0x236c2e988151586)))) (q (q (q (w 0x36ec4fd848b1092 0x41407a810313de 0xe5c180800301de 0xe644aa8a09072a) (w 0x3d66cb8a070e12 0x18dc31c84711415 0x14fc0eb86fd092e 0x17cc0a68a5b0e96)) (q (w 0x834107800113f6 0x281c50483010006 0x282c0478c828003 0x224414182fb1542) (w 0x2ec02e84970012 0x75c37e84ed032a 0x296c3a5853f03a6 0x40e0e085f3029a))) (q (q (w 0x19cc14c81a10e8d 0xc0008795108e 0x28241ca83970726 0x20346cb839912aa) (w 0x2ef446d8807147e 0x1c2418080f50636 0x29414c400185ce 0x1d4c54840a58ce6)) (q (w 0x52c05c81d70bda 0x2acc4f7847d062e 0x16042cc85890b2e 0x278a0caca090006) (w 0x140432a89ef165a 0x68c011802b04be 0x1d1c37581830cd2 0x211c3e981950e82))))) (q (q (q (q (w 0x40108213014a 0x28241ca83970726 0x365c503839912aa 0x2b5c3eb880d17f2) (w 0x23dc5de88db101e 0xc0407a831b03da 0x60e082e70e12 0x1d74657814b03a5)) (q (w 0x186c6ba8d3d0c6e 0x5f40cd87470cd2 0x1ee400080d501b2 0x23dc08189fb0e22) (w 0x2ef451f88db03da 0x3d418d8807101e 0x28343848d97140e 0x1de40e08a0f12aa))) (q (q (w 0x2cd418088c1068e 0x67402683990726 0x61a48713008e 0x8628b8aaf0a1d) (w 0x1ada011c6551c25 0xcf2015c66b0ca2 0x3c407e8b5718a6 0x2d9c32240478602)) (q (w 0x2c84797404d8c8e 0x29626d87c915ae 0x36610983c71595 0x3d64d780071361) (w 0x40e31b82a51925 0x275a0bec9cb10cd 0x212a0c1c88b000e 0x1b6c3a341958dbe)))) (q (q (q (w 0x169455d419b8e86 0x67e6318a18833b 0x686475809d1359 0x25c47181471151) (w 0x51c42a41a3813a 0x35840d1894f11e2 0x3b020d1c17b02ea 0xa2214cca8700c6)) (q (w 0xeec29c428986ee 0x2aac19642a58772 0xc5e189836506ea 0x168a280c0370cc1) (w 0x1bbc30045898602 0x82c3244599957a 0x17a477045a3840e 0xa0419545d38bde))) (q (q (w 0xa2e14582050412 0x1cd46cb8ceb1301 0x263410582050502 0xa0454589908503) (w 0xd24428854d0586 0x5c61083471142 0x492195c01b0022 0xd1c197828b000e)) (q (w 0x25e410280170412 0xdc41d541258656 0x331c1a48ae0840b 0x81e1058207002e) (w 0x1c42b85571515 0x81c42882811322 0x25e409288a10586 0x4400d89090656))))))))) (q (q (q (q (q (q (q (q (w 0x16040cd4011802e 0xefc3138517024b 0x3dc083800a840f 0x3dc54a400b8602) (w 0xa060fa80108413 0x12ac2c688611cb9 0xb0e68486028517 0x28aa195c1010b31)) (q (w 0x33fa313c3c10ce2 0x1ba44e346618b0a 0x28c413089c88d5b 0x86e10d870d1586) (w 0x258a130c5531515 0x2b1c5dd46df963a 0x145a195c2150656 0x16b409747438b5a))) (q (q (w 0x1ec628785130e8f 0x1efe1408a8912f9 0xb9c4668a670055 0xa040e0897c8faf) (w 0x212c2ac890e9097 0xa063df828112fa 0xeec1dc85470a71 0x83472747bf8502)) (q (w 0x1efe2ef87be9097 0xeec1dc854d0a79 0x79c48f894d0502 0x11643df8a0b03ea) (w 0x1464140844f08a6 0x1c661a487188f7f 0x32aa42ac77316f1 0x22f66cb887b96a2)))) (q (q (q (w 0x189a460c39319b5 0x3fc3ca46278b2a 0x1ec71a48e381e6 0x263605681ac9213) (w 0x11641de86ab1179 0xa042278453076e 0x1aac5a848bd8e6a 0x143a4e3c3b7077a)) (q (w 0x365c42949c98b5a 0x60c2a789bc9397 0xeec1db88bd10fa 0x116422784530f7e) (w 0x19ac4e748bd8502 0x2d442c6885309fa 0x136c387810110fa 0x157442b8183111e))) (q (q (w 0xedc1de86ab0aa6 0x22f450587bf1116 0xa0422c844f08a6 0x288c3568864939f) (w 0x2d444e546ad89fa 0xef4355818310fa 0x113c22987bf076e 0x5f24e5c28108b2)) (q (w 0xe3458281950dd2 0x214c3358651042a 0x1aac39a870916a2 0x144c077844f077a) (w 0xedc1dd850f0b02 0x5f64e789cb0502 0x21f42dc81ef003d 0x273c4e5850f02fa))))) (q (q (q (q (w 0x22f450583bb076e 0xa0422c844f08a6 0x113c22984591cf6 0x154c287417d8502) (w 0x11642a98e7a871b 0x22f6140844f08a6 0xa041dd83b70a1e 0x10e404f84d69397)) (q (w 0x2843a349cf886a 0x22f421c89cf0a26 0xee41db86ab1396 0x114c22c8e7b0776) (w 0x21441898281089e 0x2e64447474782fa 0x39ec2ac855d1416 0x1d1c0c1887d10ae))) (q (q (w 0x114c22784590f7e 0x7c445447478502 0x10e4050809f111e 0xedc0be88510e8e) (w 0x114c22c8e7b0772 0x2282050c281089e 0x223a050c0a114e2 0x15740beca0b03ea)) (q (w 0x116473d80a10ab2 0x3004140844f08a6 0x33f2050c281077a 0x3c444284747877a) (w 0x116432786551956 0xa042278453076e 0x37b40be48a98142 0x9c42b83451862)))) (q (q (q (w 0x113c22987bf1116 0xc4c410828108b2 0xee43a3417d9152 0x18020bec28102fa) (w 0x22a626d842d17e6 0xe6a45ec7071cc5 0x149419e833b047e 0x1c4426d8eb31532)) (q (w 0x272e2c385950b1a 0x272c1f88edf15a9 0x18a410b82110de2 0x28e44228899155a) (w 0x21a442f88651036 0x21424e5c3c50e0e 0x21f44108d9700fa 0x114c3df888b000e))) (q (q (w 0x193c1408459089e 0x1c4e349cf8142 0x113c22987bf1116 0x214a4e3c28108b2) (w 0x5f445089c7139e 0x22cc7308d4e938f 0x205440b8a311482 0x223c09d833d17fa)) (q (w 0x1c441808693185a 0xee4663823d0c8a 0x116422987bf1116 0x193c0be88a1081a) (w 0x2d44429866b0142 0x113c4e388570e6a 0x1aac1de8281076e 0x288e61682ce939f)))))) (q (q (q (q (q (w 0x1efc44589cf10fa 0xa0422c844f08a6 0x273e4e3885702fa 0x1ec62a78eb10f61) (w 0x12ac19e84430d69 0x1ec44478a0b0276 0x8f43228c2d0d26 0x214c327866b198e)) (q (w 0xef4355887d16a2 0x222c1dd83b9076e 0x116422784530f7e 0x5f4050840d0502) (w 0x1b9437989c710ae 0x271c42b8a23139e 0x114c3df888b02fa 0x110e1408459089e))) (q (q (w 0x21f41bc88c910f5 0x153c4e489bd003e 0xeec1db83bd0d56 0xa0422c844f08a6) (w 0x271c42b817d1142 0x10b23d8c44310a2 0x47c303888f0f8a 0x19544e3885701de)) (q (w 0x113c22987bf1116 0x2284050828108b2 0x181e221885102fa 0x3abc5dc86950d69) (w 0x1ec3f68841115e 0x155c2c0888f15f6 0x3c5430385130a2a 0x23241bc837706d6)))) (q (q (q (w 0x215c1dd83b71042 0x1efc4458655138e 0x114c3d88a0b0956 0x2841408459089e) (w 0x21440be88a1042a 0x1cd443d866b0886 0x113c1db83bd0d56 0x181e140845908a6)) (q (w 0x181c43e8e110595 0x5f44e388570886 0x1efc44583b7077a 0xa0422c844f08a6) (w 0x110e2a88742877b 0x1cbc39880290c89 0x1df46dc86970dee 0x1b8437585268053))) (q (q (w 0x116639789dc88a7 0x1bac37486db0831 0x1e2a2a8c73d0833 0x38bc086460781e2) (w 0x187a34ac003116a 0x4c1de461f8ef6 0x21c282473d9436 0x136c36f8a348e87)) (q (w 0x2b0c5208ef08dbf 0x28c43e084f88f63 0x2baa3e0c70b152e 0x1b046ba4821810a) (w 0x21ee3608d6690af 0x23b22dac3010b69 0xc4c1a549bd87b2 0x3a46c749c78e36))))) (q (q (q (q (w 0x26f46e4457d8afa 0x27261738204937b 0x35d24e7c8db15c9 0x124c3a949dd88ea) (w 0x13945f2853d0ada 0x191424c85389447 0x28ae7108cfc8933 0x296e2db85a50025)) (q (w 0x38e06d80e30359 0x10da533c4e91a21 0x20ca21bc401010e 0x2c2c0db4a91890a) (w 0x117c1e84a95835e 0x1b2e365843c88bf 0x1cda557c5a50a21 0x47c22147378dd2))) (q (q (w 0x13a408c85108887 0x186c1278c448233 0x2b1e0608c4a849f 0x2bda565c77d193d) (w 0x11542e146858d0a 0x6844864ae1889a 0x4a575c1f703ea 0x3b821fcccc107f2)) (q (w 0x2bde2b6848f08d6 0x28e44c78b6f0a45 0x2aac288498f8276 0x2c2e27985810b26) (w 0x1254347827f0099 0xf74657840b0c6e 0x186c515806116a2 0x46c0b94b1d801e)))) (q (q (q (w 0xb4e16980c0965b 0x26ba5b3c0791695 0x106445e4b69804e 0x53c0a488a08833) (w 0x2de62d28b3496df 0x76c4d9853101cd 0x2e760fb88ea81cf 0x125e24b848d1852)) (q (w 0x2e746bc86a30c95 0x125c51b89b302ba 0x64c5bc803b1dc2 0x76c4d98d990a26) (w 0x39c006800f15be 0x30c40b485570e2a 0x38b4235843c82bb 0x1254770840b07c2))) (q (q (w 0x13942738a2b1ace 0x30c40b4815d0dfa 0x155c56f81db1366 0x33ba073c0e7001a) (w 0x1ad453488af0dd2 0x26ea0aec66b0e0a 0x18b44d8449790aa 0x125e4dd8773092e)) (q (w 0x1c5c316c54d0695 0x186c7a44a378e2a 0x2e862b78d8e96f3 0x3d2168c2d10519) (w 0x2f064dd84971512 0x1c645e4c1f51219 0x26cc4dd849701ea 0x28dc07a47199782))))))) (q (q (q (q (q (q (w 0x1c644dd84970ee6 0x54c0a882a481eb 0x48c073415197ca 0x12ac697449796de) (w 0x2d7403683f68e33 0x28de2558655179a 0x2f063148be304b9 0x3b4a578caf11361)) (q (w 0xaac16848439086 0xb461a986d70daa 0x151c2a78b691361 0x11c428046d7936e) (w 0x140611686370c72 0x1b945c74b698c36 0x2a6654c8e2897a3 0x36425f0cb871acd))) (q (q (w 0xc1c5ab4beb8d4a 0x2fbe25586b497db 0x1afa5f8c1891dc1 0x20425f9c65505c2) (w 0x18c5be48118dde 0x3b2600c6450c8e 0x15dc3814c03861e 0x15de06d80df0a76)) (q (w 0x15c451180e50e05 0x13942bb85110a26 0x19f46ba40e58c36 0x10245b7853c8aef) (w 0x14ea29ec8a1025e 0x126c16945d38ba6 0x1c4035878e85a7 0x63c0c285c28937)))) (q (q (q (w 0x26ca2e1c53103a2 0x170c450467d83ce 0x2bdc061808f0106 0x2e744d940c388d6) (w 0x30c33e89488b87 0x30e07a87350b86 0xa6654382990815 0x170e4d986090c15)) (q (w 0x1352304c3fd1a71 0x7d4486855d199e 0x11ac2e185f908aa 0x1d2a305c71515ee) (w 0x5ca511c54d029a 0x11dc2de4a8781ce 0x3d439a85c30bf2 0x182e486846b0c16))) (q (q (w 0x2e762a184e50a71 0x182e2e181f50c15 0x8dc3288c2702b9 0x1dc43498b1d136a) (w 0xe2c52e80c9038e 0x14c40b380a9035a 0x28211bc9b90e6a 0x744087811b0172)) (q (w 0x8dc54e40a182e6 0x14c408d8b0f1836 0x2bac486855d0142 0x1de44dc80f503ea) (w 0x16040f38949081a 0x15cc2b8851915ee 0x3b843bc84d509ae 0x17e4235860b093e))))) (q (q (q (q (w 0x8de2e189950b86 0x2a1a26bcb370675 0x24342ab811f0186 0x115457085bd03ea) (w 0x3d439a846b046e 0x16f2061c5c30bf2 0x338422a8237973a 0x8da26ac46b09aa)) (q (w 0x8de2358455091a 0x26c4305877909a9 0x3d439a8af70186 0x321222ac5c30bf2) (w 0x3b842b784550a92 0x17e406189b1046e 0x11ac07a87350b86 0x142477040c395ee))) (q (q (w 0x2b9a11bc96507f2 0x25c6ae4455899e 0x1a742f78c96899f 0xf061e08bf689ab) (w 0x389a284c0830a09 0x30c307456f8c36 0x48c62345c38c26 0x183e55581728c17)) (q (w 0x48c08f81130a79 0x151424b85d30326 0x4a4427411389ca 0x302c06d83b88247) (w 0x2f4a0c9cb9d0a82 0x169426044978b4a 0x24342ef8e388983 0x64c66a453d8226)))) (q (q (q (w 0x14f427285431b32 0xb120c9c9650b02 0x37fc288435d86ba 0x28c4520897e8a7b) (w 0x193c35a88af0a83 0x11cc1f345458cd6 0x47448945d38076 0x180234ec9ad1266)) (q (w 0x2a5c1e2866b16b6 0x128c559484f9462 0x190c73786b7057a 0xd244914ae185ce) (w 0x10ac6d54af7934e 0x186c133826b0c92 0x181e07e8606966f 0xb161a9829d0589))) (q (q (w 0x1ada5adc4c50e85 0x9ca5e9c25d1ad2 0x19c12a899b0692 0x1982139c20d047a) (w 0x124c66f46618e0a 0x2ac23d44938816 0x13bc57e40ab87c2 0x2cbe2778b2e97ef)) (q (w 0x1e7a43fc3bd10fd 0x49c021479f89d6 0x6242ee81d0980b 0x30263988808980f) (w 0x248231dc2310c75 0x6254fc90b153e 0x21fa22cc6a308b2 0x245a605c115024e)))))) (q (q (q (q (q (w 0x2672608c915000e 0x283260ac99b000e 0x1e2260ec99f1a5e 0x283a3c4c391020a) (w 0x28844d389eb0e32 0x30863a986348e33 0x26c45028391126d 0x136c3ac4c2593da)) (q (w 0x27dc510893f1406 0x30845cf8daa8eb3 0x35d25cfc61b0ea6 0x35d2613c47908e6) (w 0x2e0420083d51e32 0x2c9411a4c298c36 0xee41db8438985f 0xfd441d8f26987b))) (q (q (w 0x191c1248bca9077 0x8ac5b58db711ba 0x394a46ec3430c36 0x29ba398c6f70e62) (w 0x3c9c19e4a6f8296 0x137c3004c3f8676 0x1f743f0878711c6 0x13fa26fc06b00e2)) (q (w 0x20f43fc8f2d09ba 0x3fc3c744dd906e 0x7523eeceb301e6 0x16ac3c1483d830e) (w 0x1e0e2f38f1e8b57 0x48a511c5eb1445 0x1c4449841238256 0x2c0e3858b029263)))) (q (q (q (w 0x125a623c7091ced 0x1c1c72b449789ce 0x1ee638887b89893 0xa224b3c70b12cd) (w 0x100c24c42898e12 0x1b6e36d87368933 0x3022168c2c505a1 0xde43c447378dee)) (q (w 0x20ee029883a8f13 0x2a02604c2811e11 0x1c243d84a818e22 0x1f061e287c08f63) (w 0x29824c4c3b11311 0x41c06c4a618256 0x1546385855081b3 0x1ab228ec51d11c1))) (q (q (w 0xec436e46ad8e0e 0x2e001800a8763 0x272a36ec7110f51 0xb1c06047a98caa) (w 0x30f2060c0d30196 0x39fa163c92f1296 0x26ea470c65f0cba 0x111a497c9230202)) (q (w 0x13dc57287b10cd2 0x111e1b88a41077e 0xe454a82a3036d 0x80470f8a948073) (w 0x15de1ea857689ef 0xc9e3be872f064d 0x37ca4e5c23f02d5 0x8ac7b44c519d52))))) (q (q (q (q (w 0x9da629c61b1e22 0x237431b80370d8a 0x186c788822b18a6 0xd1462d43438686) (w 0x1c8c2b1874091bb 0x31663c28f528ac7 0x2a540db82a30085 0xc6a151c46b08d2)) (q (w 0xcc2630c3010e12 0x962051cc0b0146 0xde453542b5856a 0x101c59443798e12) (w 0x139c1dd801916a2 0x145c2898a6708ea 0xf5c4884a6b8c36 0x30140db81ad07b6))) (q (q (w 0x2d6a594c1270152 0x153c30f4b5b815e 0x132473d461f8b5a 0x45c66b4c05897a) (w 0x121415c839a98c7 0x258c717833d0a4a 0x1c441808a3f1472 0x2a44292439b8276)) (q (w 0x2a4609d871112c6 0x37b2634c6a513e9 0x78c2ea4c6d868a 0x1bc07f816498f7) (w 0x1df42f38db898fb 0x1df437b82028efb 0x1df40f1894e8efb 0x320e0f489328efb)))) (q (q (q (w 0x752642c4d319e5 0x2f140c281ad058a 0x108c22f8420978b 0x1d362f6874c88bf) (w 0x250264bcdd701e9 0x32762d68c9b83ba 0x110e23484431935 0x139c288811f1935)) (q (w 0x25742ad8b771dae 0x110e4ae8c9d0886 0x59264dcc8713f1 0x136c3004c9d97d2) (w 0x1bd41b68ef2993f 0x2d4c51a8395072e 0x193c40c880f1c5e 0x179c2ac89eb014a))) (q (q (w 0x1f40f1895d0e2a 0x287426d892f0e1e 0x26ec180834913b6 0x1c4457b813b068a) (w 0x269c6f68a89140a 0x1bd63bd8c9b0ef6 0x78c4ae85e70051 0x37b457b86f51442)) (q (w 0x185237ac991134e 0x207c4fc84430b52 0x78c491855b192e 0x176c4ae8ed70732) (w 0x171c3bd85e70bc6 0x156e3298e328887 0x35d407d88a9142d 0x11bc23a89f91282)))))))) (q (q (q (q (q (q (w 0x16a637a85a90b62 0x285c5c781e902dd 0x5be26d89db143a 0x7c430884c91201) (w 0x110c49185a90ef6 0x210c4b445a9960e 0x2ba400687908bc7 0x1e465a883bf07ce)) (q (w 0x8443f68a3112cd 0x1bc41838b5705be 0x846329833b066e 0x289c1f8846302dd) (w 0x4ec03d8ae912d2 0x194c30e84db0e22 0x211440a8a97078a 0x5be40c8b21102e))) (q (q (w 0x16040b78b311245 0x17e440a8a97171e 0x1bd426d877b0886 0x118e3528b7e82df) (w 0x211c3b6876f051e 0x8441f987950726 0x22a457480ff01e6 0x76c491813b00f6)) (q (w 0x287432983c502de 0x1c4437a899113b6 0x5be26d877b0886 0x28842d486550f21) (w 0x186c38b82990696 0x9440af807b03be 0x1dec20685190dea 0x5bc50b84db09e6)))) (q (q (q (w 0x5bc1a0892282df 0x307c12f416f8ef6 0x110e5518a268683 0x2cb22d4ce031409) (w 0x153c0e046f5812e 0x10d42378d0e8f23 0x137626e83f6903f 0x210e3218c37066d)) (q (w 0x27ac0b78a891409 0x5be3c889f91286 0x24be56c86f115a5 0x11562ac877b08a9) (w 0x21f2551c0351b55 0x16842bf4ad3830a 0x20b41294b2d8312 0x1bec3b442539036))) (q (q (w 0x7442b685bc8df7 0x2b4c0e94b318366 0x28ec4a04ad38dea 0x1d7c4dd830115a6) (w 0x4cc2ae8d45017e 0x136c4b185271246 0x28ee388816f141e 0xf745928c270545)) (q (w 0x5a46ab8b1d963a 0x2fc38d8ad302ce 0x39243244ad38aba 0x2dfe30d84011456) (w 0x2fc4a088a71375 0x7d4491855d15a6 0xfbc51d886d152e 0x136c28c8b7f19fa))))) (q (q (q (q (w 0x283c6bd86970c36 0x351449148a782de 0x229c3af8a3b83ea 0x27ac0b78a0f1af6) (w 0x229c3ae8a3a914f 0x5bc5078d7b13d6 0x5bc0f38a0e914f 0x288432a88a712ba)) (q (w 0x5bc5078d7b0d2e 0x15743734a3b934e 0x194c51089eb1a4a 0x283c51d8a170ca2) (w 0x119a51dc9a702de 0x9545dd4ad3801a 0x21cc3e58bbd02ca 0x4ec0808a27159a))) (q (q (w 0x2dfe180871109b6 0x229c006840d07cd 0x289c1f78a1f19fa 0x186c38884f315aa) (w 0x344c62f86b4983f 0x21bc54b88b309fe 0x3b5c2b08c1f10da 0x1a4c1df866908e2)) (q (w 0x35ec30d8dab0c6e 0x83410a8a1703be 0x1c3c51d89db143a 0x269c18084db175a) (w 0x1ae227fc16f141e 0xf3c5ab84ab052e 0xb6c27c843f04b2 0x1a4c1a685650e4e)))) (q (q (q (w 0x285c0ff8d7b1832 0x2a5c38789db143a 0x3dc3c78145106a 0xc6418e8d13020e) (w 0x21bc3fa8bbd1166 0x276c50e887310da 0x2eb438787111476 0x283c4d3830109b6)) (q (w 0x51214bc4ff02de 0x2cf20a2c9db143a 0x2b0c41282e71d72 0x3bd21a6c1450a36) (w 0x1fb45618319137e 0x28740838795069a 0xd36180870f13b6 0x2fe4033809d0681))) (q (q (w 0x3154406855d0872 0xd3456c831d077e 0x1aac180870f0c3a 0x29cc71d8d2e8683) (w 0x36425583f11502 0x285c6bd88a70d26 0x24c41f78a1f0682 0x13fc14b8ad5144e)) (q (w 0x28745d68b7f1246 0x5bc50784db13b6 0x1c3c3888a3b134e 0x174c0d642978602) (w 0x117476b8b510312 0x344c082844b1282 0xc6418e836501de 0x1c3c27989db143a)))))) (q (q (q (q (q (w 0xf0454c85268683 0x28fc51c8ad70a3a 0x1c4426d8807101e 0x13fe2058cfc879f) (w 0x11c42b0c3e7001a 0xd041068dab0c6e 0x103433680d9079e 0x28740ef861b114e)) (q (w 0x136c279851913b6 0x172c180870f134e 0x283c2e6895d0b92 0x2e3c516434182de) (w 0x1ee4689834d14e6 0x1fac54b8a3f1472 0x41c07b81450fda 0x276c50e8e6510ce))) (q (q (w 0x172c180871109b6 0x285c10a816f141e 0x269c35582970682 0x2e3c3d28598828b) (w 0x1e5c41989d0869b 0x344c56c83cd0796 0x3a5c180871109b6 0x28e456b8bb5069a)) (q (w 0x514403880f1586 0x17241a08a17042a 0x276c50e82970b96 0x269c0b78a0f09b6) (w 0x26ec38787111476 0xdb442341458d56 0x386412c4297943a 0xa5c28d880d17f2)))) (q (q (q (w 0x276c50e81070f2a 0xfbc65a42978e1e 0x1ce4293823d0683 0xc744038a3f1472) (w 0x1c4426d813d01ee 0x20ca09ec3010e1e 0x149c5138b610b96 0x347c507434d89b6)) (q (w 0x1b1c6a2436d82de 0x192c4f5855d086a 0x248c56a83ef16c2 0x160c2c5834d0276) (w 0x203c51c8ad709fa 0x2b6418e83bf100e 0x5bc50784db143a 0xdb4180870f0e22))) (q (q (w 0xd0456a434d827a 0xc621a0c36d1472 0x28741a088071dea 0x1e5411e83010e1e) (w 0x90411f834d020e 0x26ec09e89db047a 0xc643a782588683 0x205440b8ac317f2)) (q (w 0x41c14b87950672 0xc0438789db143a 0x27ac2ae8438852f 0x2b5412d80670826) (w 0x20340598a3917f2 0xc741a683bf100e 0x4f41a0829715b2 0x2eb438787111476))))) (q (q (q (w 0x2dfc491830109b6 0x26ec0a28a2106da 0x2ce0b78a0f134e 0x11c43608d450ac1) (w 0x186c6b78dab0d32 0x83410a8a171af6 0xdb45bf89230166 0x14644dd81451442)) (q (w 0x269c0b78a0f09e6 0x4f61a38d708167 0x1aac5e741458166 0x345c2fb8b7a84b7) (w 0x333c34b861b052f 0x1c542af84d10406 0x248c0f9890104b6 0x13cc28c8991028a))) (q (q (w 0x2ae20a2c16f141e 0x2f2c4578bff0b02 0x264434986a50e32 0x68a0f9cc55142e) (w 0x35020d1c9eb0aba 0x96e4618c571af2 0x1bdc37f8bb30926 0x68c20686a51a7a)) (q (w 0xd1c4ae890114de 0xe045e58ed503ee 0x248c1a3811d1572 0x2cc28c899103ea) (w 0x25042c081e712ba 0x68e0b78a0f0b1e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9482761462708102701152),(1,67),(2,1396277518532935699),(3,16979255381),(4,124259243991208),(5,51509978373950099690519739928647213062),(8,1335320),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,567043036882735784835784442009),(17,111225344864155832655675433),(19,6235476935654773530676),(20,1085491220153966754),(21,111225787599531549271654441),(24,1072086601907026440054445768709),(28,76170444013854373186871444),(35,540419908648873741938555594438191997984789),(38,130857051734184),(43,76472970819332340091953300),(50,59847953106111429574983815),(58,900803498021822473),(59,37783101282028116575985681),(62,761166618121920597),(63,110921600388884028708667396),(64,2292169806059954773563903186337800),(68,51081285320315832667643977),(69,7859249834636969451655),(74,9445872513899808006341),(76,1391626030229389320),(80,302206634206971434986285695473415195861064),(81,39880896820988371753637127890756771974),(82,583944150102290214421471279212986682753044),(85,71334740884036637108084869),(89,9297969753449839648853),(91,1139542662422429868),(95,14496997529),(96,62871743390167550533894278),(97,121510062096436),(98,138551150149788),(107,15717068780757343856017412),(108,287227781813469854648137752581),(113,846763051743076492),(114,567042734651289897722386210948),(115,7859123707455969853492),(116,12081062043),(117,117661972979867),(122,12080611380),(129,8707894651362471116941),(132,15717068780756244143063044),(134,207993875794555023565875363844),(136,55617266207344130883035289),(137,968391029953863732),(140,990910679572979859),(144,123707139096728),(145,959353042293014580),(146,1711489362825150524),(155,8264848494286016135264),(158,16174719129),(159,932355637073141905),(162,9298244473027109249109),(168,8191327264454925869188),(171,117658348617879),(173,1013411081429581848),(174,309519166034501308107826266180),(181,2535563671855448907461402672087084),(182,6789217066326523355289),(183,16913277052),(187,15368822853),(188,1153060054414360600),(190,815231805896556657),(193,9335034403677772824780),(198,9224371956933029240979),(200,636377653200402804079133630633),(201,968391029953372212),(202,1711436585126035507),(203,9445872508951536042152),(205,1711436585126035516),(206,120410818732189),(207,1657456611449176112),(208,6641516992599805034512),(209,76170739107692162923028565),(210,636364051124423399803033100423),(224,1843416),(237,1843353),(239,1876175),(240,1085469776657326242),(249,188590712444791807627567467936092700358884403215925333),(253,9445872500154570481852),(254,27112800355),(255,27381235811),(256,138554573168781),(257,1974498),(258,1441220604396478512),(259,7707850503865366739109016880250917),(260,14647097636781151133702),(264,28317910111549464149072012818313569996221863493636),(269,126034501659974902866935813),(270,10773132750418941878276),(271,10773348923201055662084),(272,10773389486384832880644),(274,779215655408902277),(279,828761848849604741),(282,810742502202318980),(283,4888600521627108275957651102302260),(284,1026915284316102788),(285,8412620622303807742087),(290,1324083581899038726),(291,250093207855174734044971270217),(295,1949925),(297,130870573684141169419034661),(299,6678482547142590365841),(301,2542554486843007881349011593958004027550736518),(304,16980287689),(305,423386199433322527),(308,16980385999),(310,6678482549341814923397),(311,828758550046343313),(312,6973684508163130572936),(313,7822108584177943486473),(318,1769972931565568044),(320,163),(322,77380587498728999716487330),(324,11363757328498919055401),(325,37783101282034715055530057),(326,102266259734690),(328,34156139369251541321482288),(330,1153044661251342360),(331,348491019297558254292281344913932467585169),(332,1085493418640654536),(333,8707894651362471190696),(337,5111684741020732026052410554253445),(338,67103352950414751847989380),(340,1540340480276619349),(345,815249950523097250),(346,6288279873302423603151103064326180),(349,1396180759026720783),(351,7969952819276588228756),(352,125732343802867218601263118),(353,29319919527918515213860884),(354,105016045478050),(355,69218973071693807485075592),(357,1139536064345866327),(358,123155772080153),(359,139100301754455),(360,9445818447611515347106),(361,131402243891334),(364,1819512527466668073),(365,14610330271413866733609),(367,10920940921525658525704),(372,4169450589554852831249),(373,13577312604388730871825),(375,9334863232798682423321),(378,837766848812695697),(382,8117414155484079988869),(385,11363757363134139375652),(386,72543223797123918272233608),(392,102266662445202),(395,55617266225352479594938429),(403,16175079643),(405,3726625148993387438105),(411,170428463366166),(415,125908511432872),(417,5111763976437981993371424422903961),(423,972895731106521238),(424,130870721258093759498174490),(427,130870389266233430349496345),(428,17181253785),(430,860284847150874779),(431,16174997705),(432,75566313316602463133253778),(433,75564874335441879278280861),(444,11363757328498918924313),(446,10470162529),(447,111225344864161881848938569),(449,77380587593326032837787810),(451,8781614062669124649097),(452,16980517080),(453,138551150149807),(454,990909030104375492),(455,20771540473459218784380794667799199812),(456,562996686222671901),(461,562164084371668669231604741025379803037721),(464,12819210398),(465,1927609365695995929),(468,13577312604388730732605),(470,16174719145),(471,262473514794756239832910438404),(472,484618917385840316845448570179328858570756),(473,56826890376897409085155005836541607940),(474,107598678045244540498288645),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,80273342496881),(480,102762974748764479068676169),(488,11953940565911115702276),(499,954875284611965060),(500,1026932878649892996),(501,1026937276696404100),(502,1026937276964839556),(506,1468216364308684806),(507,1468220762757849094),(508,8043748802220925706402),(517,963883583378350214),(524,309517654655852345189689081929),(526,131956428636185),(534,10330568534579856220180),(539,936859236566179975),(545,11843341171760447528982),(547,126038965866607537734197269),(549,15053020595190753755202),(551,923326993851793540),(553,1540298698364862486),(554,123708548309137),(555,1135039612551176399),(556,8818561597860631429255),(557,990909029970157716),(559,6653432566578965862610439078215684),(560,114861087508177387602452557),(561,138004749713570),(563,623994323798635252136325742724),(571,17181614233),(576,124809201172684),(581,589388335463155137688662001628497389436932),(585,9224335917139552092294),(587,9224371956382870790301),(588,1017932277471658191),(589,14647043593583743614985),(592,99135754568063921825587268),(598,99135754568056224505733137),(602,391859901523443743),(605,126034243319974085320417305),(608,8080633258427125235852),(614,972891332455571592),(615,7785431311701242953865),(618,139104395911375),(619,93700975464149380839653398),(622,3791284592382472691357552008021996975769722886),(623,841887784256970507512711421961),(632,981902380739747986),(635,76171182140351088638009492),(637,1531274456545656852),(639,8338892204900095426694),(640,76171182104325590422462597),(641,1153054011731583152),(642,7674561686727914750087),(644,7674561691126296838279),(645,1950163647850782745),(653,1387172460931489828),(654,11437999191448349106226),(657,1540282755446259734),(660,11363577188362718978073),(661,125909249663140),(663,14430150840),(664,6641544022998964535348),(665,118211258949768),(667,103669890568996971143118898),(670,8117526774611486359576),(672,126035128867289459990233148),(674,309519166034487785762796896316),(677,7933036810931807658129),(680,940872212773717115899065573449),(682,8892168410377017901201),(685,89464237222577361335427080),(689,14020088509750731038780),(691,12544308439912179998740),(692,10404391531424638009371),(693,3449173),(695,125908511170695),(699,132506520756425),(700,1153060607727730850),(701,15680241428791619616809),(702,1031444725285421211),(708,35062058781549237331238932),(718,99136086532888357612363801),(721,1622179),(724,1135006622168350806),(725,1139534415615606868),(730,287228385944248190045396344852),(735,1153031462212763720),(736,1135030266232471708),(737,9445746397715736461364),(738,262473513614020486333089488900),(745,116561655931021),(746,262472306053458110236139733022),(748,9445746396066469306525),(752,1013428127752511638),(753,2292179711696922335178619168825369),(763,1008928926440464542),(768,12544240880419607224340),(771,14499438108649850052614),(772,120411020517577),(773,7969952822022145908869),(775,65287639638491247090761756),(780,968366839288701063),(783,123709353615517),(784,138548129792097),(787,940937193163764750515459170377),(790,977399329055998120),(792,10470228065),(793,1139527816062607517),(797,8449626711987857039533),(800,89464347903039054343880729),(801,89464679944432381115809817),(816,14020088505353087230043),(817,1076480171736342663),(818,68914417101837637952241694),(819,1153060607123431581),(822,3210102804130436554759),(823,2535603292888619861285517658759228),(828,2271899778577775274351287710793772),(829,77380587593330983056351400),(830,123157382332447),(831,140752589234329),(832,1080989268317118505),(833,4095654608808867905580),(834,9445818445962918887597),(836,5132016674573996467982646822371460),(838,12101960436988187844616),(839,1135039063399170220),(840,1135037413527748780),(842,6287762404088583221878367870566404),(846,7379368705414207340568),(847,8449626720235536687237),(848,594276508710383447080162173040),(854,2535568626940742411793932958859284),(869,77682376308355324911845512),(870,77682782100701645718757512),(875,8302012213255826374708),(876,170432154550294),(877,107599010185720359486521405),(878,8782545832198088770197314368553000),(879,3210116313280722411545),(883,138548666663009),(890,7969898749689559433349),(893,140753462083763),(911,8892348559309915103394),(920,138000253395106),(923,1130512369665228962),(924,170430141087763),(926,8855419053362740609158),(929,7674750845609181282439),(930,170430141210655),(931,891805094995083396),(933,999919528296767638),(934,986392782670373014),(937,1031444175731146949),(940,623994323245169848737755209778),(941,12544348967910376710169),(944,32038969473756369778688004),(954,8117526762517462917253),(955,1139534415548137631),(958,1085491218676776985),(961,122609238007904),(963,1751936540138848260),(964,68725181423645),(965,1769950938648330244),(966,107598936367221066481573924),(967,1787965337157812228),(968,1843413),(969,124824616366432827151122451),(970,1823994134176776196),(972,16175079608),(973,977373482948296728),(974,15369552038),(975,1139534965237276850),(976,11400650838089163833364),(977,126033542186047456325828627),(979,15200680126069894455316),(980,3802447216310467918036519874894467827451314217),(981,125908377215140),(982,125908376952965),(983,3219725),(984,15385147558008749203492),(985,124826092160020613624643610),(986,14352044320389790793794),(987,25388475337673277540712452),(988,1396163716596441095),(989,3318037),(990,3350805),(991,118207298977924),(992,126034354072506568654004260),(996,3514649),(997,3547417),(998,3219739),(1001,3318043),(1002,3350811),(1003,37783433377478384651042857),(1005,3318049),(1006,2535563671855448907461400457289734),(1007,3252517),(1009,2150158272886700134584116373004294),(1012,3350823),(1015,3449129),(1016,8117414164280441471121),(1018,3547433),(1019,8449626707038980866180),(1020,14499618272979467206722),(1021,1783483730447679532),(1022,1819512527466643500),(1023,1842030525603495980),(1024,14794766178158820032578),(1025,14942340130748496445506),(1026,14295670937),(1028,8338820136309062156450),(1029,2353017033360195295243216618029064),(1032,115154464449364470646071364),(1033,2353026940507877404979661744947236),(1037,3547447),(1038,126035018231867610875183154),(1039,68916926151808524284928198),(1040,828759099802001543),(1045,2892097),(1046,3547457),(1047,3252549),(1049,32039854985043498058178566),(1052,3252585),(1053,2878016373708751700007),(1054,8191210155471250104462),(1057,279796514062316369574277357590),(1058,3481929),(1059,222108462866476),(1061,815249399021543461),(1062,3318111),(1063,8458074324795586113269525281054740),(1064,756685010740740136),(1065,1026900988382969956),(1066,16980304085),(1067,1157557611426259140),(1068,2271892347914856037619194541916176),(1072,126035128889805808591347785),(1073,4612172457770383466516),(1075,11363649242107862130708),(1077,15053939344910114734133),(1080,1022438075987558469),(1084,9335079424828760301736),(1085,1157557611292016737),(1086,1134987379439861884),(1087,131951194325124),(1090,29961965646353279914391515904291907012083186728964),(1092,3514721),(1093,981902380337037398),(1095,684627416702812184),(1096,1008886589873487968),(1098,126034501659974905484714052),(1099,4612172453921891459101),(1100,3481957),(1104,810728206269186100),(1106,732933046185504256289761730596),(1108,30528587061584315375886356),(1113,3481969),(1114,170430141284371),(1117,137452846440607),(1118,309521886043794948981476966473),(1119,7969682573058819367045),(1120,16980361279),(1121,68915560935102388437680265),(1122,14315123807345938309124),(1123,102763306875732796166021140),(1124,4612194980714644938793),(1125,170430141186079),(1126,14020088513050473963580),(1128,4462655056205404788154478449705044),(1129,9335183037306198368418),(1134,118210990350505),(1136,15385395270285060120658),(1137,14942245541958624911366),(1138,140743931396120),(1139,51509734987502575367690101888523583492),(1142,8449559153044570308740),(1143,990909030103293973),(1150,936857034120347781),(1155,13577366650332836864017),(1156,84627943648308485461057558),(1159,14362935459),(1160,9298167940976408625307),(1167,981897982155882520),(1171,1878069770868924493),(1172,68916446482412814499717262),(1175,257522056684620191652699734036),(1176,188022797295635),(1185,1843401),(1186,65894316409822525625499672),(1189,125907571646597),(1190,689133764974657566),(1199,16980222140),(1201,1540278906820018201),(1203,107598235323386772274618404),(1204,99135643833552435346219033),(1205,110512261243030),(1206,41875083675052245073436103541651505288),(1207,32039670540121858879045636),(1208,30527664611779644701933609),(1209,15385147558010427047996),(1211,15385147564608570695757),(1213,37783433336941040001228877),(1215,940942028867007175288410374204),(1217,15975402818378152689700),(1218,562996688168853533),(1219,1387164214594281513),(1220,983027758704023976658423955460),(1221,529900603873446858035872211110),(1222,6936754980772325261457),(1223,1860110897226899481),(1226,98966516277300),(1227,122407650373614628820762655),(1237,98966516506685),(1246,567041827846181653771925487748),(1248,126039851594060299825225796),(1249,4280036471257103065108),(1251,118758531334197),(1252,11806479219254102499369),(1253,20771337599839837449923810689603149863),(1255,1945623765749301301),(1257,8412688192242479177875),(1258,66498779297092601092710548),(1259,981901280825409620),(1260,13577884560991651110985),(1262,125908914118852),(1274,6678505075586893078685),(1280,12544308438262912557124),(1285,1008926177124515936),(1289,6936791021115223023769),(1293,1080983771162443888),(1297,120410952949913),(1298,6936804533563372576901),(1299,12618104422856248696854),(1300,779213455781740692),(1301,124258102870167),(1302,6937351633570501068157775008382980),(1303,123155906297881),(1304,3416421),(1305,3023205),(1306,1387155418501259289),(1307,446504633733261877805967068294045044867113),(1308,3383639),(1309,9297915686063780323413),(1310,1481735960290443286),(1311,3383607),(1312,3416445),(1313,309521886338974382107604516944),(1314,131401304367238),(1315,15973376166),(1316,66498963570875804693971084),(1317,1265559329550417945),(1318,30225949719762040749342724),(1319,1540282755446104086),(1320,619038332069025138612641415348),(1321,1396180759832076310),(1322,2878016373705731522564),(1323,7859128210505706209304),(1324,12544308438262644121620),(1325,995412629462950021),(1326,1080967826297438376),(1327,6936791010669057171596),(1328,564567156693426008650593665181),(1329,72844459150362295791755409),(1330,1540278907021344799),(1331,972894630655205523),(1332,2535603292889062664220725840937040),(1333,41875489365342743288519534220527435908),(1334,16980476124),(1335,6789117975588439728263),(1336,14496997545),(1338,977380080823631924),(1339,119307279958088),(1340,119302649348120),(1341,107598235323386772274356229),(1342,119303454654488),(1343,12544348975607361216585),(1345,125354795368545),(1346,1387164214124494893),(1347,65289853382897431202562100),(1348,1843415),(1349,2072792),(1350,123159798841440),(1351,3121461),(1352,6936846554941240829743176165302278),(1353,131957302001805),(1354,76170444013856571673182348),(1355,3416405),(1357,124259243991206),(1358,101715093651496),(1359,911196410662007376466395594776),(1360,72543998803600184572494024),(1361,125907235840133),(1362,77380034118929732891557912),(1363,833251703238492188),(1364,981897982156251301),(1365,689132662241525788),(1366,107599010140684363212816420),(1367,8080646798916378140820),(1368,13171484234767120597040),(1369,262470492037476332793191841836),(1370,846777897163399315),(1371,828761847171096613),(1372,564567155771016743521914953876),(1373,990912328840241309),(1374,30528992889953937791459348),(1375,2353026940507877404993407586697224),(1376,972890232944377992),(1377,3416373),(1378,1139543210634682525),(1379,4219251281449836056367211893276805),(1380,1711436586065690677),(1381,132506252345520),(1382,3468379744108309430294),(1383,119307279974472),(1384,16980386007),(1385,623994323798635252136325742727),(1386,1540282755446382662),(1387,3514709),(1388,25692699239112873404039188),(1389,2072760),(1390,17181352105),(1391,14496899225),(1392,18481798364631823415385916500705326235227057442394514374598681),(1393,8818561598410118725765),(1394,1711436585126035509),(1395,1153045214162190495),(1396,257517825333530544712202788872),(1397,810723255983341620),(1398,9335178533710127866013),(1399,17181712585),(1400,1153045211745271860),(1401,7822108621017824526366),(1402,309521886338974361763887595540),(1403,1135008819244761112),(1404,37783433305389451108974621),(1405,126035128867289459990429732),(1406,1017935026519163058),(1407,5213203259137621209263462988292265),(1408,107598124629397786098835497),(1409,13134563722822712729673),(1410,14020088513050473963612),(1411,15100977305),(1412,7969898747490334834833),(1413,534854480019500388186961190964),(1414,170430141087775),(1415,7969898764533234868357),(1416,1540278906820042759),(1417,14056941452306693111876),(1418,118761685926095),(1419,954864831465685016),(1420,141297445634072),(1421,309517654545131344502293340220),(1422,188590712333271746419787424953176948511978879460638853),(1423,85772108308504),(1424,3514711),(1425,2531625),(1426,7969930299079092543621),(1427,7969822195093232361605),(1428,41875225624684789955349676006919176325),(1429,972878684850667653),(1430,75566165760667020611018909),(1431,1017933924859789459),(1432,343041848540563921151085769570711130718348),(1433,132506252026009),(1434,1157526819530022964),(1435,1031434828002959497),(1436,63145550647122476797166260155119796292),(1437,1139536614974398628),(1438,10920981453922841731110),(1439,118759336771736),(1440,6789217066326523355284),(1441,3449161),(1442,86871619936280),(1443,1396180759832076326),(1444,140754468847838),(1445,257522056942897136030431387656),(1446,1139514621251829917),(1447,9334881263145278742681),(1448,9298240002969432588484),(1449,1396256636872384534),(1450,1139514621721690274),(1451,262463237744544753136515039236),(1452,102762421323924269040902169),(1453,7564070381167729320071),(1454,99136086640987943144554504),(1455,1860051520645808150),(1457,76171182104325592368906373),(1458,95668787273862),(1459,2109620690476213338361293927948305),(1460,9298240002966613729413),(1461,8449626715836416032917),(1462,15200626083974951534672),(1463,7932910683750807928884),(1464,7969930299079092478085),(1465,1153054011731607725),(1466,9445732860525622345887),(1467,1153045214430691535),(1468,139103590260905),(1469,77380550699847784177729740),(1470,101716705206406),(1471,3468379745757778223129),(1472,15167725703),(1473,2535603292889062655211326757535792),(1474,15385147560759206117436),(1475,140753462124734),(1476,14020088513050675388461),(1477,3514697),(1478,15385147558008279416877),(1479,12544240884268099321929),(1480,810733700538114069),(1481,3121493),(1482,309519165997544756919495245870),(1483,563000536660877337),(1484,563003285439946777),(1485,4612100396326377136148),(1486,122060220833990),(1487,567042432309113992829350510724),(1488,1126025815756857522),(1489,77380550699847784177467564),(1490,99135643779503741924089881),(1491,940937195820136431177092005973),(1492,12618969110132251762695),(1493,8855464086055177527368),(1494,3468379744108309454855),(1495,8412616116498780954676),(1496,828755249295843365),(1497,1022418282630906004),(1498,1030001779834429645858621652999),(1499,124826203092717423957786683),(1500,99136086609449551411879944),(1501,1387155418031357977),(1502,3547445),(1503,99136086609449551411879953),(1504,19275996696640531701683464855647207432),(1505,125909248548901),(1506,549698878387688027940367483020),(1507,102767402561834363275354194),(1508,98966247841844),(1509,851279847053607069),(1510,99136086627470547662479430),(1511,17247993968),(1512,12544321954009664102473),(1513,7464659662955549919968473066577928),(1514,990912328638914717),(1515,1031448573240516772),(1516,972891882211311751),(1517,8744603462786566275220),(1518,68915560935102388437680260),(1519,16980082797),(1520,140753461821537),(1521,2924841),(1522,8191327264454925795460),(1523,6937081795588855153418335517597778),(1524,2695449),(1525,17181425839),(1526,262463237486290336104581316612),(1527,111225344864161882050404425),(1528,62267206792470830632886324),(1529,111225344855139287552073769),(1530,10367592633716290650132),(1531,1017935026518900883),(1532,3481897),(1533,2433305),(1534,3210102802481169088534),(1536,130857051824305),(1537,7748474768760792842387),(1538,8302016732800453058632),(1539,8302021208909404094606),(1540,1153043561941557398),(1541,1080963426908545158),(1542,14295834808),(1543,1080961229026295973),(1544,1139528367697231896),(1545,12618104419006816870422),(1546,1139528367697362984),(1547,89464237222577360865640456),(1549,110512261243028),(1550,911196412728114770315634802768),(1552,8707894651365021622478),(1553,792725353370058887),(1554,76170222797047273213313074),(1555,15369609357),(1556,125907840344199),(1557,138548935098465),(1558,14295572633),(1559,4381515518200857899821476688994457),(1560,14295695513),(1561,138549069316193),(1562,13490389145),(1564,130857253396681),(1565,13490266265),(1566,65289410579971019784634500),(1567,93702598237101348761026566),(1568,8117553784115361456276),(1569,292183169190877664491053121558),(1570,15973785798),(1571,1711436585125765173),(1572,1711436585126027349),(1573,7674552683927042113669),(1574,1261083213888143380),(1575,1135017067729715261),(1576,4650267540636908862637352294073604929191690290),(1577,8449563658843288051844),(1580,1085491220020134033),(1581,14430052536),(1582,9334975842585274433676),(1583,123314603042287727034376258),(1584,1387177408733814804),(1585,990910679572783251),(1586,1085491220154384529),(1587,968373436358566035),(1588,8818358913334592659613),(1589,1396180759831846931),(1590,15100977321),(1591,972895731106496671),(1592,140754267390159),(1593,534850851692515054748392677392),(1594,972895731106570441),(1595,1153060607526084765),(1596,8117540287063797440645),(1597,262472306053458110236139733017),(1598,10330559509787341668357),(1599,7674750854955835465861),(1600,6383334645262242160775),(1601,109961632350233),(1602,8892344049661161619596),(1603,17181712597),(1604,1711506404651393084),(1605,1032479775865302696979031826468),(1606,564567156693471051244407005341),(1607,1711436585663029340),(1608,1711436585662906427),(1609,8707894651362471149736),(1610,881448370804924729784841445381),(1612,13134604256868827963428),(1614,1481698022776799240),(1615,12544240881519320178708),(1617,905324691513966727),(1618,8818561598410118725766),(1620,99135754491495030974652441),(1621,1026940575633997924),(1622,99135754568059523376398344),(1625,89464348029139843910148101),(1626,16174858406),(1629,10604380257),(1631,139104395952316),(1633,68916741670855888258367620),(1635,1017931176953036934),(1637,201218077605927),(1638,122057536118943),(1639,16175054945),(1640,1837515932202229766),(1641,89767022219441209998868516),(1644,16980476092),(1645,16980361406),(1650,1765458338164301830),(1651,999917328065151126),(1652,972895731106103431),(1654,1032479775865302696979031826500),(1656,564557484106178380711255556244),(1658,102266997989525),(1659,141302211068070),(1660,7969930301278451204229),(1661,972890232943943813),(1662,124258102870150),(1664,10604445793),(1665,7969930299079226695815),(1666,68916741666347340694356100),(1667,116011765661830),(1669,594278926672802243065335120008),(1670,972891882211819653),(1671,68916741666351189388239046),(1674,594274089530506590218685087880),(1675,77380144857950866581479569),(1678,64382089111547529435299997),(1681,999913480378695822),(1682,1974488),(1683,17181614281),(1685,37783101282034714451451940),(1686,107599010100150317097787465),(1687,13577312605488242360361),(1689,16980025513),(1690,7969822201690033627269),(1691,1860038328989499417),(1692,120411020517574),(1693,59156568563266547544185103954687098884),(1694,1949922),(1695,7969961814929628668051),(1696,13288988838),(1698,17181515929),(1701,9445872513900143747292),(1705,963885232645791878),(1706,12618126954048994861078),(1707,9297875169613139968124),(1708,1157556511042060466),(1709,16979927193),(1711,7969822189595405721735),(1712,972878684850651271),(1713,137453853073567),(1714,63145550647122476797166260155119534116),(1715,15973761121),(1717,2056430),(1718,16980517048),(1719,15839568036),(1720,1974456),(1721,6789108968389319204997),(1722,15839568068),(1723,16980361423),(1724,50781046352487109069176966),(1725,15973785697),(1726,7969952817077363474565),(1727,118211460276420),(1733,1080973868241920017),(1734,139103321890973),(1735,137454323122354),(1736,17181819070),(1738,8855432568010047725680),(1739,563012082606710825),(1740,990910679573217413),(1741,7969709596305850957959),(1742,26296571781038489540403204),(1745,1013431426018943123),(1746,8265145769249180598430),(1749,15369535652),(1750,8117540287063193264261),(1753,132506319446217),(1754,15168299209),(1756,140754267545822),(1758,1153052361591742654),(1759,1387155418031472669),(1760,129757741818061),(1761,124258707095718),(1763,9445818456959444689053),(1765,972895730502500488),(1767,1544799547535278102),(1768,140754468331679),(1772,132505044328614),(1774,17181352089),(1775,8117490733720444027025),(1777,972895731106570390),(1778,13577312605488242302993),(1779,846776247694598292),(1780,999919528296767689),(1782,1843384),(1784,8744729581171271827592),(1787,990910679572709459),(1788,1022438075987951764),(1789,1139536614974202029),(1790,9335137994716143583432),(1791,119311306506264),(1792,119302783664152),(1793,14429888665),(1794,1080983215097413656),(1796,1337633964676235286),(1797,37222785662573683495227334532046520345),(1798,14429790361),(1799,2150158272886700134584118252052486),(1800,76473007717332334281031812),(1801,111225344864159682557190192),(1803,9335047910074916995096),(1805,1031448572972146821),(1809,2150173130585465956269840052797468),(1812,119687567288493311217205314),(1814,990909029500002437),(1815,1396163717401845785),(1816,963883583378350217),(1820,123157382332441),(1822,31435797822528365793714184),(1824,12064553466461813907462),(1826,8191250689517163823239),(1827,999908531435200647),(1829,999903582089371783),(1830,95668787273879),(1832,534850247008262335703962157190),(1833,1017915781911224482),(1834,55616823417928518548480145),(1836,89464347903039054343864345),(1839,19275996696640531701769053591679967257),(1842,11363649245956354228265),(1847,99135754491495030840434713),(1849,1441214007326769193),(1850,14020088509751603486811),(1852,1441220607819104301),(1854,32038674249289998237229062),(1860,1783483730783223852),(1861,13577312602189103489072),(1863,1085491220019667089),(1864,8301958174457539494028),(1866,14020088513050675290157),(1869,14020088509751603200059),(1871,1010191111911895880212456988738),(1873,1711436585663037499),(1875,10920940892388331790341),(1876,15237542093418975084594),(1880,15100879001),(1881,119688268305299409180672066),(1889,99135754523020228232028167),(1895,810742502202318983),(1897,13577312604388730732585),(1898,105014904504479),(1899,1135026966690889852),(1900,140753462124766),(1903,12101532538946816909380),(1904,981897982156111924),(1905,1085493419445690537),(1908,981897982156013608),(1921,810733705034899477),(1923,1396214850732613663),(1926,76472823227379098217324640),(1928,125907236200617),(1930,981897982155915292),(1931,77380587633858429484122274),(1933,6678405983748827086872),(1938,13504412842718512398389),(1941,6789163014883583885447),(1942,15089819494548301324294),(1944,4056937533747773737196252050784328),(1959,6420241645857810899091),(1962,9335137992517053251729),(1964,423330872915607263595841219272227271393300),(1966,1851567),(1967,828761848983879828),(1968,6789217060828495454356),(1970,125353990062177),(1977,118759336312884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c32580a91af1 0x5c448083ef1aae 0x7cc0338079179a 0x25045a58845023a) (w 0x12ac5c781ef10ca 0x248c1a38c3513d6 0x79c4ae81a303ea 0x5bc50784db142e)) (q (w 0x28840598a3b134e 0x8c40884145828a 0x257461581a393ea 0x35ec4c881e70d4a) (w 0x283c0598347028a 0x5bc50786e702de 0x1de434b8be08167 0x1cbc2f6876c828b))) (q (q (w 0x174c1138a9483e7 0x186c27b8d750c6e 0x94457b8d708683 0x355c619434d8166) (w 0x15744b58c2b161e 0x5bc0f78a0e86db 0x21f455081a4879b 0x39540ef861b0a02)) (q (w 0x193c480895d142e 0x1f40fb81e702f2 0xdb44f58a1d1442 0x2cc491825115ee) (w 0x25041a6816f141e 0x7d450740b3879a 0x2ce059817982de 0x27d460582231945)))) (q (q (q (w 0xff42a5434d9682 0x5be0b78a0e86db 0x149c76b83ef1b85 0xf3626c86fd09ce) (w 0x20144fc80b30b51 0x1fe446c8c48879f 0xfdc300883715ae 0x129c251804f12de)) (q (w 0x19040b28cb3174a 0x1fb442088af0d7e 0x213c33582e70f8a 0x1ec1e2870b0ca6) (w 0x152e53d896e87ef 0x28140f48d8d126d 0x157c2b0c32b1362 0x159620684f302be))) (q (q (w 0x29fc23f859510b1 0x7c44b48ba509f6 0x226c5c58ad70b07 0x7c4259458b878a) (w 0x254c74788f48b33 0x13ec2c081e303e2 0x27fc1fb8a03078a 0x29c01845a9938a)) (q (w 0x12cc42d87af0f16 0x14423f813508c2 0xb7c4b48ba503d2 0x211446c816503e2) (w 0x219456b87cb0fea 0x1ec1e2865310d2 0x17e42b283f70b16 0x13cc206815f0abe))))) (q (q (q (q (w 0x157c2d489c513fe 0x1594279840d02be 0x189c74d8ae08063 0xf14329870b0cd6) (w 0x235c51888af1716 0x226c56b8a7f1132 0xb645ab864080a3 0x161c259880a814f)) (q (w 0x5fc3728445087e 0x1c2c0b081e30422 0x3ec03d83c50ca6 0x1e3c3e78f2d10ba) (w 0xb9417380ff01e6 0x1fd416f88471036 0xeac471865300f6 0x29c392830706a2))) (q (q (w 0x20b40fa89ff108e 0x194c03d87f505be 0x271447180ff01e6 0x8441b480a68423) (w 0xb7c4ff89c511c6 0x3cc329807b0fea 0xe9c32040a781fe 0x29c09c8241066e)) (q (w 0x29e3fa881b0ca6 0x168430985e51115 0x134c62c87850b62 0x23d4501893712a6) (w 0x7c41fb81e903c6 0x27fc4e280a70062 0x222a053c1f513f6 0x301c3c08b7703f6)))) (q (q (q (w 0x15c7aa8c0b0172 0x24dc4a985b3070a 0x7a40f1813311ea 0x944018816503e2) (w 0x26c40fa89fb00f6 0x28143e5861d0656 0x15c49b4031814e 0x281401880ef01f6)) (q (w 0x7d44fd8251014e 0xc630e832b1362 0x29e0fa856113f5 0xfdc42488690b05) (w 0xf144ff89c50062 0x152a07dc1f5014e 0x7ee32986ef1a5a 0x2e3a108cf2d19a1))) (q (q (w 0x34b42ca82d98dde 0x94430b8cfc85cb 0x11fc108804507de 0x21245d289c512d2) (w 0x3ee1e280fb0062 0x3ec314866b0b31 0x11fc17287f910b6 0x22744b48ba514fe)) (q (w 0xc40fa884910d2 0x1c2c4ff89c5014e 0x3492018c3c50ca6 0x11e434840a794ea) (w 0x11646b340fb855a 0x2c2c15f87010dfa 0xd2c2a985931556 0x36b46068c631142)))))) (q (q (q (q (q (w 0x16044d782510aa6 0xab607a8593125a 0xefc307806716b9 0x2aac07385570a2e) (w 0x1afc4588bc91686 0x164c15689ad0956 0xb9c07a866b0ca2 0x2522073c9af0b02)) (q (w 0x7a40f1892d0c3e 0x39c4d981db121a 0x1e444d740e7935e 0xf4c21b8122855b) (w 0x100468142e5857e 0x19c1df8bc086a3 0x10ec21a8617047a 0x1a8c1fd8db50c96))) (q (q (w 0x48c22d85a51dc2 0x29d447582e506a2 0x127c25584b1135a 0x3d433587050ca2) (w 0x1a8c6b34123935e 0x16dc2d286fd1dc2 0x2aac2ab85170a26 0x18a41df81f5121a)) (q (w 0x2e0c45786e91462 0x26540cc81230d7e 0x26bc07382ad1366 0x3d433587050ca2) (w 0x76c48640e785ce 0x21845a189b312d2 0x194435f88af1162 0x2282091c0f50cd6)))) (q (q (q (w 0x2a405682b11e9e 0x6c40db87ff008a 0xd941b483730f1e 0x3cc2c08eb30896) (w 0x29fc4bf80ef192a 0x28c4520884f112a 0x26a44db8965152e 0x3d433587050ca2)) (q (w 0xda40b584f8808b 0x18a444d805115ae 0xaf4326896f0c2e 0x8f41f780530d26) (w 0x190416f8ba50056 0x1fb442088af1966 0xb9c33587050ca2 0x1145c8405180f6))) (q (q (w 0x76c4868051109e 0x128c25789b311d6 0x2ebc09184ab094e 0x18744d489b7135a) (w 0xb9c07a87050ca2 0x38e40738943008b 0x23645824123921a 0x13e44368ad708a6)) (q (w 0xefc09984db19da 0x10f472889b107de 0x6841a8836d0876 0x1634258899511d6) (w 0x48c0ed855d1366 0x1c143288965093e 0x39c022840d01ea 0x30c17e85308247))))) (q (q (q (q (w 0x3bc21e81731292 0x13f457581e711d6 0x22bc54b840d03ee 0xd9436d83bf0d7e) (w 0x2e0c4ca819b0dd6 0x76c2ae89b30b1a 0x290451880450e0a 0x194417386bf115e)) (q (w 0x1c720d0c0f50cd6 0x26cc128877b0696 0x26cc2ac890d03ea 0x48c0d0890d03ea) (w 0x26ba022c0e7008a 0x34b2073c58d0326 0x48e33584a71562 0x2b2a0c9c3f11959))) (q (q (w 0x26cc0d0c4d305f2 0x6c60f881f511d6 0x38e2156c35d0365 0x9441a587170ef6) (w 0x304c19d42b182be 0xb963888a3f1472 0x331c5b5826712d9 0xbcc0568c81044e)) (q (w 0x26d430d8f5d16ea 0x26b436b87170c9e 0x187c22a85e70b86 0x3d439a89650ef6) (w 0xaac6b742f98a32 0x193c5ba89b5044e 0x179c17c89ad0716 0x2594013877b08aa)))) (q (q (q (w 0xac44c98735136e 0x23ac0fa89b301ea 0x24b40f1894903e2 0x187c4d742f983d2) (w 0x7a44a4892d05f2 0xbe60fa89b303c6 0x36aa17ec3e10a2d 0x8f4106879d0d1a)) (q (w 0x2d0c3f7825d1cb2 0xbe4486436d80f6 0xac448642f983b6 0x26e2158c99303b6) (w 0x76c48682f90362 0xbde17b85548363 0x1dec57881b10561 0x9ac236863c8363))) (q (q (w 0xac61ea8ac1086a 0x3d217cc3491791 0x39e0d889b301ce 0x6c44d982f90e35) (w 0x25240d8867c85f3 0xbe419f438b8be6 0x22842618cf8886b 0x13b426783ff07f2)) (q (w 0x259429d853f0e96 0x2dbc04b8dca87f3 0x26d402289b907f2 0xe2c17c8993086a) (w 0xf5c6f4823687ff 0xfe45b7809707fe 0x10d44da80451372 0x25e1c582f91326))))))) (q (q (q (q (q (q (w 0x25e04b82f9167d 0x26d411bc0451ee5 0x32a1ebc2f91326 0x6447683f988e6) (w 0x3944006840500ba 0x12b4033849f11d6 0x264c4b284210836 0x333c4dc43ff87de)) (q (w 0x21141ff8655080b 0x264c07384f910ca 0x26cc04b89ad05f2 0x2cd43a587070362) (w 0xf5c38d80f50e2a 0xe2c29d84d90a7e 0x5ca073c113135e 0x18e44768035007a))) (q (q (w 0x1bf41eb80e7077e 0x24341c582f90a76 0x11d443d8b50806b 0x36aa073c61b0c6a) (w 0xbe407380398072 0xd40b381b11366 0x3d439a8715166a 0x6ba073c71b121a)) (q (w 0xc421ebca490afa 0x15c40d68d8f06aa 0xf5e1eb85bd0ae6 0xf5c27585bd1491) (w 0x2cd407385d307c6 0x1cd438d871502ce 0x44c04b81b101ea 0xd40a6814916de)))) (q (q (q (w 0x1142024035921a 0xbe44c98035136a 0xd60d889b30716 0xbe401a815f167d) (w 0x25e0d88e38806b 0x10f40618c3b0041 0x8604b890d07b2 0x103402280a71371)) (q (w 0x8601089b509e6 0x24340108c3b1325 0x2432010c067012e 0x2fc2053c0971876) (w 0x7dc47580a10972 0x2a5c44186030b8e 0xefc1ee84f90a62 0x10ec21c8ac1093e))) (q (q (w 0x79c4a48707081a 0x163426d8097121a 0x6c44d980351362 0x100445040a181ea) (w 0x4cc0b986f5021e 0x136c42f8a390a4e 0xe2073c3ef0e22 0xefc077843d0186)) (q (w 0x28407384f909fa 0x25c48687070e6a 0xd44d8858d09b6 0xe607a81b11366) (w 0x1c6c38a89b9166a 0x25c48689b51a4a 0x19c01080a7135e 0x860538993046e))))) (q (q (q (q (w 0x296420980d70a4d 0x22b454b8a3909f2 0x7bc3498023115e 0x11417389b51af6) (w 0x1c1c04b807300da 0x844d684db0e22 0x26cc01a89b10b1a 0x1c6a010c0f50362)) (q (w 0x25c4868021153a 0x2aac54340219ee6 0x19c01089af03de 0x25c48681b11366) (w 0x38c45c08cfc8043 0x97c5e18b5c806b 0x22e445887f51686 0x186c6bd86930046))) (q (q (w 0x840d889b30caa 0x2a7402289b505ce 0x1d32010c097121a 0x79c01c894902d2) (w 0xf641ea89af1dc2 0x35ec351875f0692 0x1144da87151366 0x6c404b890d153a)) (q (w 0xa9c2368c2e8073 0x2866d58d7516a2 0x3d439a861b0072 0x1144da86ab0692) (w 0x26b404b890d153a 0x1c6c4968f730042 0x860d889b303de 0x17241848b5318a1)))) (q (q (q (w 0x4246ce85c70b96 0x13e45888603005e 0x28e444483c114b2 0x22b445b881b152e) (w 0x1a4c01188b9115e 0x12ac17381ef1af6 0x1c1c0af89ad1352 0x6c44d980f50b1a)) (q (w 0x1c442ab89af09b6 0x1874010854d1362 0x29e0ef82988073 0x842a680391372) (w 0x180c24f8b728073 0x51444185c71daa 0x26e454b8ccf0d2e 0xe44da8045171e))) (q (q (w 0x79c4a489ad12ca 0x155c4d7858d09b6 0x26cc010854d1362 0x33f201cc0f50362) (w 0x7dc47581a50926 0x24b4550875f0eae 0x7bc0ef861b1af6 0x1de44dc8045136a)) (q (w 0x79c4a480390e26 0x842a681b11366 0x104456a403984a2 0x220454b8a3909f2) (w 0x11626d86031106 0x30e07580e90e05 0x252429880e783a6 0x1d743af875703ce)))))) (q (q (q (q (q (w 0x26d430d8d7b0a02 0x9c3bc89b90c9e 0xe44c98a9d0e2e 0x15342ab89b1135e) (w 0x6c44d98735136e 0x9e4d6802101ea 0x1a4c697836d1161 0x195417384ab1af6)) (q (w 0x25e04b890c8073 0x1c141c74027804e 0x9c2ae809681d7 0x46c45f40218042) (w 0x25e0c281ae804f 0xad207ac4df0439 0x42611f881b0fea 0x44e2cf85af1115))) (q (q (w 0x1db20b3c03113d9 0x28e41d841a58e5e 0xe5c74441b19462 0x1f7c3dd810b116a) (w 0x876016821f0fc2 0xa7416583471529 0x61c0de80c905ea 0x27f40548775035e)) (q (w 0x5ec6cd814d0cca 0x47c0dc898102e6 0x52c33241bd8aae 0x17d465541b98372) (w 0x6e40e781d70312 0x260476a4237815e 0x17742f28caa8533 0x17c42f58caa853b)))) (q (q (q (w 0xb54063849c856b 0x186030805f0d52 0x3102063c0830379 0x7d450342d58b4a) (w 0xe2e057829d05f3 0x2a41c582371235 0x15d40878c02846f 0x70c655828d10a6)) (q (w 0x260405e80bb0172 0x246c0dc80af015a 0x8da1c5c0a90716 0x8de056838b0532) (w 0x63418781ab06c5 0x32ac14688530e66 0x260405e80bb0172 0x8dc05480af015a))) (q (q (w 0x32ac0308852831b 0x75c0c48185051a 0x26040c681d5107a 0x8dc05480af015a) (w 0x1864c080ad1daa 0x6365038b99142d 0x43c48d85a71b46 0x45c4f881150042)) (q (w 0x2acc16e86788357 0x32ac0d58bd4846f 0xfaa0d5c0e1017a 0xa34155847b0866) (w 0x1834162835301a6 0xa666d184c90366 0x31721a9cb990041 0x281c1a98a17169a))))) (q (q (q (q (w 0x27c448d81ab0532 0x260408b810f022a 0x2ec05e818500c2 0x20ac30141ab839a) (w 0x285417384ab040a 0x19b43c78e29199e 0xc044e68a1109b6 0x27f42a68be48533)) (q (w 0x26845cd81070532 0x246c04e809b13ca 0x11ac4f880d31732 0x3544c0845d0b6e) (w 0xd8e6d18a070b02 0x94e5de82530a35 0x1c2414c83c110d2 0x2e6c083871109b6))) (q (q (w 0xe3e1a48e548717 0xe2c4f2855d1611 0x288c4fe838f1342 0x6744f88b991236) (w 0x285c50383631956 0x2d342c08da30042 0x6bc1b28bcb058a 0x2ec0e681ab035a)) (q (w 0x3540308981017a 0x32aa0d5c393030a 0x15b4067846b091e 0x26040d681af058a) (w 0x2cc400389fc86c7 0x744030829d056a 0xd4c50b42b593e2 0xad42d885bb140e)))) (q (q (q (w 0x1840e883630352 0x132414e41a993e2 0xb1406781f5140e 0x45448d81a90366) (w 0x7441b18117021e 0x61403089810356 0xbe425e8da28353 0x246c5e281af019e)) (q (w 0x6e40e381cb01b6 0x61403089810352 0x2f42f281d48353 0x6bc0fa8a071b46) (w 0x1840dc80db1236 0xcea0d5c1a9030a 0x8fc40d848b072a 0xc045138acd10e6))) (q (q (w 0x29320dcc4db0e22 0x96427c8ad50822 0x83c43488730fda 0x211c19a848b171a) (w 0x2eb41ca8397074e 0x41c0dc84db0602 0x29320dcc7091736 0x13e456a8603081e)) (q (w 0x136c4348873111a 0x2eb43ca81b904a6 0x2e6c1c781071342 0x2734508871109b6) (w 0x2e6448d870901aa 0x27f206ac301140e 0x27c42e380d50be6 0x368c655845d0b6e)))))))) (q (q (q (q (q (q (q (w 0x74c1b285810ada 0x285c5e58021017a 0x6140e780bb169a 0x179c50340d59302) (w 0x43c4f8891b1732 0x285c06a81af022e 0x2ec5e58b4d0042 0x26040d581d3039e)) (q (w 0x3560d4818500c2 0x246c6d185bb0319 0x43c05e8cab13e2 0x73c2b68021022e) (w 0x6cc52f81ad03a6 0x6140d480d501c6 0x16469140d580c2 0x2f425e80cb053a))) (q (q (w 0x1662d085b11956 0xb1435186fb0145 0x5640eb877b14c6 0x214c0488093011e) (w 0x260414e80cf178a 0x32ac05e84bd0196 0x146403085a10b62 0x38c5cb802081c7)) (q (w 0x246c2d98a170b02 0x33c5e28853011e 0x12f40658981053a 0x16842d88cab017a) (w 0x1c0424c40e380c2 0xbdc2a380a30dfe 0x23c0ea883d034e 0x2f1442980910126)))) (q (q (q (w 0x32c4c0829d019e 0x16c465580bd097a 0x28a087c0610b42 0x6fc17b85e10e02) (w 0x43c16281ad030e 0x38c4fe8b970042 0xcc04980911236 0x285c2c08853011e)) (q (w 0x33c5e280cb0b66 0x32ac05e8061097a 0x26042d8829d0b42 0x2fb2019c06100b2) (w 0x51c43f40598612 0x281405989f88147 0x38e362829a8197 0x2cb2087c697049d))) (q (q (w 0x17a43a5418d8bba 0x6a630d8a2a834f 0x248a0d5c27f0d21 0xf7c34741b9879e) (w 0x8d430d8dab0c6e 0x1a3c23a8a94837f 0x2f6a0e3cc930402 0x72e51486370556)) (q (w 0x36ac1948325036d 0x804347847508e2 0xa340c5817c83a3 0x8c423a8c29036a) (w 0x35d46d58b510402 0x231c27c80ef077e 0x386c2c684db0e0e 0x35d20c5cbcb0c36))))) (q (q (q (q (w 0xf6470d832914d6 0x6d638d861b0f56 0xa762048a2b19d1 0x352a155c3110f3d) (w 0xad65bc88d31bfa 0x1b520cbcdfd032d 0x8cc64942f79802 0x2d4434783e70c6e)) (q (w 0x9fc126840b089a 0x186c02686470c8a 0xf9c2378340809b 0x2bfc62942f998a6) (w 0x721a9c61b1e22 0xf944ee4363965e 0xe2e30d869f16c6 0x2e6c457844712e5))) (q (q (w 0xb9c1b889130046 0x247a1ebc9150b1a 0x13bc6c743eb973e 0x1a3c64943ff8e5e) (w 0x1e240e38902880b 0x372a0e3c0211732 0xf8c00944118a92 0x6962ed81a487c7)) (q (w 0x27ea209c01308cd 0x1ccc5d04421800e 0x10de1248d40886b 0x106221fcb930aa1) (w 0x2d72222c66b0c9e 0xf2407e821b1082 0x1112038c64f00e2 0xef210dc58d09b6)))) (q (q (q (w 0x178a22acdad18c6 0x1634222445b8ca2 0x226446c897e88f3 0x237a23dc86515ae) (w 0x1bac57a449d85d2 0x12b61b887090de6 0x193c1e2847b0c01 0x10fc5ac447b8cd6)) (q (w 0x24ea21fc66b0b2e 0x2b4460844af9b2e 0x24d400389368987 0x137e7968e9e899f) (w 0x2482275c5570d41 0x79c4ad84eb03ea 0x259a275c1f711fe 0x203444c858d05b2))) (q (q (w 0x221216cc80f15ae 0x127c6bf45318326 0x11e41e288108a77 0x163462d89130aa2) (w 0x152e48d87050cd6 0x155655e86ef125d 0x1c145188a411ac9 0x1bf41a745618cd6)) (q (w 0x278c2a48a8c8acb 0x22441ed8b708ae3 0xf1420f457386a2 0x107e48d89130ca6) (w 0x15d6383870513e1 0x15f61018697170d 0x3cb442e84610965 0x2e944b48ec307e2)))))) (q (q (q (q (q (w 0x2b5c422889911b2 0x160e0f8865310ca 0x2264212806d03f5 0x7ee1e28653108a) (w 0x2df45b281ab0da5 0x192c13285028357 0x194c10a85548b17 0x16ec4eb4555878a)) (q (w 0xb3c4f045998b4e 0xbc45d145a793d6 0x296c6cc427f84fe 0x40405283a285e3) (w 0x2a445d48164814b 0x161c51f8a390f92 0x2e5c403880f0b2a 0x136c09d8101146a))) (q (q (w 0xe8e00380b306e2 0x2ba425183f30fc5 0x19ac001807b08b6 0x136c22285870b2a) (w 0xaa2d4c0070166 0x1c1c463402b85ce 0x1fda2d9c0070166 0x4243fd45bb87ce)) (q (w 0xb6418188690512 0x1c1c3298215171e 0xa243fe45bd8602 0x224c5de8109176e) (w 0xc043838967113a 0xaaa084c2150ca6 0x12b423d42ab801e 0x170e080866b06e2)))) (q (q (q (w 0x1b322e6c8471085 0x314c7888191006e 0x29720c8c61b15ba 0x2df432586c90592) (w 0x145c096834a8bb7 0x20c1dd45dd9c5a 0x2ce2041c173004e 0x19ac3828a311482)) (q (w 0x13942a1850e8777 0x4ac7af8b408bc3 0x12e0258a908bc7 0x10dc45d82ed1315) (w 0x88c5a087310492 0x88e14085e30256 0x1a4c176cd6b0ee1 0x180c35a83930b8e))) (q (q (w 0x205444188af1c5e 0x126c64e85308bcb 0x112c3ea81810f46 0x7ac0f285cb1c52) (w 0xc541e186eb1886 0x311c3308b050336 0x17945208afb0776 0x12ac335864f00e2)) (q (w 0xc0409d87110006 0x263c3498b6c80e3 0x6c445641e59ace 0xd1411141b1915e) (w 0x88e1788cc283d7 0xbf60098a5b05f9 0xbb635185f505d9 0x2d62db80b5036d))))) (q (q (q (q (w 0xcb418ac6ff1eb9 0xf0e1a2812b1682 0x2fba24dcccd0699 0x27c453c866b0c9e) (w 0x188c4c188688a63 0x247c0f086848bcb 0x17b42fa839d1daa 0x79c6678145120a)) (q (w 0x17e4140855f1242 0x248469284f30a32 0x28c0ba435986b2 0x3bc6b08b270147) (w 0xc041b887591736 0x13cc39a8a710042 0x179458d45eb8692 0x27722f2c707171e))) (q (q (w 0xd04280846708de 0x3bc2f28a150c36 0xc041b887591736 0xd2427987350626) (w 0x17962f5855d13d2 0xd4e30d850106a5 0x4741c78f2b10fd 0x256c1a4893f04da)) (q (w 0x840fb81ef11fe 0x79c03e895b0bca 0xd643bc8a191242 0x9b628c84db0b1a) (w 0xd664908c2d13ed 0xe7448f81e10a05 0xd2468085ed0bea 0x1a5c6b88ccf028a)))) (q (q (q (w 0xa0413683590ef2 0x324133838683c3 0x7dc46f80b105ea 0x1d9c1ce8ed5039a) (w 0x7362fa85ed123e 0x21fc06281171bf1 0x21404882af198e 0x11ac236826704d6)) (q (w 0x2b7406780c908d2 0x21605887171a4e 0x7bc07681171205 0x331c1de86ff0dfa) (w 0x3552058cd27044a 0x73c48d88cd0266 0x2e46c78a3911b6 0x223c1aa8807177a))) (q (q (w 0x4a408b81b30636 0x2a540c380ef0a0e 0xdc43848735051a 0x18fc52840c58042) (w 0x6bc058850d0a0e 0x21464081c90386 0x2bc062828305e6 0x1aac39a87110a32)) (q (w 0x241456e80210602 0x16dc2e3871503ce 0x1d8c0fb88df0c62 0x247c0e68be10d4a) (w 0x146414085ed0bea 0x78469381e7120a 0x1b7410e40858e2e 0xc17183a705ba))))))) (q (q (q (q (q (q (w 0xefc2a240b19036 0x16dc1478515043a 0x247c34986f90e62 0xe4c1768be10eda) (w 0xc6407780b1040a 0x20b440d8bbd0636 0xc0448e82510502 0x2b7401083710e12)) (q (w 0x18c40ce81ef010a 0x244c25581e7120a 0x31648a81e11a4e 0x3b60a183f30a45) (w 0x246c30d81df1841 0xbc0128b5d0c9e 0x1aac07784f70f6e 0x308448d4025922a))) (q (q (w 0x1c8435d88cd0cd2 0x2f843b686930dee 0xdc4102839305da 0xbe69389130956) (w 0x9f40bf87250f65 0x2d1c12287e50f9a 0xbc17183a705ba 0x201c5618a3f104a)) (q (w 0x161407680250636 0x236c49886030b02 0x2124439888d1172 0x7bc318819d018a) (w 0x247439a871104a2 0x841b887090602 0x12ac0f3890515ba 0x2140f08d271226)))) (q (q (q (w 0x19c411b4025922a 0xb8c0cd8c910cd6 0xdc438480030bfa 0x42a0bfc5c90b96) (w 0x163f487bd000a 0x112c79286710d75 0xc6401680051156 0x209451f8ac30636)) (q (w 0x6640ce802f1046 0xc0438882510006 0x79c48283710e12 0x21469389130956) (w 0x5fc45c85c90b96 0x8448a802511b6 0x7d40f0891d15ba 0x7d406281f5163e))) (q (q (w 0x22cc43586ba804b 0x7bc46b80b1000a 0x1c442c8867115ca 0xc6c18c802d1036) (w 0xdc41808709177a 0x112c0f78004805f 0xc2e585c9005e 0xc6c18c802d1036)) (q (w 0xdc41808709177a 0x24415180aa800b 0x6bc6408185111e 0x16dc05784f7152a) (w 0xbc176891e805f 0x2c40ce82050726 0x7dc46f81ef0c62 0x2474355873504a2))))) (q (q (q (q (w 0x3c1c4828319122a 0xc4c40d81e1105a 0x1c245de831b01de 0xbe0fa83710602) (w 0x66c37585fb0a41 0xfbc48d866b119a 0x27c21e843b07b2 0x12c453c891311be)) (q (w 0x21648a849f0956 0x3a42bf85a50c61 0x1d5c11584e71b1e 0x77c31b8c210eba) (w 0x19ac48d861b049e 0x7d448a81e10cd2 0x198c21d40ab804a 0x23412584390c96))) (q (q (w 0x2512062c4550802 0xefc34986a30a8a 0x246c32786288217 0x42e1df810b1af6) (w 0x1aec1f7817f0a41 0x359c12586930c92 0x143c09486fd111e 0x314489810b0a2e)) (q (w 0x2ac56486e90dd6 0x227445c88db010a 0x1c241b8802f10e6 0x1c445388c630042) (w 0x16042c98903123a 0x2160fa81e1122a 0x5fc55983f10a41 0x161437582e305ba)))) (q (q (q (w 0x66c6238ac90d76 0xc01788b90156 0xf0a062c4ab0e22 0xa040f789031796) (w 0x3161b880c4830f 0x237c44782d71041 0x241c09481170d7e 0x34f448d8df90c9e)) (q (w 0x1c4c08586931af6 0x164404286e9018a 0x66c39f819d0b02 0x236c48280ab0c62) (w 0x79c439889d1172 0x24743848371005e 0x962558025122a 0x66c075858110e1))) (q (q (w 0xf0c21b836507de 0x193c4818d1d0256 0x1bfc30b866b03de 0xa046bd8d3d1236) (w 0x1a940c340c5868a 0x241c46f40c5818a 0x241411581eb1236 0x22cc31881e70bc6)) (q (w 0x841a280c511ae 0x245428c8913004a 0x240c55d8b44804b 0x2b942c08593010a) (w 0x8401788db0156 0x2454012855314e2 0x24642978917004b 0xbe48a871b0a9e)))))) (q (q (q (q (q (w 0x1c5c01787730371 0x782042c7171632 0x2141678923005e 0x1c6c48b854f1232) (w 0x3492017c9150a5e 0x21635581e11c02 0x2bdc1c482cf1bfd 0xd1448a8251010a)) (q (w 0x2ae42a8916810b 0x542062c915059e 0xbc45a2810b8be6 0x24542728b151206) (w 0x4448b8e0103de 0x31457b80250692 0xd1412880851242 0x1e4448c40258692))) (q (q (w 0x961a48915004a 0x28e418d80ed0765 0x22e44568bbd000a 0x2162a285310792) (w 0x1e52062c0250e2d 0x2a144238143005a 0xcf439c83190636 0xc40d8bbd168e)) (q (w 0x1e3a016c7110602 0x1fec1e4893101da 0x25fc15b82e302fe 0x236c29886bf188e) (w 0xb4439889d1172 0xc4f8866b0c9e 0x12ac4f983710e12 0x2bcc07340ed94f2)))) (q (q (q (w 0x14043ae875f0eae 0x8f4076861b1af6 0x79c4a8854d0626 0x380439a8d7106b2) (w 0x30b4062877b13de 0x762094c025005e 0x2bcc02e81518186 0x331c3ae875f0eae)) (q (w 0x186c6bd85010f3a 0x15343bd89ef1ae2 0x17661689510aba 0x1d743af814b1c89) (w 0x153469e8649198e 0xc04042417f8aba 0x1c444f983710e12 0x29e44f881ef0956))) (q (q (w 0x2c40d886be810b 0x1b7418c831b066a 0xc040018bbd000a 0x12ac38883710e12) (w 0x1632781ef0cd6 0x227421182730c55 0x3ac1e480051092 0x1a4c15e864b07de)) (q (w 0x193c0bf8617010a 0x1744f880ed0cd6 0x12ac0f389510252 0xc4c1288e0114f2) (w 0x35c41ac89f30e12 0x3143bd89ef0e6a 0x1c6c012802f185a 0xb5c1384005804a))))) (q (q (q (q (w 0x22bc21186bf00ce 0xc5c10685611082 0x1bfc5d983ef1bce 0x2d047ae8249086e) (w 0x193c0f78aab126a 0x2c1c4f784ab0cd6 0x944f881e10042 0x27bc5388a791c02)) (q (w 0x140108915160e 0x1741a1835280bb 0x1cd40088025122a 0x29c453c840d15ba) (w 0xba002c0050042 0x94002802f985a 0x96012802e800b 0x9448a8d5b13f1))) (q (q (w 0x2c1c0ad4005800a 0x2ccc5014025868a 0x98c482402f922e 0x248401485c70bce) (w 0x9401080111d62 0x19ba012c02f000a 0xd246b840298e0e 0x9448c8a0d005f)) (q (w 0x24e409b8c1a804b 0x29c4010823b112e 0x19ac32789e314fa 0x136c48c83490c3a) (w 0x176504800500fa 0x173c2e883f31c1d 0xc13184b51386 0x51c1de40858602)))) (q (q (q (w 0x2144aa81d30296 0x8422e80c306e2 0x119c3af875d0eae 0x93c1a98c3b14fa) (w 0x281c30d871b0a02 0x1438384f300ba 0xa5448c83491412 0x94355873513f6)) (q (w 0x2165478ae480bb 0x247403e864f11c9 0x2c6002877b0cfe 0x240a062ceb1122d) (w 0x2c406240eb9d62 0x2daa058c02500ba 0x3b61a08b75044e 0x270c2c089050bce))) (q (q (w 0x1cd400884f31736 0x841b880050e0e 0x186c7ae8aef0cfe 0x16c420941298ef6) (w 0x4a407783410b42 0x77c577839101d6 0x1dec33f891b0c36 0x8418080b1018a)) (q (w 0x1aac39a800509e6 0x246a058c02500ba 0x29f448e89170112 0xd1456e8b0706a6) (w 0x1427980b114e2 0x17401286ab0e6a 0x304475889fa804b 0x13cc012816f000e))))))))) (q (q (q (q (q (q (q (w 0x38a40224025800a 0x111c10f89e50fbe 0x1c1c00189730f62 0x16341b88b9b020e) (w 0xe5c2e58b9480bb 0x209444182050c06 0x19c435886af00ba 0x1f439186730cd6)) (q (w 0x323c3a08c910336 0x163438382510006 0x824714405d86e2 0x12ac1e08b11008a) (w 0x18941df8dab13ca 0xc6403e84f9041a 0x2ef451c8ea90ad6 0x17446d88cf11aa))) (q (q (w 0xc041b88b9b03c2 0x1c442c687070006 0xbd202ec00509b6 0x8a419782770616) (w 0x95c537814710fe 0x7dc47840898136 0x3164a780890163 0x7dc4ab808911f1)) (q (w 0x231c07780c5088a 0x163438388d50ad6 0x5b4541408989b6 0x1144ab85c71ac6) (w 0x1c8433586af1756 0x323c3a0819b00fa 0x35c40f083530112 0x1cd41a4801109e6)))) (q (q (q (w 0x142c681e70e0e 0x157402e802115ba 0x284a022c02515be 0x111449d816d062a) (w 0x13cc6b881e106a6 0x136c2c687350692 0x3cc2044cadd000a 0x253c6278a25156a)) (q (w 0xd941ba80890d3a 0x79c02e8021008a 0x1cd456f855d0692 0x2da44fe4045804a) (w 0x22639a86ab088a 0x119c1a082f913b9 0x111404489fd0c36 0x1cd42798301184a))) (q (q (w 0x841b88b9b01de 0x146a044ca030b1a 0x20545de833d1762 0x13d43a08b8511b6) (w 0xc0438386e50dd6 0x4cc044858d1736 0x23d404d802f02e2 0xdc45cd80ef03ee)) (q (w 0xbe2c683490042 0x24dc47a826f0221 0x34ac0f781f7041a 0x13cc501835313fa) (w 0x2b7456787350692 0x114567802f1ae2 0xd240128011000a 0x2a017cadf0aba))))) (q (q (q (q (w 0x356c065400b809e 0xbe00284f3005e 0x9d40fb82f511bd 0xa1c1248437085e) (w 0x29c41a2855f069a 0x1aac0f389050022 0x304449185f903c2 0x245c012800509e6)) (q (w 0x189427c4045805e 0x23545de856b0632 0x1c1c3358ae511b6 0x28e4516408986e2) (w 0x26e46d88cf1036 0x1ffc71482431599 0x324457286730ce2 0x20e43c581430136))) (q (q (w 0x22432b889f1146 0x2e6c20680f7020e 0x84180837100ba 0x94400181e1008a) (w 0x245c26d891d00fa 0x3044491858d0e0e 0x9400284f3005e 0x96012802f0c62)) (q (w 0x35c4490864f0a95 0x151c48c8913068a 0x23740c8891b14e2 0x140128e0309e6) (w 0x1163c58ce4805f 0xd140178adb1245 0x2d32017c0251c06 0x15e43a8852d086e)))) (q (q (q (w 0x1763b987291516 0x16342c789231206 0x16040088025000a 0x3145448918818b) (w 0x2a2401240c5804a 0xcec005833881d7 0x27c208400b8602 0x36ac48d84451226)) (q (w 0x2c37284f9077e 0x17cc46f8ccf1242 0x79c68081f7041a 0x206c5de856b0632) (w 0x1c3c18088db11aa 0xdc45cd80eb1232 0x14640178021018a 0x2a094c005004a))) (q (q (w 0x244a005c81b03ce 0x19ac5c7892106be 0x13e41df8d751236 0x1b84375800b10d2) (w 0x4a457287410cd2 0x2e6c07589190e1e 0xbc01080c506e2 0x2e00280250a32)) (q (w 0x19ac3758bc71235 0x236c57287410cd2 0x4a61b8870f10d2 0x19a43358d6f1235) (w 0x244c29d86b482b7 0x36ac48d84450112 0x1dc434984f9077e 0x24142f987210dd6)))))) (q (q (q (q (q (w 0x22cc46a856b0732 0x8340ad8ae511ae 0x1c3c0948bbd0632 0xe4c0a289210602) (w 0x1401283710016 0x8406280eb1232 0x24c0854089805e 0xbac2a4841111be)) (q (w 0xefc1e286251226 0x5b60088025000a 0x175c1d384890d75 0x5b45008c5f1486) (w 0x2a1442387ff109a 0xe541cb891d0006 0x23542b58399120a 0x56c57288d71166))) (q (q (w 0x4a45de8319041a 0x51449083010e1e 0x14641b8800b0726 0x3ac48c8005004a) (w 0x2240178021018a 0x1a3c14785c48113 0x186c6d5863708e2 0xc6410680891236)) (q (w 0x5144908129177a 0x2c1c98397072a 0x2e6c08380eb1232 0xc04128873506e2) (w 0xbc01080050e1e 0x336a002c0c5123a 0x2e2f4879f06b6 0xbe3438dc114d9)))) (q (q (q (w 0x226396830f1b1d 0x17470b85ef1aed 0x2b4448c80110c62 0x383401280051246) (w 0x53c43f4005804a 0x17621089ee804b 0x8cc1948e9108cd 0x186c6ba86370ba6)) (q (w 0x37b44fa868b018b 0x742075c77b15de 0x3423380c50d16 0x2a246f68aef194a) (w 0x84481824f0ef6 0x1e441b2837106ea 0x14355861b1232 0x8340ad40c59246))) (q (q (w 0x186c03a88a517a6 0x244c32a82e70d56 0x209c3f780051216 0xc1203ac8291166) (w 0xf9c234825f00ce 0x83411982310ba6 0x1aac334815b1aea 0x242c489865505ce)) (q (w 0x1d441387ef000a 0x2a7c349824e80eb 0x1aac41488b300ea 0x1448589130caa) (w 0x104c5e580ea80eb 0x77c3bd81a50d4a 0xe4c1cc824f120a 0x1e4400880750756))))) (q (q (q (q (w 0x242c17386ab0c36 0x140908923000a 0x25cc0bb819a80eb 0x127c28240eb9482) (w 0x7b4697890511be 0x309c07588af03ba 0x329401a800d08ce 0x93c0ef8a890d26)) (q (w 0x195403a89030b2e 0x186c3c889151226 0x248c002890b0d56 0x1d648c80c51286) (w 0x186c03a82031241 0x2dcc07d82ac80eb 0x131c28185b10d9e 0xc9c37b891f0ed6))) (q (q (w 0x1e14101869708ae 0x24140ee8902818b 0x131c16885e7018a 0x1bdc48f876b0ed2) (w 0x80c34b8457064e 0x1d448c80110f0a 0x5042218e72818b 0x171c2f389050732)) (q (w 0xe4c0d240fb8e22 0x12f42648291123e 0x160407d8611093e 0x245c46f84db088a) (w 0x1944335854705d2 0x1dec5778913078a 0x14485892105ce 0x1a4c39087d681f7)))) (q (q (q (w 0x2412090c76f0eda 0x3b4c1cc849f15ce 0x150441288af0756 0x2bbc48983c501f6) (w 0x194433582e70ef6 0x3ee002890b1242 0x245a094c3970d05 0x1ea430a81418a8e)) (q (w 0x25bc22286010b02 0xcdc039806d01ae 0x1dec341823f04ba 0x1944335891d0006) (w 0x120c24f80051216 0x20541ba8d97094e 0x3b4c24181290fda 0x22bc015866b0ca2))) (q (q (w 0x246c07d837306d2 0x24743c8891500ea 0x31449082e71246 0x53e48c80051216) (w 0x24640a78a7d0381 0xce412a841e829f 0x22e4458881b1686 0x194425184871da6)) (q (w 0x5020b6c9131236 0x127c0fc861514ca 0x9747698907082a 0x20645fc88b31642) (w 0x1f6411f8339102e 0xc0b687f90d06 0xdd41b4837305ce 0x16045568c4901f6))))))) (q (q (q (q (q (q (w 0x1b8c37883bb0b2a 0x2bbc48983c50c52 0x194448e8a410ef6 0x248433580051216) (w 0x1c1c03a891b018a 0x24643c889151246 0x2a920a0c14f1462 0x1a4c0a083930732)) (q (w 0x12720a0c9190ef6 0x179c48f86110992 0x6940b5890508fa 0xc1c983970732) (w 0x213a0b5c581123a 0xcec19c804f01ae 0xac45c881b02d6 0x85c37886e30282))) (q (q (w 0xf141dd8aad0c52 0x28c43bd8aef1226 0xdd41b98369029e 0x365c335865101f6) (w 0x1d448d80c51242 0x1448589230e0e 0x13e48c8791122a 0xc19d8059066d)) (q (w 0x13c3c884c280eb 0x1a8c6de404f9232 0x1c1658950818b 0x122c07b831a81af) (w 0x23dc6f288b9177a 0x1a4c5508c270a0a 0x77c209803509fe 0x365c503861b009a)))) (q (q (q (w 0x282418080d906e2 0x5bc38384db12aa 0x19544fd89ef000e 0x8207dc99f141a) (w 0x155c2be80fb1bba 0x1c542a6855d14fa 0xe541cb839303e6 0x13c0ed839912aa)) (q (w 0x96c5d94141800a 0x13fc2058bcb0dfe 0x23dc08e8a6f1572 0x16042cb82e91272) (w 0x281c1e284450cd6 0x27ec26d8955133e 0x391c725879c829f 0x13427f875d02d7))) (q (q (w 0x1dcc0b7814f0c36 0x25541768779141a 0x186c652414f93de 0x1d3450387710296) (w 0x232449c872f0bda 0x844c2837101f6 0x27ec4f784db029e 0x157453e85570e26)) (q (w 0xe5c4cf83930a9a 0x5bc1cc8955072a 0x5043bc8a0d0ee6 0x14027801103b6) (w 0x52c08f80e681f7 0xd601a84ff1b36 0x75c00680271489 0x30a073c14d0216))))) (q (q (q (q (w 0x5b637a81d3137a 0x5a40a38b1d1879 0xd438d813702da 0x1d3450541378c36) (w 0xd409b8c290296 0x43ae875701ce 0x186c38d81df049e 0xc4c1b888c9140e)) (q (w 0x1dcc0b78955133e 0x82000c779141a 0x50407d8001017e 0x141c981db0732) (w 0x5ba01ac04f0022 0x28345038d971516 0xd1c010899f1a4a 0x195435b40e78e36))) (q (q (w 0xcfc31b89e30cd2 0x1d1418c89fb041a 0x20a451f8ac31166 0xdc43848823104a) (w 0x1d7c0b78001040a 0x1c541278a8b0d26 0x8418080e70c36 0x2834173871b068e)) (q (w 0x2b4a000c99f1a4a 0x36ac31b84ff08e2 0x83430d80a703be 0x267c7328319140e) (w 0x27ec003816f0e0e 0x281a073c30113de 0x80c08786170212 0x22d43ca89c9141a)))) (q (q (q (w 0x201c5618a3f104a 0xc0406c866d01ce 0x1c444cf8a090006 0x1c0b7870709b6) (w 0x150206cc9ef13f6 0x272a073c66b078a 0x2c342518673060e 0x53c60e86b71196)) (q (w 0x93c075875f0d26 0x22cc0738a070e2e 0x208c4128829147e 0x283417386551ce6) (w 0x36401083471ae2 0x5bc4cf8a090006 0x3664fd89ef000e 0xce412f807316ad))) (q (q (w 0x1cec17440eb916a 0xf1c3ed84f903f2 0xce411f8b570ffa 0x1c4400188b51196) (w 0xdcc1ba870709b6 0x265c0fc40fb86d2 0x2d5c3fe89310fb6 0x9640398079047e)) (q (w 0x20645fc8b2104be 0x290431380fb102e 0xdd43838003152e 0xb9c1b983690caa) (w 0x20543f680ea81f7 0xbfc173865501f6 0xccc6f38a0d041a 0x24e41a3811d1ae2)))))) (q (q (q (q (q (w 0xdd41b983690042 0x5bc06c836506e2 0x27ec4f78711000e 0x15342ae8a7d0aae) (w 0x13c00880030002 0x144cf8a09006a 0x960128be48003 0x602781db0001)) (q (w 0xd630d80bf0141 0xa0c188404f87b2 0x2fc3458ece8143 0x35d46d58b5109fe) (w 0x2f9206cc61b03be 0xa6a012c0250292 0x3ae18280d30d16 0x16f207dc23117ad))) (q (q (w 0xc2aa866d0412 0x163426d87110602 0x376404581aa8213 0x22e34c84b707f6) (w 0x235a082c1050aa9 0x5742a8848903f6 0x19ac1e2828b08f2 0x4de25586550b1a)) (q (w 0x16042c98a570a79 0x2e720a0c91709ca 0x28da0a4c4030be2 0x2d7423e806d1c82) (w 0x1f0478188411c2e 0xc18982150aaa 0x16041e2890b0caa 0x3c0c0e581c680db)))) (q (q (q (w 0x30c2c68b9b01de 0x186c2068c0d14f2 0x1c5c3ab871b06e2 0x1cd400283130696) (w 0x52e0008d7b0d56 0x2414481819d07d5 0x13fc0f3800d03de 0x1c6c351814b0abe)) (q (w 0x142fc83130696 0x52e0008d7b0c36 0x1a2c1f3819d123d 0x27d41188dab0c6e) (w 0x240c48286a30d4a 0x329400681ef03ce 0x35ec30d80050022 0x53e0a580210002))) (q (q (w 0xb020aec5530369 0x2acc1cb823f0576 0x31240ca84a9094a 0x23640ad8ea30d76) (w 0xa3c118881b1166 0x21a44328a9715ae 0x2474001818b13ea 0x1c1c34986ab0e22)) (q (w 0x24540f389050b1a 0xb9c008873502ba 0x35ec35280051216 0x840a786310002) (w 0x52e48b80010296 0x8f4198820d1025 0x1a8c32586ff0c2e 0x2aba0a7c3fb1b6a))))) (q (q (q (q (w 0x22ec680415d89ce 0x36d40a786f71796 0x4ac15f815d123e 0xb9c008891514f2) (w 0x8433587050ca2 0x4fa0a7c40d1b2e 0x127c2bd413f87f6 0x3c6c2d9874310ca)) (q (w 0x2f2c05681ad01de 0x6242f68d6313ea 0x5a60cc80110e5e 0x24c63f8d151651) (w 0x176a0b6ca5f111e 0x8e45d985c70552 0x2f843b880cf1472 0x233c0498d670dee))) (q (q (w 0x3b5418286a50176 0xd941c08bcb0336 0x2d6c2628c0b02da 0x4fc0b4891f015e) (w 0x79c0fb890511be 0x442fc814f0b1a 0x194435580010e6a 0x246c6cb80210cd6)) (q (w 0x431880051216 0x150410385608127 0x88a067ca410cd6 0x1bfc3808d3d0d46) (w 0x2bec2c08a60829f 0x53c1988169841a 0x245409580cf06ca 0x365c010891d026e)))) (q (q (q (w 0x12ac76988af0c62 0x1448586511226 0x5b648d866b0002 0x5a609581690665) (w 0x16041df8df91acd 0x2f2c0cd85410d4a 0x4ac000801106ca 0x171c63841719482)) (q (w 0x2e0c301891f0e42 0x1c4c53085810b6e 0xb9c0b6817102d2 0x22bc6cb80210e0a) (w 0x12ac76988b71112 0x18c40ce866b0ca2 0x246c4898137122a 0x448e80051216))) (q (w 0x52c04981e7120a 0xcb2049c9170002 0x1bfc37e85130e26 0x2f46b38b7b1252) (w 0x16dc48f8699097e 0x140958a6105aa 0x7dc46f8d010c62 0x14b8002))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,786456),(1,67),(2,1384472),(3,16979255381),(4,124259243991208),(5,1139534965237276859),(8,1335320),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,1474612),(17,111225344864155832655675433),(18,72543740504142205408190596),(19,7969700589106730508421),(20,309521885785499995704404811836),(21,13577366650333441073193),(22,1072091136781072797330280194086),(23,16980418765),(24,64681257979041852273532953),(25,564568668145663767486845976661),(26,623994323798590210092200951961),(28,8449117745848080736281),(34,25994783133581884581265412),(35,540419908648873741938555594438191997984789),(37,56826646978078644877256099149243424777),(38,623994324130690157362028282024),(39,623994323798590216689606262937),(40,38000436521003628205184330606131640886394928570393),(43,76472970819332340091953300),(44,32038969419713175794016260),(46,1139533865390080096),(48,8412431456273702166628),(50,59847953106111429574983815),(54,2821345105143353054553936204024293777302003736),(56,20771479608898340437408508320577658905),(58,767558491579603392993440219140),(59,37783101282028116575985681),(62,761166618121920597),(63,110921600388884028708667396),(64,2292169806059954773563903186337800),(65,4381522934052627903213456376086673),(66,1391681011582730293),(68,1139536613900509331),(69,41875570492504370900940869397017591961),(73,963853891530530840),(74,9445872513899808006341),(75,8117283551094550716556),(76,1391626030229389320),(77,943336607208307166850744205316),(80,98968060403858),(81,594276507640359697515453399172),(82,170160791926429042850007756575958416695318),(83,132506520830152),(85,1139527813914345496),(88,109960827248712),(89,138546787311701),(90,7859236316689584070804),(91,1139542662422429868),(95,14496997529),(96,62871743390167550533894278),(97,9224389968032534266011),(98,140752589545662),(99,4624934147631033090224635966972004),(101,138552828133500),(103,8458299659200478544801664596746300),(106,68914638489795267929342052),(107,9335079414381654237214),(108,5111761500558051059624306256707737),(113,72846599206897212504547496),(114,567042734651289897722386210948),(115,1032479775865302696978226421820),(116,12081062043),(117,39881485104958481883228951222995222664),(118,1569464024559003476317991433505213539533193066830552621213),(122,3791264171950970227739911876054351335330488324),(125,1031448573240582317),(129,8707894651362471116941),(130,3726625148993387438109),(132,2535563674273743309091273064226857),(133,972895727884951684),(134,207993875794555023565875363844),(135,1974501),(136,55617266207344130883035289),(137,9335065932723589333078),(140,990910679572979859),(144,633892402507429072759784177705),(145,309519165813126866774155403312),(146,1711489362825150524),(148,4095654608809203548204),(155,309519165886913842519774666793),(158,16174719129),(159,113812943659153),(160,527417166237282760770863153176),(162,16174792801),(164,118211795869855),(165,5111763976135787431959763644252184),(167,68916741670850389291016340),(168,41542959242559109102093277577377661070),(171,117658348617879),(173,6051216672047154176024),(174,986407079945412756),(179,64685353223780759960363033),(181,1031446373210513543),(183,16912449632),(188,16912449561),(190,815231805896556657),(193,9335034403677772824780),(198,9224385467181551575197),(200,8449577176240515096745),(201,99135754568063921825587208),(203,77380587593330982720700584),(205,1711436585126035516),(206,120410818732189),(207,1657456611449176112),(208,132506252026001),(209,567032155258911508934968975513),(210,140752589643966),(211,120411020517526),(212,125907370311831),(222,4624934147631033090224635966980196),(223,623994323798576687746836136068),(224,1843416),(229,8449626694393053528212),(239,1876175),(242,4584104377518990501017372037087257),(254,27112800355),(255,27381235811),(256,138554573168781),(257,1974498),(264,212951379308764085510406840326),(269,37783101282034714585768009),(272,10773389486384832880644),(273,564565947767651439914572292244),(279,828761848849604741),(282,810742502202318980),(291,250093207855174734044971270217),(295,1949925),(297,130870573927336649278529577),(304,16980287689),(308,16980385999),(311,828758550046343313),(318,1769972931565568044),(319,77380550699847784177459345),(320,163),(322,77380587498728999716487330),(324,11363757328498919055401),(326,102266259734690),(331,348491019297558254292281344913932467585169),(332,1397802064810892929524559024073031033548689320380905701380),(333,8707894651362471190696),(334,8338901217047823581319),(338,67103352950414751847989380),(341,76472897005353140395344005),(344,69218973089725800596840617),(345,815249950523097250),(346,633901773564567410447979192482),(351,7969952819276588228756),(353,29319919527918515213860884),(354,105016045478050),(355,69218973071693807485075592),(357,1139536064345866327),(358,123155772080153),(360,9445818447611515347106),(361,131402243891334),(362,8080633274370178130068),(364,765084727047605651275338293284),(365,14610330271413866733609),(367,10920940921525658525704),(370,1860034479557951510),(372,4169450589554852831249),(374,13893091487),(375,9334863232798682423321),(376,7969952822025702842501),(379,9445818464106538729657),(382,65894427121817113412665477),(385,11363757363134139375652),(386,72543223797123918272233608),(392,102266662445202),(405,3726625148993387438105),(411,170428463366166),(415,125908511432872),(416,41875550212572763132474946393260400788),(422,4868276012389459831964729418703005),(423,972895731106521238),(424,972891882211385479),(425,5213203262462277893674181917581481),(427,130870389266233430349496345),(430,860284847150874779),(432,75566313316602463133253778),(433,8338856175002692501651),(438,127247891591639976254971929),(444,11363757328498918924313),(446,10470162529),(447,111225344864161881848938569),(449,77380587593326032837787810),(453,9298240002968761573509),(454,990909030104375492),(461,562164084371668669231604741025379803037721),(464,12819210398),(465,3911101603528082628633),(468,13577312604388730732605),(470,16174719145),(471,262473514794756239832910438404),(472,484618917385840316845448570179328858570756),(474,107598678045244540498288645),(475,887298196832829572),(476,896305396087570564),(477,126035128889807458127282244),(481,959370086871015581),(486,56829608514451508887160503119582519318),(487,138550613057660),(488,11953940565911115702276),(491,311733876698326225088461254254725651832856),(497,1031444175261311109),(499,954875284611965060),(500,1026932878649892996),(502,1026937276964839556),(506,1468216364308684806),(507,170159960956095201538446178750666138394644),(508,7674768880898411708552),(511,125908779679891),(514,623994323798635247736668389544),(517,963883583378350214),(520,118210990473352),(524,309517654655852345189689081929),(526,131956428636185),(534,10330568534579856220180),(538,1031445825401086130),(539,13288988841),(543,309519165813126859627061026841),(546,37783101282031965672456265),(549,15053020595190753755202),(551,923326993851793540),(553,1540298698364862486),(556,8818561597860631429255),(557,279807093602250689957939453977),(559,6653432566578965862610439078215684),(560,114861087508177387602452557),(561,138004749713570),(563,623994323798635252136325742724),(571,17181614233),(573,309519165702374335941498601492),(576,124809201172684),(581,589388335463155137688662001628497389436932),(585,9224335917139552092294),(587,9224371956382870790301),(588,1017932277471658191),(589,4868328011009155263288088823324829),(592,99135754568063921825587268),(598,563009332619681812),(599,68914527665196939723743260),(605,126034243319974085320417305),(608,8080633258427125235852),(614,972891332455571592),(615,1139528367697264668),(618,139104395911375),(619,93700975464149380839653398),(622,3791284592382472691357552008021996975769722886),(623,144294679154210597108698960015216607404038),(629,1080981020906225761),(632,981902380739747986),(637,1531274456545656852),(641,1153054011731583152),(642,7674561686727914750087),(644,7674561691126296838279),(645,1950163647850782745),(653,1387172460931489828),(654,11437999191448349106226),(657,1540282755446259734),(660,11363577188362718978073),(661,125909249663140),(663,14430150840),(665,118211258949768),(667,103669890568996971143118898),(672,126035128867289459990233148),(682,3726625148993387438100),(685,89464237222577361335427080),(688,126035128889807458127020068),(689,14020088509750731038780),(690,1022435877098954902),(691,12544308439912179998740),(692,10404391531424638009371),(693,3449173),(695,125908511170695),(696,1008924522353262664),(697,554662427453359387763721511008),(698,125358553669749),(699,132506520756425),(700,1153060607727730850),(702,17181843646),(705,31149647594653060439516344383908271666040808874005),(708,35062058781549237331238932),(709,77380144857949219730170025),(716,9335047913376740253780),(718,99136086532888357612363801),(721,1622179),(723,7896107282439410253896),(724,153825244228829024585743520819625821675541),(725,1139534415615606868),(730,287228385944248190045396344852),(733,567044850123850723992247009412),(735,1153031462212763720),(736,1135030266232471708),(737,37783101282028116576215065),(742,67128305961888817216194359846865412118),(746,262472306053458110236139733022),(748,9445746396066469306525),(750,544758907139044817620975288453),(752,120960709206212),(753,7859141737248850215069),(763,1008928926440464542),(768,12544240880419607224340),(771,14499438108649850052614),(772,120411020517577),(773,7969952822022145908869),(780,968366839288701063),(783,123709353615517),(784,138548129792097),(790,977399329055998120),(792,10470228065),(793,1139527816062607517),(797,8449626711987857039533),(800,89464347903039054343880729),(801,89464679944432381115809817),(819,1153060607123431581),(829,77380587593330983056351400),(832,1080989268317118505),(833,4095654608808867905580),(836,5132016674573996467982646822371460),(839,1135039063399170220),(842,6287762404088583221878367870566404),(846,7379368705414207340568),(854,2535568626940742411793932958859284),(869,77682376308355324911845512),(876,170432154550294),(877,107599010185720359486521405),(878,8782545832198088770197314368553000),(879,3210116313280722411545),(911,8892348559309915103394),(923,1130512369665228962),(926,8855419053362740609158),(931,891805094995083396),(937,1031444175731146949),(941,12544348967910376710169),(944,32038969473756369778688004),(955,1139534415548137631),(958,1085491218676776985),(961,122609238007904),(963,1751936540138848260),(966,107598936367221066481573924),(967,1787965337157812228),(968,1843413),(969,124824616366432827151122451),(970,1823994134176776196),(972,16175079608),(973,977373482948296728),(974,15369552038),(976,11400650838089163833364),(977,126033542186047456325828627),(979,15200680126069894455316),(981,125908377215140),(982,125908376952965),(986,14352044320389790793794),(988,1396163716596441095),(991,118207298977924),(996,3514649),(997,3547417),(1001,3318043),(1006,2535563671855448907461400457289734),(1007,3252517),(1015,3449129),(1016,8117414164280441471121),(1018,3547433),(1021,1783483730447679532),(1022,1819512527466643500),(1024,14794766178158820032578),(1025,14942340130748496445506),(1026,14295670937),(1028,8338820136309062156450),(1029,2353017033360195295243216618029064),(1037,3547447),(1038,126035018231867610875183154),(1039,68916926151808524284928198),(1047,3252549),(1049,32039854985043498058178566),(1053,2878016373708751700007),(1057,279796514062316369574277357590),(1058,3481929),(1059,222108462866476),(1061,815249399021543461),(1064,756685010740740136),(1067,1157557611426259140),(1073,4612172457770383466516),(1075,11363649242107862130708),(1084,9335079424828760301736),(1087,131951194325124),(1092,3514721),(1093,981902380337037398),(1096,1008886589873487968),(1100,3481957),(1108,30528587061584315375886356),(1113,3481969),(1117,137452846440607),(1118,309521886043794948981476966473),(1120,16980361279),(1121,68915560935102388437680265),(1122,14315123807345938309124),(1124,4612194980714644938793),(1126,14020088513050473963580),(1128,4462655056205404788154478449705044),(1136,15385395270285060120658),(1137,14942245541958624911366),(1139,51509734987502575367690101888523583492),(1143,990909030103293973),(1150,936857034120347781),(1156,84627943648308485461057558),(1159,14362935459),(1160,9298167940976408625307),(1167,981897982155882520),(1171,1878069770868924493),(1176,188022797295635),(1189,125907571646597),(1190,689133764974657566),(1199,16980222140),(1201,1540278906820018201),(1203,107598235323386772274618404),(1204,99135643833552435346219033),(1207,32039670540121858879045636),(1208,30527664611779644701933609),(1211,15385147564608570695757),(1213,37783433336941040001228877),(1219,1387164214594281513),(1220,983027758704023976658423955460),(1222,6936754980772325261457),(1223,1860110897226899481),(1237,98966516506685),(1248,126039851594060299825225796),(1251,118758531334197),(1252,11806479219254102499369),(1255,1945623765749301301),(1257,8412688192242479177875),(1258,66498779297092601092710548),(1259,981901280825409620),(1260,13577884560991651110985),(1274,6678505075586893078685),(1285,1008926177124515936),(1293,1080983771162443888),(1298,6936804533563372576901),(1299,12618104422856248696854),(1301,124258102870167),(1303,123155906297881),(1304,3416421),(1305,3023205),(1306,1387155418501259289),(1308,3383639),(1310,1481735960290443286),(1311,3383607),(1312,3416445),(1314,131401304367238),(1315,15973376166),(1317,1265559329550417945),(1319,1540282755446104086),(1321,1396180759832076310),(1322,2878016373705731522564),(1326,1080967826297438376),(1331,972894630655205523),(1332,2535603292889062664220725840937040),(1335,6789117975588439728263),(1336,14496997545),(1339,119307279958088),(1343,12544348975607361216585),(1345,125354795368545),(1346,1387164214124494893),(1348,1843415),(1349,2072792),(1351,3121461),(1352,6936846554941240829743176165302278),(1353,131957302001805),(1354,76170444013856571673182348),(1355,3416405),(1357,124259243991206),(1360,72543998803600184572494024),(1361,125907235840133),(1363,833251703238492188),(1364,981897982156251301),(1365,689132662241525788),(1366,107599010140684363212816420),(1370,846777897163399315),(1371,828761847171096613),(1375,2353026940507877404993407586697224),(1377,3416373),(1378,1139543210634682525),(1379,4219251281449836056367211893276805),(1380,1711436586065690677),(1381,132506252345520),(1382,3468379744108309430294),(1387,3514709),(1388,25692699239112873404039188),(1389,2072760),(1390,17181352105),(1393,8818561598410118725765),(1394,1711436585126035509),(1396,257517825333530544712202788872),(1398,9335178533710127866013),(1403,1135008819244761112),(1404,37783433305389451108974621),(1405,126035128867289459990429732),(1406,1017935026519163058),(1408,107598124629397786098835497),(1409,13134563722822712729673),(1410,14020088513050473963612),(1416,1540278906820042759),(1417,14056941452306693111876),(1418,118761685926095),(1419,954864831465685016),(1423,85772108308504),(1424,3514711),(1425,2531625),(1426,7969930299079092543621),(1429,972878684850667653),(1432,343041848540563921151085769570711130718348),(1435,1031434828002959497),(1437,1139536614974398628),(1438,10920981453922841731110),(1439,118759336771736),(1440,6789217066326523355284),(1441,3449161),(1442,86871619936280),(1443,1396180759832076326),(1444,140754468847838),(1446,1139514621251829917),(1447,9334881263145278742681),(1448,9298240002969432588484),(1449,1396256636872384534),(1450,1139514621721690274),(1451,262463237744544753136515039236),(1453,7564070381167729320071),(1454,99136086640987943144554504),(1455,1860051520645808150),(1459,2109620690476213338361293927948305),(1461,8449626715836416032917),(1465,1153054011731607725),(1466,9445732860525622345887),(1468,139103590260905),(1469,77380550699847784177729740),(1471,3468379745757778223129),(1472,15167725703),(1473,2535603292889062655211326757535792),(1476,14020088513050675388461),(1478,15385147558008279416877),(1479,12544240884268099321929),(1482,309519165997544756919495245870),(1483,563000536660877337),(1484,563003285439946777),(1485,4612100396326377136148),(1489,77380550699847784177467564),(1490,99135643779503741924089881),(1491,940937195820136431177092005973),(1497,1022418282630906004),(1498,1030001779834429645858621652999),(1499,124826203092717423957786683),(1500,99136086609449551411879944),(1501,1387155418031357977),(1502,3547445),(1503,99136086609449551411879953),(1509,851279847053607069),(1511,17247993968),(1512,12544321954009664102473),(1516,972891882211311751),(1518,68915560935102388437680260),(1519,16980082797),(1521,2924841),(1522,8191327264454925795460),(1523,6937081795588855153418335517597778),(1524,2695449),(1525,17181425839),(1529,111225344855139287552073769),(1530,10367592633716290650132),(1531,1017935026518900883),(1532,3481897),(1533,2433305),(1534,3210102802481169088534),(1538,8302016732800453058632),(1540,1153043561941557398),(1541,1080963426908545158),(1542,14295834808),(1543,1080961229026295973),(1544,1139528367697231896),(1546,1139528367697362984),(1547,89464237222577360865640456),(1552,8707894651365021622478),(1553,792725353370058887),(1555,15369609357),(1560,14295695513),(1561,138549069316193),(1562,13490389145),(1564,130857253396681),(1566,65289410579971019784634500),(1567,93702598237101348761026566),(1570,15973785798),(1571,1711436585125765173),(1572,1711436585126027349),(1573,7674552683927042113669),(1574,1261083213888143380),(1581,14430052536),(1584,1387177408733814804),(1585,990910679572783251),(1586,1085491220154384529),(1587,968373436358566035),(1588,8818358913334592659613),(1589,1396180759831846931),(1590,15100977321),(1591,972895731106496671),(1593,534850851692515054748392677392),(1594,972895731106570441),(1595,1153060607526084765),(1596,8117540287063797440645),(1597,262472306053458110236139733017),(1598,10330559509787341668357),(1600,6383334645262242160775),(1601,109961632350233),(1602,8892344049661161619596),(1603,17181712597),(1604,1711506404651393084),(1605,1032479775865302696979031826468),(1606,564567156693471051244407005341),(1607,1711436585663029340),(1608,1711436585662906427),(1609,8707894651362471149736),(1610,881448370804924729784841445381),(1612,13134604256868827963428),(1615,12544240881519320178708),(1618,8818561598410118725766),(1620,99135754491495030974652441),(1621,1026940575633997924),(1625,89464348029139843910148101),(1626,16174858406),(1629,10604380257),(1631,139104395952316),(1633,68916741670855888258367620),(1635,1017931176953036934),(1637,201218077605927),(1639,16175054945),(1641,89767022219441209998868516),(1644,16980476092),(1651,999917328065151126),(1656,564557484106178380711255556244),(1658,102266997989525),(1659,141302211068070),(1661,972890232943943813),(1662,124258102870150),(1664,10604445793),(1666,68916741666347340694356100),(1667,116011765661830),(1669,594278926672802243065335120008),(1670,972891882211819653),(1671,68916741666351189388239046),(1675,77380144857950866581479569),(1682,1974488),(1689,16980025513),(1690,7969822201690033627269),(1691,1860038328989499417),(1692,120411020517574),(1693,59156568563266547544185103954687098884),(1694,1949922),(1695,7969961814929628668051),(1696,13288988838),(1698,17181515929),(1705,963885232645791878),(1707,9297875169613139968124),(1708,1157556511042060466),(1711,7969822189595405721735),(1712,972878684850651271),(1713,137453853073567),(1715,15973761121),(1718,16980517048),(1720,1974456),(1721,6789108968389319204997),(1722,15839568068),(1724,50781046352487109069176966),(1725,15973785697),(1726,7969952817077363474565),(1733,1080973868241920017),(1735,137454323122354),(1736,17181819070),(1738,8855432568010047725680),(1739,563012082606710825),(1740,990910679573217413),(1745,1013431426018943123),(1746,8265145769249180598430),(1749,15369535652),(1753,132506319446217),(1754,15168299209),(1756,140754267545822),(1759,1387155418031472669),(1763,9445818456959444689053),(1767,1544799547535278102),(1768,140754468331679),(1774,17181352089),(1775,8117490733720444027025),(1777,972895731106570390),(1782,1843384),(1784,8744729581171271827592),(1787,990910679572709459),(1788,1022438075987951764),(1789,1139536614974202029),(1791,119311306506264),(1792,119302783664152),(1793,14429888665),(1794,1080983215097413656),(1796,1337633964676235286),(1797,37222785662573683495227334532046520345),(1800,76473007717332334281031812),(1801,111225344864159682557190192),(1809,2150173130585465956269840052797468),(1812,119687567288493311217205314),(1815,1396163717401845785),(1822,31435797822528365793714184),(1830,95668787273879),(1832,534850247008262335703962157190),(1833,1017915781911224482),(1836,89464347903039054343864345),(1839,19275996696640531701769053591679967257),(1847,99135754491495030840434713),(1849,1441214007326769193),(1850,14020088509751603486811),(1852,1441220607819104301),(1854,32038674249289998237229062),(1861,13577312602189103489072),(1863,1085491220019667089),(1866,14020088513050675290157),(1873,1711436585663037499),(1875,10920940892388331790341),(1876,15237542093418975084594),(1881,119688268305299409180672066),(1889,99135754523020228232028167),(1897,13577312604388730732585),(1898,105014904504479),(1899,1135026966690889852),(1900,140753462124766),(1903,12101532538946816909380),(1905,1085493419445690537),(1908,981897982156013608),(1926,76472823227379098217324640),(1930,981897982155915292),(1931,77380587633858429484122274),(1942,15089819494548301324294),(1964,423330872915607263595841219272227271393300),(1966,1851567),(1968,6789217060828495454356),(1970,125353990062177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562894 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a62c684db0831 0x9fc1a58bcb0295 0x143bc8d710d2e 0x7dc46f86310022) (w 0x194c0b489150002 0x242c0008735081a 0x52e30e8921000a 0x5b63bc86971a2d)) (q (w 0x237c0a5891309a2 0x440008d0103ee 0x52e04989171242 0x157c0fb84d111bd) (w 0x1de436785f909e6 0x52c69286690d2e 0x5c600080931242 0x323467881c51b49))) (q (q (w 0x5c448a812b0aa6 0x123c16281ef1206 0xd2c37f86fd0da2 0x1a5c66781450d9e) (w 0x34943bc8d710406 0x17e430e814b0cd2 0x248400280110002 0x43c48d414b8126)) (q (w 0x24e04989210296 0x24c38488050041 0x24d40d189508297 0x4435281ef03ce) (w 0x27c41a380011af6 0x1c1c38480210296 0x1b24069414b8126 0x32942ae8715013a)))) (q (q (q (w 0x4002861b1af6 0x5b6008816c82e3 0x244206ac0d510fd 0x6dc0d6804308de) (w 0x34c05d8a5d181e 0x35408d808f1896 0x1cd42fc8a830a12 0x5fe150829a82ef)) (q (w 0x27405f80d3060a 0x186c6bd8ca50aba 0x5dc0c3c001000a 0x1424000800502da) (w 0x2f417e416d8126 0x47c06a815d1896 0x469281ef1276 0x5c40c341778aae))) (q (q (w 0x24c284816d02ee 0x40c360820082db 0x186c2ae8715017e 0x1b246ee80e28207) (w 0x344164829f05f6 0x40c6528b810172 0x4002861b1af6 0x3440308a8281a3)) (q (w 0x24c000873502da 0x286050845881a3 0x201423b86c1037e 0x146d5863707ce) (w 0x540008d7b0c36 0xc4422c85ba81c7 0x186c00282830462 0x5b600a80011af6))))) (q (q (q (q (w 0x30c41f3885708cd 0x5b411a83470e2e 0x186c39a800501c6 0x35620b6c0011af6) (w 0x13c40b8c6a50566 0x8d41a387171862 0x35ec30d8011000a 0x5aa0bbc4510002)) (q (w 0x13c46c787650ec6 0x1a2c11883111842 0x35ec30d81770506 0x114422680150002) (w 0x14652816d0a56 0x46bd861b0126 0x5de5c08bd882d7 0x30c1db814703b1))) (q (q (w 0x1eac3ae87570ebe 0x35ec30d80111b56 0x157405f87150002 0x17b43af81d8830f) (w 0x35d41ea8aa9031e 0xee411a8147054e 0x33f4522818707f6 0x157438a80bf02ee)) (q (w 0x24c008800502d6 0x61e0008d7b0c36 0x32942ae83dd1649 0x186c6bd8187001a) (w 0x61e0498001000a 0x3d920c5cca51a79 0x34600080d1030e 0x3520c3c1f70001)))) (q (q (q (w 0x31e06381bd011e 0x9643ef80730441 0x8fc7148b4704ba 0x3b4c34181290ce2) (w 0x1fbc4598c911c26 0x209c4148a3f1482 0x1c440018823104a 0x2e0a0c7c60305ce)) (q (w 0xe543b88b950e42 0x63c4e48393072e 0x284400186030b92 0x400289a105ce) (w 0xe540948e12831f 0x223444382531166 0x28443888001031e 0xdc400289a105ce))) (q (q (w 0x2e344578bf2831f 0x84180818f0ce6 0x123c4f28681100a 0x32ac23e84910972) (w 0x31c26085810b6e 0x144d0849f023e 0x7bc49d80610d56 0x31e0c388f90002)) (q (w 0x19cc24588db0335 0x1d820c7c27b04f2 0xc40d82530f72 0xa620cac3010e22) (w 0x19c45ca83af072e 0x2b942e385cb0b92 0x236c27c86031922 0x63c0ca8869111a)))))) (q (q (q (q (q (w 0xdc45cd80f7020e 0x136c2c68a110006 0x6562498d40831f 0x27d40ca8d530e6d) (w 0x23c1178d791daa 0x47461a8a6f01aa 0x27c40c78021068e 0x7bc49d8061018e)) (q (w 0x127c00880010d56 0x61c47c80051342 0x31e049814b01a2 0x32ac06ac5ed199d) (w 0x31c50a84bf0996 0x344000818711f2 0x18dc020816a818f 0x1b1c3618d451aea))) (q (q (w 0x46bd861b0126 0x1d7c02d81508297 0x33f4515875d0eae 0x2fc1ec84270f3a) (w 0x2a842ae80350e2a 0x186c6bd84910296 0x17e400280d1018e 0x31e04987350002)) (q (w 0x10043ce8c231a15 0x3462ae861b1702 0x109c21580cd1975 0x5fc0688cfd05a6) (w 0x77c01a83d5080a 0x142ae8103017e 0x186c04987350bf2 0x32ea068c0011af6)))) (q (q (q (w 0x2a84613800501d6 0x186c00085f9089a 0x13c407d817081d7 0x3ac1a387171862) (w 0x345c0816d08a2 0x140688ca5002a 0x35ec30d80930022 0x34630d82030002)) (q (w 0x31c06881e712ad 0x79c00040c78002 0x7bc0d1893681a3 0xd1c06889530d4a) (w 0x27f46bd80930022 0xfe2075c001018e 0x2e46d580e31542 0x146c47a820d0d46))) (q (q (w 0x2e0445c8bbd03ee 0x27846528023001a 0x186c04987350bf2 0x44fe8d7b0d26) (w 0x3ac010870906e2 0x31c4ce8a0305ce 0x25340e940e3800a 0x1d7c061803507ba)) (q (w 0x1c543ae8757009e 0x24c39a80e30aba 0x27f46bd861b000a 0x31c4a980eb0002) (w 0x27f430d820303ce 0x222a01ac001018e 0x1a5c28186d5091e 0xb5c3bc8ccf01aa))))) (q (q (q (q (w 0x267401a800112e2 0xc040688953000a 0xe4c0a240c786e2 0x4f401040d18002) (w 0x24c06880c701c7 0x4dc700871a818f 0x841a38c3513c2 0x27fc0638a031b2e)) (q (w 0x24c0008005133a 0x7dc47940c7806a 0x1c0443f860b1a6a 0x5d46b088c3028e) (w 0x3ae30e802102f6 0x365c07dc4eb13ed 0x24c000800501d6 0xb644f440eb806a))) (q (q (w 0xdc46cb8215130e 0x28a081c61d0d02 0x2d9a051cd5f1a6a 0x1a044f488ff1b16) (w 0x86c058413d8c3a 0x40c01080a3027a 0x31c00080eb0b1a 0x28e01a8093186a)) (q (w 0x2c6479821b11e1 0x29046458ab70335 0x34f2075c58d0cd6 0x1fc665414b9766) (w 0x96412f8bb51d4e 0x1a4c0a5820d0d5a 0x22bc76986b7094a 0x136c10d80eb0fda)))) (q (q (q (w 0x31c38880010b1a 0x365c010866b05ce 0x1604468407f806a 0x19ac2b08afb06ca) (w 0x52c352811081d7 0x24d445780eb041a 0x29dc25581ef1da6 0x440588a6f00fe)) (q (w 0x24c2ab80c70002 0xd46cb80210cd6 0x1d203fc00103ee 0x106c42380730a3e) (w 0x17242ff8803084a 0x1ce25087110006 0x35cc5ee830d10fd 0x24fc03985250266))) (q (q (w 0x206c51c884503de 0x29bc434885f10ca 0x4f45c786750cee 0x163426d81690042) (w 0x27a44fb8109078a 0x28c2ab807f1432 0x187400080050d02 0x30d40638711006a)) (q (w 0x7dc47440738126 0x35840a38851011e 0x266c2ab817b02ea 0x1cc4d289990436) (w 0x31c01a8001000a 0x24aa039c093186a 0x86c0f7899b023e 0x7bc555407f9332))))))) (q (q (q (q (q (q (w 0x86c0f7869c8147 0x1fe03f8d970146 0x474051c1ef127d 0x269407d81030042) (w 0x1461a807300fe 0x31c01a80930002 0x26c0fb8c7280e7 0x2664077810701ee)) (q (w 0x86c5cd8ae50f36 0x24c00080050b1a 0x19ac1b88301018e 0x3ba203fc0351b2e) (w 0x23a42db85a5027e 0x7bc0fb89d5154e 0x2c60088001000a 0x24ac5de8593139d))) (q (q (w 0xdc4077811f0636 0x50c7518e7c81d7 0x1b7419d833911b6 0x1afc17182dd074e) (w 0x193c0678815115e 0x3ac05889990956 0x268c03f899b0aae 0x14001866b1b2e)) (q (w 0x1c4401a87050002 0x841b88301018e 0x1fe0498073068e 0x2c6382878d1591) (w 0x4cc35185f509ad 0x28c27480831b2a 0x2c041df85130a2e 0xc0438887210dd2)))) (q (q (q (w 0x203444c8807147e 0xdc44c381f711fe 0x200c423833a819f 0xefc04184a10266) (w 0x1614288851718c6 0x2be43a0893f0b02 0x2c433a8677019e 0x187400189e90d02)) (q (w 0x286418087110e0a 0x21144038a3f042a 0x2ef446d880d1132 0xdc44c381f711fe) (w 0x27546ca80a2819f 0x7dc47f80cf027e 0x47c05140cf93ee 0x4470289f7019e))) (q (q (w 0x144d28035018e 0x1cc1a380210002 0x5ca051c09300fe 0x27407783bf17ce) (w 0x40c3d084f90aba 0x23fc051858d09b6 0x203c51c8ad703ee 0x1fc4d28987100e)) (q (w 0x1cc1a3802106e2 0x1c140498001000a 0x1ce0638711006a 0x251a03fc1e712b5) (w 0x1fe03f8d9703ce 0x253c402813712a1 0x30d40f38959128e 0x1cc03f8021068e))))) (q (q (q (q (w 0x24c0028001006a 0x132c4eb407f8d56 0x23cc06a85f51a2e 0x7dc0f3801112a2) (w 0x1a5c0008ccf0ef2 0x2664129888c813b 0x17da051c2470c06 0x127c5bd8b731daa)) (q (w 0x2742c684db0146 0x333c0a286970b8e 0x442fc80050ef2 0x1c1430e80010e6a) (w 0x3440638711006a 0x24c2ab855d06e2 0xd604980e31a4a 0x79c01a807312b5))) (q (q (w 0x1efa01ac00100fe 0x34fc08e8d351ac2 0x2b1a039c54d068e 0x1d745508025001a) (w 0xcfc38a81df0d4a 0x365c4ab861b1af6 0x32ec2a680730042 0x24144ad8947124a)) (q (w 0xd400885f9000a 0x42a039c00103de 0x1fe01a854d0022 0xfc01e8dab095d) (w 0x23c01381731256 0x153400081ef000a 0xdc551403d806a 0x365c08d88f902e6)))) (q (q (q (w 0x1fc01e88e906fa 0xd4002854d029a 0xf5a01ec00103ee 0x246c6bd852f0d26) (w 0x242c1a58d9718b6 0x40028021007a 0x2e9c6d5403d806a 0x22bc5208a9702b6)) (q (w 0xb9c6bd86930046 0xd419f890b1226 0x24542c68707000a 0x54c673403f8002) (w 0x9643df823d0812 0x171c01f820d0466 0x12ac48a858d0c06 0x222445c87f50caa))) (q (q (w 0x35ec3498023116e 0xcfc489800105ce 0x8e002890b006a 0x8c6ff838b0215) (w 0xd428c87350022 0xff437e8c6e8047 0xd400285490012 0x22bc1df83ba807f)) (q (w 0x50409584e50a26 0x12ac48a8e011da6 0x19ac3288913026e 0x18c463380231236) (w 0x4002891d1216 0xf401f80350a32 0xd1c595810a8047 0xf4011854d029a)))))) (q (q (q (q (q (w 0x42a011c0350022 0x23fc2a6814d004e 0x1cc0118921127e 0x4400081ef03ee) (w 0x15940044023806a 0x79c01140278a92 0x17cc5a240238002 0x8c7018ccf007b)) (q (w 0x35c201fc001006a 0xd40028d250c5a 0x285a011c03f0046 0xd62a680231516) (w 0x2a4728814d0181 0x36fc03389011282 0x2ef45a18bb9177e 0x27e445c88b107de))) (q (q (w 0x341c586bd19fa 0x12ac32a82e70602 0x2bdc5e78021004a 0x1a4c3ae89eb1542) (w 0x1c6c38a8e031516 0x186c6bd833f03be 0x142a68d25006a 0x8c00880010bf2)) (q (w 0xf7c00a80a0804b 0xe2c06c818b037e 0x2fc54580cb009e 0x35ec30d8023000a) (w 0x25201ac10f0002 0xd1c3448e110d0e 0x34394877315b6 0x15742ab818b0196)))) (q (q (q (w 0x8c002861b006a 0x1c16589f0806b 0x9401a8a1713fa 0x247a012c023000a) (w 0xa344af830b086a 0xd2c6fd8b551e2e 0x1ca43b98adb0d4a 0x248c30d8d7b03be)) (q (w 0x400280251236 0x27e2012c0230022 0x27ac077811f0aaa 0x25040418620806b) (w 0x373c1e6403f83de 0x22ec3b88e4d0726 0xbf422686a30bea 0x13a401f81331aae))) (q (q (w 0xc040f789410df2 0xfe0f3895d0e22 0x23f46bc848d0c95 0x20403c8901017a) (w 0x3430583bf0076 0x88c66185130d46 0x5740f3895d007e 0x187400880cb140a)) (q (w 0xb9c10a89eb0ca6 0x28840f78941006a 0x269c1e780211a4a 0x40028023004a) (w 0x139458a82228077 0x7bc4a080350c3a 0x944d383cf0042 0xec00080050046))))) (q (q (q (q (w 0x13e0a68c32807f 0xf14040806702e6 0xd401d803f13f2 0x288417381ef1282) (w 0x8432982151a4a 0x44d383cf13d6 0x2a2c0128023000a 0xee1268808806b)) (q (w 0xd9445c8bdf1da5 0xb9c2ad8e3d0fea 0x9432780010956 0x27842aa89ec807f) (w 0x19a44578ed280e7 0x133a03fccd91382 0x33641538b4f03de 0x35c6e88b55051a))) (q (q (w 0x8458b887903ce 0x1dcc30e80110002 0x15342ab80cb000e 0x940028023006a) (w 0x166405e80c88103 0x2dc3a88a930542 0x23cc6e88b4d19b2 0x133c033807901ae)) (q (w 0x1aac0f7803f03ce 0x9430e80110002 0x1dcc3948005182a 0x1534065800713be) (w 0x20401a85570046 0xfc04e8e04807f 0x15342ab80cb000e 0x2f4201fc023006a)))) (q (q (q (w 0x2d5c65f83390b02 0x261c542836506ce 0x226c40d8bbd15ae 0x80c30b8967113a) (w 0xc04329800301a2 0x254a033c025042a 0x1fc5a68dd103ce 0x133c0338a030956)) (q (w 0x1cc08280f7020e 0x27fc3b980110002 0x155c0658c150ca6 0x38041e280050046) (w 0x153401f89e1004a 0xe142674067806a 0x280c25581ef00fe 0x19c01083471ada))) (q (q (w 0x27847008653078a 0x155c0658c15007e 0x400280350a9a 0x1fa01ac0250046) (w 0x12ac0f78903070a 0x4002890b0ca6 0x24544898025078a 0x8401180351246)) (q (w 0x248c26a8c10807f 0x247a033c023006a 0x19c4af8ccf0bd2 0x8c4918c110002) (w 0xe1458f4067806a 0x2484010800100ce 0x8c01a8923007e 0x1dcc01e8578807f)))))))) (q (q (q (q (q (q (q (w 0xd2c6b6892100da 0x3044003803f0626 0x248c0088001122a 0x1401a89130046) (w 0xb2c0554011804a 0x1401a89230022 0x46012861d0046 0x4201ac4c50879)) (q (w 0x22c76b403d84c2 0x250408f815d057e 0x154c30e800103de 0x944918011181a) (w 0xfe0118005007a 0x8f41df8cd31679 0x1bf430b864b0a26 0x3b5c6da83fb0d46))) (q (q (w 0x250408f815d057e 0xfc510865103de 0xf3c010870d042a 0x154c01e8923134e) (w 0x940118001000a 0x13c01340258022 0x1400089230196 0x601280110046)) (q (w 0x2a2c2ae85491821 0x600880250002 0x1605d839f03a9 0x464fa8bcb1319) (w 0x1608a8185000a 0x1cbc0c48d630021 0x33ec5ad844e8023 0x64009817c8047)))) (q (q (q (w 0x1400880231436 0x166928281027e 0x27ea008c1f50001 0x2bc04b40258382) (w 0x24e4687881f1816 0x78c0f4861b12aa 0x34341a8889119fa 0x3412013ca710002)) (q (w 0x21c05c8b310352 0x27d40938c0b015a 0x6246b180051796 0xa045458a710f06) (w 0x1cbc69287150ef6 0x4fc01384c51416 0x7c44aa88f7004f 0x1dec692800103c6))) (q (q (w 0x1dec013403d8e2a 0x1d2013cd250e2a 0x1f0c40d8e7918fa 0x258c17288731046) (w 0x7c447b802707de 0x29c44cf8a090e22 0x24e426d8d25141a 0x409d89ef03d2)) (q (w 0x6ba013c7150ef6 0x281c0c2866b024a 0x1e0c12780af0046 0x100460580050eba) (w 0x7c401e83a511ee 0x2834140886d1482 0x40f489391a4a 0x1638a877b004e))))) (q (q (q (q (w 0x144b183ef0079 0x7a449c81e312aa 0x943bd89ef09b6 0x1c5400080cb0022) (w 0x28ba002c0211516 0x1bf429c80010be6 0x4454483fd0012 0x160108a71000a)) (q (w 0xb32004c2810771 0x169416640238022 0x4fc47b40258002 0x40f181f112aa) (w 0x299c1e98025003a 0x12e450540258022 0x4ac0ae85b70ae6 0x7a40f8893911ee))) (q (q (w 0x8400080250022 0x1772012c1c1000a 0x57400c402787b6 0x4ac15f85730972) (w 0x7a40f8893911ee 0x9c08c80011122 0x940088a710e36 0x1601080050382)) (q (w 0x9600081f51121 0x281c03d865315d1 0x9e4cf89e313f6 0xefc1f284951ace) (w 0x1bf427285170816 0x9463c812d09b2 0x464538800107de 0x29c46838c78804b)))) (q (q (q (w 0x29c40128747004a 0xdec01d40258232 0x6dc00b8bcb0702 0x145c37e83e908e6) (w 0x7a449c812b1986 0x2e042824017801a 0x9400b80008077 0x356200bc00103ea)) (q (w 0x1c6c38a85110646 0xca46d5403d8c36 0xf7c22c403f8a2e 0x311401e8701007e) (w 0x9438d80170c36 0x1c6c3a9803e802f 0xefc0fa8026807f 0x102420384e7007e))) (q (q (w 0x136400b83ef004a 0x10b2013c00114e2 0x267c4f189fb1496 0x9c28b80ef0022) (w 0xfbc538800109b2 0x9e01280170812 0x281c2168be91749 0x444cf89e313f6)) (q (w 0x10241f78a710002 0x143c1df8025002e 0xfe013851101de 0xfc30d803d0c8d) (w 0x9400b8063004e 0x78c4ab40178382 0x840028016804b 0x9e0f888f8802f)))))) (q (q (q (q (q (w 0x27ea00cc0190e79 0x7d44f1403d83ea 0x7040118000807f 0x13e0fa899e8047) (w 0x186c5a881df0ea5 0x19e0fa8a2e80c7 0x1041988bcb1176 0x1bdc37e8cc30a26)) (q (w 0x40a786a31a7a 0x274c00c82810256 0x16942db8d2500c6 0x5c0e080230b72) (w 0x255200bc0050042 0x128c10840238be6 0x19044b48ba50482 0x1f2c3fa884502ca))) (q (q (w 0xf14001886910ca 0x67a020c2e700f6 0xb9c2d48b031466 0x1112031c3c51152) (w 0x884624406d9d66 0x1fd446c844b1cb2 0x202c4348ad7094e 0x1e3c3f08eb309f2)) (q (w 0x3fc0798f2d11c6 0x2fd4216407380f6 0x2ba41f883f300e6 0x1ce26d807b0006) (w 0x1dec2f38b531711 0x20643f9864116ae 0xb9c000813b0006 0x9041ab884880f3)))) (q (q (q (w 0x179c090407f9d86 0x2061c983a50ef6 0x20e000881b0d2a 0x24c42308e750ba9) (w 0x21cc44e88db0b3a 0x2ba41f880831092 0x17e4001810d09c6 0x1ec0f1866b03d2)) (q (w 0x1fe00082e700fe 0x1fc64a8be31965 0x1fe33582e70002 0xac03a84a30251) (w 0x3a8c1b98cb30b3a 0x28fc5fc88451166 0x1f0c3e38a410a82 0x1c4403f842d0f8a))) (q (q (w 0x19ac17380010276 0x31ac745812880ff 0x1e41d882df0056 0x28e45fc88b31d46) (w 0x1f245188a41147e 0x1c443e287c30f8e 0xb9c000807b0276 0x103c35f40798cd6)) (q (w 0x138c43988b912c6 0xb9c001810d0106 0xf24335800103d2 0x90404088428107) (w 0xf2403c842d0106 0x15d40f1895100fe 0x27c44f980010276 0x15c267407985ce))))) (q (q (q (q (w 0x1464077805783d2 0x171c460807480ff 0x409d87110762 0x28e45fc82df1966) (w 0x2fec6594081947e 0x3a2c63d408398fa 0x28e445c8c49144e 0x1fac3fa8a4112ee)) (q (w 0x4ec38880030fda 0x26c751408785ce 0x22e001805916ae 0x25dc51c8c491521) (w 0x5943e287c31482 0x974120808b01e6 0x20c26d870b05be 0x3014309408b8276))) (q (q (w 0x7c4478408f8bb2 0x43bd85df011e 0x23e4f080011906 0x16c46d185a10031) (w 0x2560b389fc8127 0x119a00cc01d0031 0x25e30d804d15c6 0x13e00081c1009d)) (q (w 0x13404b863b18d1 0x281c51789390c36 0x8403983bf03ea 0x1c1c0f482e70502) (w 0x136065865500c6 0x13450480391421 0x13c32a800100c6 0x845388005002e)))) (q (q (q (w 0x1360fa89ee8073 0xf400b80010072 0xfc000841d0002 0x70454580050002) (w 0x7d404789e28073 0x28ac29f403f8002 0x8cc1f18daa809f 0x18e0ef81a717ca)) (q (w 0x23da01fc519007d 0x7d44cf8a0d05d2 0xa841df803701a6 0x36ac15286690402) (w 0x3564118830d0c6e 0x18c204853502e2 0x34f4550875d009e 0x4140877b03be))) (q (q (w 0x186c01f871514e2 0x1b6c5c485cc806f 0x28c452080e70482 0x112c40180511e5a) (w 0x116c53f84a70946 0x19ac02083f705ce 0x267c50683c50ca2 0xc50389ef1412)) (q (w 0x193c4d0404f8aea 0xfda028c681134a 0x282428c800302c2 0x27bc506804f133e) (w 0x7d40b7877b140e 0x5c002803f006e 0x8438a8a710002 0x349454580390a32))))))) (q (q (q (q (q (q (w 0x5e30d852a800b 0x8c419084631b1d 0x25c22884f1002e 0xd146528015121e) (w 0xc943aa40378c36 0xe659d86870b5e 0x1d44353872b0305 0x1d241b0403f850a)) (q (w 0xc84192803f0b3e 0xe41f38dab1aea 0x5400680371bf6 0xd14487861b194a) (w 0x57c2af8713049e 0x37b401080050002 0x40af855f021e 0x7c447b4037800a))) (q (q (w 0x1a3c15080cd0073 0x5c10084310866 0x430d86371b56 0x1e7201fc0050ab2) (w 0xfc2148cfd00b6 0x25544fa82311b56 0x25f430d802103c6 0x156400081e91272)) (q (w 0x2b7201fc0050d4a 0x14010834506a6 0x16c01f824e80b7 0xdc2ac805d0406) (w 0x255201bc61b000a 0x18dc11881e318d2 0x7a435b89390cd2 0x1954173836d1162)))) (q (q (q (w 0x25f430d8021141a 0x1a4c000899f13c6 0x64430d824f0406 0x142a385490042) (w 0x27044204037806e 0xe14506864f078a 0x15244f181e91272 0xdc50389ef0002)) (q (w 0xfe01080050a8e 0x4d409c8cb30089 0xc43480410fea 0x1fb2020c2e70c9e) (w 0x1374120825d1382 0x25a423f84a70082 0x24e41c2803f174a 0x267c03d81e905ce))) (q (q (w 0x282428c80210006 0x44f783c50e16 0x15244f18a0d0c9e 0xdc0028547140e) (w 0x282a01fc0211a66 0x24e45628c7709aa 0x8401f877f03d2 0xfe00080050a8e)) (q (w 0x80c34b85f31db1 0x40f189550ef2 0x9ba020c0050a8e 0x302c43f8b410452) (w 0xd145178c670c32 0x283403b88f70042 0x151c000854913c6 0x25bc0364045800a))))) (q (q (q (q (w 0x3fc25384a30f1e 0xfdc22d81350272 0x24e4022899f009e 0x2834327866b087e) (w 0x281c01f816f0082 0x15244f189ef1412 0x400185190a8e 0x1e8a01fc037000a)) (q (w 0x1f4443683090302 0x3acc4008a910f1e 0x4ec00185950b0e 0x9545af404189b6) (w 0x11635687a710c6 0x3b4c2418ea30081 0x21bc52088b30056 0x16542c38a9110da))) (q (q (w 0x22c0348163008a 0xb9c0f180870106 0x4ec388866b0ca2 0xa5a015c70b09b6) (w 0x1da40f888f709a2 0x1de410186970dee 0xac506800112fa 0x281c2068a09133e)) (q (w 0x44fd80b303d2 0xf2c5898b048083 0x159a022c70b0b2a 0x14c4198a5501fe) (w 0xb942b58c6b066e 0x236c46788d51036 0x31ea027c13b0e22 0x1c2c001804f1892)))) (q (q (q (w 0x11626d80450cd6 0x1142e8849b12a9 0x28244be80210b8e 0x28340f48939081a) (w 0x10dc1a68954808b 0x289443f840103c6 0x233c4668365156a 0x25f401080451a6e)) (q (w 0x11650681e91272 0x289c4b1848518f5 0x205440c89271642 0x11437687230676) (w 0x4ec3888a090006 0x382c21b404589b6 0xe644aa834d0492 0x1041a28d71008a))) (q (q (w 0x281c05981e91272 0x25f42af89fb00ba 0x14010800102be 0xaa020c03f006e) (w 0x31b44cc402b83d2 0x279c01089e90056 0x1df400080050ab2 0xae00080050ab2)) (q (w 0x1e3c7598583171d 0x3fc07983f107e6 0x194c03d88a915d2 0x1161e284db0006) (w 0x16845bd86991dd1 0x13e26986111b8e 0x2dec168835d1bbd 0x1a5c2be8acb16e6)))))) (q (q (q (q (q (w 0x1cd4269804f0c0a 0x2c4426f404f8f0a 0x28e453f8c9f12c6 0x1f143e18a97124e) (w 0x2e3a02dc4db0006 0xfc426d8c9f0fba 0x32d4028405d87e6 0xcb419b8345047a)) (q (w 0x3a5469d8365108e 0xbfc37686f10052 0x3acc2228045187e 0x238c3c787e10fce) (w 0x8407780ff01e6 0x136c09d87110e16 0xfcc1f883ef078a 0x219444c88691036))) (q (q (w 0x402e8ad711b2 0xea423d40298006 0x23a402789a50cd6 0x105403e89611256) (w 0xa44548165082e 0xc02e88651166 0x7c40f484db0ab2 0x4ec002802b00b6)) (q (w 0xa4c07a40298002 0x193c55680e715d2 0x21145d28a310006 0x327c07f83c510de) (w 0x4ec293886d152e 0x2692022c4db0e22 0x23a202dc02118da 0x243c1a2892b009e)))) (q (q (q (w 0x2e94022805b0f32 0xa4293886f108a 0x142ac802103e2 0x7a426d813b0e22) (w 0xa6000802b078a 0x322417f80ef1095 0x290440e8c9f0c5e 0x136c3858a971462)) (q (w 0x197432f8659078a 0x286424f837e808b 0x171c3bd8c650c22 0x22bc0f88a2711f6) (w 0x22f42c0804510da 0xa432c865f0cb6 0x1c4439a80210056 0xa626d80010276))) (q (q (w 0x27840188c6d1339 0x156401080010052 0x2b744ce4029800a 0x1e0400389e10062) (w 0x84000802902de 0x82014c0050ab2 0x3cb40ff402b98da 0x90402c8f59103a)) (q (w 0x1c44001884300ea 0x9a018c4db0276 0x24c65586110992 0xc41c981a5018a) (w 0x24ec5208a111712 0x1c0598a970eb6 0x9a018ca1505ce 0x2f2c07780930fe2))))) (q (q (q (q (w 0x358c7ac86a31daa 0x1c845a987690eda 0x255c3bd85e70062 0xb9c03981e3078e) (w 0x840018a1500a2 0x4ec3888a111302 0x1d6c49d802b1342 0x142ac89e5152e)) (q (w 0x27f400380b30002 0x1da42f38024804f 0x410186970dee 0x2fca012c0270f0a) (w 0x3964423840f0442 0x1441738e7300e6 0x2f2c05d8c85142a 0x1840db87e106ca))) (q (q (w 0x238c49d89570066 0x258c58888f901de 0x59463e81e903c6 0x1fb443688af03e2) (w 0x1ec01288250f8a 0x136c2ba802b1342 0x284409d80070166 0xa44c089e513fa)) (q (w 0x400180410ab2 0xfc01b80050042 0x961c9857c800f 0x39bc42d897b0965) (w 0x293c1e4827d1dbe 0x8fc37686f1060e 0x9419b833b00ea 0x5bc03c89f70f0a)))) (q (q (q (w 0x59416f80ef00ae 0x1fb4420886d03e2 0x27cc01088150f8a 0x9444f6813b0e22) (w 0x277c03d89f10ca6 0x400289ef0ab2 0x16c434b8b7a804f 0x7a44a889351d1e)) (q (w 0x23cc269873503c6 0xa6000878503e2 0x1a6434d85ab0705 0x7a457684ce8057) (w 0x5bc01582f70dee 0x7c447984d30052 0x25d401087990f0a 0x1f1a014c00113de))) (q (q (w 0x1fc21687c30102 0x27dc173807902de 0x1ec0138a310052 0x27cc01082510ca6) (w 0x277c00089f113da 0x9e00289ef0ab2 0x27bc0138c6d1335 0x8401b803f000e)) (q (w 0x1a8c2f78b48800f 0x2f2c0e28cf0804f 0x78c49c89550256 0x1bfc13f8db903d2) (w 0x80c34b857d0dee 0x23dc4be8021021e 0x1c2a7800103e2 0xed2014c735000a))))))))) (q (q (q (q (q (q (q (w 0xae19d80750de2 0x153c50687790051 0x841d68005000e 0x14003854f141a) (w 0xd1433d82ca8053 0xa40b78d6d0efe 0x150c4fd8021141a 0xa600280070a9e)) (q (w 0x8438986670599 0x400280070a9e 0xc431982cc8063 0x14003854f0042) (w 0x7a400040318002 0xdd41e189388067 0x235c466403786ca 0x18ac436889908a6))) (q (q (w 0x1c14327866b0ac2 0x10dc503861707de 0x2d04106822b1eba 0x4ec2a989e30bc6) (w 0xdc000854313f6 0x153c018816f0052 0xb340108007000a 0x1c002854f0002)) (q (w 0xdc09582cc806f 0x14003854f0042 0x80428240378002 0x2a84610818b1702) (w 0x1584503861b03be 0x3d841068e590fda 0x5bc355897d0002 0x4ac4f1899f0caa)))) (q (q (q (w 0x24e41738a2f033a 0x7c447b802103d2 0x154c01b899f0052 0x153c00080310a86) (w 0x382201fc005000e 0xbfc72c8041874a 0xd94199832d041a 0x7a449c812b007e)) (q (w 0xdc4cf865505ce 0x1c442a989e30042 0x153c2a189fb0276 0xa40008005000e) (w 0x1e740158a06806f 0x28fc1f7823d0db2 0x1fac17288431462 0x282472c83a50fda))) (q (q (w 0x1954000813b0e22 0x2d44fa402b85ce 0x12540ce86a51416 0x190c11e86490c8e) (w 0xcc417f86ff0082 0xd941b9802b041a 0xb9c517871112fa 0x267c0f489390256)) (q (w 0x154c4f18037068a 0x150c4fd813b0052 0x153c018816f0002 0xae0108007000a) (w 0x282c2db80171919 0x291c32482d5092a 0x4ac37f8701063e 0x1a941cf8d908063))))) (q (q (q (q (w 0x8f401883311796 0x25f472c8643041a 0xb9c4f186550002 0xc60958345133e) (w 0x2bc0db8beb1795 0x6741768a0b0b6e 0x2fe441483ab0726 0xac0f888f70062)) (q (w 0xb9c0f489390256 0xd14389899f145e 0x154c4be8029006e 0x8400080070a9e) (w 0x28f40c94005800a 0x12003c5cb07e2 0x27aa002c00103ea 0x27aa010c0cb0a92))) (q (q (w 0x27ea010c0210aa6 0xbbc39a85a70ab2 0x40af80050626 0xa42a385708053) (w 0x1a22014c7350022 0x153c01e402b8556 0x57c002831305de 0x78c4a940318002)) (q (w 0x157c13481130eee 0x25e4014840d0062 0x57c002831305de 0x2de472940318002) (w 0x65a01bc2810c36 0xa4206877f056a 0xfe14080310a86 0xdc017802b0031)))) (q (q (q (w 0xa420680050626 0xfc30d80310a86 0x1a1c00580188057 0x186c00283131926) (w 0x186c005402f8506 0x222005c0310056 0x35d411683b709da 0x2c00c8687002e)) (q (w 0xc4015802f0ade 0x2e0ef803f0502 0x257c3a88f0d1271 0x1ca43b9836506de) (w 0x78c01185788057 0x203c56b84fb0b02 0x281c1e2802b146a 0xa0400585470052))) (q (q (w 0x4040188773004e 0x2e00880050002 0x151c011c01113dd 0x2a2c01885430016) (w 0x219c0b0833c8017 0x1fb43f58ac3147e 0x9e03d8301182e 0x62014c09910cd)) (q (w 0x10ec36384911a72 0xcfc61c82b1166e 0xae38a871b07fa 0x15fc72981cb0b81) (w 0x13bc06180df061e 0x2d4400c83d907fe 0x1d5c6da802b0016 0xb1c30d8d3d0eba)))))) (q (q (q (q (q (w 0xc4c38a834b166e 0x40af871b000a 0x37c46ba402b8502 0xd2c59b802b07aa) (w 0x14189800102be 0x1b2c6ba402b8e36 0xc4c1a58b370e2a 0x1c6c000815f000a)) (q (w 0x109c3638c44805f 0xde18783628063 0x10ec004801b0e3e 0x3b8c017803102ee) (w 0x36cc1a58b371296 0x1c6c38a802b0aee 0x14189815f0c36 0x28bc000401b8002))) (q (q (w 0xde4547819a8057 0x281c49c89ab0cd6 0x16040fa816f141a 0x3a406f857f02ba) (w 0x34f43ab8d590eba 0x400283010626 0xfb469284ef0016 0x7400787150036)) (q (w 0x144c67a8bf6805f 0xc6277871b071a 0x27bc4fd8a090745 0x1065cc89ec807f) (w 0x11654d82670821 0x114027c011007d 0xc4c000815f0696 0xc4022c40d000a)))) (q (q (q (w 0x1c6c00e8037005e 0x139c57e8d98805f 0x1402780008063 0x4c2068609006f) (w 0x1c6c00d804507da 0x7d40e9802a808b 0xc441ad856d0002 0xc4273838d01d2)) (q (w 0x564004801307b6 0xc4c01783fd0802 0x114000815f000a 0x99c6be8c3c8013) (w 0x242d186490496 0x57c017834b008a 0x1c6c00283130002 0x103401b40099b6a))) (q (q (w 0xae40248e7c8027 0x2ef4529816510ce 0xdac439881b0f96 0x1b7c2938bfd06ee) (w 0x1c4409d810109b6 0x27ec5048a0713de 0x1044fd402b8602 0xc669c8a0a805f)) (q (w 0x10e201bcd3913ad 0x22341df87cb189a 0x3b5a020c6030586 0x404020858d1a72) (w 0x127c2478031006e 0x14e468781330b8e 0x1400983fd069e 0x1bf400d800b0002))))) (q (q (q (q (w 0x34e424040318012 0xde37e83fd18ea 0x1d741a5824b0c95 0x14189800102be) (w 0x106200871b0e2a 0x342c03280670001 0x34941a5824b011a 0x40af84010e36)) (q (w 0xde2022c0050626 0x283449c866b010a 0x1604024c1f5140e 0x192c09786c70a22) (w 0x15402f84970876 0x1004020804502ae 0xc4c0af8015001a 0x1bdc00080050602))) (q (q (w 0xc401b87150dfa 0x5600484810036 0x400283010091 0x15fc06e83b6806f) (w 0x160428785111b32 0x34942f6819d006e 0x120400a800100ce 0xc437e820b0dee)) (q (w 0xe2004c01b0012 0x192c13384cd0022 0xc4c0af834b0d46 0xfec38d8001000a) (w 0x2c00081790012 0x56008816e8013 0x99c29940318016 0x349401b40419536)))) (q (q (q (w 0xf4c1c685810b6e 0x14e41338cf6806f 0xd2022c3fd0a66 0xfc1e98039013e) (w 0x44004840d000a 0x10438d40358002 0x2201ac009006a 0x1c6c38a86fd008a)) (q (w 0xdc0094039806a 0x6c01a86fd0072 0x12004c0310012 0x40af8009138e) (w 0x14744c740098382 0x1b7c51a8807147e 0x119454840138602 0x159c5048ad909fa))) (q (q (w 0x2dfc5cc84db0f72 0x28fc08087090602 0x203c56b88071472 0x1564000803d1776) (w 0x2c00480210a92 0x6e0028215081a 0xd607e806f0051 0x1564000801b0099)) (q (w 0x162200dc0090aa6 0xfd441b860706e2 0x149c29284851076 0x2401087090006) (w 0x1c44002840d0016 0x39f201bc0010276 0xc74630821906d6 0x30fc15c87e50c0e))))))) (q (q (q (q (q (q (w 0x21cc40d8bbd1c5e 0x1c241808003006e 0x103400580090042 0x4ec388801b000a) (w 0x7d401540398002 0x15242a985590002 0x103400580090042 0x27ca015c61d000a)) (q (w 0xdc01c886d11c2 0xc4c388802b00a6 0x6c0048553000a 0x156401780008037) (w 0x2401085490aa6 0xbe002840d0016 0x23840b285950095 0xc4c08084fd0ace))) (q (q (w 0x2a5c09d87110e12 0x20643e48b21009a 0x6c19e8acd102a 0xbc388813b0056) (w 0x156400080050602 0x2c00480210aa6 0x136c026401b881a 0x1564000801b005e)) (q (w 0x8a00dc0090aa6 0x8e00485530ab2 0x281c30d83710025 0x156400080231732) (w 0x103400580090042 0x26017801b000a 0xbc46f1814902a9 0x40af800f001a)))) (q (q (q (w 0x72006c4e50a86 0x3e0728c630b6e 0x3e007869710fd 0x3c5461084750bc1) (w 0x3c00f80e50ea6 0x13943d684990502 0x6e2b7861b0a86 0x2ef444c88db0161)) (q (w 0xdc43848319101a 0x7e03d8028803b 0x2d1c296823d1969 0x1bdc0128db90dca) (w 0x349410187790c02 0x203c506881515ae 0x40451a85c30976 0x281c00489e30002))) (q (q (w 0x2c0b7800506e2 0x340858a2e8043 0x24e401089ef0a86 0x860008a8912fa) (w 0x3400d829d001d 0x3630d854309ca 0xc4c1a0822d16d5 0x186c004800b000a)) (q (w 0x195419a8640801f 0x2fe44e482e71212 0x209440787c9101a 0x6e1b88a351586) (w 0x37c1138d5916e9 0x3c43f8b6b01c2 0x6c4cf856f0682 0x16040f189550be6))))) (q (q (q (q (w 0x344f781011736 0x80c69e8a0d0d4a 0x186c000831303be 0x25f400489e30042) (w 0x5bc00283711272 0xcc0088a890016 0x80c00d8a02801b 0x244f080050002)) (q (w 0x6e005800d140a 0x1dec2f382271811 0xd045b5813101b6 0x78c2c08953001e) (w 0x2814189815f172e 0x400480050016 0x6c4ce8033126e 0x29c00689ed0c36))) (q (q (w 0x280a007c00d0012 0x2542e1899d0342 0x7c447a800f13fa 0x244f0800113da) (w 0x2c0068a05000a 0x444fd400f8f22 0x3182006c00d001e 0x3e384873f151e)) (q (w 0xe6a00dc3710009 0x153c59f40218e46 0xc4c000815f0047 0x6ec2b44029800a) (w 0x239c4c484e30f26 0x11c3e985b50426 0x28e400187fb0ffa 0x28fc19e823f1c5e)))) (q (q (q (w 0xae180813b0e22 0x13845ae83f11c45 0x20c45db83d108be 0x3c43ca878703fa) (w 0x318410987410ce2 0xc0c3928529188e 0xa243dc802b06d6 0x2b0c5208a3f108a)) (q (w 0xc3e287c30f8e 0x1ec38487110602 0xe54717402f8caa 0x1ed44624033947e) (w 0x1e003858516ba 0x1e5429281fd0a6d 0x166c1f984e10ac6 0x1d04418887508be))) (q (q (w 0x32a4359825c806f 0xdc3c383f30482 0x311c3a08671000e 0xcc46787eb107e) (w 0xc04001836b0e4a 0x195403d87090e22 0x3f4078813b1212 0x117a003c02f085a)) (q (w 0xb6c417878f07e6 0x2d5c3f5883f04ba 0x195403d80030056 0xa245918e588057) (w 0xce32a82e1041e 0xde07c809906f1 0x3f448480f10055 0x1c240178007085a)))))) (q (q (q (q (q (w 0x4ec03d80370066 0x17f453440078602 0x3400084ab03ca 0x16d2015c0050e12) (w 0x27cc00b8101041a 0xac5048029012e 0x197c32d8a110c36 0x94432a80070cb2)) (q (w 0x1464004800b0002 0x1438486ab001a 0x153c2d68df6800f 0x3e44f98ea9127a) (w 0x3c00988cf01de 0xc04000801b1912 0x1c2400687110016 0x5e32f8659000a))) (q (q (w 0x186c00b81f51411 0x27c200bc0011422 0x281c3bd8c87014a 0x1c2409d87110006) (w 0x40068017000a 0xa44cf40178022 0x24c07640299336 0x321c4a889350bce)) (q (w 0x2c00283130ef6 0x77c30d82810012 0x45c01d88908057 0x80434585b7152a) (w 0x1eb40ce8c210032 0x2554550893911ee 0x1a94014802b13de 0x7c4009824f03be)))) (q (q (q (w 0x186c1b881e303d2 0xc4c0038011002e 0x1aac004800b000a 0x201a003c001001a) (w 0x12b4630800f0042 0x244021400f8006 0x32040c2889107c2 0x3c0778a95035e)) (q (w 0x6422e85b7015e 0x23dc0ce8d3d0d46 0x255449c820d0432 0x78c0f4801d03e2) (w 0x2c00283010626 0x19ac000800d0d56 0xdc450480070c9e 0x170c4f74017800a))) (q (q (w 0x1c0008005002e 0x161c1bb839a802f 0x1114009885f0b2a 0xc08084db0c02) (w 0x1ad401688b88033 0x1844663849f047a 0x2dd434980931902 0x34f47ae86a30ef6)) (q (w 0x254449a88f30bce 0xdc40f181e903e2 0x146400480010032 0x1c243558281001a) (w 0x1c327866b000a 0x4c4f94021802e 0x3400280210036 0x4400b87910002))))) (q (q (q (w 0x64011899a8027 0xc4c000815f0bf2 0x268c003800d000a 0x17f403840178026) (w 0x5c4cf84ab03ca 0x400280131346 0x1c327866b001a 0x24c26486108027)) (q (w 0x1dec3b486a30902 0x24d447985e7031a 0x78c0f481f112a2 0x1bf437b86ab0002) (w 0x4c30b8e5f0f22 0x1c24003866b0c9e 0x5e0008005001a 0x120446d850b05d9))) (q (w 0x42c085b715ca 0x660ce800d000a 0x1ac00788ef157d 0xe5c73e812307e6) (w 0x38bc19e83a7072a 0xdc4384813b0e22 0x193c335801d0432 0xf8602)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,24),(1,67),(2,52),(3,68727060856905),(4,201),(5,253),(6,86),(7,1900459113676713432642508546837561301390245351296189399065),(8,97),(9,1017882242846367784),(10,2064508),(11,1013378643218997288),(12,68614694683364927627829356),(15,250085952787434856848308748308),(18,17181843519),(19,35667038249726362591215641),(24,124),(25,309519164669212535031622606873),(26,30527332525343722908598277),(27,37780887443024900887068680),(82,170160791926429042850007756575958416695318),(83,132506520830152),(257,1974498),(405,3726625148993387438105),(464,12819210398),(465,3911101603528082628633),(657,1540282755446259734),(672,126035128867289459990233148),(702,17181843646),(708,35062058781549237331238932),(709,77380144857949219730170025),(735,1153031462212763720),(783,123709353615517),(961,122609238007904),(967,1787965337157812228),(1100,3481957),(1124,4612194980714644938793),(1260,13577884560991651110985),(1304,3416421),(1377,3416373),(1424,3514711),(1451,262463237744544753136515039236),(1489,77380550699847784177467564),(1584,1387177408733814804),(1603,17181712597),(1607,1711436585663029340),(1612,13134604256868827963428),(1626,16174858406),(1720,1974456),(1756,140754267545822),(1788,1022438075987951764),(1815,1396163717401845785),(1839,19275996696640531701769053591679967257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1562894 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x31841df80ef1bf1 0x3c40a8ac30a82 0x7a44aa89390032 0x27bc504837103c6) (w 0x185c0088e5f002e 0x3400080130dfa 0x193c33580050e12 0x166c647400f800e)) (q (w 0x226445788d713b2 0x11042248c991462 0x3c43c78b5710ee 0x7c01b836b0482) (w 0x23240138033006a 0x3c03d832b042a 0xc0400180070c9e 0x4006813b0e22))) (q (q (w 0x1e00287090d56 0x277c4a7861f1265 0x278c1d181e303d2 0x3400280010022) (w 0x54003800913ce 0x1e0c1d040078016 0x2c132858b1746 0x2428c80a70022)) (q (w 0xfbc65a86971ae2 0x38bc40c8b210a46 0x171c002857d0726 0x1de410186f71b72) (w 0xd2c000800d0276 0x14189815f1ae2 0x2944fb400b8002 0x2864506877b190e)))) (q (w 0x1c4400180110016 0x1c000800d0276 0xe00280310e12 0x16240fa81010b7d) (w 0x27a43bc8371004a 0x1c01887090006 0x40028009001a 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h64 h115 h116 h122 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562894 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u115 Z1801 115),(R u16 Z2450 16)⟩,⟨⟨Z164,Z3758,Z164,Z164⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z2793⟩,⟨⟨Z475,Z3916,Z475,Z475⟩,(R u57 (R u27 Z1239 27) 57),Z2142,(R u121 Z2944 121)⟩,⟨⟨(R Z642 u5 5),Z4002,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1543,Z2329,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z908,Z4163,Z908,Z908⟩,(R Z1842 u44 44),Z2551⟩,⟨⟨Z187,Z3795,Z187,Z187⟩,(R u85 Z1106 85),Z2016,Z2842⟩,⟨⟨Z499,Z3936,Z499,Z499⟩,Z1316,(R Z2191 u44 44),Z3105⟩,⟨⟨(R u16 Z686 16),Z4026,(R u16 Z686 16),(R u16 Z686 16)⟩,(R (R Z1600 u91 91) u96 96),Z2359,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z944 27),(R u37 Z1876 37),(R u115 Z2636 115)⟩,⟨⟨(R Z352 u69 69),Z3841,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1154,Z2048,Z2887⟩,⟨⟨(R u27 Z531 27),Z3959,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1367 27),(R Z2222 u123 123),(R Z3181 u64 64)⟩,⟨⟨Z763,Z4081,Z763,Z763⟩,Z1723,Z2378,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1017,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3896,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨(R u16 Z566 16),Z3982,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u85 Z1493 85),Z2276,(R u127 Z3247 127)⟩,⟨⟨(R u16 Z782 16),Z4104,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1756,Z2415,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4135,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u115 Z1811 115),Z2472⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z2797⟩,⟨⟨Z480,Z3921,Z480,Z480⟩,(R u57 (R u27 Z1251 27) 57),Z2154,(R u57 Z2953 57)⟩,⟨⟨Z648,Z4008,Z648,Z648⟩,(R Z1547 u96 96),Z2339,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,Z1846,Z2562⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,(R u85 Z1110 85),Z2025,(R u127 Z2852 127)⟩,⟨⟨Z503,Z3942,Z503,Z503⟩,Z1328,(R Z2195 u44 44),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z716,Z4036,Z716,Z716⟩,(R u32 (R u16 Z1620 16) 32),Z2366,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z969 115),(R u37 Z1885 37),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1159 85),Z2052,Z2894⟩,⟨⟨Z542,Z3964,Z542,Z542⟩,(R u124 Z1440 124),(R u124 Z2257 124),Z3192⟩,⟨⟨Z768,Z4085,Z768,Z768⟩,Z1728,Z2383,Z3437⟩⟩,⟨⟨⟨Z149,Z3715,Z149,Z149⟩,Z1026,(R u101 Z1932 101),Z2753⟩,⟨⟨(R u65 Z449 65),Z3900,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨Z599,Z3990,Z599,Z599⟩,(R u32 Z1504 32),(R u37 Z2291 37),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4110,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,Z1761,(R u127 Z2420 127),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4142,Z896,Z896⟩,Z1821,(R Z2485 u80 80)⟩,⟨⟨Z179,Z3774,Z179,Z179⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z2804⟩,⟨⟨Z488,Z3927,Z488,Z488⟩,(R Z1282 u91 91),(R Z2166 u122 122),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4014,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1552 u96 96),Z2343,Z3322⟩⟩,⟨⟨⟨Z61,Z3632,Z61,Z61⟩,Z927,Z1855,Z2567⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,Z1129,Z2031,Z2872⟩,⟨⟨Z509,Z3948,Z509,Z509⟩,(R Z1339 u122 122),Z2207,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z720 u80 80),Z4040,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2370,Z3401⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u101 Z1891 101),Z2660⟩,⟨⟨(R Z404 u80 80),Z3874,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1170 85),Z2056,(R Z2907 u116 116)⟩,⟨⟨Z551,Z3970,Z551,Z551⟩,Z1470,Z2262,(R Z3207 u122 122)⟩,⟨⟨(R Z772 u80 80),Z4091,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1737,Z2400,Z3446⟩⟩,⟨⟨⟨Z156,Z3722,Z156,Z156⟩,(R Z1038 u116 116),(R u101 Z1937 101),Z2767⟩,⟨⟨Z462,Z3906,Z462,Z462⟩,Z1218,Z2112,(R u57 Z2927 57)⟩,⟨⟨(R Z612 u80 80),Z3994,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1513 32),(R u101 Z2310 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4116,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,Z1770,Z2426,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z4154,Z901,Z901⟩,Z1831,(R Z2511 u51 51)⟩,⟨⟨Z183,Z3780,Z183,Z183⟩,Z1102,(R u101 Z1998 101),(R u115 Z2838 115)⟩,⟨⟨Z495,Z3931,Z495,Z495⟩,(R Z1310 u28 28),Z2170,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z671,Z4022,Z671,Z671⟩,(R u32 (R u27 Z1559 27) 32),Z2349,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R Z1868 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z331,Z3832,Z331,Z331⟩,(R u21 Z1140 21),Z2044,Z2882⟩,⟨⟨(R u27 Z520 27),Z3952,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R u27 Z1363 27) u28 28),(R Z2217 u123 123),Z3168⟩,⟨⟨Z724,Z4046,Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),Z2374,Z3417⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,(R u32 Z1187 32),Z2064,(R u57 Z2914 57)⟩,⟨⟨(R Z562 u91 91),Z3975,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u85 Z1482 85),(R u124 Z2266 124),(R u127 Z3240 127)⟩,⟨⟨Z776,Z4096,Z776,Z776⟩,Z1752,Z2409,Z3470⟩⟩,⟨⟨⟨Z160,Z3746,Z160,Z160⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z2776⟩,⟨⟨Z471,Z3910,Z471,Z471⟩,Z1227,(R Z2138 u44 44),(R u121 Z2940 121)⟩,⟨⟨(R Z616 u80 80),Z3998,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1519,(R u101 Z2317 101),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u16 Z799 16),Z4122,(R u16 Z799 16),(R u16 Z799 16)⟩,Z1796,Z2435,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4129,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u115 Z1808 115),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z2794⟩,⟨⟨Z476,Z3918,Z476,Z476⟩,(R u57 Z1242 57),(R Z2143 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z644 u5 5),Z4005,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1544,Z2330,Z3304⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,Z920,(R Z1843 u44 44),Z2554⟩,⟨⟨Z191,Z3800,Z191,Z191⟩,(R u85 Z1107 85),Z2017,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z500,Z3938,Z500,Z500⟩,Z1317,(R Z2192 u44 44),(R u57 Z3111 57)⟩,⟨⟨Z696,Z4028,Z696,Z696⟩,(R u32 Z1608 32),Z2361,Z3338⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,(R u27 Z953 27),(R u37 Z1878 37),(R u115 Z2639 115)⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,(R u85 Z1156 85),Z2049,Z2888⟩,⟨⟨(R u27 Z532 27),Z3961,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1434,(R u124 Z2252 124),(R Z3182 u64 64)⟩,⟨⟨Z765,Z4082,Z765,Z765⟩,Z1724,Z2379,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3897,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1197 32),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨(R u16 Z576 16),Z3983,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1496,(R u37 Z2278 37),(R u127 Z3251 127)⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4105,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,Z1757,(R u127 Z2416 127),Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4136,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1813,Z2475⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,(R u85 Z1069 85),Z1983,Z2798⟩,⟨⟨Z481,Z3922,Z481,Z481⟩,(R u121 Z1268 121),Z2156,(R u57 Z2954 57)⟩,⟨⟨Z650,Z4009,Z650,Z650⟩,(R Z1548 u96 96),Z2340,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,Z924,Z1848,Z2563⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,(R u85 Z1111 85),Z2028,Z2859⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,(R Z1336 u122 122),Z2198,(R u121 Z3137 121)⟩,⟨⟨Z717,Z4037,Z717,Z717⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2367,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u115 Z972 115),(R u37 (R Z1888 u5 5) 37),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨(R Z401 u80 80),Z3869,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1166 85),Z2053,Z2899⟩,⟨⟨Z543,Z3967,Z543,Z543⟩,(R (R Z1441 u91 91) u96 96),Z2258,Z3199⟩,⟨⟨Z769,Z4086,Z769,Z769⟩,Z1729,Z2387,Z3439⟩⟩,⟨⟨⟨Z150,Z3716,Z150,Z150⟩,Z1029,(R u101 Z1933 101),Z2764⟩,⟨⟨(R u65 Z450 65),Z3901,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z600,Z3991,Z600,Z600⟩,Z1507,(R u37 Z2296 37),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u16 Z790 16),Z4112,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1762,Z2421,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4143,Z897,Z897⟩,Z1822,(R Z2486 u80 80)⟩,⟨⟨Z180,Z3775,Z180,Z180⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2806⟩,⟨⟨Z489,Z3928,Z489,Z489⟩,Z1288,(R Z2167 u122 122),(R u124 Z3097 124)⟩,⟨⟨(R Z668 u69 69),Z4017,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2345,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,Z1859,Z2586⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,(R u21 Z1130 21),Z2035,Z2875⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,(R Z1340 u122 122),Z2209,(R u121 Z3150 121)⟩,⟨⟨(R Z721 u80 80),Z4041,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2371,Z3403⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u101 Z1894 101),Z2663⟩,⟨⟨(R Z405 u80 80),Z3875,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1171 85),Z2057,(R Z2908 u116 116)⟩,⟨⟨Z556,Z3971,Z556,Z556⟩,(R u85 Z1475 85),(R u124 Z2263 124),(R Z3209 u122 122)⟩,⟨⟨(R Z773 u80 80),Z4092,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1749,(R Z2405 u63 63),Z3447⟩⟩,⟨⟨⟨Z157,Z3724,Z157,Z157⟩,(R Z1039 u116 116),(R u101 Z1938 101),Z2768⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,Z1220,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R Z613 u80 80),Z3995,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u32 Z1515 32),(R u101 Z2311 101),(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u16 Z795 16),Z4118,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1774,(R u127 Z2427 127),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4155,Z903,Z903⟩,(R Z1839 u44 44),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z184,Z3782,Z184,Z184⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u115 Z2839 115)⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,(R Z1311 u28 28),Z2183,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R u16 Z675 16),Z4023,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u27 Z1565 27),Z2351,Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,Z934,(R Z1869 u116 116),(R Z2592 u122 122)⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R u21 Z1141 21),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u27 Z522 27),Z3953,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R u27 Z1364 27) u28 28),(R Z2219 u123 123),Z3178⟩,⟨⟨Z740,Z4048,Z740,Z740⟩,(R u101 (R u65 Z1703 65) 101),Z2375,Z3418⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,(R u57 Z2067 57),(R u57 Z2915 57)⟩,⟨⟨(R Z563 u91 91),Z3977,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u85 Z1484 85),(R u124 Z2268 124),(R u127 Z3241 127)⟩,⟨⟨(R u16 Z778 16),Z4099,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1753,(R u127 Z2411 127),Z3473⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,(R u21 Z1046 21),Z1957,Z2790⟩,⟨⟨Z472,Z3912,Z472,Z472⟩,(R Z1230 u96 96),(R Z2139 u44 44),(R u121 Z2941 121)⟩,⟨⟨(R Z617 u80 80),Z3999,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1532,(R u101 Z2320 101),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z830,Z4124,Z830,Z830⟩,(R u115 Z1797 115),Z2437,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4131,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1809,Z2462⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,(R u85 Z1064 85),(R u37 Z1969 37),Z2795⟩,⟨⟨Z478,Z3919,Z478,Z478⟩,(R u57 Z1245 57),Z2145,(R u57 Z2951 57)⟩,⟨⟨Z645,Z4006,Z645,Z645⟩,Z1545,Z2332,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R Z1844 u44 44),Z2557⟩,⟨⟨Z264,Z3816,Z264,Z264⟩,(R u85 Z1108 85),Z2019,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,Z1325,(R Z2193 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z702,Z4030,Z702,Z702⟩,(R u32 (R u16 Z1609 16) 32),Z2362,Z3339⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,(R Z959 u51 51),(R u37 Z1879 37),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,(R u85 Z1157 85),Z2050,Z2889⟩,⟨⟨Z534,Z3962,Z534,Z534⟩,(R u124 Z1435 124),Z2253,Z3183⟩,⟨⟨Z766,Z4083,Z766,Z766⟩,Z1726,Z2381,Z3433⟩⟩,⟨⟨⟨Z139,Z3712,Z139,Z139⟩,Z1020,(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3898,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1199 32),(R u121 Z2093 121),(R u57 Z2921 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3984,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1500,(R u37 Z2284 37),(R u127 Z3252 127)⟩,⟨⟨(R u16 Z784 16),Z4106,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1758,Z2417,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4137,Z883,Z883⟩,Z1818,(R Z2483 u80 80)⟩,⟨⟨Z177,Z3764,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z2802⟩,⟨⟨Z484,Z3923,Z484,Z484⟩,(R u121 Z1271 121),Z2158,(R u57 Z2955 57)⟩,⟨⟨Z651,Z4010,Z651,Z651⟩,(R Z1549 u96 96),Z2341,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,Z925,Z1849,Z2565⟩,⟨⟨Z287,Z3826,Z287,Z287⟩,(R u85 Z1112 85),Z2029,Z2860⟩,⟨⟨Z505,Z3944,Z505,Z505⟩,(R Z1337 u122 122),Z2201,(R u121 Z3138 121)⟩,⟨⟨(R Z718 u80 80),Z4038,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1659,Z2368,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z981 115),(R u101 Z1889 101),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z402,Z3872,Z402,Z402⟩,(R u85 Z1167 85),Z2054,Z2900⟩,⟨⟨Z545,Z3968,Z545,Z545⟩,(R u21 Z1456 21),(R u124 Z2259 124),(R Z3205 u122 122)⟩,⟨⟨Z770,Z4087,Z770,Z770⟩,Z1732,Z2389,Z3443⟩⟩,⟨⟨⟨Z151,Z3718,Z151,Z151⟩,Z1036,(R u101 Z1934 101),Z2765⟩,⟨⟨Z455,Z3904,Z455,Z455⟩,Z1214,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z601,Z3992,Z601,Z601⟩,(R u32 Z1511 32),(R u101 Z2304 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4114,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1763,(R u127 Z2424 127),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4144,Z898,Z898⟩,Z1825,(R Z2487 u80 80)⟩,⟨⟨Z181,Z3776,Z181,Z181⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z491,Z3929,Z491,Z491⟩,Z1305,(R Z2168 u122 122),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z669 u69 69),Z4020,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R u27 Z1554 27) 32),Z2346,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,Z930,(R Z1865 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,(R u21 Z1131 21),Z2042,(R Z2880 u64 64)⟩,⟨⟨(R u27 Z515 27),Z3950,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u27 Z1358 27),Z2211,Z3158⟩,⟨⟨Z722,Z4042,Z722,Z722⟩,(R u37 (R u1 Z1678 1) 37),Z2372,Z3408⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,Z992,(R u101 Z1895 101),Z2666⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,Z1180,Z2058,(R Z2910 u116 116)⟩,⟨⟨(R Z559 u91 91),Z3972,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1478 85),Z2264,(R Z3210 u122 122)⟩,⟨⟨(R Z774 u80 80),Z4093,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1750,(R Z2406 u63 63),Z3449⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,(R Z1040 u116 116),(R u101 Z1939 101),Z2770⟩,⟨⟨Z465,Z3908,Z465,Z465⟩,Z1221,Z2126,(R u57 Z2929 57)⟩,⟨⟨(R Z614 u80 80),Z3996,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u32 Z1516 32),(R u101 Z2313 101),(R u127 Z3292 127)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4119,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,(R Z1788 u51 51),(R u127 Z2428 127),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,Z4158,Z904,Z904⟩,(R Z1840 u44 44),Z2541⟩,⟨⟨Z185,Z3783,Z185,Z185⟩,(R u85 Z1104 85),Z2009,(R u127 Z2840 127)⟩,⟨⟨Z497,Z3934,Z497,Z497⟩,(R Z1312 u28 28),Z2187,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,(R u127 Z1595 127),Z2353,Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R Z1870 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,(R u21 Z1142 21),Z2046,(R Z2884 u64 64)⟩,⟨⟨(R u27 Z528 27),Z3955,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R u27 Z1365 27) u28 28),(R Z2220 u123 123),(R Z3179 u64 64)⟩,⟨⟨Z761,Z4079,Z761,Z761⟩,(R u101 (R u65 Z1704 65) 101),Z2376,Z3420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1191 32),(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨⟨(R Z564 u91 91),Z3979,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1487 85),(R u124 Z2269 124),(R u127 Z3245 127)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4100,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1754,Z2412,Z3488⟩⟩,⟨⟨⟨Z162,Z3755,Z162,Z162⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z2791⟩,⟨⟨Z473,Z3913,Z473,Z473⟩,(R Z1232 u96 96),(R Z2140 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z618,Z4000,Z618,Z618⟩,Z1533,(R u101 Z2322 101),(R u127 Z3298 127)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u115 Z1799 115),(R u16 Z2439 16),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4133,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u115 Z1810 115),Z2466⟩,⟨⟨Z174,Z3761,Z174,Z174⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2796⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,(R u57 (R u27 Z1248 27) 57),Z2147,(R u57 Z2952 57)⟩,⟨⟨Z647,Z4007,Z647,Z647⟩,Z1546,Z2335,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1845,Z2560⟩,⟨⟨(R Z271 u5 5),Z3820,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1109 85),Z2023,(R u115 Z2851 115)⟩,⟨⟨Z502,Z3941,Z502,Z502⟩,Z1326,(R Z2194 u44 44),(R Z3129 u63 63)⟩,⟨⟨Z707,Z4032,Z707,Z707⟩,(R u32 (R u16 Z1614 16) 32),Z2365,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3658,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,(R u37 Z1882 37),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z395,Z3866,Z395,Z395⟩,(R u85 Z1158 85),Z2051,Z2893⟩,⟨⟨Z539,Z3963,Z539,Z539⟩,(R u124 Z1436 124),(R u124 Z2255 124),(R Z3184 u64 64)⟩,⟨⟨Z767,Z4084,Z767,Z767⟩,Z1727,Z2382,Z3436⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,Z1023,(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3899,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1200 32),(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨Z594,Z3989,Z594,Z594⟩,(R u32 Z1501 32),(R u37 Z2287 37),(R u127 Z3257 127)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4108,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1760,(R u127 Z2418 127),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4139,Z894,Z894⟩,Z1819,(R Z2484 u80 80)⟩,⟨⟨Z178,Z3773,Z178,Z178⟩,Z1076,(R u101 Z1986 101),Z2803⟩,⟨⟨Z486,Z3926,Z486,Z486⟩,(R u121 Z1280 121),(R Z2164 u122 122),(R u57 Z2956 57)⟩,⟨⟨Z657,Z4013,Z657,Z657⟩,(R Z1550 u96 96),Z2342,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1853,Z2566⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,Z1128,Z2030,Z2871⟩,⟨⟨Z506,Z3947,Z506,Z506⟩,(R Z1338 u122 122),Z2205,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z719 u80 80),Z4039,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2369,Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u91 91),(R u101 Z1890 101),Z2659⟩,⟨⟨(R Z403 u80 80),Z3873,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1168 85),Z2055,(R Z2906 u116 116)⟩,⟨⟨Z547,Z3969,Z547,Z547⟩,(R u21 Z1467 21),(R u124 Z2261 124),(R Z3206 u122 122)⟩,⟨⟨(R Z771 u80 80),Z4088,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1735,Z2395,Z3445⟩⟩,⟨⟨⟨Z155,Z3721,Z155,Z155⟩,(R Z1037 u116 116),(R u101 Z1936 101),Z2766⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,Z1215,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z606,Z3993,Z606,Z606⟩,(R u32 Z1512 32),(R u101 Z2307 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4115,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1765,(R u127 Z2425 127),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4146,Z899,Z899⟩,Z1828,Z2488⟩,⟨⟨Z182,Z3778,Z182,Z182⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z492,Z3930,Z492,Z492⟩,(R Z1309 u28 28),(R Z2169 u122 122),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z670 u69 69),Z4021,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 (R u27 Z1558 27) 32),Z2348,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,Z931,(R Z1867 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3831,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z2043,(R Z2881 u64 64)⟩,⟨⟨Z519,Z3951,Z519,Z519⟩,(R (R u27 Z1362 27) u28 28),Z2214,Z3167⟩,⟨⟨(R Z723 u80 80),Z4044,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2373,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R u101 Z1896 101),(R (R Z2671 u51 51) u60 60)⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2061,(R Z2911 u116 116)⟩,⟨⟨(R Z561 u91 91),Z3973,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u85 Z1481 85),(R u124 Z2265 124),(R u127 Z3239 127)⟩,⟨⟨(R Z775 u80 80),Z4095,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1751,(R Z2408 u63 63),Z3456⟩⟩,⟨⟨⟨Z159,Z3745,Z159,Z159⟩,(R Z1041 u116 116),(R u101 Z1940 101),Z2771⟩,⟨⟨Z469,Z3909,Z469,Z469⟩,Z1224,Z2135,(R u121 Z2939 121)⟩,⟨⟨Z615,Z3997,Z615,Z615⟩,Z1518,(R u101 Z2316 101),(R u127 Z3293 127)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4120,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R Z1791 u51 51),Z2430,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z906,Z4159,Z906,Z906⟩,Z1841,Z2548⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,(R u85 Z1105 85),Z2011,(R u127 Z2841 127)⟩,⟨⟨Z498,Z3935,Z498,Z498⟩,Z1315,Z2188,(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨(R u16 Z684 16),Z4025,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u127 Z1599 127),Z2358,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z941 27),(R u37 Z1875 37),(R u115 Z2633 115)⟩,⟨⟨(R Z349 u69 69),Z3840,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),Z2047,(R Z2885 u64 64)⟩,⟨⟨Z530,Z3957,Z530,Z530⟩,(R (R u27 Z1366 27) u28 28),(R Z2221 u123 123),(R Z3180 u64 64)⟩,⟨⟨Z762,Z4080,Z762,Z762⟩,Z1712,Z2377,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3895,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1193 32),(R u57 Z2074 57),(R u57 Z2918 57)⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,(R u85 Z1490 85),Z2271,(R u127 Z3246 127)⟩,⟨⟨(R u16 Z781 16),Z4103,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1755,(R u127 Z2414 127),Z3491⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z2792⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,Z1235,(R Z2141 u44 44),(R u121 Z2943 121)⟩,⟨⟨(R Z640 u5 5),Z4001,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1536,Z2325,(R u124 Z3301 124)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1800,(R u16 Z2444 16),Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
