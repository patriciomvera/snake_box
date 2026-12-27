import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 42333143932933) (lf 10469531676) (lf 42333143932933) (lf 42333143932933)) (lf 1466419) (lf 12544200348022960848916) (lf 16443416757)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 12685107381) (lf 139103053766869) (lf 3293443)) (node (node (lf 18144022470673) (lf 136353804124246) (lf 18144022470673) (lf 18144022470673)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 128655344124076) (lf 5436465223) (lf 16040911055)) (node (node (lf 927828394321764486) (lf 10603749406) (lf 927828394321764486) (lf 927828394321764486)) (lf 31339638464533) (lf 103367511432038389123694614) (lf 8389615675)) (node (node (lf 118209782210711) (lf 1925302) (lf 118209782210711) (lf 118209782210711)) (lf 69823216607263) (lf 69825498701911) (lf 3490067)) (node (node (lf 88255274414894044026257412) (lf 15435915366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687883271) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 1712209) (lf 130857454665904)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 66526963769417) (lf 68727731888189)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 105015642808479) (lf 140202833862815) (lf 3408159)) (node (lf 56627600613383) (lf 48933166964805) (lf 66527500509225) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 86871082516496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 5839167571) (lf 2056419)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 12685107379) (lf 53332555817045) (lf 140204511707358)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 811075) (lf 123709958095056) (lf 3375401)) (node (lf 31339370061863) (lf 1044949476249747592) (lf 16712016041) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 7315497029) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 11289668610479358230546) (lf 1098999269653364932) (lf 8523800679)) (node (node (lf 47830836371463) (lf 136351522422836) (lf 47830836371463) (lf 47830836371463)) (lf 139100906021021) (lf 123709890928797) (lf 3416479)) (node (node (lf 1297089471455674396) (lf 126458870415456) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 125907571875973) (lf 9003056068993060733092) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 5302181903) (lf 140203773452495)) (node (node (lf 44531361898505) (lf 123155906297886) (lf 44531361898505) (lf 44531361898505)) (lf 11363446580124630417428) (lf 118211594469526) (lf 17114833147)) (node (node (lf 10067542152) (lf 13422362691) (lf 10067542152) (lf 10067542152)) (lf 1432213954964602910) (lf 69825364418639) (lf 3293461)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986823) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 11208302727) (lf 3342715) (lf 11208302727) (lf 11208302727)) (lf 3288719375) (lf 123709085573321) (lf 974899)) (node (node (lf 3422773267) (lf 15301640227) (lf 3422773267) (lf 3422773267)) (lf 104465886920854) (lf 6241869851) (lf 139104664395965)) (node (node (lf 1286173) (lf 16644595832) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3326241)) (node (lf 100616656707719) (lf 99135754527523827993837576) (lf 128108608659625) (lf 3342667))) (node (node (node (lf 13490004103) (lf 109960827043856) (lf 13490004103) (lf 13490004103)) (lf 26941189333009) (lf 14430150867) (lf 1859763)) (node (node (lf 46732801122309) (lf 11275165736) (lf 46732801122309) (lf 46732801122309)) (lf 16845889723) (lf 53332555767885) (lf 1148555359906676926)) (node (node (lf 86440483642843358226989070) (lf 123159530176596) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1859779) (lf 15101313232) (lf 3522857)) (node (lf 31338833158153) (lf 745551) (lf 1925227) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (lf 876603) (lf 14832771277) (lf 139104127590573)) (node (node (lf 43432789811215) (lf 10469859356) (lf 43432789811215) (lf 43432789811215)) (lf 12550856883) (lf 1098999269653250196) (lf 8121032761)) (node (node (lf 10671546503) (lf 1597622) (lf 10671546503) (lf 10671546503)) (lf 12684992669) (lf 139103053717709) (lf 3178761)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 7822338331541218279556) (lf 61029808365639) (lf 3244349))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 14966989007) (lf 16040960177)) (node (node (lf 82209907429036952849072140) (lf 15771877406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 134702859460773) (lf 48934106603593) (lf 17114816699)) (node (node (lf 1228936) (lf 14362001475) (lf 1228936) (lf 1228936)) (lf 12819292335) (lf 123710025195735) (lf 3162395)) (node (node (lf 810742502202318980) (lf 16913358972) (lf 810742502202318980) (lf 810742502202318980)) (lf 127008023109831) (lf 57731273498697) (lf 3342663))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 123709085556937) (lf 811091)) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (lf 4094124083) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 85837127537679366701088780) (lf 17047249022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1556668) (lf 9371954918371161129118) (lf 3309861)) (node (lf 127005875298439) (lf 114912455614601) (lf 136904835915977) (lf 3375445))) (node (node (node (lf 13490004101) (lf 136349106503696) (lf 13490004101) (lf 13490004101)) (lf 11879702673) (lf 14430134419) (lf 16712114405)) (node (node (lf 14295408787) (lf 139649252048936) (lf 14295408787) (lf 14295408787)) (lf 68723570860085) (lf 68725718556749) (lf 8389599329)) (node (node (lf 86441664369572614550765582) (lf 15772319828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 89464347826474012186542088) (lf 1794253) (lf 1007723) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 15906611405) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 139648446742556) (lf 87420906365063) (lf 87420906365063)) (lf 31339638579221) (lf 103366625961301253300994070) (lf 16712106216)) (node (node (lf 14429642887) (lf 15033876576) (lf 14429642887) (lf 14429642887)) (lf 139100905906333) (lf 9298154428528259072156) (lf 3326223)) (node (node (lf 55528357437477) (lf 15772450916) (lf 55528357437477) (lf 55528357437477)) (lf 47834058006599) (lf 108203214755541699262988326) (lf 3244351))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 16040714439) (lf 130857723298000)) (node (node (lf 936845489248256140) (lf 11274616867) (lf 936845489248256140) (lf 936845489248256140)) (lf 1098977826827436180) (lf 66526426882121) (lf 8389615709)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 17114325167) (lf 140202833862871) (lf 3440925)) (node (node (lf 1026919682631049348) (lf 139654620758136) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7896134315035445444742) (lf 57731273269289) (lf 3457353))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (lf 16040468655) (lf 15101206729) (lf 2056437)) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (lf 3959840795) (lf 14967070931) (lf 8523735135)) (node (node (lf 846763051944411276) (lf 125357748158536) (lf 846763051944411276) (lf 846763051944411276)) (lf 1597507) (lf 6510338081) (lf 3227943)) (node (lf 1384489) (lf 1044949476249747652) (lf 15638241481) (lf 3490133))) (node (node (node (lf 13490266249) (lf 10469269532) (lf 13490266249) (lf 13490266249)) (lf 11879686289) (lf 12544200349672429731908) (lf 16980549845)) (node (node (lf 14295474325) (lf 109963242962996) (lf 14295474325) (lf 14295474325)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3195139)) (node (node (lf 999886538786652302) (lf 123159664394326) (lf 999886538786652302) (lf 999886538786652302)) (lf 55531042021381) (lf 59930162274341) (lf 3277107)) (node (lf 128104984289447) (lf 1925327) (lf 2056427) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 9887797121271134789636) (lf 13087506460) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959857203) (lf 12544200349672429617172) (lf 8523817079)) (node (node (lf 7822230220957683957892) (lf 126455917625396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107357) (lf 139103053766813) (lf 3318163)) (node (node (lf 53328528793629) (lf 138552827412566) (lf 53328528793629) (lf 53328528793629)) (lf 112713432342661) (lf 9003074085041039229124) (lf 3473717))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 6376005711) (lf 16040911023)) (node (node (lf 927837190414786694) (lf 13087522846) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 122609976533143) (lf 8523833435)) (node (node (lf 118209782145159) (lf 16644489336) (lf 118209782145159) (lf 118209782145159)) (lf 1432179320012783646) (lf 53332690001951) (lf 3178773)) (node (node (lf 99517413531813) (lf 15772467302) (lf 99517413531813) (lf 99517413531813)) (lf 98531217785703672605851654) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 53331750363153) (lf 129757943038128)) (node (node (lf 1812111379) (lf 14227767331) (lf 1812111379) (lf 1812111379)) (lf 104465887019174) (lf 1794139) (lf 8389501021)) (node (node (lf 837756402579759250) (lf 1597547) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551833775) (lf 140202699612375) (lf 3440927)) (node (lf 10847144907794593103878) (lf 40136939708425) (lf 15638257893) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 98965710602256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040583343) (lf 6107603027) (lf 2056403)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 12685107355) (lf 68725718605909) (lf 140204511707326)) (node (node (lf 52229017165847) (lf 138551887888456) (lf 52229017165847) (lf 52229017165847)) (lf 1614019) (lf 123709958095056) (lf 3408169)) (node (lf 31338833174537) (lf 1044949476249731208) (lf 15638012073) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 385069) (lf 5167947789) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 990909030104334484) (lf 8523800663)) (node (node (lf 1252017190627065862) (lf 138550545711156) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12685058221) (lf 139103322218701) (lf 3514795)) (node (node (lf 1297089471455658000) (lf 15033262176) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 125908377247941) (lf 9003074083391570215076) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 4094009357) (lf 7449862223) (lf 140203773452463)) (node (node (lf 44532435656713) (lf 125354929586206) (lf 44532435656713) (lf 44532435656713)) (lf 11363464594523139899412) (lf 122060220711062) (lf 16980599003)) (node (node (lf 10067542152) (lf 13423370312) (lf 10067542152) (lf 10067542152)) (lf 12819325111) (lf 52232641437727) (lf 3211543)) (node (node (lf 125905424130181) (lf 16643981419) (lf 125905424130181) (lf 125905424130181)) (lf 127008023060679) (lf 1071983720075411622) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14027448521) (lf 1007715)) (node (node (lf 82814444134824463330082835) (lf 15435874339) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 855784546461073558) (lf 6376087635) (lf 1139548161054703836)) (node (node (lf 33537051025429) (lf 16912449603) (lf 33537051025429) (lf 33537051025429)) (lf 12819341489) (lf 140202699579551) (lf 3178789)) (node (lf 127005875314855) (lf 99135754527527676485877768) (lf 16712016103) (lf 3178833))) (node (node (node (lf 110512261111943) (lf 116557896908816) (lf 110512261111943) (lf 110512261111943)) (lf 26941055115281) (lf 14698586323) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 15771959336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16845856923) (lf 68725987057749) (lf 8523849849)) (node (node (lf 86441664234464075638292494) (lf 125358553464916) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1613893) (lf 15101296848) (lf 3162411)) (node (lf 31339370061833) (lf 12175328519692063703106) (lf 893035) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 25840603750407) (lf 15771861020) (lf 25840603750407) (lf 25840603750407)) (lf 12282388627) (lf 1761367) (lf 13872496543862660726840)) (node (node (lf 12282224791) (lf 13423263816) (lf 12282224791) (lf 12282224791)) (lf 16980091053) (lf 139103053652125) (lf 3211529)) (node (node (lf 811043) (lf 139653010145376) (lf 811043) (lf 811043)) (lf 8412634141899923931268) (lf 56631493189671) (lf 3309885))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 16040730831) (lf 16040927409)) (node (node (lf 82209907429036952849072136) (lf 136350046027806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 846776247694688404) (lf 66526426882133) (lf 16846119099)) (node (node (lf 1212552) (lf 14362894422) (lf 1212552) (lf 1212552)) (lf 12819292319) (lf 140202833862875) (lf 3244315)) (node (node (lf 1026919682631073957) (lf 17046683755) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 118211393151111) (lf 57731273498665) (lf 3375433))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 14027432137) (lf 811059)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (lf 8254890043) (lf 14832853203) (lf 9335178535360133824700)) (node (node (lf 85837127663781805736280084) (lf 116561655005256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12752224432) (lf 9371950412022486253726) (lf 3326245)) (node (lf 819750800968704134) (lf 128106595147913) (lf 136904835915945) (lf 3391829))) (node (node (node (lf 110512261111941) (lf 138548129792016) (lf 110512261111941) (lf 110512261111941)) (lf 1450159) (lf 8043744303020015894674) (lf 16712114389)) (node (node (lf 117110136283283) (lf 12215287860) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860061) (lf 51132995575837) (lf 211114689265760)) (node (node (lf 105014031999119) (lf 136353669906516) (lf 105014031999119) (lf 105014031999119)) (lf 46734143692805) (lf 15504023779) (lf 3326251)) (node (lf 89464347826477860678582280) (lf 1925325) (lf 1941739) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14832738445) (lf 13503516619794991923246)) (node (node (lf 113811198713999) (lf 92369580261406) (lf 113811198713999) (lf 113811198713999)) (lf 33538661834773) (lf 103367511432038939215151126) (lf 2040040)) (node (node (lf 14429905047) (lf 15302312036) (lf 14429905047) (lf 14429905047)) (lf 9298010295745849426076) (lf 1826911) (lf 3375377)) (node (node (lf 29139809902597) (lf 136354743648356) (lf 29139809902597) (lf 29139809902597)) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3326271))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 16040845519) (lf 130857723297968)) (node (node (lf 936845489248256136) (lf 12080021539) (lf 936845489248256136) (lf 936845489248256136)) (lf 9002857884217955877012) (lf 53332287332425) (lf 8389615677)) (node (node (lf 50029859676187) (lf 15302418532) (lf 50029859676187) (lf 50029859676187)) (lf 17114325151) (lf 123710025162911) (lf 3490077)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 66527500738633) (lf 3490121))) (node (node (node (lf 40134925950983) (lf 3506559) (lf 40134925950983) (lf 40134925950983)) (lf 12819226791) (lf 15101206673) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254873627) (lf 14967070875) (lf 69827243663455)) (node (node (lf 990878240020267148) (lf 126457259802696) (lf 990878240020267148) (lf 990878240020267148)) (lf 565315) (lf 6510321697) (lf 3260711)) (node (lf 26940786663461) (lf 936859236700815496) (lf 15638241449) (lf 3539285))) (node (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450157) (lf 102762089264516544363790356) (lf 16980549813)) (node (node (lf 12147925125) (lf 116560312827956) (lf 12147925125) (lf 12147925125)) (lf 68723570745373) (lf 123709890978005) (lf 3227907)) (node (node (lf 999903581552459926) (lf 125358687682646) (lf 999903581552459926) (lf 999903581552459926)) (lf 97926090784102505085681668) (lf 13134568226422340206660) (lf 3309875)) (node (lf 97318121808009) (lf 1794243) (lf 1941613) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 6241787981) (lf 16980484325)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 134705007206597) (lf 8121147495)) (node (node (lf 1237015) (lf 12080472116) (lf 1237015) (lf 1237015)) (lf 16980091067) (lf 123709890928845) (lf 3326211)) (node (node (lf 53328528793617) (lf 139652339056726) (lf 53328528793617) (lf 53328528793617)) (lf 125908377215173) (lf 9003074085041039229092) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 6375989319) (lf 17114718415)) (node (node (lf 927837191354310790) (lf 109961766567966) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464596172608782372) (lf 122060220809414) (lf 8523833403)) (node (node (lf 7896026205551422750854) (lf 16912924796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1432213954964701230) (lf 69825364451415) (lf 3227925)) (node (node (lf 95119098552453) (lf 136354877866086) (lf 95119098552453) (lf 95119098552453)) (lf 118211393167559) (lf 1071984270166999206) (lf 3260741))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 3288719399) (lf 12396644407632502292552) (lf 974947)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 104465887019158) (lf 6376104027) (lf 8389369917)) (node (node (lf 981871590655615122) (lf 1925315) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833759) (lf 122610245099679) (lf 3522847)) (node (lf 100617059377319) (lf 99135754527527676485877828) (lf 136904835916005) (lf 3260747))) (node (node (node (lf 9731907719) (lf 12214992912) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 6107619411) (lf 2056371)) (node (node (lf 46731190509573) (lf 125355600674856) (lf 46731190509573) (lf 46731190509573)) (lf 16845873339) (lf 51133398294557) (lf 140204511576254)) (node (node (lf 17044242358287) (lf 139651399532616) (lf 17044242358287) (lf 17044242358287)) (lf 1630403) (lf 15101313244) (lf 3424553)) (node (lf 31339370061861) (lf 647245) (lf 136904835670185) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (lf 483373) (lf 7315628109) (lf 16980484269)) (node (node (lf 17043571204103) (lf 125354795368476) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 1098999269653364884) (lf 7986798679)) (node (node (lf 12282159251) (lf 139650057355316) (lf 12282159251) (lf 12282159251)) (lf 12685058205) (lf 123709890863261) (lf 3547567)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 125907840311429) (lf 9003074085041038983332) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 6375989263) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 126454441230366) (lf 44533509398537) (lf 44533509398537)) (lf 11363464596172608667668) (lf 999917328870719638) (lf 16980598971)) (node (node (lf 1228948) (lf 14227767363) (lf 1228948) (lf 1228948)) (lf 12819325087) (lf 69825364418591) (lf 3277079)) (node (node (lf 125906229502117) (lf 16644923512) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 1908841) (lf 3227975))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 15101206735) (lf 1007699)) (node (node (lf 10134659219) (lf 1925155) (lf 10134659219) (lf 10134659219)) (lf 66524279119913) (lf 8255168603) (lf 1139548161054703804)) (node (node (lf 51129237069837) (lf 16913031292) (lf 51129237069837) (lf 51129237069837)) (lf 12752224432) (lf 140202699514015) (lf 3195173)) (node (lf 127004935774343) (lf 99135754527527676485861384) (lf 15638257865) (lf 3211601))) (node (node (node (lf 9731907717) (lf 123154966773776) (lf 9731907717) (lf 9731907717)) (lf 11879702697) (lf 14295916691) (lf 1126034062429536434)) (node (node (lf 10537312403) (lf 136350717116456) (lf 10537312403) (lf 10537312403)) (lf 9224227824150620029082) (lf 53332555767837) (lf 8523849825)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 46734412161093) (lf 1859683) (lf 3195179)) (node (lf 89464347826477860678582308) (lf 1695949) (lf 909419) (lf 3178845)))) (node (node (node (node (lf 106662426886276) (lf 3506533) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 14832738501) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 136349911810076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1482805) (lf 52232641372183) (lf 16712106216)) (node (node (lf 14429708439) (lf 14228570196) (lf 14429708439) (lf 14429708439)) (lf 16980091037) (lf 8265136760400524181660) (lf 3227913)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 108203214782563847118798918) (lf 3326269))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 14027448463) (lf 16040730801)) (node (node (lf 82209907429036952849055752) (lf 138549069316126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1098981675319574692) (lf 53332287348809) (lf 2072701)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 17114325175) (lf 123710025195679) (lf 3293467)) (node (node (lf 1026915284316102788) (lf 17047576702) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 127007486173319) (lf 66527500755017) (lf 3408201))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 15101206733) (lf 679987)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 4228341787) (lf 16846135515) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280076) (lf 117661166649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1556656) (lf 1843297) (lf 3162407)) (node (lf 1035923583082487942) (lf 114912455598217) (lf 128108608430249) (lf 3424597))) (node (node (node (lf 11342585993) (lf 139647641436176) (lf 11342585993) (lf 11342585993)) (lf 11879686313) (lf 1744981) (lf 16712114357)) (node (node (lf 10537312389) (lf 12080144436) (lf 10537312389) (lf 10537312389)) (lf 33538661785629) (lf 68725718556701) (lf 3162371)) (node (node (lf 122608365592727) (lf 138552693194836) (lf 122608365592727) (lf 122608365592727)) (lf 55530236715013) (lf 1876069) (lf 3522863)) (node (lf 89464347826477860678565896) (lf 1695939) (lf 1958123) (lf 3277151)))) (node (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (lf 1925295) (lf 8707854109071898083468) (lf 13503584176538449985582)) (node (node (lf 113810124955783) (lf 98966650126366) (lf 113810124955783) (lf 113810124955783)) (lf 29140480991253) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 118209782145171) (lf 15436529766) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 53332690034775) (lf 3440913)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 47833655336967) (lf 131407277777063) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3473785) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 14966972559) (lf 1071986469257216176)) (node (node (lf 936845489248239752) (lf 1490979) (lf 936845489248239752) (lf 936845489248239752)) (lf 1098981675319459988) (lf 66526963769429) (lf 68727732019293)) (node (node (lf 10404369013426366930962) (lf 15435874371) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015911309471) (lf 140202833862863) (lf 3522845)) (node (lf 25841275035655) (lf 8486466157489704943750) (lf 66527500738601) (lf 3539273))) (node (node (node (lf 40134925950981) (lf 3342721) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 8265082710607389065360) (lf 2007251)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 115457101795695841518534718)) (node (node (lf 990895282651873428) (lf 13422649416) (lf 990895282651873428) (lf 990895282651873428)) (lf 581699) (lf 106389051217826615441096736) (lf 3309863)) (node (lf 31338833174565) (lf 8560226109437932765320) (lf 128108474212521) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 1450153) (lf 12544200349672429731860) (lf 16443547861)) (node (node (lf 14295408773) (lf 117659824472116) (lf 14295408773) (lf 14295408773)) (lf 11658900734477227950124) (lf 139103322218715) (lf 3252619)) (node (node (lf 999903581552459918) (lf 126458199326806) (lf 999903581552459918) (lf 999903581552459918)) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3375413)) (node (lf 128104984289417) (lf 1925339) (lf 68726792429645) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 6241755205) (lf 15906676941)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (lf 3959840787) (lf 121510330671253) (lf 8121147479)) (node (node (lf 47830836371475) (lf 15772057652) (lf 47830836371475) (lf 47830836371475)) (lf 139100906021045) (lf 139103322218709) (lf 3350935)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 117111478853765) (lf 8707908163813707907236) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 7449731143) (lf 17114718383)) (node (node (lf 1187857) (lf 116558836432926) (lf 1187857) (lf 1187857)) (lf 11363464596172608782356) (lf 122060220809366) (lf 114248139091603012690067514)) (node (node (lf 10134659209) (lf 17047142526) (lf 10134659209) (lf 10134659209)) (lf 1432213954964701214) (lf 52232909938719) (lf 3277077)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 127007486189767) (lf 1044962122311188646) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3309947) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 12396644407632502292496) (lf 974931)) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 8255152219) (lf 14020088513050138345532)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551768223) (lf 140202699612319) (lf 3244321)) (node (lf 127005338443943) (lf 99135754491495030974873608) (lf 128108608659657) (lf 3293515))) (node (node (node (lf 11342520455) (lf 13087408144) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 5839151123) (lf 1859795)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 12819325083) (lf 68725718605853) (lf 140203706269886)) (node (node (lf 52228882882575) (lf 117661971955796) (lf 52228882882575) (lf 52228882882575)) (lf 1728707) (lf 123709958095056) (lf 3506473)) (node (lf 26940786647049) (lf 745549) (lf 9150634525732254580904) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (lf 483375) (lf 14027432133) (lf 15906480301)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 1098995421161226388) (lf 2039929)) (node (node (lf 14429642899) (lf 1491011) (lf 14429642899) (lf 14429642899)) (lf 16980091061) (lf 139103322218653) (lf 3383707)) (node (node (lf 319523) (lf 136354475212896) (lf 319523) (lf 319523)) (lf 125908377182341) (lf 1892455) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 14027448519) (lf 16040960209)) (node (node (lf 82209907356971112272592904) (lf 10604077086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 103915996881045) (lf 53332287348821) (lf 17114816731)) (node (node (lf 10067542152) (lf 14228676692) (lf 10067542152) (lf 10067542152)) (lf 17114325179) (lf 105785658228184424664121374) (lf 3293463)) (node (node (lf 125906229436549) (lf 16912449643) (lf 125906229436549) (lf 125906229436549)) (lf 127007083520135) (lf 66527500755045) (lf 3260743))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 123709085573265) (lf 1007667)) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (lf 171531867463720) (lf 104576584825608357357961242) (lf 1139548161054572732)) (node (node (lf 33537319477269) (lf 17046683715) (lf 33537319477269) (lf 33537319477269)) (lf 12752224432) (lf 8265145767599913156766) (lf 3260709)) (node (lf 127005875364007) (lf 114912455614661) (lf 15638257833) (lf 3342673))) (node (node (node (lf 11342520453) (lf 15771762704) (lf 11342520453) (lf 11342520453)) (lf 11879702697) (lf 14698602707) (lf 16980582645)) (node (node (lf 12147925139) (lf 138549740404776) (lf 12147925139) (lf 12147925139)) (lf 1548349) (lf 68725987057693) (lf 8523817057)) (node (node (lf 86441664369572614550798350) (lf 14227955796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 55530505183301) (lf 6913040483) (lf 3244331)) (node (lf 89464347790445215167578120) (lf 1679555) (lf 876643) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 15906480325) (lf 69826438291535)) (node (node (lf 9961593105864873598982) (lf 138548935098396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 31339638579237) (lf 103367511432038939215151174) (lf 2040052)) (node (node (lf 12282159239) (lf 14362787926) (lf 12282159239) (lf 12282159239)) (lf 139100905971885) (lf 9298167940976811278492) (lf 3260685)) (node (node (lf 29140078370853) (lf 15301697636) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 108203214782563847118798886) (lf 3162431))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (lf 12684992677) (lf 14966972615) (lf 15638077617)) (node (node (lf 792713258540826760) (lf 139648580960286) (lf 792713258540826760) (lf 792713258540826760)) (lf 1098981675319574676) (lf 66526963769431) (lf 8389615725)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 12819226783) (lf 123710025162959) (lf 3326235)) (node (node (lf 1026919682362613892) (lf 138555109113976) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127008023044231) (lf 66527500754985) (lf 3424585))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 123709085556881) (lf 13651140118577370775602)) (node (node (lf 12013723795) (lf 12215189544) (lf 12013723795) (lf 12013723795)) (lf 8254906427) (lf 14832853147) (lf 2089087)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1540272) (lf 6510338141) (lf 3211559)) (node (lf 1035927981531652230) (lf 128107132035209) (lf 16712016101) (lf 3473749))) (node (node (node (lf 13490069641) (lf 86871887822876) (lf 13490069641) (lf 13490069641)) (lf 11879686313) (lf 51132995510293) (lf 16980549861)) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (lf 68723570810925) (lf 68725718491165) (lf 3187075)) (node (node (lf 855771350710796430) (lf 139652204838996) (lf 855771350710796430) (lf 855771350710796430)) (lf 55531042086981) (lf 59930162520101) (lf 3227955)) (node (lf 97318121824393) (lf 1794255) (lf 1925347) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 1695823) (lf 17114718439)) (node (node (lf 113811198828687) (lf 12215107614) (lf 113811198828687) (lf 113811198828687)) (lf 33538930286629) (lf 103367511432038939215052822) (lf 8523849851)) (node (node (lf 100615985488007) (lf 1491051) (lf 100615985488007) (lf 100615985488007)) (lf 69823216705567) (lf 53332690001999) (lf 3522833)) (node (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 56630687948871) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 16040714383) (lf 130857723101360)) (node (node (lf 1204243) (lf 1597475) (lf 1204243) (lf 1204243)) (lf 105015642841255) (lf 66526426865737) (lf 68727732019261)) (node (node (lf 10404369013426501148690) (lf 15436636262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551866551) (lf 123710025097375) (lf 3359007)) (node (lf 56628003282983) (lf 1646665) (lf 57731139051561) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 85771570872336) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 1728595) (lf 2007219)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 12819341499) (lf 1810525) (lf 140203773386943)) (node (node (lf 990895282651824268) (lf 15772221512) (lf 990895282651824268) (lf 990895282651824268)) (lf 680003) (lf 123710025212113) (lf 3326247)) (node (lf 22542605918217) (lf 1044945627757707400) (lf 16712016073) (lf 3408215))) (node (node (node (lf 42333143965709) (lf 12215091228) (lf 42333143965709) (lf 42333143965709)) (lf 1450129) (lf 12544182333624451366932) (lf 16443547829)) (node (node (lf 14295670933) (lf 123157382692916) (lf 14295670933) (lf 14295670933)) (lf 11658900734477227884572) (lf 123709890977949) (lf 3260675)) (node (node (lf 999903581552427150) (lf 15772336214) (lf 999903581552427150) (lf 999903581552427150)) (lf 117111747322053) (lf 13134550210374361710628) (lf 3391797)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 68726792429613) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a353c5f10d4d 0x125a4dec39b096a 0x25a24dfc39f0a3e 0x25e24e0c967096e) (w 0x27064e084bd0966 0x196032806d0029 0xace159865f0579 0x126a4e1c28b0589)) (q (w 0xce411049c588c2 0x1c400a49c7865e 0x213c40849c980d2 0x127c32384989397) (w 0x1b5432c86d08933 0x1b4618682b6893f 0x1f7236ac5490949 0x273e3d989cd90ae))) (q (q (w 0x1632426c84f1099 0x16922c3c5870cb6 0x198c370458d8cd2 0x1814018839293a3) (w 0x1aac3658489091a 0x126a4e9c46b0cf2 0x122a4eac6490caa 0x1b2a245c4910cba)) (q (w 0x11f2248c6790d52 0x524ebc4610962 0x21524ecc0ef01f6 0xe94255485590ae) (w 0xe1c24749db8a6e 0x1d6a4efc10113bb 0x1814480475b9052 0x19ec4db49e19216)))) (q (q (q (w 0xcdc11049e38cea 0x15bc2ca432d865a 0x279635486ce866f 0x1f424f3c0ff0919) (w 0x11ec4f4c7dd10ae 0x1a5a23dc461092e 0xcec0bb49eb8cde 0xc3c33d89e493db)) (q (w 0x27c64f4847e93df 0x27ce23084b3092e 0x27d6387882f0cad 0x1b923c0c83b0f01) (w 0x20b43f149f78676 0xd1416449f9903a 0x27f62f2869a93f7 0xb124ffc6510afd))) (q (q (w 0x213c3e94a01868a 0x28162ee85829407 0x2002387c70f0ef9 0xeac25448019006) (w 0x1f5641d87d4940f 0x1b32504c37f0911 0x1a044f34a0b8d52 0x6a44cc822093cf)) (q (w 0x1a1c4f94a0d8346 0x283e395810a93e7 0x882508c5df0d35 0x271c4bb4a1384ea) (w 0xdfc2454a1592e2 0x286613e8356942f 0x242a50dc4590ad5 0x25ca50ec6750cde))))) (q (q (q (q (w 0x127a50fc90901fe 0x1c0c3974a218c0a 0x197c33286cc8e07 0x1c2e385873a8e5f) (w 0x1cee337867912e5 0x288e48680ff12ed 0x28963b887f70f8d 0x882513c21307d6)) (q (w 0x7241634a298c4e 0x258433a88f89457 0x28be13e834e945b 0x1814518c6270c75) (w 0x19ec18786ce9467 0x28de19d8354946b 0x1dce10987070ee5 0x28e63bf884f1071))) (q (q (w 0x28ee44b89ef1131 0x15fa51ec1c90591 0x1a2c4dc4a3f8ca6 0x290e35682209483) (w 0x29161ef840f07c1 0x1dfa523c2310441 0x252400a4a49909e 0x144c305849e9497)) (q (w 0x1f6440187848a27 0x11fc527c2a9149b 0x204c41687d694a3 0x52529c57f08fe) (w 0x7141644a558526 0x296619f822094af 0x296e15586550901 0x82252ec8030fb1)))) (q (q (q (w 0x17ec24f4a5f84fa 0x141427d83fe94c3 0x299629d84aa94c7 0x203c533c8571031) (w 0x29ae33582c694d3 0x5da536c6ab09b9 0x195423f4a6f819e 0x29ce3b8821294e3)) (q (w 0xd2253ac4df0ad5 0x81a53bc2df04b6 0x18b253cc5d5039a 0x105c31c4a7b8872) (w 0xebc52a82c694fb 0x10541ff4a558396 0x15a42b5843709a2 0x2a0632f86ca94ff))) (q (q (w 0xd52541c2770411 0x3dc0994a8584fa 0x228e4518014950f 0x824544c23b0c75) (w 0x43400a4a8b8bc6 0x12dc24c4a8d822e 0x178c13e8206951f 0x254454689269523)) (q (w 0x2a5618a83569527 0x1d8a54bc0770261 0x4ca3bfc77f109e 0x167c34d4a9981ea) (w 0x2a761c285889537 0xa9a359c6b30cd9 0x20ec3db4a9f8caa 0x2a8e35486e09543)))))) (q (q (q (q (q (w 0xc7e18f83210425 0x1c3b788350df5 0xc1c18b8220954b 0x2a9e41a87c2860f) (w 0x125a554c28b0571 0x2ab63458aab8a42 0x2abe3e9884f0f69 0x882558c2ef056d)) (q (w 0x15fa184c3090632 0x1c1c3824ab3833a 0x11e4328857a8e0b 0x1c1e38487d31022) (w 0xadc19e82370441 0x1c2614589c30572 0x1f9255ac2910cd9 0x6740f64ab79006))) (q (q (w 0x2aee14882209573 0x2af627680e708f9 0x2afe0ce85bf0afd 0xffa560c32b06a1) (w 0x190431d842f0c1e 0x118423e4ac386ca 0x190411a8638958b 0x2b2631c8613158f)) (q (w 0x1eea565c6b10441 0x2b3e3b38acd9006 0x18ea568c1f30796 0xc441964ad38bf6) (w 0x11e256ac35706aa 0x19d434a4ad786e2 0x1f563ea885095b3 0x1bf637e86fb000d)))) (q (q (q (w 0x2aaa56dc6710b05 0x1184345847d13d2 0x96c12a834e9557 0x2b7e22e863895bb) (w 0x2b86154865508f9 0x18ec32084130c25 0x1ace23786b295c7 0x2b9647c83711201)) (q (w 0x2b9e48d83711225 0x2ba60e78abb0589 0x19b2575c28b0569 0x884574829105d2) (w 0x1c343b44aed839e 0x2bbe0e382208ed3 0x84a386c70d0f0d 0x1dbc1094787954a))) (q (q (w 0x2bc63e183ea954b 0xada579c3010441 0x20b43dc4af5846e 0x2bde30885848f73) (w 0x1bd637b86f5000d 0x19c450e819d1339 0x2be64e6877c8def 0x126257dc3350dc5)) (q (w 0x17e45654afd820a 0x2bfe35486e29597 0x7c2580c38f0b11 0x1cc2581c19d0b7e) (w 0x9e405c47319086 0x2c1e14082c4960b 0x1d82584c6730d31 0x3740964b0b90ae))))) (q (q (q (q (w 0x2c3e02b83ca961b 0x129a588c0dd08f9 0x9740514b1388d2 0x2c5e03c8132962b) (w 0x2bca58cc7b30789 0x1bb44864af38616 0x2c761b5848a9637 0xb1258fc857101d)) (q (w 0x194c2be4b218226 0x104c31d4b238552 0x9740524b258c82 0x2ca61188356964f) (w 0xadc0178b2b836a 0x15fc0ee8598965b 0x1eec4018815103e 0x2b9448083c90ade))) (q (q (w 0x1b72597c8f90b72 0x1652598c5950c96 0x2bca599c49d0ca2 0x2cd61aa835104e2) (w 0x1a5a59bc4f513ad 0x9e44e34b398cea 0xad259dc35106ae 0x8d436686650462)) (q (w 0x2cfe27a847c967b 0x2d0609c813b144d 0xc7a5a1c45907b5 0x1fc03e83eb144a) (w 0x28963398696863f 0xf325a2c5cb0d29 0x14dc2524aaf955e 0x8cc1818220968f)))) (q (q (q (w 0x12925a4c35506a2 0x12a25a5c46f0a62 0x2d3e08e8b4d88e2 0x2d461ab82310565) (w 0x2d4e31f859d0c85 0x2d5619a85390dc9 0x2d5e4e289e908f9 0x2d6618789b115e5)) (q (w 0xc0e18183110441 0x162a5adc5410dc9 0x6d415a4b5d86d6 0x2d525afc217051a) (w 0x2d8647e86970cb2 0x154a596cb2d0569 0xb1a5b1c4d1086e 0x5b25b2c05300aa))) (q (q (w 0x165400386d9026e 0x20d43a0881b0df6 0x84c408876f109e 0x7740df81c10afa) (w 0x7762d9856f0d12 0x1d0630b8619144d 0xf223b7c6510b31 0x15cc2d24b67939e)) (q (w 0x2dae12d81d496d3 0x2daa5b6c0490261 0x12a416382c516ca 0x2db40ea4b6b8236) (w 0x2dbe16382c504b6 0x12c44eb89e90939 0x2dc6230868d0736 0x3ec09980290571))))))) (q (q (q (q (q (q (w 0x2dd6139835496e7 0x206c1e481e30b31 0x2afc408884f0f6a 0x1a342b783710962) (w 0xbe427a8a5a9023 0xcc41814a5b81ce 0x2b025bbc35506ae 0x9ec13982210606)) (q (w 0x11442b54ac196ee 0x4ec2674b798a16 0x1f563ea86c6899f 0xddc2fe8b7b8902) (w 0x2dfe2ef895e96fb 0x125c220851b0ad1 0x15c3da87df0796 0x4143e98131109e))) (q (q (w 0x11840738b7113ae 0x175c48d47d38962 0xd5c13d832c9703 0x20b440e4b8386a2) (w 0x2e1627a8b70903b 0x15a25c3c44d0ad1 0x2d844864b898a76 0x2d86346868911e6)) (q (w 0x2e2e47e8b6b11e5 0x7a45c6cb2f0962 0x206442b880f0afe 0x15bc1df8ae503b2) (w 0x78c5c641e99202 0xefc0ec81e90b32 0x2e2a0f4c9010ade 0x7645b081e90736)))) (q (q (q (w 0x19d4338865f0cba 0xe6c40841e98d2e 0x21fc5b588889023 0x113429b856896c3) (w 0x244449083ff1717 0x2b0448b4b8d96d6 0x14342b54b8f92fe 0x13fc2b24b9188aa)) (q (w 0x2e345cac5311727 0x20445b08b8f1722 0x20b43eb878314b6 0xdc40ce8abf1026) (w 0x110453a4b6183b2 0x78c14c83cb13ae 0x207c41985990cae 0x215c40187b30fa2))) (q (q (w 0x1a7c24e87dd0fca 0x12c4230839b0d12 0x1b8c319835483c7 0x78c4cf89d7866a) (w 0x2dac5b7897b020a 0x7642d68b611236 0x2dac408898283c7 0x20460ec8925133a)) (q (w 0x754110832b0585 0x1f4a53ac27304f6 0x29d45bb888d09ea 0x2dbc4bd81170736) (w 0x15bc48d899916d6 0x7a440881e30c8a 0x197c32e86590b5a 0x76434b86710cde))))) (q (q (q (q (w 0x2d40a6816c83c7 0x215c41d871b0e86 0x5360c087dd0fc2 0x2cc39f88570e35) (w 0xfac09c809102da 0x20d43b887c30426 0x1c38086fb0fee 0x7a60c081bf0382)) (q (w 0x16640f78b0b1031 0x534250846703d2 0x110422d886b00be 0x137c27b84e70ad6) (w 0x1a34461892d12de 0x17f40ee414d8736 0x5b42cc813903d2 0x6042b7873f1032))) (q (q (w 0x7bc2fe81e883bb 0x215c42587610d8e 0xaaa0eec69f03ba 0xa1406f84a115f2) (w 0xa0c3a040df88ce 0x133c59886570bfa 0x216440f88330d8e 0x20ec401884b0fd6)) (q (w 0x1f743f087e510ae 0x1a7c346856f0942 0x10ec31641e98a5a 0x772273c5690c7e) (w 0x110422d886b00be 0x37c0f4846509ce 0x884111823f029a 0xcac19882ef110e)))) (q (q (q (w 0xd541ab8b77063a 0x229c00b8a750a5a 0x45c4bb868d0736 0x259c0828113151a) (w 0x24545b58b6f13ae 0x25d44b5856f033a 0x25bc49688c311f6 0x7640f1892f12e2)) (q (w 0x197432c869b0b5a 0x19cc338866f0cbe 0x254a0a6c6970cea 0x1c3c41741dd8bbe) (w 0x1c14286570556 0xfac3e188350df6 0x113422a83ff0986 0x7a4273839f0742))) (q (q (w 0x39c111823f16fa 0xbbc442822109ea 0x2ddc18e832b0662 0x29d434f835506ae) (w 0x1a3423088a5002e 0x44c546811712ca 0x2dbc4eb8955020a 0x15bc0ce891316d6)) (q (w 0x24ac460895d12b2 0x177c51689631252 0x19642d6868f03b2 0x19c4337865f0cba) (w 0x1a5c33981dd16fe 0x95408b81d483d3 0x2a6227bc2c3058a 0x23c3c346fb80e2)))))) (q (q (q (q (q (w 0x5c409c8137011a 0x7a2046c18102da 0x11e20a6c69b029a 0x223c42b84f50fa2) (w 0x9ec4e28b770fba 0x1184258868b0a5a 0x26a44568221020a 0xcac1988b6f12fa)) (q (w 0x24745b589d70666 0x1a5c32c865d0cbe 0x256c1b889a303b2 0x2654512896d0bbe) (w 0x2472387c69b0bae 0xd5434b865f09ee 0x269a387c1d90e1e 0x5360a6870f13d6))) (q (q (w 0xcd4371859d0585 0x26ec29688b48e37 0x1e0c52d47719306 0x167c16347c38fae) (w 0x1f8608d87d38952 0x1f960dd8105058d 0xb1c024802700f5 0x1a6a3f5c131025a)) (q (w 0x20b440948198b96 0x4c4013812c903f 0x17143388698905f 0x4b407780648b8b) (w 0x20640a648338262 0x296e12a8354829b 0xcac198827b0441 0xaaa54cc35106ae)))) (q (q (q (w 0x2afc40186530f0a 0x20b423c88130fb2 0xdc43e184f501ce 0x9cc18147d9833a) (w 0x273441b481396ee 0x2be61958220905b 0x52585c3350585 0x129c25580d316ca)) (q (w 0x9c01482b29663 0x2e3637589b496c3 0x95457989c31241 0x296c5794b9786aa) (w 0x1444ec89451733 0x256a5cbc351172e 0x2a325cdc5c10b6e 0x296c579894516e6))) (q (q (w 0x2e625cec12d0516 0xd445cb8b9d1242 0xa2c02481d2972f 0xd5a5ccc2b70252) (w 0x2db44ec4b9d84f6 0x25240ec8b9916db 0x2e7e12d89ad15e6 0xb045d0c05103a5)) (q (w 0x9ec4e342c184b6 0x248437589271747 0x2e8e5d18356974b 0x2d7c5d3c6050d99) (w 0x2e8c5c1834905d2 0x241ab8ba5124a 0x96c49081d315e6 0x1b344d84ba383b2))))) (q (q (q (q (w 0x8842fc85f31753 0x2d6457583570462 0x8844a28b6c9757 0x2e6457583570462) (w 0x2db45c68af296db 0x2e8c19a832b1756 0x2e5c12d82c1173e 0x2ca45754b6d83b2)) (q (w 0x2eaa594c22115e6 0x2e5e19583310dd6 0x1f72594c9b51651 0x12742bf87dd963e) (w 0x2c7e2b7839b06e2 0x266a5ccc6eb12c5 0x1bac4934b9f8b86 0xd5a5d6c9251747))) (q (q (w 0x2e964e3830b174a 0xa341748ba71659 0xd5c12b8b3d0442 0x291e12b8a46965b) (w 0xadc15e828d06ae 0x2ebe1398af2857b 0x24925d8c35106aa 0x1ad45d54bb3861e)) (q (w 0x2ca25d5c3310656 0xcac1458b0b172e 0x3fc2474b298662 0xd44187894c972f) (w 0xb245498a8d0dd6 0xa2c5858b731652 0x2ed64e38ba29653 0x24941878b2d06a1)))) (q (q (q (w 0x1b8a596c92103b2 0x2dd25dbc5ab0cc2 0x105428c4bb9938e 0x15a42b583db09a2) (w 0x187c3704bbb88b2 0x2efe0a68922977b 0x2f0632d86690571 0x2f0e3408469172d)) (q (w 0x2f161aa82590dc5 0x1c140034bc7938e 0x55c03e8b408e0b 0x12aa03ec18102a6) (w 0xbec03e4bc98a62 0x5b4048808f1682 0x60439c874302e2 0x24602f83cc811f))) (q (q (w 0x1bac4938ba51761 0x2e964908bbf02db 0x2e94596867b1249 0xcc452d82c2965b) (w 0x2a345b08af3174b 0x2ec6145812d0266 0x4c441989c90fd5 0x76407d80ef151a)) (q (w 0x26b45d889490516 0x20ce596814d1292 0xacc5dfc32b148d 0x2e94579835106ae) (w 0x2ca25e5cb2d0516 0x2ca6596814d16da 0x15925b6c6eb1525 0xfec25485190aa6)))))))) (q (q (q (q (q (q (q (w 0x27241fa836507de 0x9e45b681310fd6 0xcd4199832b0442 0x3ec077835106ae) (w 0x7645e58af301ee 0x2e94340865d0d6a 0x2cb414588331652 0x2f2e32c8afa96db)) (q (w 0x2cb45b685f5171a 0xd42419c8331652 0x26dc4f1830f1756 0x4c402482c693c7) (w 0x3ec4ec8a8d16db 0x19ec4a689b11762 0x20cc4f1828b1652 0xb1a419c14d165a))) (q (q (w 0x2ce44d649d983a2 0xc0418583310442 0x278e133835706aa 0xd5c1aa833115e5) (w 0x278e4f188329653 0x26d4596c6eb1361 0x2ca418783351757 0x20cc133835706aa)) (q (w 0x19d449149e393c6 0x2ec434b89229763 0xe6c2cd4bb193c6 0xd5c0b68bb2979b) (w 0x278c5d8892104ce 0x187c0ea416d9066 0x20ce37182c30c4e 0x296219fc33f05ca)))) (q (q (q (w 0x6bc15c49e38686 0x18543714a598cfe 0x2ece12f82c29763 0x2f3e35483430dc6) (w 0xa2c4e1825b058d 0x1ab45e9c22117a3 0x2f5e2b7859697ab 0x19b257acaf50571)) (q (w 0x9740bf4bd985ca 0xb2212ec3410592 0x278c4e14bdb84aa 0x2f7e2b7859897bb) (w 0x270a5f0c68d0736 0x2b2c3714be3866a 0x123c1c281b497cb 0x17341f04be78572))) (q (q (w 0xcb41aa4be988b2 0x12cc2308b3e97d7 0x8841988b7497db 0x241c5bac313060a) (w 0xb125f7c16d059a 0xa4419f8bf1822e 0x8cc19a82730442 0x2fce12c8aca867f)) (q (w 0xcd419fc33f06a9 0x241c0ec86eb121a 0xb340b68bef1216 0x2fd628d856497df) (w 0x24325fbc0490029 0xc141104bf98dd6 0x1bac4854bfb8626 0x12a4025801497fb))))) (q (q (q (q (w 0x2a625ffc66b0526 0x2fbc0b682cd120e 0x4c44178bf697df 0x21c22b8b0497ef) (w 0xffc59383ab00f6 0x14dc1108b4f03aa 0xcc45fb80490a62 0xb1c59883330656)) (q (w 0x4c44178bff058a 0x26da582c11b025a 0x2c9e5f789ad16ea 0xc6a598c0e7167d) (w 0x2cc25ffc2150436 0x300623089c513d2 0x15ac2b48b631775 0x12c44b084591392))) (q (q (w 0x26b440988951802 0x43408284931292 0x14b434586d708ea 0x242435a81131166) (w 0x2a645f7816d164e 0x2bfa409cbef135a 0x1b8a593cbfb04b2 0xcfc1a84b638cca)) (q (w 0x204c19fc9b9066a 0x204e5f789ad03b2 0x18fc195823f0441 0x2e7c31c4bbb86aa) (w 0x1b1c0f785fb033a 0x168a425c84b0ec2 0x30065648b9f8ae6 0x55418f8465099d)))) (q (q (q (w 0x17f404683211682 0x214439c86c70bfe 0x1fa40f787651076 0x266c42b819d0e7e) (w 0x30042d685c31096 0xa4453a82c30376 0x99c119834b0636 0x15a421b843b1776)) (q (w 0x26b44d581d9089a 0x242417c88cf128e 0x14b420f88950302 0x5b45ff89b70d3e) (w 0xffc19f89ad1532 0x141c284850509f6 0xac438848b09be 0x3f4099805700da))) (q (q (w 0x22cc00b881312e6 0x4140898117151a 0x2fbc4a489ad03b2 0xcc45ed835482ab) (w 0x116c22c87ea83df 0xd2c110823f16a6 0xb141638b6f0656 0xc0c23a81030526)) (q (w 0x20bc09689ad03de 0x2340cd82aa863f 0x20ec40187430f0a 0x269219fc7b70f76) (w 0xf1c2c2839b0b86 0x110422a836b0726 0x25844a4856b0912 0x15a421d8bba883f)))))) (q (q (q (q (q (w 0xb743a04465889a 0x2d4059807f02ca 0x1e1436e82ab03ca 0x200c38e878d10b2) (w 0x1edc3dd833f1076 0x16b42e1841f134a 0x115426183930b0a 0x15ac24485530882)) (q (w 0x26ac2328a630aca 0x124c46789471292 0x1a7c177868b0dae 0x6042968bfb136e) (w 0x26b418188951166 0x8dc11f816d1212 0x197c33482210446 0xccc195834b0502))) (q (q (w 0xb1c5358871063a 0x2fdc03289c90592 0x15c18f897301e2 0x4b4098882f01ba) (w 0x5540f7894903b2 0x1965f7816d135a 0x2ce11982910635 0x2a6205ac46116ad)) (q (w 0x1965f789ad00ca 0xb141818bfb0165 0x26e419a835106aa 0x5b44d681ef00ca) (w 0x2692032c15517de 0x273c1e540b38736 0x5961398bfa82ab 0x125a0f2c02b091d)))) (q (q (q (w 0xccc164431f8736 0x1945828980867f 0x2fbc0ec89ad1292 0x1a341cd8b2e80cb) (w 0x177c38788f90962 0x5b448588fb1032 0x19cc338866f0d36 0x1940a681eb0d2e)) (q (w 0x258c40889a683d7 0x1c3c0f181e8883f 0x16b440c85df083e 0x19bc32f865d03d3) (w 0x19434d86970ce2 0x1e7c3a241eb83d6 0x208400b808d083f 0x2f840828a8d10d6))) (q (q (w 0x7745b7896d08b6 0x16b432f881909ce 0x25bc4b8892f0d36 0x19c44b588c3125a) (w 0x1a5c33989770a5a 0x8844438223047e 0x7ac4b888a716ee 0xc7419a83330656)) (q (w 0x99c0f0835506ae 0x197c3398ba5029a 0x23603281d90d2e 0x197c0a6c7e116d5) (w 0x77634b869b0cba 0x19cc47e81e912cd 0x197432f866f0ce2 0x23434b869b03ba))))) (q (q (q (q (w 0x1960b681d900ca 0x23647982cd1245 0x24520eeca2511f5 0x244c34b81e30ce6) (w 0x1a6c40c85df123a 0x2fd20b6c16d011a 0x1940b641e189be 0x5b63438a4080cb)) (q (w 0x2b2a0f1c3af17d1 0x7a637386e50c4e 0xdf41f58aa70f45 0xa2c0898a0083d7) (w 0x2ca45d78a9888cb 0x139e1858b9c899f 0x1c3e36586610b15 0xaf433285f30d99))) (q (q (w 0xaf61878351056e 0x1c764b183711339 0x1ce6145828f0249 0x1cfe01682390369) (w 0x18b23a1c04f1629 0xd941de462d8bea 0xeee1b283ba877b 0x11ca1dcc3650771)) (q (w 0xd8c1ca447386ce 0xe461b18390872b 0x184a1c9c3630725 0x17d453d46138be6) (w 0x1bde33786f68e8b 0x1b423b2c6751551 0x17ac30146d181ee 0x18062f586008c07)))) (q (q (q (w 0xa220e1c18f0385 0xd6c1be42898322 0xe8e1ae83a286fb 0xdea30ec5ed0c39) (w 0x17b430d437b86b6 0x15c62f785708c37 0x29e20d0c18d0341 0x19f454e406b80d6)) (q (w 0x1ede33b8af68f1b 0x2e5a3ddc67d1601 0x16c45f047e18d02 0x1fae34689bc8fd3) (w 0x1c3a408c68d137d 0xc5c59e470f8cee 0x208613b8a8a9027 0x2aaa41dc36314fd))) (q (q (w 0x864561484b895e 0x21662788b7c90a3 0x2952435c3fb13a5 0x17b43a0494986ca) (w 0x1c265e887088e83 0x2c7a4dec9211769 0x1c0400349bf8d1a 0x1be637c80068e03)) (q (w 0x32a003c6ff000d 0x1dac10940cb8e42 0x84e3b682128dff 0xa22129c77504a5) (w 0x1de414447218eee 0xa263bd82888ed7 0xfaa16ec78b05b9 0x1f041f5476d8f7e))))))) (q (q (q (q (q (q (w 0x1dde3e283ea8eeb 0xfaa3bcc7c707d5 0x20242b843eb8f92 0x1e2e40685708ef7) (w 0x15c23dfc8070ae1 0x20142b847c19016 0x195e41886568ae3 0x1a9a3e2c8490d4d)) (q (w 0x215c16e46a7908e 0x195e427865685bb 0x1cf2065c8030195 0x1e7c38f473d8f3e) (w 0x94e3cf82528e3f 0x1d523cbc8430f2d 0x210c37f47559086 0x1db6421876c8dff))) (q (q (w 0x1d322b8c8430ae1 0x211437c474d908a 0x84e42282128df3 0x1efa3bac8450ee9) (w 0x20d438a479f908a 0x1c9641a87248e2b 0x1e8a3acc8350eb1 0x20d43d647a3906a)) (q (w 0x1c8641a87208f5b 0x1d3a3bdc8350ef5 0x20a43d2474f9052 0x1c5e41487168f4b) (w 0x1a3d7c8290f5d 0x20a43bb40079052 0x1ca63fb87288eef 0x1e9a39ac7f70e69)))) (q (q (q (w 0x1fdc38047a78fee 0x1de63fb87788e03 0x1c623cdc79d0f35 0x1e743a947198f3a) (w 0x1cde3ce87368ea7 0x1e523afc79d0ebd 0x1e743a447958f3a 0x1e764a280148e93)) (q (w 0x521fac3f50029 0xd8c00a436786ce 0x1efe45f801486c7 0x523e3c9430029) (w 0xd9400a435986b2 0xda61b4801486cb 0x521f7c3ef0029 0x236c00a43fb87f6))) (q (q (w 0x1fde49d80148f93 0x52401c92b0029 0x253400a4805925e 0x20264a88014900f) (w 0x52405c9330029 0x24fc00a480d9222 0x20c649b80149053 0x5241ac8f70029)) (q (w 0x220c00a484390ce 0x4e00983fe802b 0xffa006c00d07fd 0x64c3c540118022) (w 0x1e2e0c987c087ff 0x1e7a2b8c1930ae1 0x64c3bd479f8326 0x1f0633d88128ef7))))) (q (q (q (q (w 0x21aa409cae90591 0xd2c593484587e2 0x1f6617c87d8908f 0x2c8a424c5b1137d) (w 0x6742c0484f833a 0x67451f82a490af 0x78e03481e290cf 0x21ae2e085bd12b1)) (q (w 0x66c14282830f0d 0xf8a441c2ad054e 0x116445fc5d9070a 0x29244e5886691b7) (w 0x440098a4a90cf 0xf8a47bc9ad001a 0x24462ec84590712 0x24ae08b810d06c5))) (q (q (w 0x24be08b810d1495 0x42499c1cb0b4d 0x6e249bc5330a7a 0x175403582050462) (w 0x278c162406b839a 0x197c5f888329277 0x178c1f0493f8cb2 0x12e44a9494388b2)) (q (w 0x102451349458966 0x15f42bf85eb0452 0x23e41cd8902929b 0x173c30f863a92a3) (w 0x119c1ce86fc937f 0x1de24e4c49b0932 0x25924e7c52b0a4e 0xf7a4e9c99f06e2)))) (q (q (q (w 0x43408b892b06ca 0x25942dd899e947f 0x246c2dd89129483 0x1a1c25989c494ab) (w 0x29ac0e4836694c7 0x14f4226856094eb 0x279c23683628ac3 0x16ec4804a798916)) (q (w 0x16ec4b14a7b91f2 0x4343e44a7f933a 0x43441a4a8b822e 0x71c5654a8d822e) (w 0x26fc37185a50c12 0x2a762ed85730c3e 0xd52553c23317e5 0x2fec4238aa98672))) (q (q (w 0x9c413c8af8908f 0xd52555c35706a2 0x211c1a84ac38662 0x2ba601782b4908f) (w 0x95c1108b5f051a 0xaf41ab83510f82 0xacc39f815e95ef 0x2be637689b88e7f)) (q (w 0x29245018a71054d 0x1b3c11a8a4294e3 0x7043c34a43893e 0x1aa43724787837e) (w 0xc3c33d8af69603 0xbc11d81b495ef 0x1b3c33282b5056e 0x9c41104b05893e)))))) (q (q (q (q (q (w 0x146c370427984f2 0xccc1624b1f8c2a 0x298626f8a609647 0x83e193820f0651) (w 0xc9e493833b113d 0xc9c1998335116d 0x65402b81f4864f 0x152c19d8b008653)) (q (w 0x2ca61d483da964f 0x2822597c3a50da9 0x444044a098a22 0x202259ec9b5001a) (w 0x1a044ef4b578246 0xd7c1ad847893bf 0x2df63068a0a96bf 0x180a5cbc0210b01))) (q (q (w 0x1c143d442298452 0xdee1ad802106f6 0x2c025d7c28b056d 0x187c5514bb5868a) (w 0x2f462f7857c9777 0xcd41a7830b03d1 0x17f41bb870697b7 0x2f8602085988e0f)) (q (w 0x2fa6125824517ad 0x1a4c2be881f1079 0x225a5f7c6850ade 0xd3c5f8c30f061a) (w 0x19ec1878bae97e7 0x2f8601f8be097eb 0x15ea5fbc61f0c81 0x67c5cb4c018ade)))) (q (q (q (w 0x19ec1878aea972f 0x101c20685809807 0x301e30f86e6980b 0x1734604c3ab0b45) (w 0x2f7e3428bde9817 0x2f42606c5fb0d95 0xcc1b14bd18bd6 0x4c00887f6981f)) (q (w 0x1a145eb4c11801a 0x305630f85a89827 0x4f260bc6450d25 0x5c60b5817105aa) (w 0xb56349881d1079 0x207633d831716f9 0x169241ec01306c9 0x7a260cc623039e))) (q (q (w 0x2f6e19a8bdb04f6 0x4c00680111015 0xccc1a74c1b92fe 0x3cc57a8be6983b) (w 0x277e4ef8681051e 0x2f9e1d681230951 0x23dc229837f07b5 0x12942548543008e)) (q (w 0x307e1d68469165e 0x1aa440e89e30dc9 0x308e0dd81f09843 0x7a2231c46308f1) (w 0x271c5f24c25938e 0x2c925f2c27b04e6 0x2f94613c5cd0c3e 0xeac1f04c298c3e))))) (q (q (q (q (w 0x114c47b4c2b8b9a 0x10541c94c2d8896 0x3cc617c48d091e 0x1ab4366400b8016) (w 0x30c60088c0e81e7 0x2cf64da80131679 0x882619c1211401 0xb1a61ac27b04e6)) (q (w 0x20744e34c239846 0x30e633282b8986f 0x20f61d283ad1079 0xf7a61dc38307c5) (w 0xf6261eca45072a 0xada61fc3e10056 0x11c1ed4ae995d2 0x310e23883669883))) (q (q (w 0x124630585110921 0x31161b785fd0af5 0x1292413c8270c39 0x17342d14c478a86) (w 0x1692625c61f1893 0xeea626c5a31536 0x128c1dc4c4f8872 0x22a628c053086e)) (q (w 0x9605c80bb004a 0x6ec045c1050591 0x1a6c1eb856a8177 0x11242b443d78262) (w 0x3156133835498a7 0x123a62bc4370779 0x2fec54c4c598ce6 0x316e47588d70662)))) (q (q (q (w 0x3bc62ec0690f91 0x317262fc12d0262 0x2a2c096813101da 0x1bac4784c5d8df6) (w 0x318e46b833518c3 0x1c4632c0fb0265 0x235a62fcc5f18cf 0x319c62f8c699516)) (q (w 0xc2c5a84c5f91aa 0x318c4774b51938e 0x316e50888ed18b6 0x31a215ec67b0579) (w 0x318e096813300e2 0xc42d0859d07bd 0x49c54586e309ee 0x1676475893b1616))) (q (q (w 0x14b427a84b30169 0x46c07e88e111be 0x1a0c06e81051516 0x204c03481d498d7) (w 0x23c463581310592 0x88417282e10b3a 0xd441aa8bff0466 0x317443d86b511d6)) (q (w 0x23b462f829511ae 0x318c62d889b1422 0xd440b283548b3b 0x23ac62d859d11de) (w 0x5ec21e8b1482cb 0x33c19981770592 0x4c403480770f92 0x235c089882f025a))))))))) (q (q (q (q (q (q (q (q (w 0x181436540cf82ca 0x40c007807a82cb 0x5de417812d0262 0x2a6221ec335108d) (w 0x235c475859d96ea 0x1f4e3e98b6a908f 0xa7c4e281e10d8d 0x15ec2c086450c96)) (q (w 0x29744e6881f10a6 0x12c423f87d10fae 0x2dea0f0c37108c2 0x120214fc64b0ca2) (w 0x193440a864594ba 0x192e14f86c70af6 0x2d2258ac11b0259 0x23b25a4c33503de))) (q (q (w 0x2dd62d6869b0d22 0x235a5bdc61f17c9 0xcbc1a882e109ee 0xcbe4758b7b186a) (w 0xcbc1aa833511ad 0x21ec5c288e0865f 0xd241818115170b 0x316e08282df11d6)) (q (w 0x23840f086c316e1 0x2ffc07a87c90232 0x23bc06788dd18b6 0xd541978b75108e) (w 0x33408280dd06ae 0x78646a81330262 0x78408d8b771709 0x414473867511ca)))) (q (q (q (w 0x1a5c2eb88df01ba 0x289409981311032 0x33c46e88eb0d36 0x23ba0f0c84711de) (w 0x23c45c2c8470dd6 0x7844764c5b865e 0x46c46b41e198b6 0x15ac26f8b7111c2)) (q (w 0x1a6c40c863711ce 0x23b262ec10501ba 0x237462e8c5f8dd6 0x23c442388ef019e) (w 0x4c409981e1065e 0x237c07e8c6883c3 0x786099813103c2 0x2c8462ec65f0d2d))) (q (q (w 0xccc46b4b2191ae 0x2c865c288ed1642 0xf24071839d0df1 0x1f8c50187b908fe) (w 0x20bc08289c50fbe 0x318e23084b1002e 0x318c545881916dd 0x197c33888e506e2)) (q (w 0x2ce43c4869711aa 0x236445c88d7059e 0x23b4296868b00ae 0x784590889b0dd6) (w 0x33c46e884711de 0x78602583ba819f 0xb3e25384a90a6e 0x197440c8b6b11ad))))) (q (q (q (q (w 0x33c47086970cbe 0x33e42388ef18be 0x33a3c4c6070c85 0x19c434b40cf96ea) (w 0x33c19788f09517 0x19644eb88d6819f 0x31824ebc69b0d2e 0x211c47788ed065e)) (q (w 0x2c8638682aa865f 0x33c46f8a25065d 0xcbe08d84a6819f 0x2fec1a786311415) (w 0x752318caff0c4e 0x2dd602a825f0b42 0x18c262fc06d0265 0x1bc447888ef127e))) (q (q (w 0x33c47188eb0dde 0x1bb449f88f098c3 0x24fe34b866f11de 0x1c6c08b825f03a9) (w 0x197c34d82c50586 0x318e34b8bcb0cb2 0x238c630893f11d9 0x1bb4477493f819e)) (q (w 0x23c406788e313d6 0x23b2630c93f066a 0xcd44788c610dde 0x33e06788e3127e) (w 0x24fe08d8a6b0951 0xc0a535c9eb11dd 0x23c25e3c311178e 0x1a41b34c618dda)))) (q (q (q (w 0x33e06788d698d3 0x4c2635c4370775 0x271c1a841118222 0x16d44734c6d89ce) (w 0x11c0994c6f91ba 0x2f042c44c71825a 0x1bd43d0837c9783 0x31d657a81b498e7)) (q (w 0xada63bc31506a1 0x1dbc3f54c798d02 0x18240d685848edf 0x31f607380b498f7) (w 0x31fe3f589e915ad 0x2eca640c5730b09 0x11a42544bb384c6 0x321661b86309907))) (q (q (w 0x2c2a643c39b0931 0x2d8e0e7862b16c6 0x1662644c05103a9 0x1a2c05a49f993f2) (w 0x1b9c12c83029917 0x323656a833b06a2 0x2cca647c3850911 0x752599c9cd14ce)) (q (w 0x2efc5754c9184aa 0x324e3d983ca977f 0x320a64ac4590c85 0xdc42414c978246) (w 0x11642b444838976 0x1314265847c9933 0xd441738a468997 0xc42464c9b86ae)))))) (q (q (q (q (q (w 0x327e3398c9d8912 0x135e26b84db0ac9 0x136e2f285d30775 0x303a2e9c4eb16bd) (w 0x179615982b7051e 0x1b9a650ca4d054d 0x116c2b34ca38c4e 0x329e1d385a2994b)) (q (w 0x27c0bf4ca98c52 0x14dc2248562813f 0x32ae29e86e68ac7 0x14e42b44cad8c4a) (w 0x326e64d82b2995f 0x1f82629c53718a5 0x179615b85e50cd6 0x6c2658c6051415))) (q (q (w 0xc5424f4cb38476 0x32de2208566996b 0x4b265cc27d1529 0x32f624e8cbb820a) (w 0x16aa65fc079025d 0xc543674cc18c52 0xe142474cc38cee 0x18942a686e6998b)) (q (w 0xd841ad8ab28a9b 0x331c2eb8938998f 0xd7c23c87d7103e 0x15a2664c5ad06b6) (w 0x1c3440b4ccb889e 0x129c21b84a8999b 0x123420a848e999f 0x334e037813299a3)))) (q (q (q (w 0x1b9266aca25128d 0xf8a173c2eb05ce 0x19d415b42eb88a6 0x129402984a699af) (w 0x336e025813099b3 0x12a21d9c3b30955 0x187c6264cdd80a2 0x337e2e586950cb6)) (q (w 0x2362088c0690221 0x19c1034ce193fa 0x331633e8cc499c7 0x282623486791411) (w 0x4c2642c67b1909 0x9f46714ce580d2 0x339e2e0869299c7 0x592674c0ff0579))) (q (q (w 0x198c66c4ceb8cee 0x33be08c813099db 0x2862678c5391931 0xe142454cf3861e) (w 0x96c1aa4cf581fe 0x3ca67bc26f0402 0x4641d940f38c0a 0x244603889108767)) (q (w 0x331267cc4b30d25 0x15c0984cfb88da 0x2e9e33b8ba699fb 0x33fe29986af09b9) (w 0x15a2680c4550ad5 0x10cc3734d038a7a 0x11a42524d058862 0x342603883da9a0f))))) (q (q (q (q (w 0x251a685c5e10d35 0x1a7c4fa4d0d8d2e 0x34462378cd89a1f 0x1902689c471140d) (w 0x7642f34d158896 0x2cbe2348b2e9a2f 0x2f268cc0f702b9 0xce45e24d1b84fe)) (q (w 0x347e0dd81f29a3b 0x160a690c46f094d 0x197433385891966 0x349622c83e29a47) (w 0x30d413e829109ed 0x253c19a835516f6 0x25042ce894b0dd6 0x3c467d4d27921e))) (q (q (w 0x339608b8ce499f7 0x1a4a694c335129d 0x1aa40b24d2b9072 0x199437241658cee) (w 0x251a500c3451402 0x2a42696cd271516 0x27ec4504d2f80f2 0x253c29181050376)) (q (w 0x15ec26f8c0c9143 0x252c33786a916be 0xd6c512892d0ba6 0x303640787d106c2) (w 0x23d434e829d0cad 0x6543b2866f0d96 0x137c06e894b0bf6 0x11fc2e9857b0afe)))) (q (q (q (w 0xd7c512892d16be 0x1f7c487836106b6 0x203c606894f155a 0x1a341af835d0fa2) (w 0x127445085988ba7 0x27345338aad092e 0xd841af835d0ba6 0x2c222e9c68d121e)) (q (w 0x24b449487658bbe 0x24a2407c4af096a 0x174c2d885b319c2 0x206449e45d3901e) (w 0x24e469389470ba6 0xcd416445d39a5a 0x243c3778d28901f 0x252c318894e9143))) (q (q (w 0xb1432f86f10dde 0x243c08d89411142 0x2202450c5d31262 0x4bc66480f509da) (w 0x136c1ac83d311b2 0x10dc2cf80550776 0x23d434c84a70952 0x270c32f866b0526)) (q (w 0x243c08d82c9058a 0xeec4fe81d48b3f 0x12a421b8b651536 0xafc08d865d094e) (w 0x251c2cf825b121e 0x1a5c2e989311142 0xafe4508947125a 0x46c15f8c5d058d))))))) (q (q (q (q (q (q (w 0x24c44508947121e 0x228466a42bf8ba6 0x1a664508d0c8b3f 0x197c50389fd16d5) (w 0x12ec49486990cba 0x251c2cf892d057e 0x174c498811b1142 0x136c3e942bf921e)) (q (w 0x12a429b8b650d36 0x24d432e865f094e 0x1a5c487811b057e 0x12c41eb892889b7) (w 0xd7c240847f09be 0x178446c43d786b6 0x167e2d68939198e 0xf221ebcb0d07ad))) (q (q (w 0x1bec02b89290962 0x174e1ad835d0266 0xd7c07384f50901 0x3d42e9435b86b6) (w 0x4341ac835b1102 0x2b3452e83d7022e 0x252c2d6859f102a 0x243c15f893513d6)) (q (w 0x23d426d89311a5a 0x1a5c339892d0cea 0x349c4a342bf8d36 0x19ac16242bf857e) (w 0x141c33c848886b7 0x136e0e582c687af 0x167e07f86810571 0x174e024804b127d)))) (q (q (q (w 0x4ca339c5d10d35 0x2fd234cc02b0062 0x19fc15c47d381fe 0x3bc15c48818516) (w 0x4c215cc67f0352 0x272c69548a180f2 0x8e40d848d9859a 0x260c258897491eb)) (q (w 0x4c402490f92c6 0x24a64b88011001a 0x12ac25383b71885 0x6a414682b49263) (w 0x24e61368a12926b 0x71e0e3826f040d 0xf8c21c804b0779 0x121c1ca426f87b2))) (q (q (w 0x77c1e443958062 0xfaa49ec7e90736 0x6c2206c40d098a 0x15cc499494f8066) (w 0x38c074870493fb 0x112422880109427 0x2ab616f82209537 0x2d7e36786cb047e)) (q (w 0xb2402681130141 0x9c0ff404d8e86 0x11bc62340a1805e 0x27f62e489fc8e87) (w 0x196c33083150d99 0x2f1c3328ba4981b 0x2f1e19a83510606 0x2122621c4210745))))) (q (q (q (q (w 0x3ec52c484988c2 0x331e46684ce988f 0x233a664c11b0951 0x48c5154cd58dd6) (w 0x6341b8857e9457 0x23342ce4ce18326 0x1efa693c8d11a1b 0x2da2694c117021a)) (q (w 0x233454c4b69839e 0x4c00687be9a57 0x4c2696c53d126e 0x1a6c4674d318ba6) (w 0x331e66388bc9a67 0x3400880130f7d 0x1ede0d687b69a6b 0xe4269bc61f15fd))) (q (q (w 0x13ac5624d39882e 0x277e23689de958b 0x24d269dc61f15c5 0x2bca49ac67f0602) (w 0x2ee663684e71772 0x3e415582f910f1 0x22ec0c6819101ba 0x34a445e4c6d998e)) (q (w 0x16b43488d329a53 0x15fc2eb88c88d23 0x31641b586910d36 0x31b44e58193031a) (w 0xcd454246919492 0x22e437588d318b3 0x34ce16688bd18db 0x117c4618691119e)))) (q (q (q (w 0x64c66388bb0cae 0x10e41dc46918322 0x34ac45e4d3d8b4a 0x63434882a505de) (w 0x64466388bb1492 0x34f669e89328d23 0xa9268ac6251a29 0x22ec0c8818d0d76)) (q (w 0x1a463488a49198e 0x1a4235dc1a50411 0x233c66388bb1a66 0x1272348c8c3144a) (w 0x117c1cb8105096e 0x33141ef812f118e 0x6c407e80291222 0xe143c685830c12))) (q (q (w 0x232c46485730cfa 0x331c45c85b70b7a 0x34a4097445f8b5a 0x232c03587bf01e2) (w 0xf8c46483870b5e 0x117c03c845911b6 0xee2035c5ad198e 0x168c2d2844d039a)) (q (w 0x234c30f8b7b0c82 0x22e446485730dd6 0x16d42e085bb1196 0x16b424988cd1182) (w 0x230a22fc6f1118e 0x1bc446387df00d6 0x22ea035c69108be 0x34b222fccc71a66)))))) (q (q (q (q (q (w 0x15ac2b4850509f6 0x12e446988c108b2 0x1bc434988c70dd6 0x230c466806b08be) (w 0x233a035c6911072 0x1ae461806b144a 0x232c3f48a6919c1 0x175c2e588c11192)) (q (w 0x1a6c2d6818f0bbe 0xa44161418f80d6 0xa941778d2a88bf 0x331c45d818d0322) (w 0x2f1c43c418d917a 0x297434f8b3111a6 0x6343be878513ea 0x22ec0c988cd0322))) (q (q (w 0x12cc45e8461198e 0xb34636406b80d6 0x22f466388bb00d6 0x1ac0c788ce80d7) (w 0x63668688bc80d7 0x2c720c7c2ef0555 0xbbc1a8419181ba 0x1a463138bfa8327)) (q (w 0x1e362b284310ad5 0x1ae45e806b1a4d 0x172c30f8bcb0d29 0x234c34688cb117a) (w 0x1ac34388cf0d16 0x197432f8b6a80d7 0x172c45e86970d17 0x342c03588c50d36)))) (q (q (q (w 0x1efe4668d348d2b 0x344a43cc2ef14c1 0x10cc31648b9821e 0xe4245dc63b0c86) (w 0x116c2b448bd8066 0x144e18a85129183 0x34020c6c18d11a1 0x1a5466a48c38a16)) (q (w 0x187c1dd48c9831a 0x1abc3a18d110dc2 0x15a45c584550f7e 0x1bc446385391932) (w 0x234c0c68695119e 0x1ae03588c51192 0x1dea0c6c3610f15 0xd841ff469586c2))) (q (q (w 0x15c61b0857087ff 0xe521b0c3610f3d 0x19bc5054395882a 0x1e2e2d78bde8ef7) (w 0x33e23cfc5af1825 0x19dc07947bf8d0e 0x71e2e781c681e7 0x1032462c30d1a31)) (q (w 0x1404422440d8bd6 0x231e2d78bee908b 0x2122005c6810015 0x3fc53c48498962) (w 0x232e34380b49193 0x2cca466c67b1609 0xa3c15c48cf8d1a 0x2e236800a8573))))) (q (q (q (q (w 0x1c1a468c3f31851 0x12cc465470789e2 0x234e1a18b629197 0x29862db85bd1329) (w 0x12a2534c0cd1699 0xfaa53acb4f14ea 0x2aca53cc4e109d2 0x4c6184ab38ade)) (q (w 0x2c765cd8c6e960b 0x1a142d788d91565 0x2cce538883891b3 0xdc4557caaf08f1) (w 0x31ca5a6c4610962 0x29341564b6380d6 0x207c49e857e949b 0x1f443eb8a670f72))) (q (q (w 0x15bc258846115ae 0x105e20b849e927b 0x2dae1548ccd0afd 0x2e6e343868d1349) (w 0x15bc5efc39b0b29 0x261c377899e97df 0x30464cc8c109827 0x24944dd84651169)) (q (w 0x72410244659216 0x1bc44dd4c2980ce 0x46408788089863 0x31be2de88f098db) (w 0x31ce00780090205 0x1dd4663c7f30a5d 0x1a341cd849c99ab 0xfac271847899c3)))) (q (q (q (w 0x33e6035870516c6 0x1ac37a872301d5 0x344e11281a09a1b 0x4b262fc0fb18bd) (w 0x1efa68cc10f01de 0x167a416ca63105a 0x31d607f868118ea 0x2cf2693c6ed1309)) (q (w 0x1bbc4dd4d298dd6 0x26da696c6f11a57 0x1a1c48b4d3395f2 0x1bc45d44d359246) (w 0x1bac4c94ba98be6 0x2e15c800a9a7f 0x21da15cc6eb1321 0x217a0c3c861030e))) (q (q (w 0x61e0c38183030a 0x217e25b84c112a9 0x4400680131085 0x14e4256484390de) (w 0x112429e856690c3 0x2d6e19d8b5a9a83 0x574130823d1559 0x56e0bd817902b6)) (q (w 0x576023804b0955 0x33a0bcc7b10745 0x320bdc0651142 0x2d02556c457089e) (w 0x1ac0474b4180d6 0x1f6035807c811f 0x220a3a0c06b0e81 0x1ac3c3488380d6)))))))) (q (q (q (q (q (q (q (w 0x2536035894c8f0f 0x1a37ac06b0de9 0x1ac37c400780d6 0x1c1603587048df3) (w 0x1c0237ec06b0df9 0x1ac539470180d6 0x1dce035877294e7 0x1bfa552c06b1549)) (q (w 0x1ac10946ff80d6 0x272603589c88427 0xdea513c06b144d 0x1ac509437b80d6) (w 0x19c0e4820680d7 0x350e084849a9427 0x15cc0e585c90b49 0x25ec0ce88e08b93))) (q (q (w 0x15f420486029a8b 0x351e0ce856f1566 0x352611d82310c79 0x20c26a5c6f50e21) (w 0x2634009800d0022 0x353e38283ea9a9b 0xa7a6a8c30306ad 0x27d414fc2ab0aee)) (q (w 0x12043ed87d10e1a 0xa7e329829e8903 0x190a2bbc2cd19cd 0x105a673c4590c0a) (w 0x1a4457f4417882a 0x81c01482008d23 0x2a063328a809aa7 0x355634186851351)))) (q (q (q (w 0xb126abcaef0b51 0x356e3358d598236 0x12aa589c11b1625 0x2da6aec9310776) (w 0x2160368279010a 0xe6c1ce806b07fd 0x283e37c8a0e816f 0x2bc26afc0c11a19)) (q (w 0x2aea6b0c51f0a3a 0x2aee164893b038a 0x259a6b1c9e30dd1 0x25164a28955097e) (w 0x122a34cc6990721 0xf6a6b2c38701fa 0x359e1c3848b004e 0x7d402f827f10dd))) (q (q (w 0xb342dd82670ed2 0x305c55f4d69833a 0xb346b488171082 0x305e2dd8371097e) (w 0x305c6b4c27d11d5 0x248260bc819135a 0x17d42ea85a50396 0x280c5704d6b8bee)) (q (w 0x2b8642088390e1a 0x248419a86831369 0xb340ce8ae10d26 0x35ae4d68d6b11d6) (w 0x5626b6c5bd1ad1 0x1e7403b80d50112 0x1bec6388133025a 0x86406e80e71126))))) (q (q (q (q (w 0x137c50d407787e6 0x20644d68d6d1ad6 0xd2c60b895f00ee 0x12cc6058c1a8df7) (w 0x17d460b895f0df6 0x17dc1fe83f907e6 0x302237dc819135a 0x12cc4af8c1b0b8e)) (q (w 0xfe41f985f5097e 0x18e2605c5f707fa 0x305e2f985f508b2 0x35be37d89990b8e) (w 0x17cc2fc86770d99 0x6ec1cb8ad09ae3 0x17dc2fa85a50b46 0x160c45e858495a3))) (q (q (w 0x170402f8ad0917b 0x18e44758441059a 0x99c42185c304fa 0xff41fc83f30bea) (w 0x20644d68c0b0be6 0x1bec4cc8d6f12be 0x17cc1f988bc8df7 0x9fc37d48bd8bee)) (q (w 0xf3456781f48df7 0x170c6088371033a 0x1174221805f0c72 0x23ac166827f1086) (w 0x12f42f985f504ce 0xff41f983f91a9a 0x9f44af8819135a 0x2b3e2e08d6888bb)))) (q (q (q (w 0x20644d6895f08ba 0x2b4637889b088bb 0x35b4605c9991ae2 0x35b640c89ad0696) (w 0x137c275849f1361 0x35ac6054d6f8be6 0x117403b8d6d1ade 0xfcc37d8d4d097a)) (q (w 0x26b41a583fd07f2 0x19e436640779032 0xee222ec5f30bf2 0xcd449046fb8096) (w 0x35ae37589b51817 0x11744d88819135a 0x1de1a5807712e2 0x7d26b6c5c30b49))) (q (q (w 0x3fc5d74d6f833a 0x17926b9c6811242 0x179634080ff18e2 0x17d42d280550b45) (w 0x14c0984d758bee 0x4c26bcc04b1aef 0x16ac0fc80490582 0x35d42fb85f51af2)) (q (w 0x35d62e6895e8583 0x19b46bcc0d30f39 0x17dc2fc8ae9056e 0x19ec6b589b09af7) (w 0x26b41a582c11af6 0x35ae03b89071032 0x35ee57887ad0745 0xd2c632cb6118c9)))))) (q (q (q (q (q (w 0x35ac14782c10f3a 0xb1a03bc077120e 0x19ec36642c18236 0x23aa6b5c5f30bf2) (w 0x8742db85af141a 0x194475421f843e 0x9f44c68693141b 0x2fb450186f11072)) (q (w 0x3fc07b89711126 0x7ec0da4d7d81ba 0x16bc6be82b30266 0xfe41f982191822) (w 0x35ac4d88c6507fa 0x12cc03b89a30d1a 0x35fe1a585e512e2 0x4b415b80d70f39))) (q (q (w 0x87c2c240d798e2 0x19fc06b8d7d0b5a 0x17dc2f984b31afe 0x25c46b589b118ca) (w 0x268c346834b0bca 0x174c49040d780ee 0x34643ce81190262 0x2ce44d680d71836)) (q (w 0xff41fc83f318ca 0x67460840d78696 0x26c43b48d7103ea 0x12e42bb86eb1082) (w 0x4c402b85d312fe 0x339408b89b512be 0xb342db8921066a 0x1a141fe83f907e6)))) (q (q (q (w 0x268c1a582671ad2 0x87e06b890700ee 0x31960868293058d 0x35c609880cd0265) (w 0x9f40ea8c651241 0x1dc10e821f0f3a 0x43408b879c843f 0x1240fe81d498cb)) (q (w 0x197c6328131058e 0x26b434d89210d2e 0x87e03b821d043e 0x30440ce884916fd) (w 0x1a5c512867112e2 0x35f61fe83f907e6 0x20b44b8845d1659 0x35f44d682cd08bb))) (q (q (w 0x35f641781050b5a 0x26b416685b708b9 0x20bc0828d7d0d36 0x22c44bf852d1ad2) (w 0xcd4199811b136a 0x241c03b89a30696 0x1de10f882f01ae 0x248206bc66f0d99)) (q (w 0x9fc56f407780ee 0x17cc1fc83f30bea 0x11762db8d68843f 0x17cc1c2867d0b05) (w 0x17e406b4adf8bee 0x31c460740d78be6 0x12e460d80ff1a32 0x7d43b38acd079a))))) (q (q (q (q (w 0x87c45e805f00ca 0x9fc421826712be 0xdac1f983fd07f2 0x17dc2c281950b06) (w 0x17d42f986390882 0x14543658ad0843f 0xfe46a685f30bf2 0x2a1c3b3c3fd07e6)) (q (w 0x87c60b8adf07aa 0x160c2c28639129e 0x17dc2f985f50432 0x86654589ad11d6) (w 0x2b4210fc5f91751 0x35343b3821f062a 0x87e1fe83f307f2 0x7d41e6819516b9))) (q (q (w 0x210441f8769159a 0x17dc2f982cd0aee 0x35cc3788b58879b 0x13041e68907043a) (w 0x87c4d6805f0886 0xff41fc83f31a9a 0x306a10fc9ad0d0a 0xb241e4839b0236)) (q (w 0x6ec2c5892106d6 0x2b340fa81f3032a 0x1a4c420883f0ed2 0x17cc1fe83f907e6) (w 0xf3602f86850bee 0x15a428385391755 0x12e44b88c1b0ad6 0x87c03283cd097e)))) (q (q (q (w 0x86431b85d912be 0x210c475807704ce 0xfcc1fe83f904fe 0x86654589ad08ba) (w 0x17d42fc86e31719 0x26b410c86771362 0x1e7210cc0771516 0x87e6b881310232)) (q (w 0x1b8a10cc2191331 0xf362fc85f500ee 0x87e09980fd043d 0x11761618c890589) (w 0x7523b3c11b0591 0x356c16484a900aa 0x306c10e89210236 0x1dc1fe83f907e6))) (q (q (w 0x322416148bd8b1e 0x2484543c28b1386 0x2b462c78077043a 0xe6c154846706f5) (w 0x20b424c89d50936 0x41408988b10a5a 0x7b40dd81c10592 0x20dc3b4870d139a)) (q (w 0x1a4c46384091082 0x16cc03b826711b2 0x22f41e689b50d12 0x23ac1668219033a) (w 0x4ca10ccad1120e 0x3194038837b81fa 0x25c467281d50592 0x86425c84b312be))))))) (q (q (q (q (q (q (w 0x22f42c78077043a 0x26b462e845c8433 0x163c03b821d0432 0x35aa10cc27d1242) (w 0xf3610e89b116b2 0x22f610c85cb1345 0x23660dd83970b51 0x2bf20bcc70502f1)) (q (w 0x2b462d582cb072e 0x1bbc4c6827d1419 0x17e43718693136a 0x2632506c0770bea) (w 0x26d44af86ef182e 0x283437185ad159e 0x1dc2fa85f90d0e 0x26b42e58c4c95bf))) (q (q (w 0x17dc2fa8adf15fb 0x1e7256fc2191346 0x30244af479d8526 0x1a0c50685ad159e) (w 0xff456f8c1b0bee 0x1b8c4da83f307f2 0x17d403b82191346 0x17dc2fa8afd0bf2)) (q (w 0x35ba506c2191346 0x170c4af8c1100be 0xfe41f985ad0b9a 0x23641e54adf87fa) (w 0x257c567805f03e6 0x2b7c31c8c170882 0x23ac03283cd120e 0x263413f827d1086)))) (q (q (q (w 0x20644d686eb0dde 0x17e413386e3136a 0xff41fc83f30bea 0x8644d180770be6) (w 0x20fc56688410ed2 0x119c32b4077941a 0x210e03280ce88cf 0xd9425980fd12e1)) (q (w 0x17440998d71135a 0xfe41dc897f07a6 0x2836078812c91b3 0x8644d188d9182d) (w 0x2c2246cc3f90772 0x263425b89ad0ba2 0x25fc10c89a311b2 0x26b22e8c3f90772))) (q (q (w 0x17444b884b30ce6 0xee44bf82191346 0x16922e8c07707f2 0x1bc2b481d30c6e) (w 0x43c2608365131a 0x4b44d68c510236 0x8742fa8a250266 0x17441d5895f0bee)) (q (w 0x18de03b82191346 0x9c339c0f106c9 0x87e2e88637043e 0x25c425f88191359) (w 0xeac4af8077043e 0x87e10c89a30ba2 0xedc4bf84b100ed 0x268c10f83af12be))))) (q (q (q (q (w 0x28944d645d18432 0x25c403b86378972 0xebc4bf895f0ba2 0x8644d1821f076e) (w 0x18dc624895e843f 0x8644d185f70bea 0x46c5d045d1843e 0x16ac2d184a903f2)) (q (w 0x17d42e8897f08d2 0x8644d185f7043a 0x168a0fcc077043e 0x268c10f85f5117a) (w 0x35d210ec5f70432 0x168c10e89ad097e 0x87c0fc897100ee 0x17dc2fa82191346))) (q (q (w 0x7e61458c7480ef 0x17cc2fc86790d95 0x87632f82c28433 0x87e14182850f0d) (w 0x7d22e8c3711565 0xe6c3b746378336 0x22f66a580628edf 0x7de02481f703a9)) (q (w 0x1dba46cc05519b9 0x24f23b7c9cd14ce 0x1dc31d493d8b72 0xab2567c5f30bea) (w 0x2f2c4904adf832a 0x1bb434b85f5136a 0x25fa57ec9eb1362 0xe6c0dd8921127e)))) (q (q (q (w 0x2b341e38b03072e 0x205c40a805f0ed2 0x110422d8ab310de 0x178431f837111d6) (w 0x1dc2f985f516fe 0x20644d18acf0b5a 0x25c434b8675120e 0x19d657e898d144a)) (q (w 0x266240ac6ed1369 0x19d656786750bae 0x1b2c18a8a250a29 0x17e44d8866f01ae) (w 0x210c2f983fd07e6 0x35e33a8acf0bc2 0xfce03b8c0b06a9 0x1784421898d102a))) (q (q (w 0x35e06b8acf0cea 0x24c228ac0f90259 0xa9233ac115105e 0x17e457d4815833a) (w 0xa0c152486f8bea 0xdc4271846291d7 0x24c63c3859888c7 0x24fe0e083a10f15)) (q (w 0x8624d1c31d0dcd 0x14c1dc42198a0e 0x2bee19983549363 0x35c4d686eb0799) (w 0x174c6bc82ce879b 0x46c098882f025a 0xae015848a95fb 0x1b74382842707d5)))))) (q (q (q (q (q (w 0x193c011840709ca 0xa9c156847d092e 0x1c3450189cd10aa 0x20dc5388109020e) (w 0x12cc41688411072 0x17a429684610f7e 0x35c4d686831282 0x2ccc34945e981ce)) (q (w 0xf444af84bf06e2 0x19dc36489990ad6 0x11c41498b4f0cda 0x4c4417812d0206) (w 0x39c2f4897f0236 0xccc44982ef1162 0xd5454a8357063a 0x1a0c03b85f70bf2))) (q (q (w 0x35c4d683cd120e 0x32d21e8c21912e2 0xf4449045e98a1e 0x35c4d6898d165a) (w 0x176c5a6899887a3 0x4c431d895f00ae 0x1104645810502f6 0x14b42b2856909be)) (q (w 0x22c42a980e70966 0x86457d889312e2 0xff41fc85f50bd2 0x124c36b80770be6) (w 0x35c4d689071242 0x26b45968843079a 0x1e7426d407781ae 0x20bc0988afd0ba6)))) (q (q (q (w 0x1dc4bf811b02f6 0x26341e888431242 0x8662208aae80ef 0x1de03b83f31369) (w 0x2b3a1e6c45b0c7d 0xf2a03bc0770b5a 0x21bc4da43d180be 0x1dc06b89ad0dde)) (q (w 0xdc44ff40779242 0xec02181f281af 0x15045da43f38746 0xff6212849c87f3) (w 0x2f5c3c584270c39 0x20ac11488c703b6 0x13e20edcbe9104a 0x3292213c7770fde))) (q (q (w 0x118c1d145418a82 0x1c14231c7b107d6 0x17ce1bb84788bd3 0x17d644c8be310fd) (w 0xc9c4f289c3124d 0x270a2fbc67b061e 0x17e649288b50666 0x7c40fa82450385)) (q (w 0x127408285f68c3b 0x1b2621285290a56 0x26ca3bbc04303e1 0x23323c5c91f17b6) (w 0x834144479d861e 0x82c0e1486f8342 0x187468981a103e6 0x22c618783569127))))) (q (q (q (q (w 0x224a353c6a713e9 0x1be438087570ea2 0x24944f78926920f 0x7c468981f29243) (w 0x246c5fa899c9283 0x6c1e18b6292bf 0x25fe12881f292e3 0x242c47f83f91219)) (q (w 0xa224c6c8f3113a 0x165430e49998e02 0x289c109842b0eae 0x84e0f881f5048a) (w 0xd4c5218add0595 0xf624d6c0770cee 0x20c24dac5cd08b2 0x26a24ffc1d101de))) (q (q (w 0x15d41b589d3136a 0x3bc03488069487 0x1c74633812d0262 0x2ba44ff4a718f3a) (w 0x27fe1458baf058e 0x29c2557c79d1321 0x2b3e2ba882d020a 0x2b3c47f8a1b15c9)) (q (w 0xc3439f4acf8aea 0x2bf62fa873f81ee 0x2032581c73f1115 0x14cc0068013178e) (w 0x15ac2b28451126e 0x2b9443e890d1a82 0x2fb43758afd11fe 0x137c4168105159e)))) (q (q (w 0x280c23f857508fa 0x12cc23087bf1072 0x1d644494acf80ee 0x2bf63b68af10e96) (w 0xffc3a5875f1125 0x131c57e475f8ae2 0x241c063875f13ea 0xdcc1cc8d4e95fb)) (q (w 0x1d4c2c989409613 0x31c26387a913ea 0x101c5b181eb06fa 0x286c47c4b2d8082) (w 0xc745f98b3391fe 0x1a1c26384e50dba 0x7bc4924b4d89be 0x2d761ab830f16b2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,959376683940782227),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,62871669684270893469147278),(21,990909025943101573),(38,927845989125062799),(50,15099961385),(53,15089819494550180372486),(59,235),(62,3166850113202627131669033295454382120826470417),(66,8633913991144248819845),(69,104465886920727),(70,1116992775226073129),(71,38365811920806453636391324482660539411576364630033),(72,812120101089506725772176728081),(79,8191286718315256602774),(80,792726454291046533),(89,9150620954450769551431),(90,292182262422707962826025254932),(91,2028486098790218399601680219283477),(93,104465885880343),(101,129660319644891343849947155),(103,11274756136),(107,107598235323379625314820132),(111,19608019699752977633698428442313408531),(121,139103590383803),(136,13490184327),(166,8597151127729539006632),(170,103669226351082535891025928),(173,579423041885830131666939723924),(174,122060220211335),(178,140204712960220),(182,139654620700759),(184,47525620721578901624694724067850338318),(187,64080447947945132453707920),(188,252563344724350999821138575364),(189,123708548235321),(195,711654512695975969),(198,222108194734179),(199,11364045558875070693396),(200,120960573808661),(201,1556541),(208,10773348927599370608644),(225,1324114368627269638),(227,127005338443912),(237,305334548536127322622260815760605982121686302294679593),(238,136901277941812),(240,1035941177416278153),(241,127008694149255),(242,9002970490149545255045),(244,140202632265900),(245,2150183033198643116711202311913476),(247,12282355862),(251,1035925232752582793),(252,8412674664949647474820),(263,174830805049374),(265,1206579386618466794203814112333048451496016429700769465977196957990918),(268,4239281126499911338646651638677512),(270,134702926586022),(271,2150190453584401461496005454520324),(276,1639378441399271473),(297,130870278536229392593764366),(302,999899734335545494),(311,72241878047169870420320452),(316,128655344148625),(324,1819486138784964626),(335,51177813389013529809865595747207389204),(345,103366241058964),(348,1135030259923492960),(350,16980025492),(351,67),(352,118209782366374),(359,69521536631063728872407177),(362,13245307245356535971896),(366,124826092160020613624643610),(371,140202632241307),(373,1044947826982289544),(385,128655545450653),(387,1139539361270243502),(388,1139539361270186141),(399,846786653983331405525146026057),(403,12818825246),(404,89466598694077210393182249),(406,128655679651999),(407,122060220809399),(411,108203214782563847118823494),(415,100616455315606),(428,80273342496835),(429,116011228913814),(432,216060880781411),(433,108311694327940),(434,109411205955716),(435,116008275722372),(436,124804368744580),(445,14295302277),(446,11953940561512800755716),(456,954875284611965060),(457,1026932878649892996),(458,125359158239381),(465,12027736546106405347334),(473,122060220784775),(476,963883583378350214),(477,1035941177416278150),(478,1035945575865442438),(486,1071986468787191953),(488,812120101089506725772310945809),(491,1139534415078768836),(501,15053020595190753755202),(503,112709740839044),(505,54172044679000361373051270024059551785),(506,113809252466820),(508,1148557008301383839),(509,120406322233476),(510,846786653688156478197937594390),(511,224307217989731),(518,15053034108739421585474),(523,139101979844796),(527,3547423),(531,2515281263158786803703400460992540),(542,140204713001143),(558,8486358058452854882472),(559,104466155495590),(561,37272083048780572420597276233285205777193980411910),(562,1134976383651840030),(563,126035018231857714532073491),(569,981902380739747986),(573,2393557093766823631470802110021652),(576,1393962652311383053320290390642009411860971540),(577,102762421346446116274118676),(581,120960574849172),(584,140204712829133),(588,12617996333166656798742),(591,139104060407996),(613,12544213862120780636180),(615,15704973493),(619,15101288603),(621,1040432131183288470),(627,1482925),(635,8486358058452854907048),(649,16980222109),(650,14295474326),(672,1148541614802854033),(678,140201625632927),(688,140202833838287),(689,1013430876867518665),(696,213861857525859),(699,113643491687314119574593577),(707,1062977070777794724),(710,1071984270166614182),(718,16980459703),(719,117110136520868),(738,16711999717),(740,1071983720276615337),(744,881444743842984925567394422825),(745,118209782030471),(754,14295728309),(756,254429624190183575191061200664560047942885678698774532),(761,102762421323925919114084429),(762,815237304528388124),(763,9335043392730924302366),(764,1135006621967024158),(768,1639370194458083372),(769,1639378441399271468),(777,1135037413527748780),(781,1648378493358686254),(782,6004321182859828947085543893696518),(790,1144045712428351662),(792,1148557009576870078),(795,732891937394529156525574914053),(802,15827720793143261036564),(805,63140865368410444705342629295335899156),(811,15385134061506068627506),(825,959376132037197956),(826,127008492937375),(837,1103508366972870824),(840,1148557008905420989),(842,218259904036963),(844,116561924391109),(851,68629589687874528167707200597950677042),(857,9003029041897000100018),(861,8560081978854747472005),(868,56829628814183202972019385151735349327),(872,134152566751389),(874,1148536116574019782),(890,1751936540138848260),(891,1121531005711491109),(892,1769950938648330244),(893,963883583378350217),(894,1787965337157812228),(895,1751958533056086060),(896,1823994134176776196),(897,3318039),(898,1842008532686258180),(899,126035128849273411341033549),(900,73753108896977124009885844),(901,3514653),(902,3547445),(903,9335115476717939490980),(906,3252489),(907,3285261),(908,3350799),(909,9408965505607322230962),(910,9298185943824139460677),(911,3547409),(912,1787960941393371154),(914,3252501),(916,3318037),(919,139104060145843),(920,3186971),(922,3318043),(923,3350811),(924,7896021713497137275014),(925,139104663568468),(926,3547421),(927,1026941673467609245),(928,314470321470415540720478142508),(929,140202431144134),(930,1144045712428294318),(932,3350817),(934,3219749),(935,3285285),(937,3350821),(938,3186983),(940,3252519),(941,3285287),(943,402911604467389742150291048996645355175940),(946,16711852233),(947,118210252169382),(948,3547433),(949,1801471740275482642),(950,14352044320389790793794),(951,8376927351593283010995480424947750),(952,9372081014208897974367),(953,1842030525603495980),(954,14499618272979467206722),(955,732891937947944985687117332487),(956,14942340130748496445506),(957,1148557009912430780),(959,2531625),(960,3449141),(963,2150190453584585897409895756611588),(964,1044961021591658672),(965,122057938419819),(966,15101296847),(970,3350845),(971,3187007),(973,3350847),(974,1139536064815734952),(975,13208413752811003355174),(977,3252549),(978,3285317),(979,3318085),(982,3252551),(983,3285319),(987,9335097462319832539309),(988,3481929),(989,8560320698775009263749),(991,13872496536164938457144),(992,139100369068205),(993,128150748948012475185659933),(994,15053110685878018850874),(995,80273342496875),(996,756685010740740136),(1001,139102516601013),(1002,12581242475300793319484),(1004,2535551290943898797158613677056029),(1006,2924887),(1008,117112082825397),(1010,100617259638807),(1012,13208332683068834390054),(1013,103366958043230825345597513),(1019,1026900988382969956),(1024,3514721),(1025,900800198816596040),(1026,954843394345042004),(1027,1134987379439861884),(1028,1143994578694602878),(1029,963850593599782998),(1030,100065357119620),(1031,140200014823574),(1032,103366958043227526810714191),(1033,8634116662475879710870),(1034,93091014622876103306788905),(1036,2040039),(1038,140204712566957),(1039,3481957),(1040,1071967223843987592),(1043,1765480330611507246),(1044,1035908187637710950),(1046,36573843389496063554945046),(1047,1228933),(1048,1008886589873487968),(1049,77078245228254011124416646),(1050,810728206269186100),(1053,1053966021823094981),(1054,70730204196258027646017668),(1057,15100870713),(1058,139102919499976),(1059,16979918888),(1060,31133566489239492302766102),(1061,38386973855493776128655380),(1062,3416445),(1063,7221300422609028972431230869250068),(1064,8781695134059420057773),(1066,3383679),(1067,107598382910851808959569961),(1068,309521885785468468857410125844),(1071,963880279541031001),(1072,9408852905719624155286),(1075,1032473428561865710277509947433),(1077,1026930674324283433),(1079,1000343807017002160010809196548),(1084,139095536541757),(1088,1031424932129833108),(1089,419245489656327940694835022079390155702278),(1097,3300910509964962717898521593580833262075428868),(1104,13490266262),(1105,711649014467035166),(1112,16980025520),(1116,127008023060627),(1117,9372008966515296960686),(1118,21763099804354644795244548),(1119,1031441426616492168),(1120,15101313169),(1121,16980385997),(1122,120958427046042),(1123,36573991003988746660413476),(1124,990909028157669508),(1125,36573474445607390108893204),(1126,9335079442970970595496),(1127,1022571721747150195846537592854),(1128,140203236368585),(1129,140203236188335),(1132,118211594215559),(1133,1031448024021803144),(1141,11363464597822077575204),(1146,810740302977540228),(1147,1117012568181407864),(1155,3300651863796856685991141680545426103951474692),(1159,9298122900031526633561),(1160,125909182521477),(1168,990891985727373436),(1172,981901280825409620),(1173,108314177495172),(1175,1116993323036344440),(1176,32702415023542671729326757736682564768141433520132),(1177,8560329705973257527465),(1178,125906632220841),(1179,9408893443614701092999),(1180,128655344148649),(1181,9408893420521936748694),(1182,255046176864326375480163336233),(1183,108203325431501441642864647),(1184,49187358565167906968323662714765377540),(1185,1013420430365892744),(1186,963886881912594521),(1188,69822882570179408582328452),(1190,484579372508127609298420768501293839138852),(1191,887308094182588581),(1192,8486403092793753395252),(1199,1026920230775914596),(1208,247610980067397176060280905734),(1215,732894054785614424002032640008),(1222,6641395388264651063326),(1228,19949416080169151068422148),(1233,140203706269759),(1238,626466878998998536346987282582),(1240,963883583378350231),(1242,1040455222471213252),(1246,860287595929641081),(1247,1148547662855143593),(1248,1008923978503233625),(1249,104465887043734),(1250,103367511432038939215175702),(1251,140203437580460),(1252,65969876167093161339265914265216925700),(1253,3416421),(1254,3383639),(1255,122407650373614628820762655),(1256,140203706269907),(1257,9371972920119111884869),(1258,12617996333166656643094),(1259,140204444024872),(1260,1040432131183132807),(1261,1013428127551529110),(1262,9002970490153102114949),(1263,959377233696587923),(1264,1067452076055625780),(1265,1148546560659218604),(1266,1148557009576755388),(1267,120960574963893),(1268,2810197),(1269,2072825),(1270,1148505326489878670),(1271,140204712886453),(1272,12654862798066708676628),(1273,36573474423088291454156820),(1274,15237560108916392214578),(1275,140204511576223),(1276,103669742931986839857840166),(1277,1148518521434792086),(1278,1040457421293019305),(1279,604184562902336441354898554976),(1280,1148539963052384406),(1281,3416405),(1282,73753182891143743537709225),(1283,1040449725517078678),(1284,1139528917520589001),(1285,1148557009576886460),(1286,14295416979),(1287,2435105338364073656324),(1288,2040009),(1289,1044935730676441223),(1290,954868135906754644),(1291,990909029768831124),(1292,1540265),(1293,15101296841),(1294,136905640345652),(1295,1116974629257904180),(1296,139103590645948),(1297,1143996227424780340),(1298,2040021),(1299,262470492037476332793191841836),(1300,1148549312323993772),(1301,968374537145360519),(1302,1103491867922202676),(1303,12752224425),(1304,1148547662922252463),(1305,9408979015856314253487),(1306,139104999932085),(1307,17114202271),(1308,3088693),(1309,8117382629735120470044),(1310,855784545856962695),(1311,8560194574341781913732),(1312,9371972920119112179817),(1313,628941549339804665363735158853),(1314,1044947826982305928),(1315,1053947328648847525),(1316,3416373),(1317,1116972980930379896),(1318,12580949705037439074324),(1319,12580931688989460824084),(1320,1785062519713513823478733091405844),(1321,2109620692289638961272484285153300),(1322,1026930678418055273),(1323,855784546259771542),(1324,1031423832416747653),(1325,12752117927),(1326,3514709),(1327,127554691563656),(1328,1035953266741813289),(1329,12618117933655130808342),(1330,1013428126947205270),(1331,3383655),(1332,118210788761747),(1333,136900472963112),(1334,9335052421375286984858),(1335,7010478902823754031246),(1336,564567155512690251850559692869),(1337,1819512527466643500),(1338,7932991765037983121540),(1339,9371806280889343991966),(1340,123314344747336099095494722),(1341,8412616116501197168692),(1342,1071984268623323333),(1343,9298185943824139755625),(1344,139104060407987),(1345,1044930232648499336),(1346,1556649),(1347,8486358058453056209064),(1348,1071984266475577509),(1349,2040037),(1350,824257697989820468),(1351,103367622126017478889357334),(1352,110512261349512),(1353,139648111247486),(1354,16979984541),(1355,13490110609),(1356,15705014455),(1357,8634089656273023344775),(1358,9408879935012627415209),(1359,11363568181163262910484),(1360,3449161),(1361,140204713033950),(1362,1783483730447679532),(1363,1148555909729329329),(1364,17114202287),(1365,128655478415505),(1366,8634089656273022886021),(1367,68917036850270319936503904),(1368,1098977826827305021),(1369,107598235332395619655786537),(1370,9224471039422762541239),(1371,3514711),(1372,732891939054749636707565772838),(1373,77077654932443652016119958),(1374,102762273731957281459183645),(1375,107598124629397786098835497),(1376,15704973469),(1377,12282364079),(1378,102763306790159455443656724),(1379,130857454665901),(1380,76171108339870595209101516),(1381,140204578291884),(1382,3514697),(1383,228689857253927585985362827678836907737108),(1384,465545827166514644037136952800634645184599),(1385,130857454403693),(1386,128654672912541),(1387,102762421323925919114084425),(1388,16712007861),(1389,9187541525778134745284),(1390,12617900199),(1391,11363937476332707291156),(1392,933434598162037657476048125972),(1393,76171108339870595208839340),(1394,8412616116498780954676),(1395,1026930678417760325),(1396,1098981675319574661),(1397,1098981675453816996),(1398,4949487369053198098334472266375318),(1399,8634116660276118233255),(1400,14610298737421724516418),(1401,128655545508014),(1402,1098977826827509908),(1403,1139539363887489192),(1404,1144050653183541345),(1405,12282364063),(1406,11402682531472404011356285110039253155182286528098521690605231669826863108),(1407,140204713033918),(1408,140204712902846),(1409,68917036850270319936274460),(1410,8634058124478226407589),(1411,104465886789683),(1412,144294679154210597108698960016868626284550),(1413,140200014921894),(1414,1228821),(1415,99136972084698533870510150),(1416,12544457057050414456914),(1417,122060220833975),(1418,14429905044),(1419,13490266260),(1420,124523196739434889154707524),(1421,1144013269788008500),(1422,1035937876733272169),(1423,140204510666847),(1424,15975150612950527803412),(1425,100617260621974),(1426,130857454641328),(1427,140204712845471),(1428,7674777890300112208007),(1429,1026924080409124996),(1430,93410775297821933661036817603605025402686060113738037159309754495009564983300),(1431,1148536116775346377),(1432,102763306749625409194074141),(1433,990890880511049780),(1434,128655612616849),(1435,102763306745121808962527252),(1436,2039989),(1437,140203437555857),(1438,1144034165945630846),(1439,102763306749625409193877524),(1440,2150128559605231334346751075393563),(1441,1013420430366113928),(1442,16712106215),(1443,1013428127752904902),(1444,1148546560122134678),(1445,123709756727494),(1446,285862414170004076553541828836692313823004899553116212),(1447,118210789040275),(1448,1148546560659202196),(1449,1062976519612530855),(1450,1148555359034204343),(1451,76774722469722402436710526),(1452,103915996954748),(1453,140204511600799),(1454,99517614702716),(1455,76473782561669116780339374),(1456,103366240837765),(1457,247610980104290664207699984388),(1458,109413689344135),(1459,103669226351078687398985736),(1460,8781695141208258961583),(1461,2109620692288900960889202582781972),(1462,100617260548231),(1463,1035928531555909782),(1464,31133234447846165530722324),(1465,134152566751365),(1466,131404995559591),(1467,128655142813853),(1468,139103322087625),(1469,140203437908145),(1470,1148557009576493229),(1472,136904835514468),(1473,15705014431),(1474,92367500550184),(1475,15101313231),(1476,123709488234655),(1477,15101255887),(1479,14362583126),(1480,15101173917),(1481,123709958086813),(1482,123709756727453),(1483,107598382910851807147368453),(1484,1135017065783959624),(1485,136354877857879),(1486,1540269),(1487,1071984270167023814),(1489,139650191564921),(1490,12282380463),(1491,139105000005820),(1494,139654889652345),(1495,1098981675453816980),(1496,140204511314031),(1497,131403921899695),(1498,1148557008100057247),(1499,9408911461310067622054),(1500,17114677429),(1501,140204712976606),(1502,140204511650014),(1503,73753108933009770930413745),(1504,73753035317174659844440212),(1505,118211795779765),(1506,140204511314095),(1507,140203437514909),(1508,1013430327111630998),(1509,140204176162999),(1510,886400735498763035596462563366),(1511,1148557005482770607),(1512,1603340298196131876),(1513,8633913996644223123606),(1514,76473819410093227761827990),(1515,108203214782563847118823462),(1516,9003029036947452944562),(1517,140202632208565),(1518,9408893420522138075286),(1519,886400735498763035597200875593),(1520,108203214755541699262603271),(1521,140200014946454),(1522,140203706368177),(1523,968389382095954055),(1525,128654673019039),(1526,102763306898245296610058260),(1527,886400735498763035597402202185),(1528,103915996545052),(1530,139100503318676),(1531,1148545463832150192),(1532,1144013269788205108),(1533,139103925936302),(1534,1135006070667681844),(1535,1135011022027219100),(1536,13134568226422474448964),(1537,139100503318692),(1538,13134550210374026240036),(1539,140203236507838),(1542,139104060465309),(1543,108312969494662),(1544,1026940575633997924),(1545,1144039664711049316),(1546,1148545463832068262),(1548,1044962122311065775),(1549,981902380337037398),(1550,103366375375007),(1551,77078171553884201188122744),(1552,9408979016955356176565),(1553,6004046382538006359147260923904008),(1554,140203437834412),(1555,1148544912331448496),(1556,1044935730206638215),(1557,1040449725382860936),(1558,1117012568382709880),(1559,73752887671172173986431108),(1560,1144052852273913953),(1561,1148536114761842847),(1562,15704998065),(1563,1148557008905429173),(1564,1130537659036631188),(1565,8560226111637156855941),(1566,70126110207819738898301060),(1567,1044949476249747589),(1568,7674750867053080666247),(1569,12027736547755672788998),(1570,107599010100150317097787465),(1571,125906229543045),(1573,1148544913740734662),(1575,1076486768202145926),(1577,123709488226505),(1578,1556529),(1579,1035950524204638342),(1580,17114259625),(1581,11275280424),(1583,12147892357),(1584,1144006672718241832),(1585,1148554806929318056),(1587,13490364549),(1588,950370032092782724),(1589,1035950523265114246),(1590,1144032512986611838),(1591,9371702663459204046949),(1592,1212551),(1593,954862087519248519),(1595,16980099229),(1596,959370086871089300),(1597,9003056068993060610221),(1598,2393557093766823631470800968851478),(1599,17115859209289541455071325853751853129),(1600,9003074085041173471396),(1601,118211795796118),(1602,140204713001141),(1603,103366958029716727928528918),(1605,314465183129844807774209490964),(1606,1148546562739396765),(1607,9003042553245503996105),(1608,1035925232349929606),(1609,124523196739434889154707464),(1610,1062977070509400240),(1611,968391031162069127),(1612,15101313225),(1613,1053945679045681300),(1614,1098999269653364869),(1615,1121517267790217349),(1616,12580949705037439189012),(1617,140202632265903),(1618,123709958094993),(1619,8781695141208057831625),(1620,9408884439714182586569),(1621,1148548761964372158),(1622,140202833731774),(1623,140202833797328),(1624,1148557009576829116),(1625,1067452079008948356),(1627,123709958094929),(1628,16979927197),(1629,1212439),(1630,103368618344769752845140038),(1631,110512261218452),(1632,9408879933364501004454),(1633,1139548160047939741),(1634,1031441426750709908),(1635,118479379334138030998536222),(1636,118211594469559),(1637,123709957988497),(1638,2924853),(1639,118211594543254),(1640,1098995421161300116),(1641,11342610565),(1642,2555846082366163931527589801771038),(1643,1121499673456427156),(1644,122060220809351),(1645,13355892871),(1647,17114800359),(1648,103366958002694580072947734),(1649,127554691580039),(1650,13490380935),(1651,9335097462319765594288),(1652,16980287669),(1653,139105000005852),(1654,138003609215111),(1655,14429520007),(1656,140202833797321),(1657,16980025513),(1658,1031445275242733749),(1659,127555094257828),(1660,254429624190180850772069485349912856758289860076290052),(1661,125908377215123),(1662,1228809),(1663,9408852908469007302810),(1664,15101296845),(1665,140202833739983),(1666,140201759989950),(1667,122060220833990),(1668,936859236700815493),(1669,2039977),(1670,19949194611137382822494212),(1671,124826276911220015699214386),(1672,122060489285767),(1673,10773348927599706152964),(1674,1148545462221480112),(1675,9150634525732254580777),(1676,14429888659),(1677,114358941221000),(1678,17114808495),(1679,89466672332408328712167432),(1680,122060489285782),(1681,70126147096801536703266948),(1682,1044958822098567304),(1683,1144031961485680726),(1684,9371927887426607882361),(1685,1144052852139696225),(1686,139654889152609),(1687,13490266278),(1688,118209782136967),(1689,1144052860461187169),(1690,136353804632183),(1691,140204712976574),(1692,1067469673342738564),(1693,631425590996300850455075225772),(1694,4706091024657542299553403883536518),(1695,1144037459044016224),(1697,846786653651262990050518097927),(1698,8412679160296561352741),(1699,7383678546517717019819654160678953),(1700,1071984268623061157),(1702,1008926177124515936),(1703,262470492037476332790507159556),(1704,128654673035421),(1705,1044931881915957381),(1706,139653412757623),(1707,589330189420618157237992784041),(1708,118210252169394),(1709,118211661512887),(1710,67103316016415098771914884),(1711,19949194611138482535448580),(1712,119687567288493311217205314),(1713,77078245444454833737621676),(1714,120960574890117),(1715,8117526773515532419205),(1718,1071983720276967590),(1719,732891939054749636707565772808),(1720,1204360),(1723,13355778183),(1725,2150187984958800258232302042628102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cca5bfc30f1441 0x8c0fa826716ba 0x1da40828b2d1667 0xe6c41684df1082) (w 0x20dc4e68497073e 0x118434384b30f7e 0x8341058322965b 0x1b7413381ed0342)) (q (w 0x1d4c2c98591169a 0x1e843d489f50f2e 0xdf40638107098e 0x2cb400d897103d6) (w 0x21043b4839b073e 0x125c020840710aa 0x12cc3df8837139a 0x68641684610d0e))) (q (q (w 0x1ea43aa87531125 0xc8e599837d0f42 0xc8c1b9839915f9 0x41441b84610d0e) (w 0x137c3df88410ed2 0x68467e8041080e 0x20dc4e68497020a 0x118434384b30f7e)) (q (w 0xa2c16341a1905a 0x203c47943239242 0x2632191c323121a 0xdce08384650bee) (w 0x8c689874b0dea 0x41415f81f303e2 0xdcc4b845918082 0xafc19181bb0b22)))) (q (q (q (w 0x10420384df020a 0x21043b482bf0342 0x1efc41b89cd092e 0x20b423086870966) (w 0x23141868c9a8343 0xdce03b85f501ee 0x24344798b4910f9 0x1bac1b9c07706e6)) (q (w 0x68441684df020a 0x11f423f81a117da 0x12cc3df88391406 0x291a0d0cacf08c2) (w 0x22c415a83510d5a 0x2cfc4d7830f146a 0x19fc14086d11122 0x17bc482899713ea))) (q (q (w 0x137c56781a10be2 0x20dc41c8a0308fa 0x118434384b30f7e 0x6fc51341a180ee) (w 0xb4c4fa4591873e 0x233439f88968b27 0xcd416245f797e2 0x1b3c32f88f30eab)) (q (w 0x243443e86a9062a 0x28ea2fbc5f71216 0x1bbc2fb47978e7e 0x20b426f81050aea) (w 0x1b422fbc4ed09d6 0x17d62fa89210516 0x137c08287970cfe 0x231627684eb105a))))) (q (q (q (q (w 0x21f4466c6a91985 0x2314485890d1202 0x13ac26f85f70dde 0x280c23e81a109da) (w 0x12cc23087bf1072 0x222c27a8aae8343 0x26422fbc4df0e7e 0x2f8c4c986eb15ee)) (q (w 0x15d42fb88cb020a 0x2dfc4c845f780ee 0x1b4444584df09ea 0x2f4a462c28b0cfe) (w 0xc3c60180f3035a 0x2f8c4c986eb1322 0x261c46288cb020a 0x1dc47f89190bee))) (q (q (w 0x68403286ef0bef 0x23419a8c76918b 0x1e5c485890d10fa 0x137c27584ed118a) (w 0x68403285f70d1e 0x1dc57b48c58aea 0x26ec5f189249477 0x18c2567ca3b155f)) (q (w 0x2bde19a87550cbe 0x2b3c485890d011a 0x232c37886ef020a 0x17dc3478575118a) (w 0x231603b81a100ca 0x169a57ec07717a9 0x45c00a4b2d83a2 0x1b4457480ef1667)))) (q (q (q (w 0x19fc1458baf0bea 0x2fc437787971242 0x17dc27684eb09be 0x8822fac1a100ca) (w 0x1dc162832b0662 0x2794377890c95d3 0x240443e8677062a 0x13ac27685f51216)) (q (w 0x68403285f709be 0x2bf45d345f5918a 0x19ec57581ad1693 0x32c44934b4d861e) (w 0x2b3c33d830f169a 0xcd43184acf955e 0x2344868b4d8cee 0x414567890b1202))) (q (q (w 0x17d446586f10dde 0x68403285f7118a 0x18a0d0c0770d1e 0x150443445f58162) (w 0x17bc4fa4541914a 0x286c2a045ef8be2 0x17de2e68c148a83 0x231606e8cbb1059)) (q (w 0x2e3614a8acf8342 0xfa4351861b0db9 0x2e861348aa48c37 0xae25d4c6eb135d) (w 0x3745c68065057a 0xab25c6c2950342 0x27d2113c197044e 0xdb458480b70d46)))))) (q (q (q (q (q (w 0x2eae071846106e2 0x2f4e0108371120d 0xf625eac0dd1975 0x180a5f4c4590bb2) (w 0x213c1568bf1845a 0x92c4bf4bf3833a 0xa0c55283210dba 0xffc263819713ea)) (q (w 0x25c41cd8b090c3a 0x1c343b48bf316c6 0x101c42a89cb1082 0x20e4501847d08fe) (w 0x1d5c38288250dfa 0x273424b80410df2 0x1a1c25987bf106e 0x247a125c82d08c2))) (q (q (w 0x283a263c0770b3a 0x125c02082bf0496 0x12cc3df8837139a 0x92e41684610d0e) (w 0x288403b8a991235 0x3026199835092ff 0x674605c2ef12fd 0x92c14282a9054e)) (q (w 0x137c35a88410e1a 0x280c23084b308fa 0x305e3df84c71072 0x66c1bc8c0b0559) (w 0x11fc420870d182e 0x1184259847d09be 0x302e3df88391406 0x18740fa8229118d)))) (q (q (q (w 0x12cc1bb812900ae 0x20943df88410ed2 0x215c43c88668453 0x674114887988f2) (w 0x272c50184b308c2 0x8a635a87bf1072 0x305e03b859d1235 0x25fa624cbe91109)) (q (w 0x305c62483150a1e 0x1a1c1b58bab1893 0x2ba25d5c0e7072e 0xc4c43f86051502) (w 0x25fe60b897f062a 0x2eac626c47909be 0x39c41c8a03053a 0x1be43ab84c70452))) (q (q (w 0x37403580e301d2 0x20dc4e684970082 0x118434384b30f7e 0x1872263c82d020a) (w 0x31245d5c3c30736 0xe5c420876906d6 0x1be43ab822901ce 0x37403580e301d2)) (q (w 0x20dc4e684970082 0x118434384b30f7e 0x131c626882d020a 0x20e450181050452) (w 0x1d5c03580e701ba 0x125c02080e90df2 0x12cc3df8837139a 0x38c41684610d0e))))) (q (q (q (q (w 0x8a656782bf1816 0x131e03b859d1231 0x2e345fe42298452 0x1bac1254c0b8452) (w 0x249460488b48497 0x33f40f94c498dd6 0xd3416482670376 0x313649288b50666)) (q (w 0x41c15382ef1891 0x139417f4c49850a 0x18742c886eb09cb 0x2a9437f87590f1e) (w 0x7d41418245044e 0x6c15482ad03e2 0x210438687690336 0x20dc4e684970082))) (q (q (w 0x11fc203882d0d0e 0x280c23084b308fa 0x92a628c7bf1072 0x20b415f8c511892) (w 0x1efc5d488410e1a 0x8a4605882d17aa 0x19416688fe8453 0x1872114cb8d0452)) (q (w 0x7c455285910eb2 0x20443f581ea8497 0x8a637782288fd7 0x2e362e1861f173d) (w 0x2d8c58484e30de5 0x1c1442e8407033a 0x1b145f98b628de7 0x1d5c37982ad1756)))) (q (q (q (w 0xafc38286f9104a 0x272c420870d0ed2 0x280c23e847f080e 0x273424b80411072) (w 0x1a1c25987bf106e 0x1bce166882d08c2 0x261c4cf83f91155 0xc9c4d643f99236)) (q (w 0x1b3c33286a9124e 0x1b1462683f90cee 0xaa4153819d05de 0x4141668285020e) (w 0x1e3c27243f989be 0x89c12286ff0496 0x7c40fa82830d8a 0x66c00d82a9055a))) (q (q (w 0x10420382bf0de6 0x20dc4e6849707f2 0x280c23e847f0d0e 0x1c3423084b31072) (w 0x20b43df88410ed2 0xa043aa43f9859a 0x139648f89b30bde 0x41441b868707f2)) (q (w 0x118416687bf105a 0x1e941cc837c87f3 0x13e43f687ef0eda 0x1de40c646c5880e) (w 0x15c2379c3990736 0xdf40f587a1073e 0x1b1436089f50de6 0x1de435346c5880e))))))) (q (q (q (q (q (q (w 0x682353c3990de6 0x25621fcc22907f2 0x258a3c7c9871436 0x1e3459e47a59436) (w 0x33ac0b286ab1326 0xc5443f478f8f1e 0x217612f82c88fdf 0x138e27884e315e1)) (q (w 0x2242135c26b1741 0x1dc48f89b3178e 0x261c287888c935b 0x15cc184888e9743) (w 0x19dc3028ba70b16 0x143c4424c0b80ee 0x17642c34c4992ae 0xb344624c4d8c0a))) (q (q (w 0x246c5e3888c98a3 0x31441fc4c5d80ee 0x91445e81f098a3 0xafc37e8aa504d6) (w 0x23ae17888ea954b 0x246a632c8bd0c39 0x31d603b8901099e 0x2f4e1cd83c317a5)) (q (w 0x31de35082f30d8d 0x23fa1fcc8c507f1 0xfe40328919099e 0x5ba1fcc07718a2) (w 0x5ba126c24d049e 0x9340f68249048e 0x7b2124c41f0ed2 0x93615f8787154a)))) (q (q (q (w 0x264c47f89ef1321 0x265c46689ae918b 0xa9a466c9b31122 0x2c2414286a70b26) (w 0x11fc2c9c4610de6 0x13842748a7900d6 0x11f2353c39908c2 0x13943538c5197aa)) (q (w 0x21043868105057e 0x125c02088391406 0x273441686870966 0x118416687bf106e) (w 0x25c431b44e58de2 0x1fac0c6463796c6 0xbfc16985ef13ea 0x1ea43d381970f2a))) (q (q (w 0xa141be82a70552 0x247a169c9cd0006 0x6ec122824b058e 0xaa40f882810506) (w 0x25c431b819b044e 0xafc23b82d316c6 0x21043868769020a 0x10441c8a03157a)) (q (w 0x1efc41b89cd092e 0x20b423086870966 0x13a427084e5059a 0x7b412481c2844f) (w 0x1da4141829d027a 0xb6c16b816e8387 0x107c0e189f50f8a 0x1bf43998a0f0ab6))))) (q (q (q (q (w 0xafc06086f90eae 0xb344088429031a 0x125c02080c10e02 0x70e15f8687139a) (w 0xa0c14e826b18c9 0xafc37c87570dfa 0xb5c2ad816e8493 0x9244fa87c505b6)) (q (w 0x304380818d141e 0x204421481c3057e 0x3a403588cd14f2 0x137c270822708fe) (w 0x210420f8769057e 0x10441c8a03157a 0x1efc41b89cd092e 0x20b423086870966))) (q (q (w 0x20b20e1c4e5059a 0x118441c8a0318a2 0x70c16687bf0966 0xfe4378822907f2) (w 0x2402113cacf0387 0x92603b808d169a 0x9244af830f174d 0x2fd449342d38d52)) (q (w 0xb4e16982d7921a 0x45c08681af100d 0x26744928aaf1102 0x1bc416982db9216) (w 0x70c0d080dd044e 0x70e1fc82290d1e 0xa0c37e879105fd 0x13ac1bc822d050a)))) (q (q (q (w 0x11fc42782a9055a 0x2af416682bf08fa 0x2fc44334227833a 0x2094274847710ae) (w 0x10411382bf00d6 0x20dc4e68497105a 0x21043868a030d0e 0x20e44e584610966)) (q (w 0x1872169c2cd0f7e 0x1b8a0edc1f503b6 0x22400689c70c4a 0x21fc3f781590a26) (w 0x22603b86a9058e 0x1dc44c8ac1124d 0xb1c044892482b3 0x5bc140813502b2))) (q (q (w 0x8b40dd8325054a 0x130c111820d0416 0xfac4638d471572 0x108462180ad0152) (w 0x22f405381850aba 0x4141668a0f03b6 0x2f44386841f0ed2 0x1e6441287b1033a)) (q (w 0x10437c87570dfa 0x20045338229057e 0x1ac06e8abd107e 0x89c07480e3057e) (w 0x273424b882d0082 0x21043868687106e 0x11e41bb8ad71396 0x20e450183f905a6)))))) (q (q (q (q (q (w 0x12cc23082cd0f7e 0x1061fc86f10386 0x682044c30f0565 0x29e416804117aa) (w 0x26ea056cb590565 0x2bdc485413585ae 0x2aba0b7c077011a 0x1dc09a816f190a)) (q (w 0x18c432f883282df 0x242c19a81170d52 0x3212046c077011a 0x133c49241c380ee) (w 0x5bc09a808d0386 0x374114868f00ee 0x1bc405380410342 0x11041e8404187f2))) (q (q (w 0x286c2b3887312c6 0xe742c9408d994a 0x2ed445540a792c6 0x6860b2816f9236) (w 0x187c165804f03a9 0x1b9437386650c4e 0xbbc56f870e809f 0x127a0e1c6051442)) (q (w 0x159c313862f0612 0x261c4468ba11546 0x143c44841db80ee 0xe74584420d9316) (w 0xb7c514422786da 0x313411b81e91546 0x8a603b86a9174e 0x185431385951815)))) (q (q (q (w 0x11042c5863f0ada 0x7c41e58267032a 0x283c01f803903e6 0x19dc35482bf092a) (w 0x2ed4489422d8c0a 0x2e344d042d3914a 0x12746708397044e 0x118411482d3045a)) (q (w 0x8b61b5851b057e 0xfac24e810900d5 0x38c230836d044e 0x5fa16bc52b0a4e) (w 0x13e0898345009e 0x159c43984410121 0xb5c23c84df194a 0x32644b1804f116a))) (q (q (w 0xbfe4d7851b08c2 0xc9648c8bb51151 0x1dda169c2d31932 0x42424e83f98076) (w 0x14ac29383eb00d6 0xddc169842188c2 0x67428d82bf06e2 0x272c501887885a7)) (q (w 0x2f4423082d30853 0x22b2169c9cb033a 0x2eec48e44959776 0x1bf449f8495176a) (w 0x118421483771ac2 0x20dc533851b0966 0x20e44e5819d17a2 0xb4c29182cd0f7e))))) (q (q (q (q (w 0x20e415f84b30d0e 0x20dc4e688410ed2 0x38c07482cd0f7e 0xfc01c81f085a7) (w 0x6c21fcc3f9093a 0xc64355844d001a 0x28843878ceb0ace 0x256462488850c0a)) (q (w 0x27a18cc0771932 0x5041848d4d0682 0x1dc089815b0da6 0xf7402b8c22813f) (w 0x27c2818d4d0896 0xfe4507849d072e 0x160c0ca86610cd2 0x19dc30285d9189a))) (q (q (w 0x222c45489570226 0xafc18c8919130e 0xdac230840106da 0xfac60285f2813f) (w 0x56e0e18c168283 0x264464c80a70119 0xdac15f815b135e 0x70c0d0899e811b)) (q (w 0x249402788b4814f 0x148c05389bb0387 0x137c1b58407011a 0x118423e847f0996) (w 0x2c040ac408d8a36 0x562184c327014f 0x1e3c5d08c490452 0x149c16b81eb0802)))) (q (q (q (w 0x146c15f83090a56 0xdac07389ad01d2 0x249417f89908453 0xafc11489bb0613) (w 0xc240b281da8453 0x1184114847909be 0x39c0ac851b057e 0x137c116847882cb)) (q (w 0x146c23081a102de 0x594291851d0386 0x39c07480e302b2 0x299c4e6851b011a) (w 0x1134026817e811b 0x159c199811308b6 0x56c4928991116a 0x11f423f84df06d6))) (q (q (w 0x21dc18a8a2082b7 0x44c4bf41659156 0x59460b8a210fde 0x30345f0888e82cb) (w 0x6542c5856d0ae6 0x89c035849d07f2 0x19dc30283eb03d6 0x11840b28ba1041a)) (q (w 0x38c07480e7057e 0x137c23c809f06d6 0x37414a846102ca 0x27e07180e901ce) (w 0x27c4928ac1112d 0x1494294815b01ce 0x118404685210a5a 0x1dc53389cd0a36)))))))) (q (q (q (q (q (q (q (w 0x2fcc37e8822811b 0xaa46028379050a 0x27e0ce847d08fe 0x264402785231169) (w 0x564169892505fe 0xfe404f80e70a36 0x2b3404689cd033a 0x10441b8769107e)) (q (w 0x20e450189cb0d0e 0xb343df88410e1a 0x56e23084b3057e 0x56c29285290281) (w 0x2f441fc809f00d6 0x1184343808d033a 0x1da402082bf0966 0x272c50188410e1a))) (q (q (w 0x2b3441b89cd1072 0x23616687bf107e 0x23d204fc3251325 0xcd4580402d805a) (w 0x56e3c385968283 0x2d6c0b2c6650ea9 0x10f448f416f8226 0x68603b89b3135e)) (q (w 0x26ec4928bc7112d 0x31744cf41c380ee 0x83602d83ca83b7 0x8a60cb82f50559) (w 0xde420682850e09 0x11f423f884f0552 0x283c24e422d833a 0xa1421282d38a56)))) (q (q (q (w 0x11fc154822d06f2 0x8b60ce82bf08c2 0x1b8a17ac2830499 0x1bac4d642ff8c3e) (w 0x2c2416983ea8613 0xa145b187050612 0xafc25984610d0e 0x14bc3a0859a85a7)) (q (w 0x1a543f98107037e 0x2bc43ba8a270e0a 0x77c1e5431987d6 0x1ea41ff837d0b36) (w 0x20fc566883714ce 0x79c0ef8252864b 0x15c40df859a83bf 0x77c1e5837d0f42))) (q (q (w 0xc943cd8773041e 0x10b421585290a56 0x27d424e83190846 0x65c17886c10d8a) (w 0xb4c2f782a9054e 0x20fc5668a670d0e 0x11f427884eb1662 0x2734501847f0996)) (q (w 0x21043868839106e 0x12cc15f82cd0f7e 0x9a422341df88c2 0x1f340de83cb03e6) (w 0x1dd4513839d00b6 0x1d5448c41bd83d6 0x9ac0ac854103cf 0xf2c0f9837d0f46))))) (q (q (q (q (w 0x12740828039007e 0x109421185290a56 0xa041418309037a 0xb341fc8197057e) (w 0x1e9c0c6420f8d0e 0xfc1e5859b06fa 0x1274211842b0072 0x1b0436281bd13ea)) (q (w 0x83c2f782a705e2 0x1a1c0ef83f9032e 0x2cc441f8acd14ce 0x11f427884eb09be) (w 0x2734501847f0996 0x1da43868839106e 0xafc16687bf1082 0x84a0c6c4610966))) (q (q (w 0xbdc12283090496 0x7c40fa86530506 0x66c00d82a9055a 0x132c278818d0002) (w 0xafc343847d08fe 0x299c420870d0ed2 0x280c2598b31106e 0x118416687bf1072)) (q (w 0x283c5d5849c831b 0x17ac204842116c6 0xa6c32784770d8e 0xa741fc86f90eae) (w 0xafc07180e908c2 0x138c50783fc837b 0x11841fc86fd0842 0x13c415f80e301d2)))) (q (q (q (w 0x6f423c830903bf 0x21043b48687053a 0x2cc441b89cd109a 0x1efc41c8a030966) (w 0x6f60c68461059a 0x89c05b84cd13e9 0xafc16b8a0f093a 0x17bc07180e9139a)) (q (w 0x187c6b6420f88c2 0xcd437242138ae6 0x92e64c8912848b 0x1a740ac82451232) (w 0x146c15182538d8e 0x93c0b180b08537 0xe8c0f68063093a 0x29cc1268aa50c3a))) (q (q (w 0xa6c15282f105ee 0x1c0416686870a5e 0x1be43ab86f50e22 0x102420586f1057e) (w 0xdf41f283e70806 0x1ec43fc86eb041e 0x1da415f806b0f52 0x2134420871f0e1a)) (q (w 0x280c2598b31139a 0x17bc07180e91072 0xb343df8837037a 0x63423b868708c2) (w 0x196419386e480c7 0x15b42fd81590b16 0x149c26689f50d8e 0x83e28d84610d0e)))))) (q (q (q (q (q (w 0x7ac3ba82d7198d 0x109465e424d81d2 0x37415f824d049f 0x93623089cd0bde) (w 0x9341b6840904a5 0x213428d81db041e 0xdac41c8a031662 0xfe415186eb032a)) (q (w 0x12cc4208769139a 0x20dc0de847700c6 0x63434384610f7e 0x1bc402082cd011a) (w 0x42c24e4063811a 0x1cb4212852b041f 0x1184035800707d6 0x1e07180e9057e))) (q (q (w 0x9361ce805b0791 0x9a4123818b02d1 0x27d43508a27027a 0xe8401e81f30d2a) (w 0x42424e803b0086 0xfac3a48737139a 0x14ba01ec5ef057e 0x1dd43f9803d0dd6)) (q (w 0x1da415f84b309c6 0x20dc2f78841083e 0x13ac34384610f7e 0x246201ec4f1098a) (w 0x93c01e413d848a 0x13c40ef8197000e 0x17bc0318479098a 0x63406e80e3037a)))) (q (q (q (w 0x21043b480410d0e 0x2345988837139a 0x1efc41c8a030966 0xbd201ec461059a) (w 0x15bc46389f50bfe 0xfa4266849d02f2 0x77c0038a0f15ae 0x8b407480e30842)) (q (w 0x6743838bd107f2 0x12cc2308687007a 0x1c343b48041057e 0x20e44e58a031082) (w 0xb343df8837139a 0xf0c4494007811a 0x31c01ec49d19c2 0x23ca031c37d0e0a))) (q (q (w 0xc8c5498b0b1242 0x23fc5f48950811b 0x201a0c6c39716ba 0x2a3408b810d1162) (w 0x249445888f2832f 0x99c63a818d032e 0x1d7430e858f03ea 0x14b410782bf0ef2)) (q (w 0x137c4e68687011a 0x6ec15f87750e56 0x8c00d855703e2 0x1e8403180170006) (w 0x1db41f587510eba 0xa0415f86870ef2 0x132c4208769139a 0x11f423f840706d6))))) (q (q (q (q (w 0x12cc3df88391406 0x1d6c30e406388c2 0x283c39680230036 0x12742ca80c70216) (w 0x18c212842b0a56 0x273432982bf0d0e 0x11fc420876914ce 0x11843df88391406)) (q (w 0x1d4443740638966 0x1094211820c8217 0x42c3d3877906fa 0x18c002800107f2) (w 0x11f423f84cb080e 0x20fc3b48a03159a 0x1a1c3df88411072 0x273415f84b308c2))) (q (q (w 0x246460188fe80c7 0x155c020418d9322 0x6f608b8830832f 0x311c33b830f13fe) (w 0x24644c3898911fe 0x31c67081971322 0xfac0f58705017e 0x12cc23084c5080e)) (q (w 0xa040038041057e 0x45c5a440bf80ca 0xc3c0d680ef1062 0x23fc0c68bf5188e) (w 0x31e4c88919130e 0xfac16c840b02a1 0x63638287010512 0x8ac3bc879305f9)))) (q (q (q (w 0x3240a881530816 0xc9c053818d050e 0x148428e855908ca 0x1f6c39e80c70a46) (w 0x12cc23080bf08fa 0x1c020851b057e 0x54a05fc0650502 0x54a0c6c2d905a2)) (q (w 0x6344cc80c90326 0x15642328327014e 0x31c29185210aae 0x2fc23f87db0e7a) (w 0x146c15f84b308c2 0x19414080070082 0x26404e804c817f 0x45c454833302fe))) (q (q (w 0x3bc4c988310a5a 0x246447f8bf513de 0x146c26f81971322 0x26603280070082) (w 0x1de409f808102a1 0x29c0c682890e6a 0x14742ac8465064e 0x31c39e85230a42)) (q (w 0xc04c847d0fb6 0x12cc23080bf002e 0x1c020851b057e 0x2642040c0650502) (w 0x147c294852b013e 0x1c06340998a36 0x8ac17e409d80ca 0x1e4409f815102a6))))))) (q (q (q (q (q (q (w 0x63414487210e6a 0x156439e8327014e 0x65c232847d0fb6 0x27429185210a3a) (w 0x19404c8081000a 0x146c259846100c6 0x273414080070082 0x2bf408988ae80c7)) (q (w 0x26cc18b86cb0a5a 0x146c6108a210c0a 0x11f426f80770cf6 0x12cc23088391406) (w 0x26ca040c9af123e 0x1efc04e85211842 0x265c4d7891f0102 0x1c020851b120a))) (q (q (w 0x65c04e408180ee 0x1f4441b847d0f7e 0x1184140808100c6 0x41c06540638966) (w 0x1e9c3a84081826e 0xfc1e5894106fa 0x1094211849d0072 0xfc24e40998002)) (q (w 0x1d441ce805b1282 0x404c877903d6 0x24340a088f2813f 0x2fe3328a35014f) (w 0x2fc485828b1249 0x6c0f881bb011a 0x20438280170046 0x6e28d82bf0a5e)))) (q (q (q (w 0xccc0898a810589 0x8e47989e1113a 0xc3c1a88bbf06ad 0x246a040c0770cf6) (w 0x14b4011808116fe 0x109c3ba87f30036 0x2b34203809f07d6 0xafc41b89cd0bde)) (q (w 0x132c23e84df0d0e 0x12cc41c8a0308fe 0x1efc41f88410ed2 0x44c4e1402388c2) (w 0x249445a80818666 0x14b4011890b011b 0xfac21387f30036 0x101c04f84df0eea))) (q (q (w 0x280c23f84cb08fa 0x17bc41f8acd1072 0x1da441b89cd00c6 0x10400387bf1082) (w 0x1a1c23084b3057e 0x263436484648037 0x137c00d85290a56 0x20dc50189cd08fa)) (q (w 0x118434387bf1072 0x6e00380410966 0x27448c828b11fd 0x6e003801b00ca) (w 0x20e4501855708f9 0x8e25984610f7e 0xd42031c2491219 0xc9c031809d861e))))) (q (q (q (q (w 0x148c29084650046 0x1c020868f0036 0x8e08b88068037 0x149c295809f1a9d) (w 0x1d443ae803c80c7 0x27c0f5803d8182 0x14ac0108063139e 0x2f4c24e40638a4e)) (q (w 0x8415f8461141e 0x4a2063cb63017f 0x22dc08988810652 0xaf405340c9924e) (w 0x37428d82db0197 0x1de401e80be827f 0x1184010836d013e 0x8415f81eb057e))) (q (q (w 0x22040ca83f8807b 0x17bc4cb80c51332 0x273406e82bf0422 0x5063308582813f) (w 0x22740a8c1130259 0xaf406e817f91e6 0x63609f852d01ba 0x63449281511169)) (q (w 0x10406e813f0a5a 0x227200dc01b000e 0x146c48688f3176a 0x27209fc5210a46) (w 0x1484291813f064e 0x276291852108ca 0x240a09fc5c30b05 0x546480890d0426)))) (q (q (q (w 0x5e6010822702f1 0x63603b8b5106a1 0x4fa0c9c6110361 0x1dc4e3413f8ae6) (w 0x77e03b8220832f 0xcb20f5c0771075 0x1dc40941f180ee 0x84603b8aec841b)) (q (w 0x2b52110c0770e11 0x1dc571422780ee 0x8b603b8af28457 0x2b22124c0770605) (w 0x1dc5bb424f80ee 0x9a603b8b8284a7 0x291a143c077099d 0x1dc4f1428980ee))) (q (q (w 0xa8e03b8a988537 0x2fea154c07717d5 0x1dc18342d180ee 0xb6603b8bdc85a7) (w 0x24ea16dc0771669 0x1dc00642f180ee 0xbd603b8aaa801b 0x9e217bc0771675)) (q (w 0x1dc008427980ee 0x4e03b80128023 0x2f9217ec077126d 0x1dc612430380ee) (w 0xc2603b8b50860f 0x30d218bc0770c61 0x1dc5dc431980ee 0xc9603b8c368647)))))) (q (q (q (q (q (w 0x1672194c07716f5 0x1dc21e432d80ee 0xf7603b8ac08797 0x3232200c0771079) (w 0x1dc5e3440780ee 0x108603b8b5e881b 0x2a6a214c0771271 0x1dc556442b80ee)) (q (w 0x125603b8b04887b 0x3542265c0771a75 0x1dc6b144cf80ee 0x139603b8d5689c3) (w 0x2bba042c0770109 0x1dc34844e980ee 0x1de03b8aba8a07 0x6a28fcc9911f1))) (q (q (w 0x26ea294c1d90d6a 0x1c378890b0646 0x76402085210a52 0x6f608681bc8a53) (w 0x19fc6238af515d2 0x24644c388ff0516 0x31dc3b5455980ca 0x20944fa80eb0c02)) (q (w 0x1d3c11285710e52 0x7cc3a587510ea6 0x16c24e803f1282 0x27341fc8005073a) (w 0x15c408589f480b7 0x16c1be87a10f4e 0x27341fc80050042 0x17c4266803c80b7)))) (q (q (q (w 0x1a1c230809900b6 0x6c00380410966 0x2134420876903b2 0x2b3441b89cd1072) (w 0x16e23b87bf107e 0x12744fa83c30ebd 0x118405f80c1018a 0x76400384b30d0e)) (q (w 0x20dc4e688410ed2 0x27d205fc0210f7e 0xdf406287a10ae2 0xf426680bf19f2) (w 0x104259868708c2 0x76400d82bf000e 0x20e450188410ed2 0x20fc5668837139a))) (q (q (w 0xf602d80210f7e 0x2fe15f80c1141d 0x27e482809f123d 0x16c01e80bf07f9) (w 0x8404f89cd0082 0x1efc41b88410ed2 0x1a1c25981d9000e 0xe44a0403d88c2)) (q (w 0x42e24e803f00b7 0xdf61fc8d1307e6 0xdf405f83a30939 0x1fcc3fa874d0f5e) (w 0xf9c1b686eb0a5e 0x1a1c230803d07ca 0x6c00380410966 0x2734420876903b2))))) (q (q (q (q (w 0xf601087bf106e 0x52e0a5814f02d1 0x23fa0a7c22d0565 0x90c0a7837d8a3e) (w 0x1ca40758c770dfe 0x7cc3a58751044a 0x127401d80431282 0x141fc8109032a)) (q (w 0x2c201dc0dd0ab2 0x1bf463b88bd04d6 0x58c0b38d5f120e 0x244a021c2bf0182) (w 0x56409e824517d2 0x76c1b089f50d3a 0xe8c07080c50f56 0x10c24e839702f2))) (q (q (w 0xdb4204840b0076 0x14ac29380630806 0x8404f803d0a5a 0x1a1c230836b08ee) (w 0x10428d82bf0966 0x210438f87690036 0x20dc4e68839109a 0x15643df883f159a)) (q (w 0x76400380dd0a52 0x1d3c212810a8043 0x27c39187270eda 0xafc002800101d6) (w 0x343c66a403b939a 0x3142128d7b0de6 0xafc05f8d0d093a 0x1094107403d939a)))) (q (q (q (w 0x1d5c3ae87750e06 0xc00c801f0c3a 0xec4e682bf007a 0x19fc08982208007) (w 0x24144cb891f115e 0xe06e85590006 0x27d201ecca510c5 0xafc68680c50d72)) (q (w 0x6400f861c8087 0x138c3ac86950086 0xc296852b135a 0x13d426284f10076) (w 0x1da4501802108f2 0x1efc4208839106e 0x1a1c230801b0ab2 0x10415f80070966))) (q (q (w 0xe29480dd03b2 0x6341aa82590459 0x19fc55840198dce 0x17bc4cb86c70502) (w 0x20dc2f585f1120a 0x224200fc839109a 0xa0433f84f50da2 0x264c0de8be28043)) (q (w 0x24641458c470dd6 0x1c032898711fe 0x2f0201dc52903b2 0x7b437381950c66) (w 0xd5433f82670192 0x10428d800718ea 0x7643df88410ed2 0x7040634043864e))))))))) (q (q (q (q (q (q (q (q (w 0xafc00386870086 0x21043b480dd03b2 0x3940708837139a 0x280c27a847906d6) (w 0x12cc23087bf1072 0x70402d849c8087 0x16e3a686f90742 0x10429783e70085)) (q (w 0x384072805b0fe6 0x21043b48837139a 0x76400382bf0f7e 0x10e23086870966) (w 0x26402dc0bf0939 0xa04cc3e5084a 0x11e404c85290086 0x39441c8a0309ea))) (q (q (w 0x20dc4e6883f159a 0xec3df88410ed2 0x12cc0ec8041000e 0x2432021c4610d0e) (w 0x10c479889d009e 0x764020851b000e 0x13e5ed89188087 0xa2c19a8ba508b9)) (q (w 0x2a4a04cc04f0496 0x264096896518ce 0x18c1b6837d0133 0xafc00386870086) (w 0x3740ec80410a36 0x1da429480030b1e 0x2b3441b89cd1082 0x280c27a8479107e)))) (q (q (q (w 0x118401d87bf1072 0x2eba021c6eb0966 0x18e4938899061a 0x18c00cc3090031) (w 0x13da031c1db0cfe 0xcd412283550cca 0x1bac03188f3121a 0x10428d80070086)) (q (w 0xc2c780dd03b2 0x265c010801e8007 0x20dc00189050bde 0x1a1c230803b0f7e) (w 0x6c06e81d9000e 0x210c3df400383b2 0x23fc0278992803f 0x10428d80070043))) (q (q (w 0x21fa01dc6f103b2 0x3dc07d80ef1666 0x21f2021c06306e6 0x10c479890d081a) (w 0x280c23e8bed09be 0xec42187bf1072 0x146c00384b308c2 0xe00181d90082)) (q (w 0x6a01dc00d1069 0x2c8a001c1d90006 0x19fc36840438226 0x6c3758002809f) (w 0x91c1f9400383b2 0x24fc084814b093a 0x289c3d686fd0126 0x6e3438af119aa))))) (q (q (q (q (w 0xd42031cc9915c9 0xbcc00d8527064e 0x6e15f82ef05f6 0x290c34e8bbd0131) (w 0x12742bc83970d8e 0x1bf449f810907f2 0xafc3438af119aa 0x1c1c42688410ed2)) (q (w 0x2b5c41b8a67139a 0x20e4501847900c6 0x12cc23088430f7e 0x146c00185750042) (w 0x24e0ec80070082 0x163c1fc85e900b5 0x133436380990af2 0x1a1c00d80930a4e))) (q (q (w 0x39407080dd057e 0x2134420841f0ed2 0x20dc53389cd0e0e 0x280c23c806315ae) (w 0x118442187bf1072 0x1bc437580210966 0x10428d80030aea 0x7ca00dc1d9000e)) (q (w 0xfc01c832718aa 0x1094295849d017e 0x20dc3b489cd0036 0x8442187bf1082) (w 0x118407286f10dd6 0x146c00384b30d0e 0x2bd200dc1d90082 0xcd44de86590cca)))) (q (q (q (w 0x26430f86e70dc2 0x280c56b847900c6 0x56442187bf1072 0x6c37886eb0042) (w 0x1c259846101ba 0x15d40ec80410a36 0x7c010401b8006 0x1bc450186eb1072)) (q (w 0x12cc230801b08fa 0x764020851b000e 0x7e58188fe8037 0x268c0c5809502d1) (w 0xf40a782430c4e 0x8465b80908043 0x35ec66a87190e92 0x30c24e842508c6))) (q (q (w 0x1a1c23080050182 0x131428d82bf0966 0x210420f84f10082 0x2b3441b89cd1406) (w 0x1bac0ac80dd107e 0x16040ca857b0ade 0x20e44e584770d86 0x13d400f88430f7e)) (q (w 0x15d400d84df09d6 0x860ec80070006 0x127401c80af0a81 0x10b429580830312) (w 0x1c5c3a384250846 0x1c9c392824d0eda 0x840758d0d0e46 0x5645cb85810332)))))) (q (q (q (q (q (w 0x118423b86eb0d86 0x131415f84b30d0e 0x210438f84f10082 0x20dc4e688391396) (w 0x210c3df883f159a 0x137c27584f5003e 0x1c00185750036 0x1cfc442402183b2)) (q (w 0x146c00f80631932 0x8423f83710082 0x1efc41c8a0308c2 0x13ac27a801f1086) (w 0x1c2ba801b09be 0x6e00184b303b2 0x6c4828ba90f15 0x764020851b000e))) (q (q (w 0x2c04232401b8d6a 0x28ec47f401f864e 0x104032809d1322 0xc2ba81d9000e) (w 0x7c09a40218036 0x7e28d85230a42 0x7d201cc0cb0385 0x253411784450bea)) (q (w 0x164404b8199118e 0x1b6c3528bd7037e 0x1f2c2b781890cae 0x35ec38a87190e92) (w 0x149457883eb0eda 0x109400f80390a5a 0x38406280c1093a 0x2734533847d01ba)))) (q (q (q (w 0x1da438f8a031396 0x1efc4208839106e 0x1a1c23080050042 0x146c15f80070966) (w 0xde400d81d90082 0x16001837706e2 0x29c1fc81950111 0x14846b084650dfa)) (q (w 0x7e28d82bf0a46 0xe623282bd1319 0x2b449288d3134d 0x29c485403d857a) (w 0x65409a803d007f 0x2bc437e83f9127e 0xafc01c852b0a4e 0x7e343801f0a36))) (q (q (w 0x24943b881130bf1 0x1b5c296817f057a 0xde41bb8005003e 0x76400380410926) (w 0x21043b4801b0006 0x37441b8a67139a 0x1efc41c8a0308fa 0x11e423084b30042)) (q (w 0x843df88391406 0x29a002c4b308c2 0x148427684650f2e 0x8626f851b0a46) (w 0x43438e8c67100d 0x2484538879d022e 0x384072801e8073 0xe4279847f01ba))))) (q (q (q (q (w 0x2734533803f0f2e 0x20e441b87691406 0x231442187bf1082 0x137c28d84b308c2) (w 0x15d400d80050042 0x76402080070006 0x863ce808c803f 0x7bc01cc2d106a1)) (q (w 0x23cc44e81130666 0x7c29680211216 0x15d40ec8041000e 0x1426f801b0006) (w 0x34009880c800b 0x860098806803f 0x3400980111051 0xc2ba8a3a807b))) (q (q (w 0x26bc0ec8007120a 0x2bea001c01b000a 0x101c43d400584fa 0x1e44d88d501ce) (w 0x6e13e832706a9 0xc8c28d8003000e 0x1efc00d80ce800f 0x11f450188390006)) (q (w 0x1e2598461000e 0x249a00dc0e702b1 0x23c445b827d15f6 0x2c42003c003000e) (w 0x1efc41c80191406 0xc2598461019e 0xfe18581968033 0xd42020c35506ae)))) (q (q (q (w 0x9b413a822d032e 0x16e00c80418082 0x2cc443d840d11ad 0x23543df88391406) (w 0x12cc23080cf11de 0xc440cb40638006 0x9f4041c35506ae 0xd52046c88b0113)) (q (w 0x9f448c8093866a 0x25e4f48ce0812b 0x133c47980e710fd 0xd5419c833504fa) (w 0xa5c240409984fa 0x192c14f86b70afe 0xbbc4798ae7013b 0x32641aa8357066a))) (q (q (w 0x20e442987bf04fa 0x280c52e870d103e 0x26423e87db0fae 0x12cc3438461012a) (w 0x25629185750a36 0xd4435882750635 0xcd4122814906aa 0x18c04a89250386)) (q (w 0x16e003851b00b6 0x272031c287124d 0x1efc1ab89d305de 0x20e4429827d1932) (w 0x280c52e870d103e 0x6c23e87db0fae 0x26ec4c98063121a 0x1a1c230805b11e2))))))) (q (q (q (q (q (q (w 0x15d428d80030966 0x3492003c0070a46 0x8b200dc0790bc6 0x4401d405b838a) (w 0x9d40cb40958026 0x6204cc35106ae 0x326446e40198a36 0x226c29182d711c6)) (q (w 0x21ec15f851b080e 0x6404ec8d501ce 0x280c4e6847d08f2 0x23c43df8839106e) (w 0x12cc3438461019e 0x19c0eb40198006 0x176c1048201137e 0x161a04fc1a70c12))) (q (q (w 0x29e2ed81a70c12 0x2b60d48cf70459 0xce40cb809f1235 0x27e13e8355066a) (w 0x190c1b580570431 0x69c30480a70412 0xb7c49383dd0636 0xd5c1aa8965015a)) (q (w 0x176c13e89931932 0x27c4dd899f0de2 0x146c25984610032 0x44c5004007800e) (w 0xe4403782088033 0x2b61828428813f 0x2be1878325145d 0x2c600680130f91)))) (q (q (q (w 0xc140cb842906a9 0x27205fc0990626 0x11f423c80dd057a 0x20e441b8a03139a) (w 0x1a1c23080cf0f7e 0x1c05f80030966 0x3061968926813b 0xd5c1a8832b0851)) (q (w 0xb442148ac28187 0x31e06180c5860a 0x274064c8f1124e 0x328a003c0070006) (w 0x15bc2be409d868e 0x3400880208197 0x38603c89428043 0x2c3a072c56f0afd))) (q (q (w 0x155c00340eb8882 0x52e05f890a8217 0x20c20a7c1171479 0x238a07ac0ed01ea) (w 0x13d444580030112 0x26420b1c00709d6 0x58c08588e3017e 0x22443f410b8006)) (q (w 0x103443d416391ae 0x5a605f892482cf 0x146c00384df0ac9 0x6a4575410b8216) (w 0xcf40ef41798cfe 0x13d40ac417f8682 0x2592003c10b000e 0xc5406141899142))))) (q (q (q (q (w 0x2b60568afa8333 0x1c4dd80030191 0x41446540078216 0x20b40828be28193) (w 0xc06788d511ae 0x9f4281834e8217 0x1040a541bd866a 0x225a0a5c6f10216)) (q (w 0x5a20dec87f037a 0x6f637881bd07ba 0x6f20e0c4390dc1 0x20b446580cf01ce) (w 0x2c3423e41c38006 0x33c3df88391406 0x76e00184b308c2 0x1bc40b4cc5902d1))) (q (q (w 0x2bfc21d854e83db 0xa6c03b41f39602 0x4140f681da80ef 0xf2c47741c38386) (w 0xc0de81db91ae 0x52c0e184eb09da 0x104479414b800e 0x1c08581bd98b2)) (q (w 0x11642f186408217 0x8e01189248387 0x2642046cb310119 0x2464501808d0796) (w 0x118408289c50fbe 0xc47184b30d0e 0x222c07a812c811b 0x125c1cd895681eb)))) (q (q (q (w 0x2cc43e889cd0bc6 0x238c259868708c2 0xc4c1a741ed8006 0x82407a81ed1322) (w 0x20c44c4806f034a 0xb2413a82930396 0xcd403b814f0eaa 0x2464046800311c6)) (q (w 0x236085814b000e 0xc0b18c5902cd 0x52e08580e701eb 0xd520a7c29309b5) (w 0x58e03b833504ea 0x24740cb823f137d 0x244c13e839b06aa 0x33c0bd81630132))) (q (q (w 0x20e408284970f7e 0x1f4450188cb139a 0x118407a8b3109ea 0x1c00184b30d0e) (w 0x2360a5808d0216 0x234001816903b5 0x2c600880b0811b 0x7a07ac8a112c5)) (q (w 0xcac0ef401f8022 0x234031890c8217 0x52e598815880c7 0x280c0a580c51375) (w 0x27143ef89270186 0x23c4259868708c2 0x173c49941638006 0x26a40b3c4db0cd2)))))) (q (q (q (q (q (w 0xc47883970736 0x1f7c501814a82d3 0x11844938169092e 0x4140c484b30d0e) (w 0x23c4003806302c6 0xb420a5c08d0006 0x249c0b4c0c303de 0x58c082814b1376)) (q (w 0xc478800700c6 0x19a44994007811a 0x235a031c5d509b6 0x23600188d5050e) (w 0x9f42f1826f0385 0x2b605680c28297 0x8220b1c6eb000d 0x6a449a85dd0852))) (q (q (w 0xd5c13a81f082f7 0x10a4154418986a2 0x6260c48313060a 0x2492085c3310215) (w 0x286418781db850e 0x6e2046c08d02c6 0x7b60ff82070bb6 0x242c107c32d11e5)) (q (w 0x236003808d0dd6 0x267210cc32d1169 0x2b44d34221982e 0x2b40e5833e815b) (w 0x8961968990815b 0x862056c39b0159 0x1c296800502c6 0x58c0c48924800b)))) (q (q (q (w 0x1c2968005113e 0x9741998038800b 0x58c47788d70226 0x146c29680051136) (w 0x125a002c0070006 0x302201cc0ad16ce 0xe407a8885062a 0x2c5c089812900ae)) (q (w 0x186c18e8a848073 0xffc2c086030416 0x209441586a30cae 0xe641cd806b084e) (w 0x39c0038461073a 0x23441682990542 0x2adc42d87df1396 0x2b62598687138a))) (q (q (w 0x132405580a902d5 0x1fc438984f900c2 0x38c15f806b0df2 0x5c2030c0e901ce) (w 0x1fc439887490316 0x62a035c4f90fda 0x111c0b587cf0e92 0xdc03583e90992)) (q (w 0xf241e2806100b2 0x38c15f8003015a 0x1f9c20f808d01ce 0x1a1c4e287e30f72) (w 0x33ac4d340378966 0xe6c32b89fd0d3a 0xf1405b8221072e 0x118401b8405180a))))) (q (q (q (q (w 0xa8415f84df02c6 0x272c046882d0532 0x27143f187b90fbe 0xde25980050d0e) (w 0xdc442819912c5 0xe410c8b17020a 0x1406e808d01ce 0x58c23086870966)) (q (w 0xf7444b40378aaa 0x3d202cc1690073 0xdc02c406182d2 0xde0b1808d01ce) (w 0xe6c0b48167134d 0x4140308105072e 0x1f444e68a6300b3 0x118401b847f13e6))) (q (q (w 0xde0b180050966 0x1c01b86ef0449 0x173c2d4403782c6 0x27cc1cb839b123a) (w 0xb4412d80e704c6 0xd5c1aa891310fe 0x23413e8a1b152a 0xdc49284df000a)) (q (w 0x1bbc48c406182c6 0x1c01b806100d7 0x181433b8140806f 0xe2030cceb0bb6) (w 0xcac18d40a9865a 0x31413e80a706aa 0x88406180a90292 0x1e92055c36b06e2)))) (q (q (q (w 0x23414a80ab065a 0x2ae01b84df02c6 0x2212031c94900c5 0x77a056c9631972) (w 0xd3c24f832b0476 0x2a4410481c505a2 0xdc44ab80790bc6 0x264413e80611826)) (q (w 0x58c00386d70dde 0x2ac01b836b09be 0xefc0308ae68157 0x249401b836b09be) (w 0x6a030c1630156 0x184489803706d6 0x32e449240378156 0x1c01b806a80c3))) (q (q (w 0x16424b40378156 0x11843e889cd14c6 0x58c00284b30d0e 0x11f407380a880b3) (w 0x23401b816300b2 0x139202cc4610966 0xe6c1cb891d0b9e 0x70c4e68913092e)) (q (w 0xb4423e82630fa2 0xd540738313060a 0x246413e887f06ae 0x16449286ef00c2) (w 0x1a1c2308163006e 0x1404680070966 0x160038003170a 0x23a43758cf3135d)))))))) (q (q (q (q (q (w 0x144828003000a 0xc02088e8800f 0x1400389b3120a 0x94c1368248800f) (w 0xcb44d740378186 0xbe43ea40418dd6 0x68402ccb3109ea 0x17c42f580891122)) (q (w 0x118448f80411366 0x12cc00188e9000e 0xe0c1ed4003800a 0x24bc16c400588a2) (w 0x10637d8206800f 0x23da030c6230b49 0x25c56b406b8a7e 0x10541c8408d88c2))) (q (q (w 0x2a60338808812f 0x2ae0378067100d 0x2de2c48d390b09 0x16242c280311a71) (w 0x38e06e8132818b 0x342c00182871245 0x38422c81ea81d3 0xe042c340e18036)) (q (w 0x14f447b40f58c0e 0x342c48441298a66 0x3a600180e90283 0x58e27e850b0129) (w 0x163421c84290081 0x72c26d81670522 0xf8c21783bc82d3 0x2d941b2416b87be)))) (q (q (q (w 0x62e2308c7e82e3 0x66613e8afb1245 0xe5c1cd81671349 0x322c4e68105092e) (w 0x39c59884f50fa2 0x248c23083dd112a 0x26e40cc88b30a5a 0x248a0b3c00302da)) (q (w 0xc0b3819998b2 0x1bb40cc89b882cf 0x2584070898e8333 0xc0b381990343) (w 0x59e00189b701d2 0x6820ccc4530c85 0xc0b384af0962 0x686304864282cf))) (q (q (w 0x353a0b3cd0b02cd 0xf12105c3a1073e 0x31c49142198882 0x77a0b3c00302ce) (w 0xb2c334829100c2 0x39c44c406182fe 0x8860f8835082ff 0x8960ce8a4f08f9)) (q (w 0x2652123c4430121 0xc0a125c5cb0bae 0x65c5e2424d8c66 0xc4c35482d104b3) (w 0x9ae50888f884bb 0xa5e1618add08b9 0x2f7a14cc2291105 0x18842d4429f8d1a))))) (q (q (q (w 0xb5e30681968543 0x1b341a7860d03e1 0x34dc16b8a0a85b3 0xbee310864085e7) (w 0x253c1c88313082d 0x170c2c185850066 0xc462b986770c0a 0xc192c32d1245)) (q (w 0x3cc0ef432b93d6 0xd441ab82570f82 0x64c2c4433d861e 0x27ac19241938b06) (w 0x64e33b8192867f 0x187c69b82d70c75 0xcf451d42d78652 0x292a1a0ccf3067b))) (q (q (w 0x6bc2c4434780d2 0x105c1c843618712 0x112c321436d835e 0x1aac18c8381092a) (w 0x21aa1b9c5850b06 0x261a1bcc8dd0622 0x18141bec8e30b7a 0x16b4320863b08b2)) (w 0x33e16680ce8713 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,8301958181607116439685),(3,77078171409751418980040824),(5,959376683940782227),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,140202632208543),(13,123708548612265),(15,119860593524918),(16,1135026966690889852),(17,1134990129024237692),(18,62871669684270893469147278),(21,990909025943101573),(22,98967322140813),(27,12282306717),(28,138550747037724),(29,65894058146388948185825332),(30,1035947774888738918),(31,140200551882933),(32,574468863360725217921069293734),(33,12282380447),(38,927845989125062799),(39,125906229543069),(44,309521886043736398337828888605),(45,851280947035054247),(48,70126220757663846895968406),(49,8523301086195570884740),(50,15099961385),(53,74961702855362755492569208),(59,1148518521837527190),(62,3166850113202627131669033295454382120826470417),(64,12282405023),(65,17114202269),(66,837764648178663557),(68,17114144925),(69,104465886920727),(70,255046176864330880180107681814),(71,38365811920806453636391324482660539411576364630033),(72,812120101089506725772176728081),(73,17114259632),(74,981897982156111924),(75,995412079304810628),(76,17114300585),(78,140202632143007),(79,574468258824028433212132106404),(80,792726454291046533),(83,125907236135081),(84,9371707178055021658238),(85,1135000024628928636),(86,900812842528735260),(87,140204712566953),(88,981897982156013608),(89,9150620954450769551431),(90,292182262422707962826025254932),(91,604184865318429938479321612420),(93,104465885880343),(95,17114833065),(96,17047724158),(97,12617965737),(98,604184865318429938479321612437),(99,16980041897),(100,45641414225907037403521044),(101,13134568226422474448932),(103,92367097372725),(107,107598235323379625314820132),(111,19608019699752977633698428442313408531),(112,15101141161),(113,1114133),(114,13134550211474074664996),(116,761165517469425716),(117,99139628564472732379062342),(121,139103590383803),(122,1044961021390299300),(133,12819292332),(136,13490184327),(148,9408956494009484279928),(154,1143995677669294132),(158,1148555358967152736),(159,1099008066954502340),(160,98967388880948),(165,69521536626559029800894633),(166,8597151127729539006632),(167,1040432130579153043),(168,6641575533349660557364),(170,103669226351082535891025928),(172,17046683676),(173,32702415028987521927355516847590045967915260461060),(174,122060220211335),(177,9335065932723052249140),(178,140204578365590),(179,1116985623300464725),(180,70126220897290829648175254),(181,70126184003803232857030790),(182,139654620700759),(183,140202833535135),(184,896316943107244164),(187,64080447947945132453707920),(188,1031427681043259561),(189,1031434827734524040),(191,9371648620261259255829),(195,711654512695975969),(196,16979927199),(197,2089338282383977228402261456756809),(198,140200350490772),(199,11364045558875070693396),(200,120960573808661),(201,626467786025566774630070681732),(203,17114325164),(204,1062977069167222960),(208,1044961021591421101),(222,17114144820),(224,1148555358832812231),(225,1071980419862626473),(227,127005338443912),(237,16912916604),(238,136901277941812),(239,12483674284),(240,1035941177416278153),(241,127008694149255),(242,9002970490149545255045),(243,1148541062228394080),(244,140202632265900),(245,123709018398917),(246,54408155911284314405404804),(247,12282355862),(248,12819202207),(249,77078356061860084581908638),(251,1035925232752582793),(252,8412674664949647474820),(261,2150190460839210870385628521054212),(262,1040435979809554582),(263,16980017204),(264,604184562976222496840935071894),(265,140203236565158),(268,99139628415845147576156228),(270,134702926586022),(271,2150190453584401461496005454520324),(272,12617875615),(274,16783369646371238462501565343279161364),(275,11812462749),(276,93089354384378223936118804),(277,9298230997419579277484),(278,12685058222),(290,140204511576247),(291,812120101421584147895967621137),(292,12685000861),(293,136904834859108),(294,17114669233),(295,9298230997419579539660),(297,12282364061),(300,140204511191212),(302,17114833085),(308,1540255),(309,136901277843508),(311,72241878047169870420320452),(316,12483698833),(323,1499317),(324,105015844151461),(331,8486358061201969529000),(332,419245489656327940694835022077740082954246),(333,140200551833772),(335,108202919607636519910301769),(336,1044962121036120230),(337,1540279),(340,11812569247),(345,103366241058964),(348,1135030259923492960),(350,16980025492),(351,67),(352,118209782366374),(359,69521536631063728872407177),(360,16980091054),(361,139100905971886),(362,13245307245356535971896),(363,140204712984807),(364,9335178535356912238751),(365,12752167057),(366,124826092160020613624643610),(371,140202632241307),(373,1044947826982289544),(376,1148518522240204950),(377,1148557009576845500),(378,12617965713),(379,17114300561),(381,1044962121103302832),(382,1148541615004549255),(383,140204511649982),(385,17114710193),(387,17114579116),(388,140200551817364),(392,76473081517828225436647592),(395,140204713083070),(396,1523889),(399,846786653983331405525146026057),(401,2089141),(402,16980574328),(403,12818825246),(404,17114652849),(405,139095200948309),(406,2072759),(407,122060220809399),(411,108203214782563847118823494),(414,16980025512),(415,2072696),(416,2072757),(419,9150490364358582894712),(428,80273342496835),(429,116011228913814),(432,73753035317191153861173381),(433,108311694327940),(434,109411205955716),(435,116008275722372),(436,124804368744580),(438,626466878703895672112046055589),(441,5132071149376776782812847300747450),(444,5132021622102470410890788075282504),(445,14295302277),(446,8412724196295184293984),(452,626469598381053333067606597728),(457,1026932878649892996),(458,125359158239381),(473,122060220784775),(476,963883583378350214),(477,1035941177416278150),(478,1035945575865442438),(485,17114833079),(486,1071986468787191953),(488,812120101089506725772310945809),(491,1139534415078768836),(494,1499293),(503,112709740839044),(506,113809252466820),(509,120406322233476),(512,8043748802220925706372),(518,17114259613),(528,9335178535359059845294),(532,12483698857),(533,1013429776953188487),(542,1013429776952729733),(558,8486358058452854882472),(559,104466155495590),(563,126035018231857714532073491),(569,981902380739747986),(573,2393557093766823631470802110021652),(577,102762421346446116274118676),(581,120960574849172),(584,140204712829133),(586,981897982156251301),(588,12617996333166656798742),(591,139104060407996),(611,16980377696),(613,77078319204407881946759340),(619,15101288603),(621,1040432131183288470),(624,9408965508355497320620),(626,71939646596761015184359593),(627,1482925),(628,1040433780048076967),(635,8486358058452854907048),(641,140204712640701),(649,16980222109),(650,14295474326),(678,140201625632927),(688,140202833838287),(689,1013430876867518665),(699,113643491687314119574593577),(707,1062977070777794724),(719,117110136520868),(738,16711999717),(740,1071983720276615337),(744,881444743842984925567394422825),(745,118209782030471),(754,14295728309),(763,1148544912062988454),(769,1639378441399271468),(777,1135037413527748780),(782,6004321182859828947085543893696518),(790,1144045712428351662),(802,15827720793143261036564),(811,15385134061506068627506),(825,959376132037197956),(826,127008492937375),(837,1103508366972870824),(844,116561924391109),(857,9003029041897000100018),(861,8560081978854747472005),(874,1148536116574019782),(891,1121531005711491109),(893,963883583378350217),(894,1787965337157812228),(901,3514653),(902,3547445),(909,9408965505607322230962),(910,9298185943824139460677),(919,139104060145843),(924,7896021713497137275014),(925,139104663568468),(926,3547421),(928,314470321470415540720478142508),(929,140202431144134),(930,1144045712428294318),(938,140200014921878),(940,3252519),(946,16711852233),(947,118210252169382),(948,3547433),(951,8376927351593283010995480424947750),(952,9372081014208897974367),(954,14499618272979467206722),(957,1148557009912430780),(959,2531625),(960,3449141),(963,2150190453584585897409895756611588),(964,1044961021591658672),(966,15101296847),(975,13208413752811003355174),(987,9335097462319832539309),(988,3481929),(989,8560320698775009263749),(992,139100369068205),(993,128150748948012475185659933),(995,80273342496875),(996,756685010740740136),(1001,139102516601013),(1004,2535551290943898797158613677056029),(1006,2924887),(1008,117112082825397),(1010,100617259638807),(1012,13208332683068834390054),(1019,1026900988382969956),(1025,900800198816596040),(1026,954843394345042004),(1027,1134987379439861884),(1028,1143994578694602878),(1029,963850593599782998),(1030,100065357119620),(1031,140200014823574),(1032,103366958043227526810714191),(1034,93091014622876103306788905),(1036,2040039),(1038,140204712566957),(1039,3481957),(1040,1071967223843987592),(1043,1765480330611507246),(1044,1035908187637710950),(1047,1228933),(1048,1008886589873487968),(1057,15100870713),(1058,139102919499976),(1059,16979918888),(1060,31133566489239492302766102),(1061,38386973855493776128655380),(1062,3416445),(1064,8781695134059420057773),(1066,3383679),(1068,309521885785468468857410125844),(1070,1076464776828543126),(1071,963880279541031001),(1072,9408852905719624155286),(1075,1032473428561865710277509947433),(1089,419245489656327940694835022079390155702278),(1105,711649014467035166),(1116,127008023060627),(1117,9372008966515296960686),(1119,1031441426616492168),(1120,15101313169),(1121,16980385997),(1123,36573991003988746660413476),(1124,990909028157669508),(1127,1022571721747150195846537592854),(1128,140203236368585),(1129,140203236188335),(1132,118211594215559),(1133,1031448024021803144),(1141,11363757331797856657444),(1147,1117012568181407864),(1159,9298122900031526633561),(1160,125909182521477),(1172,981901280825409620),(1173,108314177495172),(1175,1116993323036344440),(1176,32702415023542671729326757736682564768141433520132),(1177,8560329705973257527465),(1178,125906632220841),(1182,255046176864326375480163336233),(1186,963886881912594521),(1240,963883583378350231),(1242,1040455222471213252),(1247,1148547662855143593),(1248,1008923978503233625),(1249,104465887043734),(1252,65969876167093161339265914265216925700),(1253,3416421),(1254,3383639),(1256,140203706269907),(1258,12617996333166656643094),(1259,140204444024872),(1260,1040432131183132807),(1261,1013428127551529110),(1262,9002970490153102114949),(1263,959377233696587923),(1264,1067452076055625780),(1266,1148557009576755388),(1267,120960574963893),(1269,2072825),(1270,1148505326489878670),(1271,140204712886453),(1272,12654862798066708676628),(1275,140204511576223),(1276,103669742931986839857840166),(1277,1148518521434792086),(1278,1040457421293019305),(1281,3416405),(1282,73753182891143743537709225),(1283,1040449725517078678),(1284,1139528917520589001),(1285,1148557009576886460),(1286,14295416979),(1288,2040009),(1289,1044935730676441223),(1290,954868135906754644),(1291,990909029768831124),(1292,1540265),(1293,15101296841),(1294,136905640345652),(1295,1116974629257904180),(1297,1143996227424780340),(1298,2040021),(1301,968374537145360519),(1302,1103491867922202676),(1303,12752224425),(1304,1148547662922252463),(1305,9408979015856314253487),(1307,17114202271),(1308,3088693),(1309,139103523217576),(1311,8560194574341781913732),(1312,9371972920119112179817),(1314,1044947826982305928),(1316,3416373),(1317,1116972980930379896),(1318,12580949705037439074324),(1320,1785062519713513823478733091405844),(1321,2109620692289638961272484285153300),(1322,1026930678418055273),(1323,855784546259771542),(1324,1031423832416747653),(1325,12752117927),(1327,127554691563656),(1328,1035953266741813289),(1329,12618117933655130808342),(1330,1013428126947205270),(1331,3383655),(1332,118210788761747),(1333,136900472963112),(1334,9335052421375286984858),(1335,7010478902823754031246),(1338,7932991765037983121540),(1339,9371806280889343991966),(1341,8412616116501197168692),(1342,1071984268623323333),(1343,9298185943824139755625),(1345,1044930232648499336),(1346,1556649),(1347,8486358058453056209064),(1348,1071984266475577509),(1349,2040037),(1350,824257697989820468),(1351,103367622126017478889357334),(1353,139648111247486),(1354,16979984541),(1355,13490110609),(1358,9408879935012627415209),(1359,11363568181163262910484),(1360,3449161),(1361,140204713033950),(1363,1148555909729329329),(1364,17114202287),(1369,107598235332395619655786537),(1370,9224471039422762541239),(1374,102762273731957281459183645),(1375,107598124629397786098835497),(1378,102763306790159455443656724),(1379,130857454665901),(1381,140204578291884),(1384,465545827166514644037136952800634645184599),(1385,130857454403693),(1387,102762421323925919114084425),(1388,16712007861),(1389,9187541525778134745284),(1390,12617900199),(1392,933434598162037657476048125972),(1395,1026930678417760325),(1396,100617260728470),(1397,1098981675453816996),(1402,1098977826827509908),(1404,1144050653183541345),(1405,12282364063),(1407,140204713033918),(1408,140204712902846),(1411,104465886789683),(1413,140200014921894),(1414,1228821),(1417,122060220833975),(1418,14429905044),(1419,13490266260),(1420,124523196739434889154707524),(1421,1144013269788008500),(1422,1035937876733272169),(1423,140204510666847),(1424,15975150612950527803412),(1425,100617260621974),(1426,130857454641328),(1427,140204712845471),(1428,7674777890300112208007),(1429,1026924080409124996),(1430,8560329705973257527431),(1431,1148536116775346377),(1432,102763306749625409194074141),(1435,102763306745121808962527252),(1436,2039989),(1438,1144034165945630846),(1439,102763306749625409193877524),(1440,2150128559605231334346751075393563),(1441,1013420430366113928),(1442,16712106215),(1443,1013428127752904902),(1445,123709756727494),(1447,118210789040275),(1449,1062976519612530855),(1450,1148555359034204343),(1451,76774722469722402436710526),(1456,103366240837765),(1458,109413689344135),(1460,8781695141208258961583),(1461,2109620692288900960889202582781972),(1462,100617260548231),(1463,1035928531555909782),(1464,31133234447846165530722324),(1465,134152566751365),(1466,131404995559591),(1468,139103322087625),(1470,1148557009576493229),(1472,136904835514468),(1475,15101313231),(1476,123709488234655),(1477,15101255887),(1478,140203236565190),(1479,14362583126),(1480,15101173917),(1481,123709958086813),(1482,123709756727453),(1484,1135017065783959624),(1485,136354877857879),(1486,1540269),(1487,1071984270167023814),(1489,139650191564921),(1491,139105000005820),(1494,139654889652345),(1495,1098981675453816980),(1496,140204511314031),(1497,131403921899695),(1499,9408911461310067622054),(1502,140204511650014),(1505,118211795779765),(1508,1013430327111630998),(1509,140204176162999),(1510,886400735498763035596462563366),(1511,1148557005482770607),(1516,9003029036947452944562),(1521,140200014946454),(1523,968389382095954055),(1524,1031448023216472260),(1527,886400735498763035597402202185),(1531,1148545463832150192),(1532,1144013269788205108),(1534,1135006070667681844),(1535,1135011022027219100),(1536,13134568226422474448964),(1537,139100503318692),(1539,140203236507838),(1543,108312969494662),(1544,1026940575633997924),(1546,1148545463832068262),(1547,16980410468),(1548,1044962122311065775),(1549,981902380337037398),(1550,103366375375007),(1551,77078171553884201188122744),(1555,1148544912331448496),(1556,1044935730206638215),(1557,1040449725382860936),(1558,1117012568382709880),(1559,73752887671172173986431108),(1560,1144052852273913953),(1561,1148536114761842847),(1564,1130537659036631188),(1565,8560226111637156855941),(1566,70126110207819738898301060),(1567,1044949476249747589),(1568,7674750867053080666247),(1570,107599010100150317097787465),(1571,125906229543045),(1573,1148544913740734662),(1575,1076486768202145926),(1577,123709488226505),(1579,1035950524204638342),(1580,17114259625),(1581,11275280424),(1583,12147892357),(1584,1144006672718241832),(1585,1148554806929318056),(1588,950370032092782724),(1589,1035950523265114246),(1590,1144032512986611838),(1591,9371702663459204046949),(1592,1212551),(1593,954862087519248519),(1596,959370086871089300),(1597,9003056068993060610221),(1598,2393557093766823631470800968851478),(1600,9003074085041173471396),(1601,118211795796118),(1603,103366958029716727928528918),(1607,9003042553245503996105),(1608,1035925232349929606),(1609,124523196739434889154707464),(1610,1062977070509400240),(1611,968391031162069127),(1612,15101313225),(1614,1098999269653364869),(1615,1121517267790217349),(1616,12580949705037439189012),(1619,8781695141208057831625),(1620,9408884439714182586569),(1621,1148548761964372158),(1622,140202833731774),(1623,140202833797328),(1625,1067452079008948356),(1631,110512261218452),(1632,9408879933364501004454),(1634,1031441426750709908),(1636,118211594469559),(1637,123709957988497),(1638,2924853),(1639,118211594543254),(1640,1098995421161300116),(1641,11342610565),(1643,1121499673456427156),(1644,122060220809351),(1645,13355892871),(1647,17114800359),(1648,103366958002694580072947734),(1649,127554691580039),(1650,13490380935),(1651,9335097462319765594288),(1652,16980287669),(1654,138003609215111),(1655,14429520007),(1656,140202833797321),(1657,16980025513),(1658,1031445275242733749),(1659,127555094257828),(1661,125908377215123),(1663,9408852908469007302810),(1664,15101296845),(1665,140202833739983),(1666,140201759989950),(1667,122060220833990),(1668,936859236700815493),(1669,2039977),(1672,122060489285767),(1674,1148545462221480112),(1675,9150634525732254580777),(1676,14429888659),(1677,114358941221000),(1678,17114808495),(1679,89466672332408328712167432),(1680,122060489285782),(1681,70126147096801536703266948),(1682,1044958822098567304),(1683,1144031961485680726),(1684,9371927887426607882361),(1685,1144052852139696225),(1686,139654889152609),(1687,13490266278),(1688,118209782136967),(1689,1144052860461187169),(1690,136353804632183),(1691,140204712976574),(1694,4706091024657542299553403883536518),(1695,1144037459044016224),(1697,846786653651262990050518097927),(1698,8412679160296561352741),(1700,1071984268623061157),(1702,1008926177124515936),(1705,1044931881915957381),(1706,139653412757623),(1708,118210252169394),(1709,118211661512887),(1710,67103316016415098771914884),(1714,120960574890117),(1715,8117526773515532419205),(1719,732891939054749636707565772808),(1720,1204360),(1723,13355778183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc60b85bd108d 0xcac19f83570632 0x188c37783888723 0xe4418282d10632) (w 0xa54195847506f2 0x18140dc4389867e 0x188c1008d530c76 0xc4c18282d109d2)) (q (w 0xe4614a827d1432 0xe221ccc429040d 0xe2619585ad0722 0x2e9c079866106e5) (w 0x26221b9c6050cee 0xc1418c8c950dde 0x239c530860506e6 0x31c48e43918b5a))) (q (q (w 0xcac1c4895b0722 0x31bc4cf4389867e 0xde41b982d70723 0x18144cf43798b5a) (w 0x23c431185bd0c76 0x16b418c82d705a2 0x18ac57f42d7860a 0xb5e16b8378873b)) (q (w 0x25941bcc62b0b49 0x81c0dc80790ae6 0x10a42748d530402 0x2864189830505a2) (w 0xa542d6847505ae 0xb4418c8a3085af 0x29843028ba7060a 0x239a1cfc6a90b5a)))) (q (q (q (w 0xb5c4d4839f017e 0xb5e19f832b0712 0xe2648085bd11a9 0xdb447c439f9476) (w 0x18141b985850b06 0x11d41cf86770ae6 0xb5c19f832b0b5a 0xc64311863a873f)) (q (w 0xc3c1c482d10c0a 0xcac2d6839f060a 0x28641cfc2d7067e 0x23e403c83988743) (w 0xc4c182830f09d2 0xcac2d6839f0742 0xdcc530439f85ae 0x33cc47343a18b5a))) (q (q (w 0x256c481830f0742 0xb5c19f832b073e 0x160c187836c85af 0x15cc30283110b0a) (w 0x16b458e88e50cee 0x17042dd8a190623 0x1021b6c475077e 0x188c32084e5085e)) (q (w 0xc4c274827d05a2 0x4341064041860a 0x124c020439f8216 0x18ec13183548083) (w 0x265413e82d10c0a 0x16ec188836d0082 0x11d416b83bf0b82 0x10619f832b0b5a))))) (q (q (q (q (w 0x286446e837311c9 0x16dc2d780030b5a 0xb5e020833f0006 0x18ea188c11303dd) (w 0x1814195c39904be 0x2234214807905a2 0xc1435a887b015a 0x339c47140ad862a)) (q (w 0x261a1b6c8dd11ca 0x97c0e1863b0c0a 0x244a1b9c0790732 0x1bbc1b68373018e) (w 0xb4400185ad0632 0x16bc2db82d7060a 0x31e020833f0006 0xdb64728a3311e1))) (q (q (w 0x71431d86051235 0x1f21ccc39904be 0x2574452815700fe 0x1d403c818710d2) (w 0x1cf44e688110732 0x13b455e87db0fa2 0xc2d785ad08c2 0x259203ec24301ce)) (q (w 0x62403e8373017e 0x16dc2d6831906da 0xbbc16880030b5e 0x31c0568315060a) (w 0x16dc2d682d7057e 0x10419f80030b5e 0xb44214832a80fb 0x23e446a89e100f2)))) (q (q (q (w 0xc3c18286b500fa 0x16bc2db85ad05ae 0x1f6020833f0006 0xcfc056c5b50005) (w 0x22ca020c04100fa 0x65c1ce407d8666 0x2a1a063c2d10626 0x6261458335179e)) (q (w 0x4c00680111005 0x3ce07983188487 0xde2150c3a70541 0xbea16bc1df09d2) (w 0x188459e42fb8896 0x17344b043158c3e 0x1c41a3432b8b96 0xdb63108ca6868f))) (q (q (w 0x24c2065c5b30195 0xa0e32982850506 0x1ab41b9cc1903bd 0x170c64043798cc2) (w 0xc7e346831e8733 0x311a0fbc25503ed 0x176407a439d8516 0xa862e682a081eb)) (q (w 0xd821d0c5b31565 0x17341b643618cfe 0xe8e3468bee86db 0x2321e1c5bf0ba1) (w 0x1a343b7408d8962 0xf2629d8674878b 0x82a0c5c4af0315 0x173c0b4420b86ba)))))) (q (q (q (q (q (w 0xe8e2d883a282d3 0xf121f2c3711279 0x9bc31c43e78376 0x1ae29a806a87d3) (w 0x27f40b484391361 0x9540e943eb8b92 0x78c2e682a105f6 0x4cc1ca83da8543)) (q (w 0x12bc258895685f7 0xe7457a8006872b 0x39c47c40078516 0x5fc48643f3910a) (w 0x159422a806a82ff 0x4c01d406b8ad6 0xee29e853305fa 0x298447285af11cd))) (q (q (w 0x23c42db89a885fb 0xcfc259804087f3 0x267c2d789a88083 0xff603c8a82867f) (w 0xffe2dd85af12b5 0xffc4ac85b51329 0x71c37d84e487ff 0xda20e3c21b0c46)) (q (w 0x100e0088013001a 0xb0c334829105ad 0x122a16bc1cb0536 0x9cc1a94405805e) (w 0x101e13c80b886a7 0x24a2204c19b0c39 0x6e2205c4fd0a16 0x105e1008d530476)))) (q (q (q (w 0x107e280851111ed 0x34f212bc25703bd 0xd9449944238396 0x103c1c9442586d2) (w 0x440098362884f 0x153a1c5c38f0716 0x2521c7c3ed07e2 0x2722216c5010a22)) (q (w 0x53a222c6fd0212 0x3f4418414f821a 0xd8c1eb444781e2 0x44006801306ce) (w 0x15ac3c6884508aa 0xab21ebc5071436 0x8320c8c8670322 0x1dfc15644638216))) (q (q (w 0x4b402b80dd03ea 0xcd418b41f58262 0xb4223bc92308cb 0x12061aa835704b6) (w 0x13164f584b70649 0x19e4280846b0911 0x133633c84768993 0x2792063c0c705e5)) (q (w 0xbce0f985030a02 0x246c2fd819d118d 0x235c12e8ba71416 0x19e423280bf019e) (w 0xcd417940bf8d52 0x19e424980bf123a 0xcec28140bf8aaa 0x1404232801e819f))))) (q (q (q (q (w 0x124433c80cf13ca 0x31c05f833b0a9a 0x2fe2628679099a 0x302067c66b0585) (w 0x181420b42f38dde 0x105e2e784e90c76 0x2fe05f82f30649 0x7ca05dc3350175)) (q (w 0x18344f28501032e 0x124c2aa825d1416 0x1f4c49341f38cf2 0x1bbc05f81f3121a) (w 0x77c2a3809c83e7 0xc3c1898305012a 0x203204ec33b0a9a 0x4c00680af0312))) (q (q (w 0x27942808011012a 0x1244063854d013a 0xad204ec33b0cf2 0xb640f886650346) (w 0x2be187827d145e 0x4043e080f30369 0x249c09a8c03183a 0x274486830f015e)) (q (w 0x1bbc05f86790d6a 0x85c1a4409d83e6 0x33a448440af842a 0x1dea04ec0bf013a) (w 0x2fe12e81970c1a 0x255a04ec9eb0139 0x27426340c78972 0x3ce66682ac813b)))) (q (q (q (w 0x18fa04ec3d70139 0x14cc5de41018876 0x67c1ba857e826b 0x1f943f441898b7e) (w 0xe6c4e68a670932 0x7ce1688a18833f 0xa7a15ac33b0a99 0x245214fc31f0ca2)) (q (w 0x27604e8041065a 0xb66354825d174d 0x92063c4b7018d 0x92179c0b9047a) (w 0xd7c24b40258136 0x744161409b86ba 0xccc0898b06860b 0x272408384448693))) (q (q (w 0xd7e078880886bb 0xdd62f683a31341 0x1fa43ba8251104d 0xd9a128c3750746) (w 0x16d44b24375801a 0x3f469144459352 0xf8c02583d888cb 0x133608f82ca898b)) (q (w 0x4c4054c0f10151 0x74426644cf905e 0x263c25a8960899b 0x2fe05f8316896b) (w 0x1292271c11b140d 0x21440ef44e58a72 0x1abc3588c190b46 0x187c19486e30cc2))))))) (q (q (q (q (q (q (w 0x195452944f1866a 0x6742df837116d6 0xd6e1ad84a689e7 0x129227cc621173d) (w 0x30fc1b145038cba 0x149654f847c8a3f 0xfb4229862d1a91 0x11942444527842a)) (q (w 0x236c4b144658916 0x14a64c88975133a 0x16942d1805503a5 0xaa418083188a57) (w 0x1b1a273c4e704d2 0x3284598452f95a6 0x96c52d454181ce 0x151e27e856484b7))) (q (q (w 0x127a2a6ccd90775 0x912189c60d0626 0xe9425245578a66 0x156e1b88c008ab3) (w 0x15622b3c6831309 0x16f44bd45598a6e 0x4ca2b6c8e11302 0x322b8c10300f6)) (q (w 0x46408785711716 0x13f4287850b02ee 0x15ac22a892882ef 0x143e2b285310f1a) (w 0x1e341968455003d 0x15c62b285310ad6 0x15c22bcc4550129 0xd9c252417782ee)))) (q (q (q (w 0x44009857b86ca 0x142c227855f087a 0x14dc00f443d89fa 0x13f4285832d0ad2) (w 0x11d421e817689fb 0x10f62b884fd0ae2 0x102c29b8ccb02ed 0x143a0bbc43d0a0e)) (q (w 0xcf421e817707ae 0xeec5e4801282ef 0x105c6398103024e 0x85467983d703da) (w 0x98c54a825b0436 0x230c0bb826d06aa 0x31c4087880c83db 0x7b619681ed025a))) (q (q (w 0x96c0f680a119a5 0x151a050c17704da 0x2840f941ed8a62 0x7a050cb8b02ee) (w 0x7b40508b7918a6 0x1bb44db40a1865a 0x15420f6c09d02ef 0x7ce25584a909b2)) (q (w 0x86e091811d06c5 0x12c42ad87dd063d 0x154109425b88c2 0x19ac668433d971a) (w 0x192459043d78cbe 0x2b2c170871a8817 0xd541a8823303be 0xb7220bc33511a6))))) (q (q (q (q (w 0x6fc3c386171682 0x207c2cc8337188a 0x20543be878314ce 0x6fe2b782f90d3e) (w 0x195410f89f90941 0xc740858223037e 0x15bc0ce845d01be 0x197c17c896b17fe)) (q (w 0x16b42eb88df0546 0x342c4218697110e 0x25bc49683dd0d36 0x201400b868d020a) (w 0x254c1cd810d022e 0x1ad440c896d1422 0x259c296828711f6 0x5e08988a70236))) (q (q (w 0x5e00b86ed12d1 0xd5406fc2910631 0x2ffc62c845d037f 0x5c4bb83350546) (w 0xf7440c82870d6a 0x5c1968974802f 0xb7613d8354802f 0x342c34b865f16dd)) (q (w 0x5e40c8017066f 0x27344678b1f0931 0x30a40378424887b 0x8160a781cb040a) (w 0x13f62a485430129 0x22e41ec88d90a3d 0x27447e450b8756 0x16246598ada8a1f)))) (q (q (q (w 0x12a228fc5d70ce2 0x11a408d8b1318d6 0x15462db86928a8f 0x122a2b8c42f0775) (w 0x10442b245098a12 0x160627d85648aff 0x454532458b8a62 0xd4414483568b1b)) (q (w 0x91433282c48b23 0x2a9c1a84593866a 0x165e37383550b2b 0x33622ccc11716d9) (w 0x14c466c459b8a6e 0x16a607e848e8b3b 0xa2c5f180511615 0x43408b880a8b93))) (q (q (w 0x175607f8c788ba3 0x17a622784571679 0x11e22a0c2f90a81 0x35e50189cb01ae) (w 0x22ea23cca2512ed 0x17ae10a82310476 0x101223cc4791371 0x181c2c144058066)) (q (w 0x15162a28d208bdb 0x2a609880a90259 0x77a2f7c0290265 0x325a2f8cae90522) (w 0x31b4404892719b6 0x17ce4bb802f01e2 0x123c0198c6d0259 0x25dc2f9867d08d2)))))) (q (q (q (q (q (w 0x10e421d84aa8be7 0x17d608e8b568957 0x123c2fcc6791861 0x31b4019802f0c03) (w 0xec45a3461188d2 0x141427d800c8c2f 0x185c6368405880a 0x184623486111326)) (q (w 0x10bc21c85e71a91 0x1a0428185590366 0xbc202848f0a6e 0x11a43478c6d0066) (w 0x11a430041b38c22 0xbc01981b31326 0x7e449341b398da 0x7e64bb85f3036e))) (q (q (w 0x7e401780290255 0x25dc23c85f30366 0x6ce4ed84948257 0x7e62348531094d) (w 0x202406d815f028d 0x36c025812e81b7 0x14ec10b82370472 0x121425484a70372)) (q (w 0x11a4019865f0d02 0x6cc61740db83f2 0x11a40fc80db19a2 0x17e461740db8066) (w 0x11a406d8993197e 0x36e0198c6d0066 0x11a425483b706bd 0x4ac51180da828f)))) (q (q (q (w 0x57e4bb84790be6 0x2f9c1c9840f0c7d 0x29d407887451012 0x249c10a82310476) (w 0x57c0a382950372 0x4ac06d803308d2 0x31b44bb84790be6 0x141468040338066)) (q (w 0x36c2c58b3c81b7 0x333c59e41479716 0x122401785110bea 0x11a433c84c9091e) (w 0x2a620280a882bf 0x264a0d9c4cf0259 0x333c4dd80a90de2 0x249c234811b02be))) (q (q (w 0x11e44bb812b0066 0x2a62b985a68067 0x17044b28385027d 0xe440ec867d07f2) (w 0xab4511412b91e2 0x202209fc19501ba 0x33ec48888db00d2 0x264c04e8c3082bf)) (q (w 0x8e60178cd283f3 0x25dc11c8a930365 0xcc0fc89848367 0x9c401241f988f2) (w 0x13ec03d8b3d0bd2 0x23240da8cfb0a0a 0x8b418680291012 0x17940998c71046e))))) (q (q (q (q (w 0x25dc0d9890d1446 0x2a4c096402583f2 0x57e0af89648473 0x9c634386930972) (w 0x9c21afc5ef0471 0xbe4095813f1472 0x6dc0d888990476 0xa541af802f01f2)) (q (w 0x6cc0fc8843004a 0xcc4c2809d1376 0x249a012c97708f2 0x1c3415382810b32) (w 0x57a019c8431082 0x210c47882710b82 0x121c5948b3c8257 0x1a422c8a1b09f6))) (q (q (w 0xe4434984b912ca 0xbe4019812b01b6 0x3c407c88091132 0x1a1c42180dd1446) (w 0x8e44bb809d1376 0xcc0a389848067 0x14c4690403392ee 0x4fe13e82008257)) (q (w 0x14220a3c3870b51 0x14ec6ae415f81f2 0x66630781988367 0x7e630385db0c85) (w 0x8e620083a50019 0x134421884110129 0x99613280a484e3 0x23ca1afca1d0d2d)))) (q (q (q (w 0x342c200c6970d16 0xf940ee44059032 0x1014545890111fa 0x342c40c88d51206) (w 0x1a6c2ef88f909be 0x23f412d88fa880b 0x146c26c8531193e 0x11e668080948873)) (q (w 0x146c12d88fd0a6e 0x23e42e589030872 0x1a6c2d684051422 0x7760ee8a8b1202) (w 0xd7c48086c307c9 0x240c68588d511f2 0x23ec0ee869b0b96 0x7765458a11144a))) (q (q (w 0x23f429b853108f1 0x10142b2840503ba 0x96e40c833683bb 0x7760ee88f3151a) (w 0x15e2202c26303bd 0x8fc2024439889a 0x101616f86430c82 0x13ac1f2840111f9)) (q (w 0x24044818a2511f6 0x23fc1af8a8b19be 0x23fc58d88d503ba 0x24240a0835f03ba) (w 0xd520a0c90904d6 0x37c1a741dd849a 0xccc090835a84d7 0x9a4139824886b7)))))))) (q (q (q (q (q (q (q (w 0x13c45fc4227844e 0x240c020890b0b5a 0x10060a080030b6e 0x10448586eb0281) (w 0xce435786e288f3 0x187c0e98095090b 0xca419e8ca9184e 0x100423c890d02a2)) (q (w 0x16dc47c89030ae6 0x16b42de83890b82 0x5460ec81410006 0x242c1c4c6f111fd) (w 0x11e6378890a8803 0x197c5aa83170801 0xcd408d82c50cca 0x23f4486814111e6))) (q (q (w 0x114c3c4415182a2 0x1d0c68883ba862f 0x125609084ac8803 0xe4a132c43f04c9) (w 0x123420783d50cfa 0x2a8c48543938916 0x10fe37786f1121a 0x23fa253c0a10a1d)) (q (w 0x9c421984a7087e 0x18d412e83568993 0x9c4377843f121a 0x58e264816311fe) (w 0x132647f843f88f2 0x133e5c6833d0771 0xd5416f80a70635 0x235413e83570d32)))) (q (q (q (w 0x29ec2e0843909fe 0x13240b1841111f2 0x10e2284c4c908b2 0x1324284851189f6) (w 0x13545de8bf88993 0x58c48582710872 0x9c60b1890b0712 0x10fe21f851111fd)) (q (w 0x58c48584590711 0x134c2ce85708713 0x23fc48684390e86 0x58c48586f10dd6) (w 0x1b520b1c38904e2 0x10fc47d427193a2 0x13240b188fd0006 0x10cc217827082c7))) (q (q (w 0x58e0b181408713 0x2422219c07118d1 0x10e635a835f0dde 0x10e621c84a711fd) (w 0x10fe31285491545 0x182c253c25d093d 0x77c30684a68993 0x108432e8a6d05ce)) (q (w 0x1aa455186271602 0xb9c264809485cf 0x25426484fc812b 0x25621c890d0a1e) (w 0x54412e809911a9 0x25421688fb121a 0x143c23c40958872 0x243421f80948133))))) (q (q (q (q (w 0x50437886ef1216 0x15a40b18564812b 0x266249809882a3 0x58e149811d058d) (w 0x792173c27f0799 0x3f401541e581fa 0xf3613080a48057 0x108637486650585)) (q (w 0x8ce16f823304ad 0x333c25483d303c1 0x95e0b6856683c3 0x2cb2128c58f04a1) (w 0x8fc57543d3875e 0x15cc216c1ad0b0a 0x6b405b85c70cfe 0xb2a05bc67f0ae6))) (q (q (w 0x98e0e78b6904c6 0x270a21cc2df175d 0x19fc069843901b2 0x2ebc06689c28873) (w 0x10e433682e505d2 0xb9633f828b0ae6 0x15cc0e7842d03bd 0xb1a216c2e50cfe)) (q (w 0x336216828b019a 0x6b42c2823f0575 0x2ecc0ef44398cfe 0x10b42d280cd0872) (w 0x336145857305ca 0x6bc1b080c514b1 0x11cc5ec42e58cfe 0x18241fb82bb03be)))) (q (q (q (w 0xd842c283b9018a 0xaee33f8009035e 0xde436780970b05 0x14c13182d30c0a) (w 0xa2c1e981d10b4e 0x25e2b987b70cfe 0x25c30283630b05 0x19fc145857305ca)) (q (w 0x17044b24097819a 0x42c182426391e2 0xb9406680b7100e 0x32205bc5730516) (w 0x374108852d09d6 0x202441888a3035a 0x201440583671496 0x8b40e88aeb175e))) (q (q (w 0x19fc0b88c190b4e 0x15cc14582e5019a 0x2060408097016e 0x2da40e882bb06c9) (w 0xa2c2b985a50b46 0xd8a04bc61f019a 0x162401880c507a6 0xa2c2b981ad0872)) (q (w 0x169a05bc0cd0cfe 0xa2c2b981d116ca 0x17045f48802818b 0x2b640408a4b0006) (w 0x201440587c906c6 0x334062842506ca 0x31ea040c39d012e 0x17b400840978cfe)))))) (q (q (q (q (q (w 0xba4336846b0716 0x16841dc80530596 0x25c0ef867f0516 0x188404085731832) (w 0x16243dd8362818b 0x201c3758a4a8193 0x940b8c60515b2 0x3240d7861f08ea)) (q (w 0x33406285a703a2 0x160c04085730cfe 0x169c0e880c9181e 0x33433f8573018a) (w 0x6bc06440c58102 0x16942d181d106ca 0x204066867f0ae6 0x160c31783d88423))) (q (q (w 0xf4c1b0838506ca 0x15cc0408211018a 0x2f0a040c0cd0cfe 0x20406680c9181e) (w 0x2cb2062c67f0ae6 0x188400640c9876e 0xc52108c363071a 0x160c0d783ef02e2)) (q (w 0x77c35982110b12 0x169c2d181cf016e 0x314066867f0516 0x5c62b980810192) (w 0xe3400686b306e5 0x2dc1b281af0b12 0x314066867f0516 0x5c41d885730192)))) (q (q (q (w 0x2baa040c5c30102 0x19fc085822d035a 0x31608b89d8816f 0x1072064c4610a81) (w 0xed4660402d805a 0x3f41fa40cd83a2 0xa4414440fd81e2 0x6b61bf82ea82e3)) (q (w 0x28ac26d83bb0951 0x13ec28288f6835f 0x846347825683a3 0x1742063c0c70969) (w 0xcc452b42578236 0x21610b80848513 0x155a15dc67d191d 0x48459142cb8d5e))) (q (q (w 0xb962e184f885a7 0xc5a174c46f0b39 0x15241c442eb8bb2 0x2de19880b6860b) (w 0x101218bc6850aa1 0x45c69843618466 0x9c62a4827086e7 0x2fa003c67f000d)) (q (w 0xdc406b40bf8cde 0x71e10a81c681af 0x119204dc09b06b9 0x16d44d3435d8cfa) (w 0x16bc4ce437992c6 0x3844214389934e 0x8dc1028a54871b 0xb7c22681c703be))))) (q (q (q (q (w 0x9f41aa835706c2 0x210c2d6838d07fe 0x69c04f80a6871b 0x244c2da891c873b) (w 0xe740ef81c70216 0xd8416f844d08aa 0x16b413e835506ae 0x210c070838d1086)) (q (w 0xe3600184750926 0x6a449a84e9027d 0xe204bc573012e 0x3d201cc90b01ce) (w 0x6c2016c607005a 0x161c64a827b1222 0x77c085845e876b 0x11fc1b583b50c12))) (q (q (w 0xe42d684611406 0x9ec0d043b58082 0x125c082877100c2 0x1bac1da87df093a) (w 0x1a1c24980a9072e 0x116425984610082 0x306404086d701c2 0x1862b980030b5a)) (q (w 0x1dc411082e302f9 0x8340828a630a36 0x1b5c02084930fbe 0xdac5f440a98216) (w 0x28c0548a0308fe 0x2dd413d827f0632 0x118431c8b530072 0xf4c60c84590966)))) (q (q (q (w 0x15cc1b680030b5a 0x10404080e100c2 0x24441cf83fa8073 0xe430386090042) (w 0xc2d683d30082 0xe6375857306da 0xe402086eb1249 0x341b28b8c8073)) (q (w 0x18659e80130022 0x2a601c80e10542 0x18f42d282550a55 0x5f430f892682fb) (w 0xc2d680a90c0e 0xe4070857308b2 0x11f417c8a4c8153 0x26ec486817f1132))) (q (q (w 0x5f430f863882fb 0xb40ca84df0a1a 0x1841c0860701ea 0x104054808106da) (w 0xc2d684b308c2 0x3842b98459071a 0x1abc09a402d8072 0x32642688a1a8073)) (q (w 0xfe2016c02d0103 0x269a054c00301c2 0x38437588ef0b6e 0x2a401680410006) (w 0x14cc64c40a9805a 0x38447740a98152 0xc01689a70b6e 0xfb428c41358082))))))) (q (q (q (q (q (q (w 0xe0430383e882fb 0xfe429e80b082ff 0x1bac64c817f01c2 0xc2d684930b6e) (w 0x4d4054802d08b2 0xf429e89a88163 0x2c464c817f0dd6 0x124c01680a9026a)) (q (w 0xb622c80030b5a 0xb400180e105f9 0x26742de88ee8153 0x4d61948bf68163) (w 0x93a0bfc5ad0722 0x3840bf41a194fa 0x384058417f88b2 0xc020817f0dd6))) (q (q (w 0x3042016c0a9005a 0x115412180610b76 0x187c01c8ac7089a 0x27a030c6d70b5a) (w 0x29c0d3864308aa 0x2c741ff82770c12 0x7e2030c5ad00c2 0xf404fc45504fa)) (q (w 0x16d404f8242807b 0xffc01e802d0006 0xf60168003163a 0x187c26783290455) (w 0x124c29e8533007a 0xb403085ad0082 0x65a01ec4750006 0xc016847500c2)))) (q (q (q (w 0x11d4030803d03d2 0x338a01ec02d0006 0x18600185ad039a 0x27e4b185c111dd) (w 0x10401680610dd6 0xc03082630006 0x2902030c03d005a 0xc53f80a78dd6)) (q (w 0x2a6016803d0082 0x11540e3839d03bd 0xd541b082df089a 0x1704478827d06ae) (w 0x124c2d686eb12ca 0xb401e800308ea 0x108c492417f8152 0x2a42b9817f013e))) (q (q (w 0x16b4020849300c2 0xde2030c02d0006 0x184054c4450dd6 0xc020802d007a) (w 0xd9c664880c805b 0xe844c4403d86ca 0x197c5914061930e 0x71e08582c282ff)) (q (w 0x20bc098804b0365 0x16020d9c1150b1a 0x10442b441e98a6a 0x27c467041f98aca) (w 0x342c477420d88c2 0x9562a685028443 0x2942131c5bf1add 0x1a5a13bc4f30ca6))))) (q (q (q (q (w 0x154a0bfc11302fe 0x15a42b584d102fa 0x267438e827682fb 0x118434b86710dee) (w 0x8840328983121e 0x28444b18a2512ea 0xa86328864484ef 0x9dc0a6c14d1249)) (q (w 0x3bc06880d31216 0x8840ec812d01ba 0x20bc40340d18d36 0x19740f084a9076e) (w 0x346068869b0d2e 0x3441af8b0d04ed 0x212440c89a681a3 0x1a5c33886f7133a))) (q (q (w 0x28944ba82211306 0x3440828a1112c6 0x34c08d892481a7 0x197c0a640d181a2) (w 0x8840ec86970cba 0x38c13b40d38d36 0x34606880d306be 0x802069c1eb1a49)) (q (w 0x38e0d489350852 0x258a0a6c0730d75 0xb44db41eb9422 0x34ac4db422181a2) (w 0x1da13bc2211322 0x8c6148a130462 0x5ac1bc4231900e 0x240178031040a)))) (q (q (q (w 0xbe2d680ab0462 0xc608682930ea9 0xc2498925005e 0xde2017c277136e) (w 0x8162d6820507fa 0x69c118814f0711 0x53e2d68205034a 0x9f40d5c1ab0411)) (q (w 0x4341c480ab0462 0x16b40a7807705ae 0x53e5ff8adc8157 0x9f402881d70106) (w 0xe2403c8d2f02f6 0x65a055c0ab06f2 0x9f44df8a9d0c12 0x26dc00182770156))) (q (q (w 0x1e441084ca840b 0x81453f827d0c3e 0x26dc00185ad0156 0xbe017812d04ee) (w 0x23440e984850041 0x84c654861f09e2 0x16dc4d38573067a 0xbc47780b1013e)) (q (w 0x26dc00185ad04ee 0x23bc2df81ea805f 0x17144ce409f805e 0x7aa04fc02f013e) (w 0xbc04f89a70b72 0x63c17a409f91de 0x2afc07388730ca6 0x207c50e86f7048e)))))) (q (q (q (q (q (w 0x1f5c5a2870d0f72 0xf9456b89a70fb6 0x258c38e889709da 0x12bc2308a1107ba) (w 0x27c47782211322 0xbc4928a8b133a 0x8a017c02f1a16 0x17341de409f821a)) (q (w 0x7943358b728157 0x27e04f89248163 0x63e23584fb13cd 0x30e2058c6810161) (w 0x174c49241e58cb2 0xbea0f5c1190262 0xec0a842058bb2 0x1a3c0a0403b81b6))) (q (q (w 0x84e5d9845c8283 0x30ea110c65d04a9 0x1894127423180e6 0x19f41cc424f87da) (w 0x9de2e184f084ab 0xb5e0ef8acb1569 0xbee25685a10dd1 0x2444293801b0361)) (q (w 0x6e2ec80f50702 0x6aa07ac44307a1 0x7dc16441ab80e6 0xccc089813106aa) (w 0x242404c88fe83ef 0x25447f40998282 0xec04ac09911fa 0x23f429c81508077)))) (q (q (q (w 0x242401d88fb005a 0x243201dc0950282 0x242401d820f17fa 0x115460d403b8282) (w 0x2e1a04ac56b0f1a 0x1bac4c280998a7a 0x141c28289831836 0x21144c14095812a)) (q (w 0x135c67f89850dd6 0x25e404a84fb08d6 0x2520a0c85f128a 0xf2c48b40958102) (w 0x1bc44c281519306 0x50404a89790dde 0xc0c319826e812b 0x245c107c33506aa))) (q (q (w 0x14f460d88d1082a 0x286c22c80811932 0xbf6196891684df 0x2614375835f9306) (w 0x2544e0826f06f3 0xc8c01d40958282 0x9be29985648283 0xc8e68085611836)) (q (w 0x104460d82cb122d 0x340c60d4389889a 0xe4628284fb071b 0xe321cbcc59122d) (w 0x15021c6c50d09fe 0x2b8434986490c8e 0x137c1c6888901ce 0x259a1c6c8430712))))) (q (q (q (q (w 0xe246a2838d0722 0x260c19183970ada 0x504347809505fa 0xd5406f84f6812b) (w 0xcd462c827701bf 0x13ec1374277922e 0x25613b809485fb 0x542116c22d0075)) (q (w 0x25604a89790de2 0xde20a8c3410075 0x173409a4095812a 0x11640a5413588b2) (w 0x9de187803a8297 0xc8e299853d1835 0xd0604e86f112e9 0xde6174859b0021))) (q (q (w 0x25921c4c4ed12e9 0x2844452438d9422 0xe5e19a8c628723 0xe6602086ed005d) (w 0xc7422d808f10d1 0x37c0be81050f02 0x255c0328337055a 0x118429688590dda)) (q (w 0x10c4aa819d0722 0x28b434f84f505f2 0xfcc4b1865f0d16 0x1a5c59c838d110a) (w 0x5c1cb83dd13d6 0x257415f868f144a 0x25642f088dd1032 0xea021c69b0bae)))) (q (q (q (w 0x10c489408f9672 0xbc4ba40439422 0x13ac23e43379306 0x2fe05f8984871b) (w 0x9c21c8c54b13ed 0x150c69042718956 0xed62828a16873b 0xbb21d4c3a907b1)) (q (w 0xbb60ef81971596 0x38a0bdc07902f5 0xa14233405b80b6 0x8c40a6861281c7) (w 0x9f42f18c950356 0x17c20a6c459065a 0x42c4e182c9029e 0x6ae1358296829f))) (q (q (w 0x8c62e683ab187d 0x14dc2b18d070a31 0x18b43a283ed07ee 0xcc41a5823f0c7e) (w 0x9ae22c832d0216 0x84a142c3dd01be 0x14e45aa86e70cca 0xa140d54213866a)) (q (w 0x53422c82310426 0xa1413582a2850b 0x8c40a683dd0426 0x1a144be414d88b2) (w 0x9ec0cc426b8d0e 0x34940558004850b 0xe0c1f6800900e2 0x3492055c14d000b))))))))) (q (q (q (q (q (q (q (q (w 0x122c1de80270b9a 0x116400684fb1ace 0x26d214bc3870012 0x315c64c4331874e) (w 0xe1c14b83310012 0xa5e22c83871a12 0x2042b583dd0a31 0x25da198c32d08b2)) (q (w 0xcc21a5c985005a 0x2ae0a680ab052e 0x53660d802d1251 0x4d41b1814b01bd) (w 0xb2c65680110026 0x7dc2a940df866a 0xd8c1b289b51932 0x4d606f80110026))) (q (q (w 0xb220a5c2870075 0x4b2023c049008e 0x1bac04f8ce501fa 0x38423a832d0066) (w 0x20419880df026a 0xd941ec40338156 0x126091811d0436 0x4745a7812b0471)) (q (w 0xba44ed8010813f 0x27c01e40df8246 0xce055803301be 0xdc1428049029d) (w 0x12622c832d0bc6 0x173431f82130c59 0x85413d81990c1e 0x116419683dd029e)))) (q (q (q (w 0xfba024c04907da 0x1260248123023a 0x27e4be802d12d9 0x37e08b810d07dd) (w 0x70c14280770c59 0x9f42f180630512 0x2344107406387da 0x326450d8553082a)) (q (w 0x1de1f883ed08b2 0xfbc13d839f03a9 0x339418883550592 0x37c03b833300c6) (w 0xce05580330092 0xd5409f82370215 0x9f42e780c30396 0xb2c65682428093))) (q (q (w 0x1de375896480c7 0x2ae1968963066a 0x36c055806300ed 0x18e196803312c6) (w 0x58c22a8b53059d 0x90c13d823f08e2 0x4c4095814f007a 0xdcc5c582a3105e)) (q (w 0xb44aa83dd0236 0xcb4019806312a6 0x18e20b84f08067 0x46c2a388d9101d) (w 0x16e02d817880ef 0x2ae27584ef110d 0xd3c51783291921 0x37e04e80948187))))) (q (q (q (q (w 0x25e2013c02707e9 0x3444c840e1813a 0x249c4fb889e81a3 0x3f628d85210a46) (w 0x64208ec81f0f85 0x76a09ac19d1492 0x128209fc30f0dda 0xa8455f414f8782)) (q (w 0x1f0c156881f0f0a 0x13d40ce82f901ce 0x34e22c80d282f3 0xe320c8ca890455) (w 0x1040178461095e 0x70e11f86128333 0x1ed20fbc6291955 0xb6a06bc24701ae))) (q (q (w 0xea01fc2f7007e 0xdc446f420f99ae 0x10ac1ba421391ba 0xdd210dc4510892) (w 0x704110422b8022 0x14e40e0c6590a06 0x10459b802e8443 0x1a6c12680828487)) (q (w 0x195c35e855a850f 0x21243ef829d1396 0x414106849d011a 0x96c2d6856f0426) (w 0x1a5c338869b11ca 0x118423a868d11ae 0xefc2aa804101a2 0x12c440c88e70736)))) (q (q (q (w 0x41412d40d1811e 0x5ae1c3816a841b 0x3182109c30d0075 0x96e53588e313ae) (w 0x235a144c4270911 0x34447086970d16 0x289446f825b1032 0x2e2c0d9425b8086)) (q (w 0xcec2ca8a368367 0xa762f2803a852f 0xd7201fc03f0075 0x96c47642a1870a) (w 0x3dc01d425b98b6 0xfdc2a1840081ef 0xa3e147803a859f 0xa72186c10513a9))) (q (q (w 0xc14657429d85f2 0x68e0d1803a860b 0xea15bc2b70075 0xc2c01d43018602) (w 0x3fe07f803a8617 0x40a159c2b30075 0x3bc01d4103852a 0x3ee07d803a81df)) (q (w 0xea187c67b0075 0xa2c01d43318cfe 0xc6e14a831a8517 0xea146c28d0075) (w 0xa540d841a98352 0x6de14a81b68363 0xea0dcc2950371 0xac401d42af855e)))))) (q (q (q (q (q (w 0xd765f1803a8563 0xea1bacb610075 0xb6c01d43838fc2 0xe3614a8bfe85b7) (w 0xea15ec2bd0075 0x300c01d439f8e72 0xee640e803a874f 0xea1e0cbaf0075)) (q (w 0x27bc01d43cb93be 0xc26184803a87a3 0xea1e9ccf50075 0x346401d43e98b3e) (w 0xfe662f803a87e7 0x31ca005c00b0075 0x63401d43fd852a 0x13e027803a831b))) (q (q (w 0xea0c9c2950325 0x175401d4007800e 0x1016273803a8803 0xea20ac2950a3d) (w 0x2dc01d44178b92 0x25e04b803a816f 0x6a0c7c18f0075 0x76c01d401b852a)) (q (w 0x7960f2803a83b7 0xea058c0b10075 0x5ec01d405b80b6 0xee09f803a82f7) (w 0xf3209fc2950541 0x8141f0417382e6 0x31c2102c4591436 0x5e4444429587fa)))) (q (q (q (w 0x210c02183dd06e2 0x19c44bd85e111c2 0x289434b808f002e 0x260c04a89810d36) (w 0x320a150c979065a 0x19ca1e6c3ad1882 0x3c41f743e19aca 0xdfc1da83cd1aca)) (q (w 0x49c5a143b588a2 0xde41f083631906 0x3c46b283b508d2 0x122c1c38362824f) (w 0xed4234812706f2 0x348406a84dc86f3 0x15641bc80130a62 0xed4093848d0cb2))) (q (q (w 0x43c4ed412788d2 0x49c28284fb0026 0xf6c0ae802686f3 0x27741fa4027890e) (w 0xe942818469004e 0xde409385370766 0x1394694402788b2 0x44006802106ca)) (q (w 0xde43b2802703a2 0x49c28384fb0a0a 0x11645c4402788d2 0xde61d68c3c824f) (w 0xe9635785430dc1 0x1bc4017c041005d 0x261c1f589888767 0x124c1df83b311c6))))) (q (q (q (q (w 0x16d42dd85c1005a 0x1bc448c43b58006 0xed6017802d076a 0x13c41e6c1ed1371) (w 0xf6e0b385ad134a 0x16c59880371129 0x62c3ef899b1406 0xbc2758461063e)) (q (w 0xf6c25881670b5a 0x170c2788af8806f 0xd3a02dc9a5005e 0xcd446987d9045a) (w 0x7b412989b9112a 0x91c438827f134a 0x118456b87d70f72 0x16fc1b8802f09d6))) (q (q (w 0x266c01b88ed0962 0x26e202dc52300b6 0xcc400383c10076 0x39c1ee8894800f) (w 0x280c56280dd000e 0xf9418f899b0fbe 0x13ac01b88ed00b6 0x12c401784610a46)) (q (w 0x185419086dc800f 0x23b4421863b1106 0x17ec2e1822304f6 0x41402c846302d2) (w 0x26e405a8d430d3e 0x251c4d5849302da 0x27343ed870d01ce 0x118459887d110aa)))) (q (q (q (w 0x18c01782f909ea 0x27341df831f134a 0x11842588b310fa2 0xf7444a8007131e) (w 0x165c1224007805e 0x146c29689b9066a 0x23b2003c14b000e 0x103444a87d918b2)) (q (w 0x11ec02480b2806f 0x13d43ec80e711da 0x5b41b883dd112a 0x118401784b1006e) (w 0x52c01b89b90a5a 0xbc23080071336 0x1e1da89230962 0x1ec22b8087080d))) (q (q (w 0x333c05281af11ee 0x854238812b0262 0x292c1498ae9042e 0x12044db40378236) (w 0x263c3aa89b90dda 0xa4c0b18161006e 0x2ba413d811b1496 0x46c5258293077e)) (q (w 0x24c4dc403786e6 0xdc08d882e8077 0x29245018524806f 0x248c01b89808093) (w 0x14643c64007800e 0x32ba01bc3ed07ee 0x160a02cc5390afe 0x16e1c086070bb2))))))) (q (q (q (q (q (q (w 0x2602043c25706b9 0x245a059c095144a 0x392095c5550542 0x342c4c040e5903e) (w 0x25e40a08d2682cf 0x5a60a889830256 0x259a0d7c28d0b21 0x472123c981144a)) (q (w 0x25ec6a283c306e2 0x25f405f8a8b1306 0xd7a05fc8e11032 0x91c02180bf0dda) (w 0x59c095897902d2 0x2e3c44440bf9302 0x47604a80bf817e 0x6aa095c28f056d))) (q (q (w 0x3e46624167945e 0x5a604e898081f3 0x6ae67d8433117d 0x4fa123c4110a2d) (w 0x112c115413f8bb2 0x6ac67d846b0822 0x10bc115413f827e 0x177450283df0826)) (q (w 0x11ac33383850cfa 0x94e0d58cfb0866 0x4fa12bc09d017d 0x13c123413f84a6) (w 0x4fc1e980b3013a 0x11ac23481ab0436 0xd92027ccfb0cd6 0x2ce1f183d900d2)))) (q (q (q (w 0xda41ef80790829 0xe0c67d83651496 0x19f40278147070a 0x35dc1ef413f8bb2) (w 0xe142ec813f00d2 0x26ec4078924827f 0x24620d5c6ef0de2 0x14a43758993101e)) (q (w 0x140402980550356 0x15d4034801107be 0xaec2088475077e 0x1764059844b08b2) (w 0x4fc67d867d028e 0x64a029c385009e 0xda41ef851700f2 0x1164029836507f6))) (q (q (w 0x51c2ec80b30822 0x13c1c180f90576 0x13e1c2867d19f6 0x14e008844b0751) (w 0x14e02984530989 0x2ce6968d3f1321 0x8aa07cc197145d 0x353209fc46d08d6)) (q (w 0x16e33086af00b6 0xeea0c9c2ef0539 0x20641fb8b4b05d2 0x258464389808357) (w 0x37e05080de8437 0x8ae06f80a104ad 0xdc42d880e50fad 0xe2444b40e58906))))) (q (q (q (q (w 0xb448b42478156 0x95e48c8253922a 0x263a024c0491071 0xa86047829d8dd6) (w 0x96a15dc08f131d 0x3ec09942098412 0xa8412c899285d3 0x9dc185822d03b6)) (q (w 0xba4014837503ca 0x97c371425981f6 0x14e418486e484bf 0x23c5d189228543) (w 0x79601481e50542 0x25dc150c6eb12e5 0x4cc0f281da85d3 0x3ec12c82bd162a))) (q (q (w 0x25c3fb41e5823a 0x17042dd882904b6 0x76a04bc5ad0b6a 0x1bac40442598dd6) (w 0x76c52581410613 0xc8604780a107e6 0xade1878277056d 0x1bac1aec1411325)) (q (w 0xa3c15b835f83b6 0x794190883101de 0x79419082bb023a 0x106450541e5823a) (w 0xa3e187827707a2 0x263c1a8827706bd 0xe9c05942b7811e 0x21c05b8a2b1656)))) (q (q (q (w 0x263c00489190516 0x4740f282b7011e 0x76c0cb8d3e810f 0xadc04382770616) (w 0x248a043c08f131e 0x2e8a05bc373011e 0x4c41b9815d0a72 0x2dc05081db0232)) (q (w 0x21e08e81e5010e 0x5440ed40b78de2 0x76a05bc0b702bb 0x1bbc40441e58de2) (w 0x576376815c856f 0x2dc043808f1372 0x2de077812a810f 0x16fc25d837101ad))) (q (q (w 0x21e0a0808681af 0xc1be81a301f1 0x3e604381e512d2 0xd2a095caf9131d) (w 0x68e49184930dd6 0x6341078401010e 0x292a0f2c2bd03b6 0xa15bc831056e)) (q (w 0x1bac01240a7814e 0x4341988923014e 0x31c409682b7016e 0x5440ed818d010e) (w 0x83a014c2b30052 0xa409940a7835e 0x76a014c2b3014e 0xa744c940a7813a)))))) (q (q (q (q (q (w 0x6340148a110dda 0x2dc05989b8816f 0x1ad40c680291422 0x792014c087014e) (w 0xa40a58591051a 0xdc2a940298566 0x124c09283cb0282 0x32641098277010e)) (q (w 0xa409684050102 0x2852053cb1718e2 0xbca05bc02507d2 0x123c668838b089e) (w 0x63c1f482b1036a 0xa8405b415187f2 0x2de13b81db0616 0x2dc0c6c02d1245))) (q (q (w 0x9e416d826102a2 0xe7c06c822d007e 0x84c0438493024a 0x23c01483010616) (w 0xd5201fc12d18e2 0xfc460827f02ea 0x5044bb403f825a 0x9dc0ed82a1016f)) (q (w 0x1ea06cc08f0052 0x2c609980b118e2 0x21c047818d01b1 0xfe053803f0162) (w 0xba2058c18d010d 0x7ec15481250016 0x8b206cc30b0926 0x2c0d1415199ee)))) (q (q (q (w 0x76c0438493024a 0x7f41aa81f104ee 0x4cc09680d902a2 0x76c185808718e2) (w 0xfc04780b104ee 0xfc0de8029014e 0x222c0c0886c8017 0x246201fc1871152)) (q (w 0x9dc0ed89270dda 0x2e0a0800b0052 0x2a014c04f12ad 0x8ac12c400b8296) (w 0x29c0a0834a814f 0x21c00580ff0926 0x2c60a5818c814f 0x2c043808f143e))) (q (q (w 0x50457c40a7814e 0x29c1df8043131e 0xa06cc087005e 0x96c04380d90b6e) (w 0x287c1a08968824b 0x21c02181250267 0xefc053800b01fe 0x3fc0998086824b)) (q (w 0x2c0218133814e 0x1bac19f414b877e 0x10406c80e901f2 0x297c157814b005e) (w 0x2c07f80870bc6 0x5ec03c80a70b1e 0x5744b440d9824a 0x2dc00580ff014e))))) (q (q (q (q (w 0x212a05bc00b01fe 0x22a2055c02f0156 0x273418f852d080a 0x2ac44582430fa2) (w 0x2c07f80f701ba 0x36405b839508c2 0x21c021839b014e 0x3a6053835c8157)) (q (w 0x148c0a08405116d 0x6643e889cd063e 0x2c06e80ab01d2 0x36405b839508c2) (w 0x2ae02180a7010e 0x3a64dc84450005 0x2c7403381a914bd 0x200c00185ad07fe))) (q (q (w 0x3bc07d808712c2 0x2dc06c858f0016 0x50407440f78156 0x36405b858f0732) (w 0x263a06cc0ab010e 0x2ac07b80d9015a 0x29e04380a7016e 0x81c0d481cd1329)) (q (w 0x19c053827d14be 0x16ec2e0809704b6 0x16b400580ef01f6 0x29c3788988812f) (w 0x2ae043802d005e 0x2ca056c1cd1a5d 0x2b41d9837d171a 0x21c0168041075e)))) (q (q (q (w 0x19c12d40418156 0x104378895680cf 0x21c0168097005e 0x25e37888308083) (w 0x3bc07d802d0082 0xb6043802f0016 0x248a020c0b1010d 0xe644dc80ab89e2)) (q (w 0xb44d28041131e 0xb604380a70b5a 0x2694491828b0189 0x3bc07d8a4b014e) (w 0x21c01680030016 0xb4099800a805b 0x178412d400b811e 0x1a6c54589950fb2))) (q (q (w 0x12c423088190016 0x106126869a805b 0x20640168287111d 0xa5c373402d8086) (w 0x21e07e889f064e 0x23e48d83dd1119 0x414044859310fd 0x62c046825b0a36)) (q (w 0x226545808f07ca 0x146c2918593010d 0x1f4408289cd063e 0x2240738b3f16e2) (w 0x1b5c230800b09d6 0x21e02184b1005a 0x15a42d68ae70431 0xefc48c869b1516)))))))) (q (q (q (q (q (q (q (w 0x1ee418f851b0b26 0x1f443eb8105139a 0x39c27a8b3f16e2 0xb41cd84610016) (w 0xb604380430962 0x21e48c83dd1115 0x20c1aa833510fd 0x2c62016c02d0082)) (q (w 0x14b44468371033e 0x21dc32f86710882 0x12c40bf869702fa 0x221443f88990736) (w 0x124c23a8819111e 0x342020c69b0b5a 0x272c5c08d0b0786 0x1184296831f0fbe))) (q (q (w 0x2262588819123a 0x249c0448227113d 0x1a6c016800b1226 0xb435a804107ba) (w 0x562020c0871422 0x106020802d0dda 0x26a4493820d16e1 0x3ac09840879032)) (q (w 0x22634d85690b5a 0xe8c0448a8b130d 0xc7c082851b0db2 0x12c4230839b16e2) (w 0x92c3ec825a8113 0x21c044869b1a16 0x1f5c4e68a670f72 0x10c25882430fa2)))) (q (q (q (w 0x2c073802d08c2 0x156a043c04109ea 0x267c2d882510bfa 0x10c18f8a8b0a3a) (w 0x1f5c40f8a67057e 0x206437689a91022 0x2af43e889cd005a 0x12bc230800b0082)) (q (w 0x7846b8402d810e 0x67406b4041821e 0x342c545825b133e 0x21e27580430016) (w 0x1ffc5508ae70121 0x96c1cb803f0aba 0x15541268d0b0106 0x19c422184eb0976))) (q (q (w 0x19641c8869b0b5a 0x206434b81c10a36 0xefc347802d017e 0x219201fc0870086) (w 0xfc43a8d0b072e 0xe5c041887e807f 0xfc0ac8d0b04fe 0x20a40ce80e4810f)) (q (w 0x10d40b940898fee 0x20bc03680851a36 0x1040ef823d0112 0xd5432e838d05be) (w 0x1a5c34d825b06ae 0xa546858a8b04fe 0xfc043814901ce 0x11d440c800b09d6))))) (q (q (q (q (w 0x1a3c01680bf0d6a 0x88448c403f8086 0x342c3458043077e 0x2fc01f86971032) (w 0x1a2c493868f005a 0x2fc40c86971a16 0x21fa01fc68f005a 0x2e2c0bc801f1722)) (q (w 0xdc448c88430356 0x96c02183bf0016 0x1a5c40c8d0b0d16 0x2e04347802d017e) (w 0x2064685868b0d36 0x1a3c01680bf0d2e 0x249200fc03f0dda 0x27ac68586970d16))) (q (q (w 0x206400f802f017e 0x5c48a401f8d1e 0x151a00bca25003e 0x182431f401f86e6) (w 0xfe542825a805b 0x133c194842f0c81 0x1062e18b8d0c3e 0x2462021c4110c7d)) (q (w 0x19946ac406d866a 0x1b430f86e31232 0x104654805a810b 0x198432c80850b86) (w 0x16e30f806d0dc6 0x10c431f81c3069d 0x301c070832907da 0x16c042861f00da)))) (q (q (q (w 0x16c51b854e80b7 0x1b8c3578c070652 0x16e042861f00da 0x902042c1230591) (w 0x7a4057408784f6 0x202a044c4fb04de 0xf6403809d007a 0x7b2046c5e304b5)) (q (w 0x14e4191408f8dde 0x29e19c83528123 0xf2056c28b038d 0x9d412d40b18dd6) (w 0x2fe0d2825a816f 0x96a062c26d04b5 0x176c12d40d184fa 0x3662e7825a81af))) (q (q (w 0x96a03ac07504b5 0x1bc12d407980f2 0x3960e2825a80df 0x96a074c1cd04b5) (w 0x69c12d40eb8396 0x1ce039825a81df 0x96a07bc1c904b5 0x7fc12d40f98402)) (q (w 0x3f6103825a81f7 0x74a07fc20304b5 0x7640ea412383b2 0x4ce0ec81b0824b) (w 0x1ea0a0c1d9036d 0x1bc401e407b83b2 0x160c11d81328293 0x1e41ef41338b12)))))) (q (q (q (q (q (w 0x1afc071414b811a 0x1fa410f8787054a 0x20342ff85471016 0x6740c488c711d6) (w 0xf43e38359059a 0x272c342858f1006 0xcd40b340e38ade 0x576068808282a3)) (q (w 0xf440683350611 0x15ea0b3c0d106aa 0x25c40580590122 0x24601e8309007a) (w 0x17043fb804f1005 0x66c14141738b7a 0x37415682a70452 0x57c00a848f05f2))) (q (q (w 0x1c3453381491062 0x210441b83670736 0x12e42e186931052 0x13c33e88030266) (w 0xda41b187c706b2 0x59c0b982cd007a 0x202200ac0910d0e 0x2034375882900c6)) (q (w 0x210441c870d01c6 0xb341df84b90d26 0x244343816702e6 0x5601e80150fee) (w 0x54071c0331019 0x5601e809714ce 0x1bc425c80e31061 0x1a1c00a88370d26)))) (q (q (q (w 0x59c16681730122 0x202200ac00b007a 0x5342bd80b10a72 0xfec1fa81491062) (w 0x292a00ac01507de 0x34200ac015002e 0x5201ec26704c6 0x48c06c409181ee)) (q (w 0x187c33085a30b56 0x3140ef4097977a 0x240b540b1816e 0x48e1c6812481c7) (w 0x11605e80450171 0x5205ec06f06f5 0x4ce6b88131022e 0x520a4c10d1419))) (q (q (w 0x520a6c133008e 0x10220afc13300ce 0x1d6404d800100ba 0xdcc07680148003) (w 0x17608d8b15105e 0x26e4ba801f1249 0x3b62a3806719dd 0x24a042c0f70109)) (q (w 0xf7448c416781a2 0xb141a1812482d7 0x5445c829302c6 0x4bc038807900d2) (w 0x46c48c40718236 0x5c4c74173873a 0x8e41388d4c82eb 0x1dc48c4179873a))))) (q (q (q (q (w 0x5c063897908d2 0x262203bc3bf0b1e 0xf6203bc07700b6 0xdfc2298053077a) (w 0x24ac407417b9a9a 0x30fc31381251232 0x1d520bec3d90342 0x205448c8281147e)) (q (w 0xf5403088170e1a 0x13c4c3836b070e 0x122c268813c80c3 0x111c1de817d00c2) (w 0x5ec35782cd05f2 0x1e7a030c04f1322 0x6ec09a86151036 0x91440784d10dc6))) (q (q (w 0x1840048069147e 0xbe42d9817b0d5e 0x26444c48335059a 0x93a030c04f130e) (w 0x246419a80611a0a 0x1dc4ab805b009e 0x263c070816b1116 0xf5c0f34061802e)) (q (w 0x5f418384470946 0xdfc229828500a6 0x2cbc0b98d4d1412 0x255c027805b00c2) (w 0x2ec43cf405380ee 0x203c3aa81bb0cca 0xcd40ee4061866a 0xb0a029c0531232)))) (q (q (q (w 0x14c0054069824a 0xff412f812480a7 0x203c3aa80710cca 0x246408d800b066a) (w 0x5ac4e084bf12ae 0x5d402d805312d2 0x8dc036834e80a7 0x23407182090372)) (q (w 0x13c03c805b01a2 0x2c4bc89c1018e 0x1b600b898f00a6 0x75c142811902f1) (w 0x16c19a81970672 0x29141d681d680e3 0x150c1708d4d1ab2 0x8dc1c683070636))) (q (q (w 0x824038834f04ba 0x1e40468d1501fa 0x1c6068805b0016 0x246203bc8d903ad) (w 0x255c25f896901da 0x1b4029816b00e2 0x14e00b898f00b6 0x5c4c7832d0165)) (q (w 0x2c2029c91900a6 0x1b616080fd0522 0x3f2038c37b0265 0x2c616482c702e2) (w 0xa4416480e503bd 0xae2076c2f10536 0x5c4c7849301c2 0x38402d899281c3))))))) (q (q (q (q (w 0x2f34014898680b7 0xc4b486870f3e 0x2462014c017131e 0x2ec4014411982ce) (w 0x1d5440786650376 0x16dc0708993066a 0xb3418b883714ce 0x16c4c480530016)) (q (w 0x2464099c017131e 0xc0c1aa413d820a 0x299c2db80290c2a 0x3844c98335106e) (w 0xb3402983171232 0x263c005805b1312 0x18542104029802e 0xe6c24c88cf0a36))) (q (q (w 0x33c10e814712ae 0x43441880290376 0x246419a8133022e 0x20dc4b489cd027a) (w 0xb342db83170006 0x264c00b898f00a6 0x16c4c4800b01c2 0xe07089930232)) (q (w 0x161c32183cf0949 0x150c18380ef0c12 0xc4bc402988de 0x14e06883568007) (w 0x16e12482731551 0x46c19a81bf0ea9 0x30c16140cf9232 0x30e19a828b082e)))) (q (q (w 0xc2c11680e50159 0x2cc0678002815b 0x12418b4003898e 0x191c1124049859a) (w 0x13b457086930c92 0x67416685bd01ce 0xb1c43f40cf897a 0xbb469b80d5024a)) (q (w 0x540a08087032e 0x187c0a8887e81c3 0x347407080d10c7e 0x1cbc14785130d52) (w 0x182c24f841b0822 0x1c3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297101911708597518757382289245388661301564229751742495),(1,15033376864),(2,1013427577661497477),(3,1116958683990401055),(5,52),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9798992004),(11,249),(12,140202632208543),(13,76775276079250882472517685),(15,1035946126091026615),(16,1135026966690889852),(17,1134990129024237692),(18,139649050722388),(19,123709488275657),(20,631419546182676780979045400616),(21,120960574365829),(22,1071982619355644077),(23,8322211925),(24,17114259603),(25,123707340038216),(27,1135030815384264860),(28,140203236532443),(29,1116993324714016888),(30,89467041253788350406893576),(31,1556520),(32,1148544913942167752),(33,1071986468518994096),(34,936845489248239751),(35,104465886683271),(36,2454426605498485770566647756955668),(38,927845989125062799),(39,15369674953),(41,1540136),(44,140202833797325),(45,17114308765),(46,14429905053),(48,108208269519228106309427301),(49,17114652855),(50,15099961385),(51,9195020328),(52,69520245214845787196932137),(53,1117016417411260536),(54,8560257624737571733544),(55,9195003944),(56,14295687304),(57,110510113595432),(58,9731907624),(59,8486470663287214555303),(60,13490004008),(61,7379346223155702169641),(62,1116997723230240798),(64,15101288649),(65,17114202269),(66,968378385771323432),(67,1062952877763625100),(68,8302021238598500008109),(69,104465886920727),(70,15638011944),(71,136347965464663),(72,824250550828695592),(73,17114259632),(74,14362288214),(75,77077544396102644843004038),(76,17114603727),(77,9298194959274832003156),(78,2072663),(79,8486515701484524347494),(80,16980386007),(83,17114300591),(84,9372081023007809544297),(85,1148554259992469624),(86,103916130172968),(87,1144019320927789214),(88,70124449793667727749087272),(89,139654889996409),(90,292182262422707962826025254932),(91,11879686184),(93,140200013783063),(94,14295277608),(95,95118829854760),(96,17047724158),(97,140200350507060),(98,11879702568),(99,1117015866312695895),(100,309511609399492896150295822365),(101,13134568225872583925796),(102,9408879933364500881543),(103,36573732722541318520512541),(104,1450024),(105,1044958822098591880),(107,15638241320),(108,15638257704),(109,15101239501),(111,16980385913),(112,631425893006273204392106688540),(113,70126184003809830262341765),(114,100617059360808),(116,127004801294376),(117,127005875298344),(118,1148518521837371432),(121,13171245515396144726036),(122,812120101421584147896101838865),(123,100616522227752),(124,1044931881714614312),(125,792724804889280552),(126,1044931881714384936),(127,8560081975006121230376),(128,1062972121566273712),(129,7822122130718134927413),(133,12819292332),(136,13490184327),(142,1753174),(145,623991300008080946497585586217),(146,1035923583015108649),(147,123709488177311),(148,9408956494009484279928),(149,1144050659827359864),(154,8458309562719169406249846012551209),(159,117112150016204),(160,1026911433608568873),(164,14295687315),(165,110514207752232),(166,104465886756996),(167,6936876266711183307981994496401430),(168,140203169120439),(170,103669226351082535891025928),(172,17046683676),(173,32702415028987521927355516847590045967915260461060),(174,17114046504),(175,100615112917032),(177,118209782268051),(178,140204578365590),(180,139104865665144),(182,139654620700759),(183,140202833535135),(187,1135043454063018081),(200,9298230997419579277477),(201,117106377465885),(203,17114325164),(214,1044952225297277064),(217,123709488169119),(220,1026915284114505781),(225,1135037413527748797),(232,9150598491986426708088),(237,16912449588),(239,12483674284),(241,127008694149255),(244,123709756711071),(245,138552894611580),(247,12282355862),(249,76775054655261157344133270),(250,371413446070785582392838266916),(251,1148544913673674942),(252,15101313229),(258,123708548628616),(260,1044931881580167208),(261,262474421489161483201370275844),(264,139652339015799),(269,6937198167393267421107041015103510),(278,12685000756),(280,1040449725382860933),(281,12819341489),(291,1135023664799686749),(297,1013427578131103865),(298,1062976521022120100),(299,963886880704634976),(302,17114833085),(306,131402243891334),(308,1540255),(309,126458199482487),(324,604183656060510382629311807620),(327,140204712763444),(330,116558702633013),(332,419245489656327940694835022077740082954246),(335,7261949422343466637973225424478281),(337,1540279),(346,17114456223),(357,140202833830071),(359,1148544363515273416),(360,16980091054),(361,118209782366367),(362,13245307245356535971896),(363,77078024029469556937703596),(364,17114833125),(366,1556653),(370,127008962633926),(371,130857723240593),(373,125907840344240),(374,9408686252190030200986),(378,12617965713),(379,17114300561),(381,5172633488774476053746941877870742),(382,140202833830101),(383,140204511649982),(384,12685107252),(386,140202833797327),(387,17114579116),(390,12618253041644019048499),(392,12282355871),(393,16980345005),(394,1076487319165960318),(395,13872496535615249514537),(396,1523889),(397,9298010295745312423989),(399,103366958029716727928602697),(402,16980574328),(404,17114652849),(405,128108607766600),(406,2072759),(407,122060220809399),(411,138552828133500),(414,140203236565127),(419,1117003218305491064),(420,12282224691),(421,9371959417022582866041),(429,122060220588191),(432,127557309030589),(438,127008761307337),(441,14429905031),(444,574473094933189306742308135044),(445,14295302277),(454,1135011021691519029),(455,1008928926440464542),(457,66498779337650835523969156),(462,140202431144086),(464,13134545706772720951337),(466,140203706245335),(476,140204712501300),(477,1035941177416278150),(482,1022569908321500267456127115302),(484,127008694263967),(486,1144050652847808599),(494,1499293),(499,1022588948940079709260549382217),(513,124809201172684),(517,15975416329177034686484),(527,9335169515514951745656),(537,116011966808201),(542,8377266591289876541631214310178838),(543,140204712845519),(561,127005875339414),(571,1148557009845387384),(584,140204712829133),(586,8191322758108935544991),(588,12617996333166656798742),(591,139104060407996),(613,77078319204407881946759340),(614,8523251546600273862791),(624,9408965508355497320620),(625,1040449725517078711),(645,70126220901799928511668391),(649,16980222109),(650,14295474326),(663,940906369503238031822543355964),(674,120410952949910),(675,8486470664937690030214),(699,113643491687314119574593577),(709,123709756727509),(757,1144041864137384101),(760,100616992293014),(763,1148544912062988454),(769,1639378441399271468),(790,1144045712428351662),(901,3514653),(902,3547445),(919,139104060145843),(925,139104663568468),(926,3547421),(928,314470321470415540720478142508),(929,140202431144134),(938,140200014921878),(947,118210252169382),(948,3547433),(966,15101296847),(988,3481929),(1031,140200014823574),(1034,93091014622876103306788905),(1039,3481957),(1047,1228933),(1062,3416445),(1066,3383679),(1070,1076464776828543126),(1072,9408852905719624155286),(1075,1032473428561865710277509947433),(1089,419245489656327940694835022079390155702278),(1116,127008023060627),(1128,140203236368585),(1132,118211594215559),(1147,1117012568181407864),(1175,1116993323036344440),(1186,963886881912594521),(1253,3416421),(1254,3383639),(1256,140203706269907),(1258,12617996333166656643094),(1260,1040432131183132807),(1270,1148505326489878670),(1277,1148518521434792086),(1283,1040449725517078678),(1307,17114202271),(1316,3416373),(1317,1116972980930379896),(1331,3383655),(1332,118210788761747),(1335,7010478902823754031246),(1339,9371806280889343991966),(1351,103367622126017478889357334),(1355,13490110609),(1374,102762273731957281459183645),(1384,465545827166514644037136952800634645184599),(1390,12617900199),(1405,12282364063),(1414,1228821),(1418,14429905044),(1426,130857454641328),(1427,140204712845471),(1431,1148536116775346377),(1464,31133234447846165530722324),(1470,1148557009576493229),(1477,15101255887),(1480,15101173917),(1481,123709958086813),(1482,123709756727453),(1484,1135017065783959624),(1485,136354877857879),(1486,1540269),(1494,139654889652345),(1499,9408911461310067622054),(1502,140204511650014),(1509,140204176162999),(1523,968389382095954055),(1531,1148545463832150192),(1539,140203236507838),(1546,1148545463832068262),(1551,77078171553884201188122744),(1557,1040449725382860936),(1558,1117012568382709880),(1561,1148536114761842847),(1573,1148544913740734662),(1575,1076486768202145926),(1598,2393557093766823631470800968851478),(1609,124523196739434889154707464),(1612,15101313225),(1614,1098999269653364869),(1622,140202833731774),(1623,140202833797328),(1639,118211594543254),(1654,138003609215111),(1656,140202833797321),(1672,122060489285767),(1674,1148545462221480112),(1675,9150634525732254580777),(1677,114358941221000),(1678,17114808495),(1679,89466672332408328712167432),(1689,1144052860461187169),(1690,136353804632183),(1691,140204712976574),(1706,139653412757623),(1709,118211661512887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb1c07080cf1235 0x3540cb8d37024a 0xa3c0a0808705da 0x182c397849f0836) (w 0x245400a86a91a3a 0x34dc06a8125058e 0x504043819705da 0x127c397841b00a6)) (q (w 0xb64248860b051e 0x1aa468e825d002a 0x4c087839c810f 0x21e21f8015010e) (w 0x21fa06ac25d00a5 0x144c06a8915019e 0x2e7418340d58922 0x97406a800d0a86))) (q (q (w 0x21c16c843f1236 0x356001809d012a 0x35606a825d02a1 0xa3c0068543060d) (w 0x21c21f80d50772 0x356001809d012a 0x9741948043093d 0x187c1d2800d0c16)) (q (w 0x25421f808701aa 0xbb2021c003013a 0x144c3978145173a 0x347459383f10c16) (w 0x3442043c25d0d52 0x10fc04380110a86 0x27404a8043001e 0x21e0a889248087)))) (q (q (q (w 0xc37880830652 0x21202dc05b0086 0x11d419b8925066a 0x267406781da81ab) (w 0x1241778086819f 0xcf44d3800b01ce 0x91c25e80d5019e 0x1bc402d889708ea)) (q (w 0x3f2024c0030086 0x249419a80f7008e 0x6e202dc6f101a2 0x3dc02380fb046e) (w 0x76c492833502a2 0x35c2c780d10012 0x3fa023c6f100b6 0x18ec60a823b0096))) (q (q (w 0xcf406c80e90996 0x34402389a70c3e 0xcd449240478de2 0x153c06689248097) (w 0x1b8c60386610d5e 0x12e0b0861f0096 0x122202dc46911b1 0x183c31f8411081e)) (q (w 0x65c5de85490806 0x16ac5db86610cb6 0x11a41db83a500b6 0x12e194861f0096) (w 0x1b8c33284cd1249 0x187c02588b50676 0xb742f8404b92ea 0x249419d811f0622))))) (q (q (q (q (w 0x203a02dc6f1116a 0x2494011883707ce 0x16dc342800b0aee 0x7ac08e85230982) (w 0x3c4ce804f12c6 0x12c4d389750012 0xb3416a8060810f 0x12dc00589250046)) (q (w 0x16c04381eb023a 0x12c4d386850b6e 0x3c0048049008e 0x8e00180430de2) (w 0x1c34030830d1029 0x20dc53389cd1082 0x2a3a023c2cd062e 0x258c1cd83c50176))) (q (q (w 0xbbc023899d009e 0x163c291892502a2 0xc5c41b89cd0b6e 0x203a023c4b7059a) (w 0x24940898311024a 0x11e2c78047116a 0x269c19480931249 0x4744ba800b008e)) (q (w 0xc37880430046 0x23441d28020808f 0x46c03040218c3e 0xc5c41b8a67124a) (w 0x844d3800b059a 0x258c0278b2f133a 0x151c492404992ea 0x594371404b877e)))) (q (q (q (w 0x249408d861f066a 0x1264ba80490096 0x5443b3805d0245 0x2cbc0108925066a) (w 0x124260800b12c6 0x10c3788975008e 0x492010c0230006 0x199468e86e30c3e)) (q (w 0xcd43b3811b0eaa 0x11d419b8925008f 0xc02186f10042 0xe3405340218046) (w 0x12e01080528093 0x1bc00a80311249 0x24c0eb40538de2 0x12406c805301f6))) (q (q (w 0x82202dc0d10106 0x14e068805b00a6 0x14c11b8197007d 0x12c01180210016) (w 0x2ca010c0030086 0xc37780210182 0x4400980148007 0x37c001400d801a)) (q (w 0xc14167800c8023 0x8612980028027 0xc01080590025 0x19040168d168027) (w 0x32011c44d0c4a 0xc6c044802d8132 0xd5c1aa80db05be 0xc068800b0106)))))) (q (q (q (q (q (w 0x32021c0130022 0x32b4025c0db05fa 0x12a029c0030026 0x14c0cb827b0046) (w 0x10c00980030d1e 0x2c94226800c8027 0xe406c80d117ee 0x14e412b40238c3e)) (q (w 0xc0098555180e 0x16ac02888608087 0x198430f89d1012e 0x18fa029c539177a) (w 0x3402cc4550c1e 0x9ec01080530762 0xe402181970672 0x86009861f0006))) (q (q (w 0x7dc021c0db0019 0xe401640538072 0x9ec02c80030026 0x187c0108053032e) (w 0x10f2009c0030026 0x1ac42f88837020a 0x9ec2bb85b50736 0x25141c680d10632)) (q (w 0xd5404a826b013e 0x44657815107ba 0x32b400684550066 0xc00982cb066a) (w 0x18fc3038d168043 0x8b418c8627164a 0xb60618301015a 0x1a3c016804b0041)))) (q (q (q (w 0xcd4656800d08aa 0x8600180130596 0x20dc0e789cd15a1 0x12e402c869305ae) (w 0x199404a83290d0e 0x146c29c86610cc6 0xbfc5e580650b82 0x8430f8023180e)) (q (w 0xcd41658cad001a 0x4e00180130066 0x8600980110151 0xc1a586eb066d) (w 0x2e644b240238022 0xc6a016c0130022 0xb7c00680af1726 0xd5c5c581f90366))) (q (q (w 0x4c01180110006 0x13ec006403981a2 0x15a406d8565089a 0x1660088bac80a7) (w 0x29a4081405b8026 0x2e2c58a882f0776 0x4c011811b06e6 0x18602d800307ba)) (q (w 0xc64004829100d1 0x5241aa814d01a2 0x52405e815e80d3 0x4245868882810f) (w 0xa7c24c8619020a 0x20dc38689cd14ce 0x21c03285771082 0x42c1998223116a))))) (q (q (q (q (w 0xe3425c839b00d2 0xa8c28d809505de 0xc1ee80530136 0x16c0108d55005a) (w 0x4c4dd806108ea 0x444d389af1296 0x2e2c2c580428043 0x41458682a68087)) (q (w 0x273418f84990caa 0x15dc42088370e1a 0x19404a84b90736 0x64c043801f0a36) (w 0xb4001815900a6 0x26a4030805b1aaa 0x2c00980210dd6 0x11bc19780388043))) (q (q (w 0xd8422a800d0a62 0x364068835706aa 0x4c01180210006 0x8f422d80b88073) (w 0x7bc052807b04f6 0xa8c098882f08c6 0x16c08d83730792 0x840118b8b0072)) (q (w 0x162011c0030026 0x3201cc013010e 0xb0a02dc1e90a7e 0xdec14880571a3e) (w 0xd540a682670632 0x15f202bc14900ca 0x20541b786530c06 0x9544ce819d10ce)))) (q (q (q (w 0x42c111823f046e 0x208c15182ef00ae 0x16c45a8001124a 0x1da438689cb139a) (w 0x15dc4208839106e 0x12e401c80650b82 0x10c06d851b012a 0x26ec341802300a6)) (q (w 0x842c7802d0022 0x32000c0030026 0x465c58b951722 0x21c07c8a7706a9) (w 0x16c06c80d106ae 0x18fa01cc05301b6 0x4d427d855f062a 0x8cc11f8255133e))) (q (q (w 0x15c17c82a30216 0x20e43b4892702b2 0x1942e085771082 0x25410884b90072) (w 0x14c02180db004a 0x4375802308ea 0x8401680130006 0xcc00140018016)) (q (w 0x33c41298001077e 0x12a009c0030002 0x40018c990a7a 0xcc02c40138026) (w 0x41df80030026 0x19c03780148003 0x8d411d82088007 0x2c405f80908027))))))) (q (q (q (q (q (q (w 0x33b462784a48043 0x8e37286e70cc6 0x8607680210411 0x345417580290019) (w 0x82006c08d01a2 0x8603c80310236 0x23403c80d30409 0xd0c42e84e0804b)) (q (w 0x19ac17d4029842a 0x30cc090866513f6 0xce417814c805b 0xcd40238d5b17cd) (w 0xcd460380228073 0xa401681248047 0x30cc4fd866500aa 0xa61a28121092a))) (q (q (w 0xb604680790359 0xa025c3330109 0x364075806d02c6 0xd3407282d080af) (w 0xa202cc3330ece 0x3cc1d040298a96 0xdcc491405b833a 0x123464e80f1002a)) (q (w 0x137c4b9873b08d2 0x19e1ee892280c3 0x184276806d912a 0x248a030c98f136e) (w 0x13bc44a805d80ba 0x25ca030c98f00c2 0x2844db84f50086 0x4444a406f80c2)))) (q (q (q (w 0x4600b806100de 0x8a030c0730411 0x8e37689b90a96 0x2fc011808d00c1) (w 0xa44072801503be 0xccc16982c90526 0x5606881210096 0xb9a011c53b06b5)) (q (w 0x8fc02280b904ca 0xd54199810b047a 0x56a022c45b05ea 0x15bc3448741003a) (w 0x17c200ec3a10b66 0x22cc02c80b7018a 0x26da025c11b000e 0x1c459804b002a))) (q (q (w 0xcb40148d32802b 0x22cc1998d5b002a 0x258400f8973000e 0x7e20f8312802b) (w 0x7c4db80470255 0x15c2348373199e 0x46c4c7801508c6 0x1c57d88b2803f)) (q (w 0x118c13d801f12e6 0x263c491811b002a 0x1c459401592c2 0x25cc4918023003f) (w 0x564b080150086 0x46c07285eb0be1 0x34407e82091246 0x8e00a8079011a))))) (q (q (q (q (w 0x65c03b865d16f9 0xa612e834f15ba 0x75c0048c1f06f1 0x3401080290092) (w 0x34403c80fd0046 0x72004c015011a 0x8bc09d8139026e 0x1c2c065815302ae)) (q (w 0x1e141bb8a67103e 0xab402d877d0f06 0x5da006c19d01ce 0x764c789b9064a) (w 0x2400e80391245 0x10cc6154009802a 0x4542a28a07185a 0x199c1b6401d9172))) (q (q (w 0xeac08d84e303e6 0x54004801d1246 0x199c616850a803b 0x7462585f70e86) (w 0x5400485cd0756 0x46c54b88708013 0x266c00689230302 0x26dc00d806505f2)) (q (w 0x2e2c45988f7004a 0x4409380810142 0x9c4b989ab128e 0x269444a80150012) (w 0x2422c8caf1372 0x8c4525400d802a 0x116400688b903c6 0x25ca004c0150012)))) (q (q (q (w 0x174004400d803e 0x1fc1054009802e 0x240b489b68023 0x6e0048168802b) (w 0x7600483cd1301 0x7e004808f1301 0x860688a370039 0x187c02081910411)) (q (w 0x65a011c0d101b2 0xbdc68d8355047a 0x1574220844310e2 0x269410d89cd0ff6) (w 0x31c4b080d10046 0x14ba011c5551302 0x269432680d90c3e 0x21344e6821b0936))) (q (q (w 0x110c2ae87fd0ff6 0x1d401888711a6a 0x60c00e80230006 0x258406886b509de) (w 0x22cc2918555018e 0xe00489810042 0xc44a815d0799 0xf32001c0091302)) (q (w 0x4c31d4021946e 0x8e068861f0996 0x4bc0a5848709b9 0x3c02880550286) (w 0xd3c19a86df03ae 0x85c00982370c76 0x1abc01180e30372 0x13c01688f7027e)))))) (q (q (q (q (q (w 0x1e410480fd0012 0x12404680d11a2a 0x102c05a400f82ba 0x12bc55e80e70fb6) (w 0x13bc007897308c2 0x148c00e815d112a 0x8240ca80211166 0x3440018079011a)) (q (w 0x5435a80091302 0x25cc28a88948007 0x4e00c8922801f 0x260428d85211372) (w 0x55410d40198012 0x17c221839b0b72 0x9fc1948871134a 0x6404789b9146e))) (q (q (w 0x244c080c712c2 0x9fc04940198aaa 0x8407a88708043 0x86c3f189230f72) (w 0x31c4b0839b0b72 0x8e2aa80091302 0x8c4d280631245 0x22cc291808f1372)) (q (w 0x6600489810032 0xe6c2dc83c51925 0x26e400988b28047 0x260428d85210a46) (w 0x1a44b940138012 0x31f4013c049066a 0x26e435a889509de 0x244c08b9b011e)))) (q (q (q (w 0x248c1ee80131246 0xa619580aa8027 0x260404789b90026 0x4e00c83bf0012) (w 0xa449183dd004d 0xefc00984af003a 0x5435a80030032 0xea001c0091302)) (q (w 0x4e0688923003e 0x269402f84430045 0x1b9417f88710a36 0xcd401086650376) (w 0x248c00e8755101e 0x244c08961018e 0x4c00181050aaa 0x13ac277800e8033))) (q (q (w 0xbc39d8476801f 0x28a00fc981136e 0x9cc17189ed0222 0xad4134827f0632) (w 0x66c0084023946e 0x27341558157092e 0x1f6c3e8870d0e7a 0x11842578abd01ce)) (q (w 0x23dc44a80270986 0x26945cd81850106 0x21c418c838f0c4a 0xa4437286e305fe) (w 0xcd401082810cca 0x148c08389230eaa 0x1ad400780231166 0x4c00c801d003e))))) (q (q (q (q (w 0x26044d58003020a 0x1b2001c5550012 0xe001801505f2 0x3e0a4834700e1) (w 0x25cc01f800700f9 0x944b08923010e 0x14a008c003131e 0x2582009c0db0252)) (q (w 0x186436e4015800e 0x1ecc38688550532 0x12241b583c70f7a 0x18ec01a8d170cfa) (w 0x8cc03d80dd047e 0xac1c9831d0216 0x13644b9807100d2 0x154c220851b000e))) (q (q (w 0x15ac2b288b30c5a 0x26ac4a3806b0f1a 0x5b4001898f00ca 0x16e400489810736) (w 0xa8c008887100be 0x25844dc89a51246 0x4940458b708033 0x1a44b9829501ce)) (q (w 0x258400880091302 0x7649189a5112a 0x14c0e8855f0201 0x22cc11f800712e6) (w 0x74199810b0466 0xa8c1c6801909be 0x2744db82f90d3e 0xc4c780091302)))) (q (q (q (w 0x258444a89b91246 0x6613f8044800f 0x248c001898f000e 0x197c12a8288800f) (w 0x118c4ec8237047e 0xac09f892f00f6 0x1c406d878d0ad6 0x44035800d0546)) (q (w 0xc4c7892312c2 0x19540a789d4803b 0x292443389cd102a 0x7d43b18761020a) (w 0x16fc31f8267007a 0xb944cd81c3033a 0x146c2af843b086e 0x260402980db03a2))) (q (q (w 0x258400880650012 0xc4c789230546 0x3241a488b2803f 0x7c4b984b1002a) (w 0x5b44c78065003a 0x2744db82f91246 0x17c00489810006 0x644b0801110e2)) (q (w 0x248c001898f000e 0x5bc0064007912a 0x263c49189610026 0x248c1ee80070006) (w 0x1345378032800f 0x14fc0898333025a 0x263c00389231932 0x3c491400d8006)))))))) (q (q (w 0x6c0408553006e 0x263c003800d1932 0x3603380090006 0x263c00680191245) (w 0xcd40a6400d8006 0x4a400289230062 0x1c00680091932 0x400b8003131e)) (w 0x16 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h64 h76 h80 h81 h92 h96 h108 h120 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),Z1905,(R Z2776 u56 56)⟩,⟨⟨Z265,Z3947,Z265,Z265⟩,Z1235,(R Z2142 u58 58),(R u121 Z2982 121)⟩,⟨⟨Z505,Z4042,Z505,Z505⟩,(R u96 Z1527 96),Z2361,Z3325⟩,⟨⟨Z779,Z4130,Z779,Z779⟩,Z1750,(R Z2567 u58 58),Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1959 37),(R u120 Z2838 120)⟩,⟨⟨(R Z348 u69 69),Z3967,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1302,Z2196,(R u57 Z3112 57)⟩,⟨⟨Z557,(R Z4060 u27 27),Z557,Z557⟩,Z1573,Z2388,Z3408⟩,⟨⟨Z908,Z4148,Z908,Z908⟩,Z1785,Z2639,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2011,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z408 1),Z3993,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1384,Z2240,Z3168⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,Z1596,Z2418,Z3462⟩,⟨Z946,Z1820,Z2667,Z3663⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3897,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z466,Z4024,Z466,Z466⟩,(R u85 Z1478 85),Z2330,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2482 u108 108) u128 128),Z3508⟩,⟨Z994,(R Z1869 u108 108),(R u120 Z2691 120),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1256 u27 27),(R Z2164 u108 108),(R u57 Z3010 57)⟩,⟨⟨Z530,Z4047,Z530,Z530⟩,Z1536,Z2368,Z3331⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4134,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1754,Z2591,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z1971 37),Z2849⟩,⟨⟨Z360,Z3972,Z360,Z360⟩,(R Z1312 u58 58),(R (R Z2220 u108 108) u123 123),(R u121 Z3132 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4079,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R (R Z1578 u27 27) u32 32),Z2399,Z3418⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,Z1798,(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3872,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1132 21),Z2042,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z423 1),Z4001,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2285 37),Z3203⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,Z1605,Z2425,Z3475⟩,⟨Z970,Z1842,Z2677,Z3670⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3906,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1188,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,(R u85 Z1488 85),Z2340,(R Z3263 u123 123)⟩,⟨⟨Z745,Z4115,Z745,Z745⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3515⟩,⟨Z1003,(R u37 Z1879 37),Z2700,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u101 Z1933 101),Z2797⟩,⟨⟨Z309,Z3955,Z309,Z309⟩,(R u121 Z1274 121),(R Z2169 u108 108),(R u64 Z3070 64)⟩,⟨⟨(R u76 Z543 76),(R Z4052 u27 27),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1540 96),Z2372,Z3351⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4139,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1760,Z2606,Z3601⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u120 Z2889 120)⟩,⟨⟨Z377,Z3976,Z377,Z377⟩,Z1332,Z2225,(R u121 Z3144 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4083,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1584 96),Z2409,Z3441⟩,⟨⟨(R Z930 u81 81),Z4159,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1808,Z2650,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2048,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z440 65),Z4013,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1452 21),(R u101 Z2304 101),(R Z3208 u128 128)⟩,⟨⟨Z693,Z4102,Z693,Z693⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2432,Z3495⟩,⟨Z982,Z1851,Z2681,Z3707⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3915,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u96 Z1216 96),(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z489 76),Z4033,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1507,Z2346,(R u64 Z3276 64)⟩,⟨⟨Z749,Z4119,Z749,Z749⟩,Z1726,Z2511,Z3524⟩,⟨Z1013,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z1939 101),Z2824⟩,⟨⟨Z331,Z3960,Z331,Z331⟩,Z1291,Z2192,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z547 76),(R Z4056 u27 27),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1546,Z2380,Z3390⟩,⟨⟨Z896,Z4143,Z896,Z896⟩,Z1770,Z2618,Z3609⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z403 u80 80),Z3981,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1338 u92 92),Z2231,(R u64 Z3161 64)⟩,⟨⟨Z621,Z4087,Z621,Z621⟩,(R u96 Z1588 96),Z2414,Z3454⟩,⟨⟨(R Z934 u81 81),Z4166,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1813,Z2657,Z3656⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,(R u85 Z1159 85),(R u120 Z2054 120),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1464 21),(R u101 Z2313 101),(R u64 Z3219 64)⟩,⟨⟨(R Z718 u80 80),Z4106,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1659,(R u64 Z2445 64),Z3501⟩,⟨Z989,(R Z1865 u108 108),(R u120 Z2685 120),Z3713⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3941,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u96 Z1222 96),(R Z2138 u58 58),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z498 76),Z4038,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1519,Z2353,Z3319⟩,⟨⟨(R Z772 u80 80),Z4124,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1732,Z2560,Z3559⟩,⟨Z1022,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u37 Z1906 37),(R Z2777 u56 56)⟩,⟨⟨(R Z272 u5 5),Z3948,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1242 57),(R Z2143 u58 58),(R u57 Z3000 57)⟩,⟨⟨Z510,Z4043,Z510,Z510⟩,(R u96 Z1529 96),Z2365,Z3326⟩,⟨⟨Z781,Z4131,Z781,Z781⟩,Z1751,Z2588,Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u37 Z1960 37),(R u120 Z2839 120)⟩,⟨⟨(R Z349 u69 69),Z3968,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2214,(R u57 Z3117 57)⟩,⟨⟨Z558,(R Z4062 u27 27),Z558,Z558⟩,(R (R Z1574 u27 27) u32 32),Z2389,Z3412⟩,⟨⟨Z920,Z4149,Z920,Z920⟩,Z1788,(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2029,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3995,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1389 u92 92) u123 123),Z2276,(R u64 Z3172 64)⟩,⟨⟨(R Z665 u69 69),Z4093,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1597,Z2420,Z3463⟩,⟨(R Z962 u27 27),Z1822,(R u120 Z2674 120),Z3665⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3901,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4025,Z469,Z469⟩,(R u85 Z1481 85),Z2335,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z731,Z4112,Z731,Z731⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2483 u80 80) u108 108),Z3509⟩,⟨Z997,(R Z1870 u108 108),(R u120 Z2692 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u37 Z1912 37),(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),(R Z2165 u108 108),(R u57 Z3011 57)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4048,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u96 Z1537 96),Z2369,Z3337⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4135,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1755,Z2592,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1084 21),(R u37 Z1972 37),Z2850⟩,⟨⟨Z371,Z3973,Z371,Z371⟩,(R Z1313 u58 58),(R (R Z2221 u108 108) u123 123),(R u121 Z3137 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4080,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u96 Z1580 96),Z2400,Z3424⟩,⟨⟨Z925,Z4156,Z925,Z925⟩,Z1799,(R Z2646 u123 123),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u120 Z2043 120),(R u57 Z2923 57)⟩,⟨⟨Z429,Z4003,Z429,Z429⟩,(R Z1393 u123 123),(R u37 Z2287 37),(R Z3205 u128 128)⟩,⟨⟨Z677,Z4099,Z677,Z677⟩,(R u96 Z1634 96),Z2427,Z3488⟩,⟨Z971,Z1843,(R u120 Z2678 120),Z3689⟩⟩,⟨⟨⟨Z177,Z3907,Z177,Z177⟩,Z1194,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R Z480 u12 12),Z4029,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1493 85),Z2341,(R u64 Z3265 64)⟩,⟨⟨Z746,Z4116,Z746,Z746⟩,Z1712,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3517⟩,⟨Z1006,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),Z2804⟩,⟨⟨Z317,Z3956,Z317,Z317⟩,(R u121 Z1277 121),Z2170,(R Z3076 u58 58)⟩,⟨⟨(R u76 Z544 76),(R Z4053 u27 27),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u96 Z1541 96),Z2375,Z3352⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4140,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1761,Z2610,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R u120 Z2892 120)⟩,⟨⟨Z378,Z3978,Z378,Z378⟩,(R Z1335 u92 92),Z2226,(R u121 Z3150 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4084,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1585 96),Z2411,Z3445⟩,⟨⟨(R Z931 u81 81),Z4160,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1809,Z2651,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1456 21),(R u101 Z2307 101),Z3209⟩,⟨⟨Z694,Z4103,Z694,Z694⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2434,Z3496⟩,⟨(R Z983 u81 81),Z1854,Z2682,Z3708⟩⟩,⟨⟨⟨Z183,Z3916,Z183,Z183⟩,(R u120 (R u96 Z1217 96) 120),Z2112,(R u121 Z2975 121)⟩,⟨⟨Z495,(R Z4034 u27 27),Z495,Z495⟩,Z1510,Z2347,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z767,Z4121,Z767,Z767⟩,Z1727,(R u121 Z2516 121),Z3525⟩,⟨Z1014,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1940 101),(R Z2829 u56 56)⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,Z1294,Z2193,(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨(R u76 Z548 76),(R Z4057 u27 27),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1551,Z2382,Z3392⟩,⟨⟨Z897,Z4145,Z897,Z897⟩,Z1773,Z2619,Z3612⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z404 u80 80),Z3983,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1339,Z2234,(R u64 Z3162 64)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,(R u96 Z1589 96),Z2415,Z3456⟩,⟨⟨Z936,Z4167,Z936,Z936⟩,Z1814,Z2661,Z3658⟩⟩,⟨⟨⟨Z151,Z3885,Z151,Z151⟩,(R u85 Z1166 85),(R u120 Z2057 120),(R u121 Z2932 121)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u21 Z1467 21),(R u101 Z2317 101),Z3225⟩,⟨⟨(R Z719 u80 80),Z4107,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R u64 Z2451 64),Z3503⟩,⟨Z990,(R Z1866 u108 108),(R u120 Z2686 120),Z3715⟩⟩,⟨⟨⟨Z190,Z3943,Z190,Z190⟩,(R u120 (R u96 Z1223 96) 120),Z2139,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z499 76),Z4039,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1520,Z2356,Z3321⟩,⟨⟨(R Z773 u80 80),Z4125,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1734,(R Z2562 u58 58),Z3560⟩,⟨Z1027,(R u101 Z1898 101),Z2753,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R u120 Z2790 120)⟩,⟨⟨Z285,Z3949,Z285,Z285⟩,(R u57 Z1245 57),Z2160,(R u57 Z3001 57)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R u96 Z1530 96),Z2366,Z3327⟩,⟨⟨Z786,Z4132,Z786,Z786⟩,Z1752,Z2589,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u120 Z2840 120)⟩,⟨⟨(R Z352 u69 69),Z3969,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1310 u58 58),(R (R Z2217 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z564,(R Z4063 u27 27),Z564,Z564⟩,(R (R Z1575 u27 27) u32 32),Z2394,Z3415⟩,⟨⟨Z921,Z4151,Z921,Z921⟩,Z1796,(R Z2642 u123 123),Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1130 21),(R Z2032 u56 56),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2278 37),(R u64 Z3174 64)⟩,⟨⟨(R Z666 u69 69),Z4094,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1598,Z2421,Z3467⟩,⟨Z967,Z1839,Z2675,Z3666⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3902 u27 27),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,(R u85 Z1482 85),Z2336,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z735,Z4113,Z735,Z735⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3510⟩,⟨Z1000,(R u37 Z1873 37),Z2693,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u120 Z2794 120)⟩,⟨⟨Z305,Z3953,Z305,Z305⟩,(R u121 Z1268 121),(R Z2166 u108 108),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z541 76),Z4049,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 Z1538 96),Z2370,Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1757,Z2593,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z1973 37),Z2858⟩,⟨⟨Z372,Z3974,Z372,Z372⟩,(R Z1314 u58 58),(R Z2222 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4081,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1582 96),Z2401,Z3427⟩,⟨⟨Z927,Z4157,Z927,Z927⟩,Z1800,Z2647,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u120 Z2045 120),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1409,(R u37 Z2290 37),(R Z3206 u128 128)⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2428,Z3489⟩,⟨Z972,Z1844,(R u120 Z2679 120),Z3690⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3909,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u96 Z1213 96),(R u121 Z2100 121),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u76 Z486 76),Z4031,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1496,Z2342,(R u64 Z3267 64)⟩,⟨⟨Z747,Z4117,Z747,Z747⟩,Z1723,Z2488,Z3519⟩,⟨Z1011,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3782,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u101 Z1936 101),Z2806⟩,⟨⟨(R Z323 u5 5),Z3958,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1288,Z2188,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u76 Z545 76),(R Z4054 u27 27),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1542 96),Z2377,Z3353⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,Z1763,Z2615,Z3604⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1988 101),(R u120 Z2895 120)⟩,⟨⟨Z379,Z3979,Z379,Z379⟩,(R Z1336 u92 92),Z2228,Z3158⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R u96 Z1586 96),Z2412,Z3447⟩,⟨⟨(R Z932 u81 81),Z4161,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1810,Z2655,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1461 21),(R u101 Z2310 101),(R Z3210 u128 128)⟩,⟨⟨Z695,Z4104,Z695,Z695⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2435,Z3498⟩,⟨(R Z985 u81 81),Z1857,Z2683,Z3710⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3917,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u96 Z1219 96),Z2117,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z496 76),Z4036,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1517,Z2348,Z3317⟩,⟨⟨Z769,Z4122,Z769,Z769⟩,Z1728,Z2541,Z3543⟩,⟨Z1015,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1068 85),Z1957,(R Z2830 u56 56)⟩,⟨⟨Z344,Z3964,Z344,Z344⟩,Z1296,Z2194,Z3105⟩,⟨⟨Z554,(R Z4058 u27 27),Z554,Z554⟩,Z1553,Z2383,Z3394⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,Z1774,Z2627,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),(R u101 Z1999 101),(R u120 Z2908 120)⟩,⟨⟨(R Z405 u80 80),(R Z3985 u27 27),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1340 u92 92),Z2235,Z3166⟩,⟨⟨(R Z643 u5 5),Z4089,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1591,Z2416,Z3458⟩,⟨Z942,Z1817,Z2662,Z3660⟩⟩,⟨⟨⟨Z157,Z3892,Z157,Z157⟩,(R u85 Z1167 85),Z2059,(R u121 Z2933 121)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1470,Z2325,Z3237⟩,⟨⟨(R Z720 u80 80),Z4108,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2457,Z3505⟩,⟨Z991,Z1867,Z2689,Z3716⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,(R u120 (R u96 Z1226 96) 120),(R Z2140 u58 58),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z500 76),Z4040,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1522 u32 32),Z2358,Z3322⟩,⟨⟨(R Z774 u80 80),Z4126,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1735,(R Z2563 u58 58),Z3563⟩,⟨Z1034,(R u101 Z1901 101),Z2770,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3767,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1040 u92 92),(R u37 Z1910 37),(R u120 Z2791 120)⟩,⟨⟨Z289,Z3950,Z289,Z289⟩,(R u57 Z1254 57),Z2161,(R u57 Z3002 57)⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,Z1533,Z2367,Z3328⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1753,Z2590,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u120 Z2841 120)⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,(R Z1311 u58 58),(R (R Z2219 u108 108) u123 123),Z3129⟩,⟨⟨(R u76 Z593 76),(R Z4064 u27 27),(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1576 u27 27) u32 32),Z2395,Z3417⟩,⟨⟨Z922,Z4152,Z922,Z922⟩,Z1797,(R Z2644 u123 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3871,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R Z2035 u56 56),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z420 1),Z3999,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2284 37),(R Z3183 u58 58)⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1599,Z2424,Z3471⟩,⟨Z969,Z1841,Z2676,Z3668⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3905,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1182,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R u85 Z1487 85),Z2339,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z742,Z4114,Z742,Z742⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2485 u80 80) u128 128),Z3514⟩,⟨Z1001,(R u37 Z1875 37),Z2697,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R u121 Z1271 121),(R Z2167 u108 108),Z3052⟩,⟨⟨(R u76 Z542 76),(R Z4051 u27 27),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1539 96),Z2371,Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4138,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1758,Z2594,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u120 Z2888 120)⟩,⟨⟨Z375,Z3975,Z375,Z375⟩,Z1331,Z2224,(R u121 Z3143 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4082,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1583 96),Z2406,Z3428⟩,⟨⟨Z929,Z4158,Z929,Z929⟩,Z1801,Z2649,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),Z2046,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1419 u12 12) u27 27) u32 32),Z2299,(R Z3207 u128 128)⟩,⟨⟨Z683,Z4101,Z683,Z683⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2430,Z3493⟩,⟨Z980,Z1845,(R u120 Z2680 120),Z3696⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3913,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z488 76),Z4032,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1500,Z2345,(R u64 Z3270 64)⟩,⟨⟨Z748,Z4118,Z748,Z748⟩,Z1724,(R u57 Z2490 57),Z3521⟩,⟨Z1012,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2823⟩,⟨⟨(R Z326 u5 5),Z3959,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1290,Z2191,(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨(R u76 Z546 76),(R Z4055 u27 27),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1544,Z2379,Z3376⟩,⟨⟨Z894,Z4142,Z894,Z894⟩,Z1765,Z2616,Z3606⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u120 Z2904 120)⟩,⟨⟨(R Z400 u80 80),Z3980,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1337 u92 92),Z2229,(R u64 Z3160 64)⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,(R u96 Z1587 96),Z2413,Z3449⟩,⟨⟨(R Z933 u81 81),Z4165,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1811,Z2656,Z3654⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u85 Z1157 85),Z2052,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z446 65),(R Z4018 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1462 21),(R u101 Z2311 101),Z3211⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u64 Z2438 64),Z3500⟩,⟨(R Z988 u81 81),Z1863,(R u120 Z2684 120),Z3712⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3940,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u120 Z1221 120),Z2135,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z497 76),Z4037,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1518,Z2349,Z3318⟩,⟨⟨(R Z771 u80 80),Z4123,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1729,Z2548,Z3557⟩,⟨Z1021,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),Z1958,(R u120 Z2837 120)⟩,⟨⟨Z346,(R Z3965 u27 27),Z346,Z346⟩,Z1299,Z2195,(R u57 Z3106 57)⟩,⟨⟨Z555,(R Z4059 u27 27),Z555,Z555⟩,Z1569,Z2387,Z3399⟩,⟨⟨Z899,Z4147,Z899,Z899⟩,Z1782,Z2630,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,Z1378,Z2237,Z3167⟩,⟨⟨(R Z644 u5 5),Z4090,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1592,Z2417,Z3460⟩,⟨Z943,Z1818,Z2663,Z3661⟩⟩,⟨⟨⟨Z160,Z3896,Z160,Z160⟩,(R u85 Z1168 85),Z2064,(R u121 Z2934 121)⟩,⟨⟨Z465,Z4023,Z465,Z465⟩,(R u85 Z1475 85),Z2329,Z3257⟩,⟨⟨(R Z723 u80 80),Z4109,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2463,Z3506⟩,⟨Z992,(R Z1868 u108 108),(R u120 Z2690 120),Z3718⟩⟩,⟨⟨⟨Z262,(R Z3945 u27 27),Z262,Z262⟩,(R u120 (R u96 Z1228 96) 120),(R Z2141 u58 58),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z501 76),Z4041,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1524 u32 32),Z2359,Z3323⟩,⟨⟨(R Z775 u80 80),Z4128,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1749,(R Z2565 u58 58),Z3564⟩,⟨(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2771,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
