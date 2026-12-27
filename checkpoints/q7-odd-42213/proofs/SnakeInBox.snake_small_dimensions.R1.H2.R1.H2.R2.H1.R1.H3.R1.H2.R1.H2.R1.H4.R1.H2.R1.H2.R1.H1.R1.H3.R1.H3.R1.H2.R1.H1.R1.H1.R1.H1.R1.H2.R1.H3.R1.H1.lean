import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2612788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808194401632412) (lf 1153045214564909216)) (node (node (lf 110511187370119) (lf 100065759117336) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 13758963909) (lf 140203907735759)) (node (node (lf 46730922074117) (lf 1335363) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 6375989319) (lf 141304224686273)) (node (node (lf 1261025489527668744) (lf 131953610063926) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036613654) (lf 1008925627905638552) (lf 3178801))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 16912449643) (lf 53330676293661) (lf 53330676293661)) (lf 96114251522628260181950494) (lf 1612349146718330918)) (node (node (lf 95118293082253) (lf 10469269532) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 127007083520135) (lf 13577312605488510992432)) (node (node (lf 117110136316053) (lf 16107462768) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 62128917192781) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 139650862661696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107875993) (lf 68725987057693) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 106113677893785) (lf 1581121) (lf 16175145161)) (node (node (lf 113811198828687) (lf 10469965852) (lf 113811198828687) (lf 113811198828687)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 1024085)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 91880723694654925561987088) (lf 132505178546321) (lf 3178773)) (node (node (lf 51129237020685) (lf 1597560) (lf 51129237020685) (lf 51129237020685)) (lf 12819325083) (lf 52232909938719) (lf 3342663))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (lf 1351717) (lf 141300197695665) (lf 139104396091597)) (node (node (lf 1812111379) (lf 10604077086) (lf 1812111379) (lf 1812111379)) (lf 4094042157) (lf 6241787981) (lf 17181941948)) (node (node (lf 118208171532435) (lf 12080472116) (lf 118208171532435) (lf 118208171532435)) (lf 132503030800529) (lf 188022797295638) (lf 3227941)) (node (node (lf 846764701413228692) (lf 123159530176596) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557187741) (lf 122609976598687) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528793629) (lf 15033368672) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956091) (lf 15906709669)) (node (node (lf 110510650499205) (lf 13423018008) (lf 110510650499205) (lf 110510650499205)) (lf 88858040197222780681601030) (lf 14295867589) (lf 131407143362735)) (node (node (lf 83418980840616371454885892) (lf 14227767331) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 14966989007) (lf 1157564759124213952)) (node (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (lf 1396149973036613654) (lf 6376104027) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293649) (lf 16107110512) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 1908841)) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 114912455614661) (lf 132507192107185)) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 12396716465226540220432) (lf 3383707)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3408193))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 106113677861009) (lf 1441187619047702576) (lf 1080992019110232232)) (node (node (lf 44533509398537) (lf 10940039198) (lf 44533509398537) (lf 44533509398537)) (lf 385069) (lf 1695949) (lf 2089175)) (node (node (lf 47832446984199) (lf 11275272232) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849705) (lf 8855446076609906966672) (lf 3408153)) (node (node (lf 85837127537679366701088780) (lf 17047249022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 9664552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 9445602264933595545760) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (lf 4094009357) (lf 7315628109) (lf 69826438225983)) (node (node (lf 6715326495144419672198) (lf 138550545711156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136010772) (lf 999917878962077846) (lf 3309863)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 9371954918370892693662) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 35736342749201) (lf 131956831289446) (lf 35736342749201) (lf 35736342749201)) (lf 35738356146207) (lf 15570862244)) (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 56630687948871) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 13893165199) (lf 3195139)) (node (node (lf 119309428007049) (lf 117660629778496) (lf 119309428007049) (lf 119309428007049)) (lf 12819292311) (lf 14899962010) (lf 3408183))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 17046683768) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117039) (lf 66528037642281)) (node (node (lf 9961593105864873598982) (lf 13423050780) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10920940892388331929636) (lf 128107668906183) (lf 9445818464107210014896)) (node (node (lf 17044108140563) (lf 100066832859176) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605737) (lf 132506252353743) (lf 3326217)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495894168) (lf 53332690034719) (lf 3522881))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 1441187618913386528) (lf 1941739)) (node (node (lf 114910844690577) (lf 105563719991326) (lf 114910844690577) (lf 114910844690577)) (lf 1532077) (lf 1695939) (lf 1761463)) (node (node (lf 118207768879251) (lf 105565196386356) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 14497259716) (lf 3522841)) (node (node (lf 88521223397525) (lf 15436677222) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 123710025195679) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 138548129792016) (lf 22541666164741) (lf 22541666164741)) (lf 11342749829) (lf 565315) (lf 62129856897071)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 11879686285) (lf 14027432077) (lf 1720444884026638398)) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996881045) (lf 123709622509769) (lf 3506473)) (node (node (lf 122606218076311) (lf 123159664394326) (lf 122606218076311) (lf 122606218076311)) (lf 106115557073053) (lf 1585320401457348688) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 16107044971) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705567) (lf 61029942616135)) (node (node (lf 6198790635083801870468) (lf 10201530392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360903) (lf 118211393167559) (lf 62129856913457)) (node (node (lf 99516339658901) (lf 876579) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 8781650092566125265038) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 15772155968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 68725987057749) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 106113677910161) (lf 105015642808479) (lf 15638257833)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 101716705222823) (lf 8560262142083443769540) (lf 9445818463007429755056)) (node (node (lf 30238650343447) (lf 13423149096) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 132506252353741) (lf 3440913)) (node (node (lf 981886983952621714) (lf 1925315) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 69825498701903) (lf 3162439))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 303139) (lf 141300197744825) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850312) (lf 116558836432926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1925307) (lf 1925339) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 116560312827956) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607917) (lf 118761551593620) (lf 3440925)) (node (node (lf 103914654638229) (lf 1638520) (lf 103914654638229) (lf 103914654638229)) (lf 33538661785629) (lf 123710025097375) (lf 3539285))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 6641602578041397330052) (lf 1613893) (lf 110621361578709332567638062)) (node (node (lf 15944596496389) (lf 12885426211) (lf 15944596496389) (lf 15944596496389)) (lf 12684992653) (lf 1062963875027648652) (lf 141304359002305)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366241058964) (lf 123709622493337) (lf 3244331)) (node (node (lf 8191075032088930599054) (lf 131955757547606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971885) (lf 141302345490649) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1153045214564843680)) (node (node (lf 110512261111943) (lf 105563317338136) (lf 110512261111943) (lf 110512261111943)) (lf 56627600613383) (lf 14295834821) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 1597603) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 7449731143) (lf 141304224555201)) (node (node (lf 84122774184073) (lf 12214796342) (lf 84122774184073) (lf 84122774184073)) (lf 170428463505446) (lf 977398781112287384) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 35736342700049) (lf 16913358972) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 1612345848116068390)) (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (lf 8486322021408760414342) (lf 118211393151111) (lf 13577312605488510795824)) (node (node (lf 99516339626117) (lf 983075) (lf 99516339626117) (lf 99516339626117)) (lf 16040452239) (lf 53331750395921) (lf 3514795)) (node (node (lf 10404369013426366930962) (lf 1638467) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288703145) (lf 51132995575837) (lf 3326271))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 35738356260913) (lf 16175145129)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 1024053)) (node (node (lf 47830836371475) (lf 11275165736) (lf 47830836371475) (lf 47830836371475)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 3277077)) (node (node (lf 51131384569877) (lf 16912449603) (lf 51131384569877) (lf 51131384569877)) (lf 104466222637210) (lf 69825364418639) (lf 3162443))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 29139809902597) (lf 141300197695649) (lf 139104396091565)) (node (node (lf 1812127763) (lf 15771877406) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 7315529805) (lf 16980476092)) (node (node (lf 100615985488007) (lf 15772057652) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320616) (lf 188022327394326) (lf 3309861)) (node (node (lf 846764701413228684) (lf 126458065109076) (lf 846764701413228684) (lf 846764701413228684)) (lf 139101174472891) (lf 140202699514015) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 18144022437905) (lf 138553498501216) (lf 18144022437905) (lf 18144022437905)) (lf 35738356211759) (lf 15906414757)) (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 88859811084653856798556166) (lf 14295801989) (lf 140203773255855)) (node (node (lf 86321931657363) (lf 14228414548) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 16040730831) (lf 1157564758318907584)) (node (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 6241869851) (lf 3506485))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372703) (lf 66528037642343)) (node (node (lf 774704907479523460) (lf 105563585773596) (lf 774704907479523460) (lf 774704907479523460)) (lf 57727649128487) (lf 119310502125765) (lf 141303419347153)) (node (node (lf 6641530511650192507012) (lf 17046683683) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688745) (lf 123709085573321) (lf 3178761)) (node (node (lf 120407194837147) (lf 14362001475) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 1826911) (lf 3440961))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 123705863905425) (lf 1441187619047702560) (lf 1925227)) (node (node (lf 82209907429036952849072140) (lf 92369580261406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 385059) (lf 1679555) (lf 2089143)) (node (node (lf 84022336846697872777953286) (lf 138549740404776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783057) (lf 1744981) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 14228717652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 3293515))) (node (node (node (lf 1122313) (lf 15771762704) (lf 1122313) (lf 1122313)) (lf 11611218085) (lf 9445602264933595480224) (lf 1957999)) (node (node (lf 10403111059) (lf 139648580960286) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 6241755149) (lf 210015244632158)) (node (node (lf 7895918115861830975622) (lf 139650057355316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447589) (lf 123709622509781) (lf 3326247)) (node (node (lf 86441664369572614550798358) (lf 14228062292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 9371950412022486253726) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 53328528793617) (lf 15436021862) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956079) (lf 15839297700)) (node (node (lf 110511187435657) (lf 10201423896) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 56630687883271) (lf 1974385)) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 16040845519) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282290327) (lf 53332555817045) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 88521357598865) (lf 139654889193596) (lf 88521357598865) (lf 88521357598865)) (lf 140200686117023) (lf 1621361843598311464)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (lf 10920940888539839889416) (lf 128107668906181) (lf 8892402629997261095088)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 123709085573265) (lf 3178765)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 53332690001999) (lf 3547567))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 8264866511433774596240) (lf 106115691421881) (lf 1958123)) (node (node (lf 6493974569610265067656) (lf 10603749406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925293) (lf 1794255) (lf 139653413519542)) (node (node (lf 87421443301511) (lf 12080144436) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 14497259668) (lf 3244315)) (node (node (lf 103914654638235) (lf 1638507) (lf 103914654638235) (lf 103914654638235)) (lf 35738221912093) (lf 123710025162959) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 139647641436176) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 581699) (lf 69826572574799)) (node (node (lf 29138736029715) (lf 12080930868) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 15906480325) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 13423263798) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 123709622509721) (lf 3522857)) (node (node (lf 105014032031887) (lf 126458199326806) (lf 105014032031887) (lf 105014032031887)) (lf 139101174472877) (lf 1585320401457348640) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 16108052592) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672815) (lf 57731273252903)) (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 127005338427527) (lf 127007486189767) (lf 62129856716849)) (node (node (lf 117108525703317) (lf 1925155) (lf 117108525703317) (lf 117108525703317)) (lf 11745419407) (lf 1712209) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 53332555767837) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 123705863954577) (lf 140200551833759) (lf 132506789404873)) (node (node (lf 113810124972175) (lf 10469859356) (lf 113810124972175) (lf 113810124972175)) (lf 97318121824393) (lf 7969930299079227113608) (lf 1024121)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 123709085556881) (lf 3457297)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 1414164371881811994) (lf 53332689936415) (lf 3211591))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 141300197744817) (lf 16980517101)) (node (node (lf 7674638256168252833928) (lf 117658348077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 141304224653501)) (node (node (lf 118207768879239) (lf 117659824472116) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833297) (lf 1761367) (lf 3490077)) (node (node (lf 103914386137229) (lf 16913072252) (lf 103914386137229) (lf 103914386137229)) (lf 95509714830349899919622172) (lf 140202833862815) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 1368103) (lf 1459212463857246274) (lf 110621361574202983892762670)) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 5436465223) (lf 141304358904001)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 119311307448473) (lf 3260715)) (node (node (lf 8191210140627843104918) (lf 14362280022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 141302345441489) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 286725) (lf 286725)) (node (lf 18144022470681) (lf 15772418144) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244535) (lf 9445746397715736690848)) (node (node (lf 84122371432581) (lf 10201096216) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 117111478853765) (lf 140203773452495)) (node (node (lf 46731190509573) (lf 1638435) (lf 46731190509573) (lf 46731190509573)) (lf 4228259887) (lf 7449862223) (lf 1157564759124345056)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 170428463505430) (lf 1008925627905540248) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 53328528744465) (lf 17046683755) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 13208364209916567142438)) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 13577312605488242360368)) (node (node (lf 117108525670533) (lf 1335416) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715618958) (lf 62128917192721) (lf 3522821)) (node (node (lf 10404369013426501148690) (lf 1638595) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288703129) (lf 105180088500219139439820828) (lf 3350935))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 35738356162593) (lf 15638012073)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 647245) (lf 696373)) (node (node (lf 47832446984211) (lf 15771959336) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 8855446076609906966728) (lf 3211543)) (node (node (lf 51131384569869) (lf 16913031292) (lf 51131384569869) (lf 51131384569869)) (lf 1548349) (lf 52232641437727) (lf 3195211))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 10773096719422698307588) (lf 7121298999747529801888) (lf 16980484301)) (node (node (lf 1234000593027235859) (lf 131951999451166) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 4094009381) (lf 5436448781) (lf 140754468831420)) (node (node (lf 118208171532423) (lf 131953475846196) (lf 118208171532423) (lf 118208171532423)) (lf 8855234388183685070992) (lf 1540282755446259734) (lf 3211559)) (node (node (lf 846763051944411276) (lf 14227955796) (lf 846763051944411276) (lf 846763051944411276)) (lf 103916399665309) (lf 9371954918371161194702) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211743) (lf 15839592644)) (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (lf 88859811120685952352403462) (lf 7822338331541218279556) (lf 9372026984762366017710)) (node (node (lf 99516071190675) (lf 14362001443) (lf 99516071190675) (lf 99516071190675)) (lf 4228243471) (lf 14027448463) (lf 3162371)) (node (node (lf 101715631349909) (lf 13423345728) (lf 101715631349909) (lf 101715631349909)) (lf 12416639127) (lf 1558297154291458074) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631633) (lf 139654083887216) (lf 88521357631633) (lf 88521357631633)) (lf 140200686117047) (lf 62129454243881)) (node (node (lf 918828891648401540) (lf 10469531676) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112241161) (lf 128107132035271) (lf 141303419347121)) (node (node (lf 7822122132367603810436) (lf 17046986878) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622097) (lf 132505178595529) (lf 3211529)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 864792845495992472) (lf 53332690034775) (lf 3473729))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 123708011454617) (lf 11806208975238779502624) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 98966650126366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 10994736881380318609442) (lf 1794253) (lf 1892567)) (node (node (lf 87421443301523) (lf 139649252048936) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 1531274456545656852) (lf 3473689)) (node (node (lf 85837127663781805736280076) (lf 14362935382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 123710025195735) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 131951059927056) (lf 22541666164743) (lf 22541666164743)) (lf 99517145063557) (lf 9445602264933327044768) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 11274616867) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 14027432133) (lf 210015244632126)) (node (node (lf 7896026205551489900690) (lf 105565330604086) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 103916265447573) (lf 119311441764553) (lf 3375401)) (node (node (lf 86441664369572614550765582) (lf 138552693194836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138589) (lf 1843297) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 129757942939812)) (node (node (lf 110512261177481) (lf 15771828248) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707719) (lf 12027664488512300269574) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 15435874339) (lf 117110136283283) (lf 117110136283283)) (lf 11879702671) (lf 14966972559) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 53332555816989) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (lf 106113677910169) (lf 105015911309471) (lf 16175145191)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (lf 10920940892388331929608) (lf 128107668971721) (lf 9445818464107209818288)) (node (node (lf 47830433718291) (lf 11274838056) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 123709085556937) (lf 3211535)) (node (node (lf 837756402579759250) (lf 15436636262) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 69825498701911) (lf 3178821))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624773776) (lf 106115691421873) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 13087522846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532079) (lf 1925327) (lf 25233924200)) (node (node (lf 100615985504407) (lf 13087703092) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 118761551593620) (lf 3293467)) (node (node (lf 86322065875085) (lf 1925320) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311917) (lf 123710025162911) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12148121765) (lf 1614019) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 12214255651) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 13758931085) (lf 141304359002353)) (node (node (lf 18143619768341) (lf 116560447045686) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 119311441666201) (lf 3162411)) (node (node (lf 122606218076303) (lf 14362173526) (lf 122606218076303) (lf 122606218076303)) (lf 139101174472861) (lf 1585320401457250336) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342732817) (lf 983147) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672799) (lf 61029808136231)) (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298439) (lf 113812943986823) (lf 62129722499121)) (node (node (lf 99516071190661) (lf 1925283) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 62128917192783) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 12885884992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 68725987057741) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 123708011454623) (lf 140200551768223) (lf 132506789404841)) (node (node (lf 96217938911367) (lf 15771861020) (lf 96217938911367) (lf 96217938911367)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 991317)) (node (node (lf 30238247673863) (lf 117659019165736) (lf 30238247673863) (lf 30238247673863)) (lf 62125695639569) (lf 132506252353737) (lf 3522833)) (node (node (lf 33537319477269) (lf 16107724912) (lf 33537319477269) (lf 33537319477269)) (lf 12819341499) (lf 69825498701855) (lf 3227975))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 1351843) (lf 106115557171361) (lf 16175177933)) (node (node (lf 1204243) (lf 123155906297886) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 1679437) (lf 17181941996)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 52232641372183) (lf 3522845)) (node (node (lf 6936696433977169445004) (lf 17047289982) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3424599))) (node (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 56628003282983) (lf 1459208065340948484) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 548899) (lf 46731190542357) (lf 46731190542357)) (lf 15906218125) (lf 6376005711) (lf 141304358772929)) (node (node (lf 1261021641035644936) (lf 12214689846) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 123709622395033) (lf 3309867)) (node (node (lf 8191210140627843104910) (lf 138552827412566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905906333) (lf 1153045214564909264) (lf 3359079))))) (node (node (node (node (node (lf 286727) (lf 3178857) (lf 286727) (lf 286727)) (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 1153045214162190496)) (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137479) (lf 13490495621) (lf 140203773452463)) (node (node (lf 83417800140907063963435012) (lf 1638563) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 14027448519) (lf 1157564759124345024)) (node (node (lf 101715094462601) (lf 139650191573046) (lf 101715094462601) (lf 101715094462601)) (lf 170427993604118) (lf 1794139) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293657) (lf 17047576702) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 1071984270166769830)) (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 8486466157489704943750) (lf 13577312604388730732592)) (node (node (lf 117110136348821) (lf 16912449571) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 12396644407632502292496) (lf 3547567)) (node (node (lf 87421711769747) (lf 14227767363) (lf 87421711769747) (lf 87421711769747)) (lf 101716973658265) (lf 105181121531399715726917660) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (lf 123705863938193) (lf 11806208975238779502624) (lf 132506789159081)) (node (node (lf 44532435656713) (lf 10603487262) (lf 44532435656713) (lf 44532435656713)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 2089191)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 8855378520966094717072) (lf 3375385)) (node (node (lf 85835946946058649289785356) (lf 17046683715) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 69825364418591) (lf 3244363))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 10773132750418740527108) (lf 9445602264933595545776) (lf 16980484269)) (node (node (lf 10134659219) (lf 10604183582) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 7315497029) (lf 2089087)) (node (node (lf 118209782210711) (lf 12080578612) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 1540282755446259734) (lf 3227943)) (node (node (lf 846764701413179532) (lf 15772319828) (lf 846764701413179532) (lf 846764701413179532)) (lf 139100906021045) (lf 9371954918371161194654) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 15772467302) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 15839592612)) (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 1630279) (lf 8855513644349823500462)) (node (node (lf 117108257235091) (lf 14362632278) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 14966972615) (lf 3187075)) (node (node (lf 101715094446217) (lf 116561118134336) (lf 101715094446217) (lf 101715094446217)) (lf 12819292327) (lf 14967070875) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910173) (lf 16912449656) (lf 106113677910173) (lf 106113677910173)) (lf 106115691307167) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920688686960707141640) (lf 114912455614601) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 114912858284177) (lf 3227913)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 69825498701915) (lf 3506497))) (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (lf 123708011454609) (lf 1441187619047604256) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 100066161770526) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433773) (lf 1925325) (lf 1892535)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849681) (lf 119311307415701) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 15034024032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 140202833862875) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 9664659472) (lf 13745036271621) (lf 13745036271621)) (lf 12148088997) (lf 9445602263833815416992) (lf 62129856897103)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 15906513101) (lf 210015244501054)) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973625493) (lf 119311441764505) (lf 3457321)) (node (node (lf 88521357615255) (lf 139652204838996) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472885) (lf 53332690051153) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 139653412798566) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705591) (lf 1892455)) (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774343) (lf 12027736546106338197510) (lf 62129856913489)) (node (node (lf 86321931657349) (lf 15436374118) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 16040714383) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 12885778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 53332555767885) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (lf 123705863954585) (lf 140200551866527) (lf 15638257865)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331913224) (lf 128107668906121) (lf 9445818464106941382832)) (node (node (lf 17044108140551) (lf 13087604776) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446957) (lf 114912724066449) (lf 3293455)) (node (node (lf 981886983818403986) (lf 1925187) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124059) (lf 53332690001951) (lf 3195205))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 1335331) (lf 106115691421857) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 13423067166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925295) (lf 1794243) (lf 2072701)) (node (node (lf 118208171548823) (lf 13423247412) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 14295793812) (lf 3326235)) (node (node (lf 103914386186381) (lf 16107765872) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311901) (lf 140202833862863) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 86871619387416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148056197) (lf 1630403) (lf 110620845065368920025317422)) (node (node (lf 46731190509587) (lf 12215148598) (lf 46731190509587) (lf 46731190509587)) (lf 15906218149) (lf 15906480269) (lf 141304359002337)) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 123709622493385) (lf 3195179)) (node (node (lf 7010483411371519295630) (lf 15772336214) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 103915996946589) (lf 1585320401323032608) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 1925240) (lf 53328528777233) (lf 53328528777233)) (lf 96114251527134608856825886) (lf 1612349146718330950)) (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 118210990497927) (lf 13577312605488510992464)) (node (node (lf 117108257235077) (lf 16107044899) (lf 117108257235077) (lf 117108257235077)) (lf 12819226767) (lf 53331750412305) (lf 3449251)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 53332555702301) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 88521223381137) (lf 9371810785588751548590) (lf 128108608430249)) (node (node (lf 113810124955783) (lf 131951865233436) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 991285)) (node (node (lf 47830433718279) (lf 123156577386536) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446929) (lf 123709085524113) (lf 3391763)) (node (node (lf 33537050976269) (lf 983107) (lf 33537050976269) (lf 33537050976269)) (lf 12685107355) (lf 69825364451415) (lf 3293511))) (node (node (node (lf 11208351879) (lf 13422952464) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 141300197728433) (lf 16175177901)) (node (node (lf 1543675923) (lf 126454441230366) (lf 1543675923) (lf 1543675923)) (lf 3288703013) (lf 5436448837) (lf 140754468831420)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607913) (lf 188022797295686) (lf 3490079)) (node (node (lf 720662262378037388) (lf 117661971955796) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557187765) (lf 140202699612319) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 30239321546759) (lf 117111747322053) (lf 132507192058031)) (node (node (lf 29138736029701) (lf 1597475) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488437388) (lf 7449747535) (lf 141304224686305)) (node (node (lf 1261025489527685128) (lf 15772074038) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 1008925627905638600) (lf 3326251)) (node (node (lf 8191210140627843072142) (lf 139652339056726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a25ac4b50a89 0x157a51ac207081a 0x260251bc4910b66 0x1b8a51cc97b0c56) (w 0x209c3f94a3b878a 0xfdc1bd4a3d8e96 0xdea139c12304e6 0x1bba51fc12304da)) (q (w 0x10c416d4a41883a 0x19428c4427884e 0xc5c0dc85d903fe 0x1592521c2d50626) (w 0xe941ba4a458b6e 0x1f6a524c3ed148f 0x200c3114a4b907a 0x1e3a390c7df0e42))) (q (q (w 0x293e3a38a4d907a 0x294e0bd8a51870a 0x20d252ac5bd1481 0x5040bd4a57906e) (w 0x296e33686ec94b3 0x1b7252ec26f06f1 0x3a40da4a5f8cb6 0x292c3a341d183a2)) (q (w 0x1bba531c56114c3 0x29963ee871f1082 0x20ea533c1470709 0x54c00e4a69907a) (w 0x29942b04a6b829a 0x29be0a385c714db 0x29c62e984990ad1 0x29ce09484850aa9)))) (q (q (q (w 0x25a2522c13b1489 0x27b253ac9650cb6 0x66a53bc9e90cb6 0xe944994a79846e) (w 0x10bc16d4a7b874e 0x8d40cd4a7d884a 0x2a0613782c294ff 0x22644ec857b13d5)) (q (w 0x28242be89d89507 0x2562543c899150b 0x1b82544c9570af6 0x4842a94a8b8df2) (w 0x239c11e899c951b 0x20dc3d44a8f9412 0x267c52f899a9523 0x2a5641887c49527))) (q (q (w 0x2a5e4ce83a91291 0x227454cc3ef1515 0x2a764418a9b9136 0x20ec54fc83d0fdd) (w 0x2522551c5f51543 0x15ec4f04aa5874e 0x15e44e54aa7939e 0x2a9e5538aa98afa)) (q (w 0x1a923c4c8270f11 0x1be44ce4aab8c56 0xe52556ca2f1462 0x20dc3ea4aaf8876) (w 0x2ace32d860c9563 0x15ec4c74ab58906 0xe844b64ab7931a 0xea44984ab99266))))) (q (q (q (q (w 0x1f6a55ccab9073e 0x2aee2af8a9f953e 0x1ebc55ec7f90fed 0x1e1a560c5f5157f) (w 0x1b2c4b64ac39522 0x2a5e54b8898958b 0x29ec43e83a31105 0x11fe23f855094f7)) (q (w 0x15a2563caa512cd 0x15ec4ba4ac9893e 0x103c3774acb92e6 0x2b3e41e87a6959b) (w 0x52a568c6f70dc1 0x29343d3414b8e8a 0x22ca569c3830e8b 0xb6a56ac8a70242))) (q (q (w 0x109c4f74ad786a2 0x7e256cc90b13ce 0x19543714adb8456 0x24ec090892e95bb) (w 0x272c090895695bf 0x2b8e41e881695c3 0x2b964a7812112e9 0x2b9e4b3812113d5)) (q (w 0x1d6a574c65b0dc9 0x4844f7475b8e46 0x9bc1b94aeb92d6 0x259409089e895db) (w 0x1df43f687ca95df 0xdd2578c2cd098e 0xd7c2334af3822a 0x2bde24f801c95eb)))) (q (q (q (w 0x1b8257cc26906f5 0x1f5c2a64afb87de 0x166c0e487590e3e 0x8d4219846c8393) (w 0xb3438e877e8e3f 0x1dfe14a83948eb3 0xfec37047d78856 0x46408d895895fb)) (q (w 0xe844a74ad595aa 0xe6c4984aff925e 0x22a257fcaff074e 0xb6a580c8a50742) (w 0x20dc3c342ed85da 0x24944e0801c9607 0x2c1633086e49383 0x49c583c3fb06e9))) (q (q (w 0x2c2e14783949613 0x2542586cacf1075 0x2bda587c95d049a 0x9344c74af788ee) (w 0x97c1614b1193c2 0x209c4124b1384ba 0x2b2258ac7ab104b 0x1c042374b178b9a)) (q (w 0x17542b44b1986be 0x1ff641e87fc9637 0x1ac258ec65b0d5d 0x1df41664b1f8cb6) (w 0x8dc2ed86048efb 0x2aac571883a9643 0x164241dc66d0de2 0x10ec0ff41ad835a)))))) (q (q (q (q (q (w 0x2c8e5868a5a95c7 0x2c9639487db0ac1 0x2ca62fa8b278fde 0x235646488d50039) (w 0x2cae0ab815b02a2 0x243c4d68a6b11b5 0x29ac46c4b2b9656 0x23da535c9a91216)) (q (w 0x16d45944b2d8da2 0x191c1af82c49653 0x9041fa846e965f 0x2cce3a2844a9663) (w 0x155259ac03d0c21 0x24c0ca4b378906 0x2cee24585549673 0xe0a1c0c7450701))) (q (q (w 0xc442324b3d881e 0x2ccc1c14b3f8632 0x2a4441a4b33881e 0x2d0608b819c906b) (w 0x143c5a1c58f0bc9 0x18425a2c1ff03ee 0x85443b4b478906 0x1f7641387dc9693)) (q (w 0x2d362af8b4b9082 0x2d3e10a8415089d 0x21043c9c8270f25 0x2d4e377838316a3) (w 0x243bc88210e25 0x184417b866896ab 0xbdc1634b578c1a 0xb6a5acc66905e6)))) (q (q (q (w 0xaca5adc3e707f2 0x2af42fa4b5d805a 0x1ca43c7838696bf 0x2d862da855e8e53) (w 0x18325b1c1ab0b21 0x19943074b658cca 0x2da613a837296cf 0xfa61f483fd05b5)) (q (w 0x1bba1fec26f0c1d 0xf0421f4b6b9542 0x1c6a5b6c1ff03f2 0x1fe43f0471b8e3a) (w 0x1c3c3da847c8e3b 0x1ed626387c308fb 0x2d4a5b7c11106e9 0x112a5b8c5bd083a))) (q (q (w 0x17ca5b9c5f3157e 0x89c2f94abb9576 0x2dde54f85f296eb 0x1f843918797070d) (w 0x216c11688ac8e47 0x1d4639387508fc3 0x17da5bcc5250be9 0x1c4c0044b7b8a36)) (q (w 0xc4423347138e2a 0x6a40fd47158632 0x2dfe039817e96fb 0x1dca5c0c7591029) (w 0x1c9c3cc47738e4e 0xb6a5c1c3830f33 0x6a40f14b858526 0x1c9e393878c970f))))) (q (q (q (q (w 0xb323c6c35d08c9 0x1de41664b5596aa 0x1f1e3e384c68ef3 0xb6a5c4c3df05b5) (w 0x206a5c5c3f707ca 0x2e363fa881b903a 0x2d8a5c7c5f70d4e 0x20dc3a44b918bbe)) (q (w 0x1e4c59e47878f0e 0xbd41ba47938f56 0xbfe05082fe9727 0x17da5cac7ab089d) (w 0x199c3074b97947a 0x2e6e09c83889733 0x2e76113821b1155 0x225cfcab10e91))) (q (q (w 0x2e6a387c70f0e1a 0x10ac2324b9b883a 0x2e8e39185629743 0x1d343b7c81d0edd) (w 0x2423e870c974b 0x2964530856288fb 0x17ca5d3c1410e1b 0x86c2f94ba98b36)) (q (w 0x2eb609e817e9757 0x1d2a5d7c23908c9 0x2ec63d5874b904e 0x10341c44bb382f6) (w 0x16d45bb8b60976b 0x1f5654887d4976f 0xc3c33b84091701 0x1f6a548c6eb0dde)))) (q (q (q (w 0x122c30847db959e 0x11445d8817e959f 0x2ee607f81809703 0x35a5ddc1a703c1) (w 0x2a7c2fa4bbd8142 0xd6c06b4a9f8aca 0x2f0624184c2977f 0x25325e1c4830aa1)) (q (w 0x3b25e2c93d0b6a 0x2f260898bc7834e 0x34c06c80a30a89 0x2afc2fb4bcb847e) (w 0x2f3e04280d4979b 0x1e3e3c7883d0ed9 0x78241ec41d14dd 0x2a543f54bd18356))) (q (q (w 0x2f3a2e5c5cb098e 0xc6c0614a95813e 0x1fe43d78450979f 0x2e223fbc5f70fee) (w 0xbd42004b8987d6 0x2f4e13b837685eb 0x17fa1c0c381089d 0x19543504bd58baa)) (q (w 0x2ece5d9845097af 0x2f661eb821908a1 0x2f6e2e384150ddd 0x2f7635b84ef0d61) (w 0x3625efc2f30dbd 0x19b43754be18172 0x2f96413884097c7 0x2f9e1f78a231711))))))) (q (q (q (q (q (q (w 0xf861f083f105b5 0x66a1f8c8310f6d 0x171c52047b780b2 0x2fae1a6846c97d3) (w 0x2fb60fb85d1036d 0x1b7a5f7c5350c0d 0x2f944004bf18caa 0x200e40e880297cb)) (q (w 0x2fce0cd8033032d 0xddc1ba83bd05e9 0x2fd605c832485eb 0x108c214835905b5) (w 0x208a5fbc46908de 0x190435b4bf99496 0x2fe42b04bfb8a7a 0x2ffe38186e097fb))) (q (q (w 0xf0a600c42305b5 0x2d2c2b04c038352 0x30160d481e09697 0x27b2603c62f13a1) (w 0x302e35d8c098d7a 0x303632886df1445 0x303e4f4866d13c5 0xbb2608c70315f9)) (q (w 0x2d2c5f442ed8626 0x304e090855497d3 0x2260ac4ef0c0d 0xcf4439471b8e36) (w 0x2e40ff4c17945a 0x306e05980d89833 0x1bc260ec6410d71 0x19b42268b0d961a)))) (q (q (q (w 0x2e4e5c98376983f 0x36006800b02e1 0x307e2e38415183d 0x2f4a610c66d0d41) (w 0x1ecc3d84c23823a 0x309618883948f63 0x2f6a613c03903cd 0x14625a5c5c71696)) (q (w 0xcf44f44bdb8176 0x4c0b64c2990c2 0x2c096416d82de 0x209c400416f8026) (w 0x209e1be8b2c9003 0x2cb61f983e305b5 0x30962148c2508d9 0xe5201bc0370aa9))) (q (q (w 0x2c542274c2b8856 0x30be2bc8a8c985b 0x11ba618c63113ad 0xdd21f5c3eb06b2) (w 0x17c5e74c3387de 0xa8e12f82a2979f 0x1a3a253c477094d 0x194c346468f8ca6)) (q (w 0x129623b84a48d1b 0x29c2246c4750919 0x97c14f4a718ae2 0xa9612f82a4853f) (w 0x1a42150c25f0541 0x194433446918ca6 0x9e612e82788cd3 0x2922176c25d05d9))))) (q (q (q (q (w 0x193432c4a498232 0xa2612d82888cb3 0xa2a146c25b0519 0x11c423d428b84b6) (w 0x1256239849488f7 0x19e224bc473092d 0x193c33d46798c9e 0x19de32786768cf7)) (q (w 0x99a132c25904c9 0x58c3eb426784b2 0x2a5611f8a948faf 0x2f7a61ac1471769) (w 0x19445ac4bdf87f2 0x290e18a8a4296b3 0x2238cc7190011 0x1c5c00447118e22))) (q (q (w 0xbe392802e8013 0xb32072c73f01c9 0x1ddc16647178eea 0xb363bd82cc8e4b) (w 0x131a1ddc79b0775 0x1f14263473f8f86 0x1dde3e484c68eeb 0x131a3bdc7cb098d)) (q (w 0x1f942c644c78f9a 0x39641b80e48b1b 0x1d3a39dc81d0e75 0x1fe43af474f8ff2) (w 0x1d763d9875c8ebf 0xba39ec7b30e79 0x20bc3dc402f8f66 0x1c5e41787168f37)))) (q (q (q (w 0x1c4239fc82f0e7d 0x20c439247119062 0x1dd641887748e4b 0x1d82397c8210e5d) (w 0x20843b347619042 0x1ece41087bc8ecf 0x223dcc8211011 0x204416640099022)) (q (w 0x1dde4088776859b 0x1d5239bc7ed0e6d 0x1fb43df47558fda 0x1c663f687188f7b) (w 0x1e8a3bdc7ed0ef5 0x1e943ab47a38f4a 0x1dae3d2876a8eaf 0x72398c7a50e61))) (q (q (w 0x134400e47a59372 0x11d623a801c89a3 0x723dfc8ff0039 0x132c00e447788ee) (w 0x135e26b801c8997 0x723e1c9370039 0x26a400e47c5934a 0x1f2e4c5801c8f93)) (q (w 0x723e6c9c50039 0x26f400e47e59392 0x1fe64d6801c8fdb 0x72404c9710039) (w 0x221c00e4811936a 0x20864d8801c903b 0x72417c9550039 0x22bc00e483190ba)))))) (q (q (q (q (q (w 0x6e00d84da803b 0x136a41bc90309b5 0x5c26d40118022 0x136e48e8836802f) (w 0x1efa3d2c91d0f49 0xe743eb47bf84ae 0x1f0e47787c28faf 0x1f223e2c9070f89)) (q (w 0x23ec3e547c99216 0x1f3649487cc8f97 0x1fb23f2c92d0fc9 0x243c3fc47ed9242) (w 0x202647b88088ff3 0x2072408c9171021 0x244c410481d90f6 0x20be479882e9043))) (q (q (w 0x72418c8511061 0x4c521401d9146 0x299c3a28446906f 0x19045e04851881a) (w 0x6c4e0485d8a7a 0x221e50f8011002e 0x22be0ac814f08e9 0x23fe0ac814f1381)) (q (w 0xe12481c40d14cd 0x245e42389138f32 0x112a48ec26f06ed 0x9b41bb4937962a) (w 0x25c629885fc92ab 0x262e46b840d12e5 0x3002428c3d110a1 0x11bc234834b06ae)))) (q (q (q (w 0x26a6214846c934b 0x26964d28b2d0696 0x34a4d6c56d0aa9 0xdca4d8c313063e) (w 0x2e7c2a649b5807a 0x166c07e81811373 0x9f41418b54937b 0xd5c1a582da84fb)) (q (w 0x271609987128507 0x131a4e4c5af0ddd 0x1f22521c51d0a42 0x3e40c04b558222) (w 0x2f0656e86a6973f 0xa0a2d8c5b10be5 0x1142600c46b1806 0x193c3504c378676))) (q (q (w 0x9641584c398c9a 0x17745b14c3b84b6 0x69c0b080ec987b 0xa0c4374c3f8222) (w 0x1962620c925143e 0x17ca405c77b1016 0x16bc4e48c439542 0x4cc1c24c458b26)) (q (w 0x31263b78828988f 0x164c625c5af0be5 0x261c21988ce989b 0x10ac21688ea989f) (w 0x164c2d84c4f989e 0x3d4098817a8b63 0x31461cb83728263 0x1e72629c06b056d))))) (q (q (q (q (w 0x1d0a1eec3dd059a 0x165462540098012 0x13d627a80ae8e87 0x312e42c822d1155) (w 0x1c6262ac1270aa5 0x6c3e54c5781e2 0x1baa62cc011002e 0x9fc1c34c5b8ce6)) (q (w 0x4400b87e498bb 0x22406d4c5f944e 0x1f460d4c61813e 0x318e1cb84649837) (w 0x224008852f01b5 0x2840694c65813e 0x318a634c0b318cf 0x14842fb4c638856))) (q (q (w 0x106620c86ee98d7 0x4de036813702fd 0x21324e2c13d1389 0xe12636c245045e) (w 0x5945644c6f8272 0x31c6154817e9593 0x1e82639ca690ddd 0x107e1da841f059a)) (q (w 0x270263ac69d0bed 0x28c263bcc611836 0x5944e04c798d92 0xc1c378416182c2) (w 0x1cfc3e74307860a 0x28644dd8c7b8a52 0x31fe1cb837498fb 0x2d6a5fac43917e9)))) (q (q (q (w 0x320612f8653063a 0x602004c0090211 0x187a084c0710202 0x31fa641c5010a0a) (w 0x1d444164c8587de 0x32261f786de990f 0x322e1cb83ef06e5 0x2602216c42d08cd)) (q (w 0x32364c2896d0e02 0x1fa407a80f10b51 0x323e3e387770e26 0x270c4dd87011311) (w 0x324e32786ea9923 0x289264ac4090ddd 0x325e51089971532 0x326637a86f91335))) (q (q (w 0x32644d087011459 0x267c37d8a329933 0x1b5264ccc991456 0x195436e4c87990e) (w 0x17d427f86ea9937 0x37c0044c9d8b72 0x32860208474993f 0x1f325d6c06d1759)) (q (w 0x20a436a4ca38252 0x2e9415b4ca58ede 0x24a45f34ca78302 0x8bc0dc4be787de) (w 0x32a609385568373 0x1b52650c25d1941 0x32ae2288b15962a 0x32b609785ab0ad1)))))))) (q (q (q (q (q (q (q (w 0x1b7a62cc99918b1 0x32c61fc8caf8cc6 0x1df2659c6f50dc1 0xde265ac3290662) (w 0x5c3fc4cb787f6 0x32e64fb801b0022 0x108263bc22d18ed 0x2a8456647a18f42)) (q (w 0x32f608a8b369977 0x112a65fcc9515e1 0x602660c74b0f56 0x2c342274bb19762) (w 0x330e5268384961b 0x31fa662c4330de5 0x11aa663c3ed024e 0x19ac3754cc98472))) (q (q (w 0x4bc24785689997 0x5fc5278b9a999b 0x2d4452a4a4f8272 0x2e6e62186ee94ab) (w 0x310e2ca859f18f5 0x32ba5d8cbb1089d 0x1c4a657c2db16b6 0x4c609b81310212)) (q (w 0x201209bc3fb1179 0x16bc3e34ccf8f32 0x6c62f45af8b72 0x2afc2f94c5f944e) (w 0x2e965d2817e957f 0x17ca668c5230bed 0xd3416d4cd38b42 0x9741b9435986b2)))) (q (q (q (w 0x32c6658842699ab 0x335e0c08a3d0be9 0x336609381290039 0x1fb266dc34f01ad) (w 0x337650d801b002e 0x130266fc11508ed 0x45466c4ce180fa 0x330e2078cc299b3)) (q (w 0x13025cac74b1729 0x113a671c07d0a82 0x33962078cc30f4e 0x1baa4dac9b506e9) (w 0x19b4550c5f31542 0x33a605181e699cf 0x35a330c6610db9 0xdd2675c34f0172))) (q (q (w 0x34a676c1271716 0x10341c24cef8166 0x320c2fa4cf18272 0x4e420681ec9907) (w 0x102c142838283db 0x33d6143838699e7 0x13fe27f84fb0c3d 0x27c3e54c839906)) (q (w 0x33de06c80db0166 0x21e03d80870f95 0x33e606c803101ad 0x17d267dc33508a1) (w 0x4e45da45bb8b76 0x33f655e882a976b 0x2ba67fc4831825 0x340606b80d90062))))) (q (q (q (q (w 0xe525d4c2211751 0x4641ba4d03825e 0x181629586049a0b 0xc7c0614d078bb2) (w 0x134c2e881fb03f2 0x342e28784a69a13 0x3436046811d0339 0x343e32d86ff0db9)) (q (w 0x11bc37282f306c9 0x2cb41ac89a89a23 0x1a7a1accbf707c6 0x25025fbc7df1036) (w 0x2c9c2f94d138d9e 0x345633386de964f 0xe5268bc0670729 0x1c041ac4d198532))) (q (q (w 0x346e042819c86b3 0x66a68ec5250d4d 0x1e41198d1f82a6 0x348e33686f09a43) (w 0x11a2692c31706c9 0x1582693c3eb084e 0x15c0ce4d29828e 0x146c25e4d2b832e)) (q (w 0x24ba697c4791a5b 0x4a45e94d318d7e 0x2f965f286209a67 0x158269ac3f51515) (w 0x1740b54d378282 0x5ae0918bd280bb 0x34e611c828308c9 0x2f0a69dc03901a5)))) (q (q (q (w 0x15dc59b4d3d8aee 0x35062b585529a7f 0xbb26a1ca4b0ac5 0xc4415042ed8846) (w 0xbb617683729a8b 0x2da24d2c24f1349 0x96c1c14b6987ee 0x35260a085629a8f)) (q (w 0x154a6a5ca4d1045 0x26f26a6c551007e 0x26e40bd49bd8436 0x3f410d859b1373) (w 0x2d060458b409a9f 0x5ea6a8c0fb02f5 0x10342274d53844e 0x355e07e8ba69aab))) (q (q (w 0x356607e859b0a99 0x356e2da840f14c9 0x1f8a5d4c5b51751 0x1a0c3794d5d9226) (w 0x16dc1048b269abf 0x1afc4df4d61828e 0x155c24189a29ac7 0x2fe65fc86d49acb)) (q (w 0x34f44d14d679a92 0xde26b4c6bd134e 0x3040ff4d6b84ee 0x35be1d383749adb) (w 0x254a6b8c52b0bfd 0x1bca6b9c6bf151a 0xfd43704d758bae 0x9bc1d1837a9aef)))))) (q (q (q (q (q (w 0x35b62ec8d6c9af3 0x35ee34085e30de5 0x35f64118a4b1a91 0x35fe33383f30dbd) (w 0x354a6c0c65b0c1d 0x1b8a6c1c0ef14a2 0x48c6b54d858cca 0x79c01881949b0f)) (q (w 0x29840bd4031822e 0x2e6a530c563022f 0x2ce26c4c227081a 0x45c2b34d8b8466) (w 0x159e21e81fe822f 0x363611980910325 0x363e3d48ab11ab1 0x504239821b0e19))) (q (q (w 0x364610a85f28e1b 0x31ba6c9c339089d 0x103c52d4c6f883a 0x1d7e3af87969b2b) (w 0x4e4678840d03d6 0x36660a981fe9b2f 0x2f8a6cdc4830c19 0x19145a34d9d8b6a)) (q (w 0x26b26d0c26f1b3f 0x15b42a849ad8906 0x11fa6d2c4831b47 0x8945bc4da78ada) (w 0x36ae35e89be9b53 0x11926d6c11b0aa5 0x35cc4d34daf94fa 0x35cc2bd89a29ae7)))) (q (q (q (w 0x35ce4df8dab134e 0x35e26d5c8230da9 0x368c4d54d7987de 0x35a66b489be9b63) (w 0x1b826d9c7031aed 0x8346cb4db583a6 0x7ac3af83849b2f 0x305660a86e483d7)) (q (w 0x36de381824d0c01 0x2b226dcc2190895 0x163c3004dbb8baa 0x14d424084ba9b7b) (w 0x37061af86b89b7f 0x5a6e1c70315f5 0x127c6df8a71162e 0x19a258bc08102b6))) (q (q (w 0x17342c842fd85fa 0x36fe20784488cd3 0x1bca6e2c5cf0b21 0x15426e3c5090a16) (w 0x103c1c244ed89da 0x1a926e5c1411b93 0x1ff43114dcd8676 0x374620786ec9b9f)) (q (w 0xe12551caa30de1 0xfec5744dd3825e 0x375e29686b69bab 0x269a6ecc6290da9) (w 0x35964df86bd1aca 0x49c456870d1b61 0x254c2418d6501de 0x268c35e86bf134e))))) (q (q (q (q (w 0x26fc6b489af12de 0x25be1e88caa8e1b 0x6526b2c2210895 0x15ec67f4d698102) (w 0x1af44d389a319ff 0x254c4df870d110a 0x15bc2a9470d9ac6 0x1b2c4e349538242)) (q (w 0x36c638685b51ac7 0x2cda4d9c6cf1365 0x2040cd4ddb821e 0x2ba26efc1591bbb) (w 0x1bd436e4de18dfe 0x157a6f2c65b1bc7 0x2fe62398bf91b62 0x1b726d8c0970985))) (q (q (w 0x4341bb4de78dee 0x25c0cd4de984de 0x37b612181929bd7 0xdd26f7c1af0785) (w 0x196c3844df18732 0x37ce1cc891c8e13 0x1f222a7c54f0c21 0x279c00b80110036)) (q (w 0x37de21b8c029beb 0x37e6086811d0f91 0x9e256bc34515ad 0xfec45540418082) (w 0x2f6e2978bda9bf7 0x37f611482151099 0x1b8a5a4c2271691 0x6c40e4dff87d2)))) (q (q (q (w 0x380644a8011002e 0x5a1e0c3c1036d 0xe12701c52b0a6a 0x381e5268e058282) (w 0xbec704c3bd05b5 0x337217dc6e10dba 0x354266eca1b0022 0xf040fc4e0b840a)) (q (w 0x25c2bd819c8783 0x65c049857e9c1b 0x3174132457f8326 0x1de438c87610292) (w 0x145c34742658efa 0x13ec24b43238646 0x31762da85608d1f 0x51c3cb871d0ac1))) (q (q (w 0x2444764e0f94ce 0x384619f833b109e 0x384e3178df311d9 0x5640a78c230f7d) (w 0x3306660817a9847 0x2ec603983391761 0x385648a866d0c41 0x96c3208637123e)) (q (w 0x1aec4914e178c52 0x1ff470b89049c33 0x4a44aa4e179046 0x29ce2b68a729c37) (w 0x242270ec26f1915 0x1b2c4954e1f8d7a 0x24ac70b86d49c43 0x385e31489230d96))))))) (q (q (q (q (q (q (w 0x21e2711c33d1875 0x247c0398359049a 0x96412d8e230566 0x95c38189a5109e) (w 0x4743df4e259236 0xcc1614e27821a 0x15c5404e2984da 0x39c1c98e290f7e)) (q (w 0x249a1c9c3991c2e 0x95c5ad8a818d76 0xe641b989231236 0xe5418982be9c57) (w 0xe6470b8e2b051e 0x4ec5a543938726 0x37cc13783929c57 0x38b66428a808727))) (q (q (w 0x2fd44274e2f9246 0x188419383390cd6 0x208c3b987fd1876 0x38ac36a88c7105a) (w 0x38bc47c8c2310f2 0xe4c476825b072a 0x1b4448686cb1256 0x248c36789151c26)) (q (w 0x1acc30584bc9847 0x123c48f884f0a82 0xcec19c806b120a 0x1ff461d82b30c46) (w 0x1b5441688230ee6 0x38be476825904b6 0x385c7178e2d11f1 0xc444918e130726)))) (q (q (q (w 0x1b3c48a8377063a 0x2284103844a9c5b 0x249c4168b070f62 0x23e446386bb0daa) (w 0x308c20184290872 0x24541e28e131c5a 0x308e49186cf06ea 0x5ea716c53d0d65)) (q (w 0x2fd402e4e2f990e 0xc9c335884f064a 0x5f461d862100e6 0x208c3a887730ffa) (w 0xe4407386d5105a 0x308c077825b025e 0x23b436789150c5e 0x248c36881730726))) (q (q (w 0x23e471588c680bb 0x1741ca84290872 0x1b4448686cb1256 0xe46247806880bb) (w 0x387a5fac62300d6 0x17443c8e318242 0x1efa02ec9231846 0x24240948e33822a)) (q (w 0x308c02e82990d7a 0x2fd40c0405d9246 0x208c05e87510ffa 0x1b54463812f105a) (w 0x388412d8e2b1c5e 0x22843df82190532 0x23e40948127022a 0xe6c43c80ef072e))))) (q (q (q (q (w 0x23b4491862f00ba 0x1efe4918e1f0726 0x1efc5fac6cf1229 0x308e368890c8f7f) (w 0x308a407c7b3101d 0x1bfc58e47bf8f7e 0x38d632d8a809c43 0x247c42785410d66)) (q (w 0xc9c19d83390cd6 0x1dcc3fe8c3b0c42 0x248c12d882d1046 0x384c36a89051c6f) (w 0x1efc1c988ed1c2e 0x248c02e839711f2 0x2ad4484405d97ea 0x1efe35d86bd124e))) (q (q (w 0x18c448f89051c2e 0x2ad6491839311da 0x95c5c48e3118fd 0x2fd6491805d1236) (w 0x1acc260857d0e11 0xce442785410d6e 0x19b448f8bf511f2 0x1884482848f0cd6)) (q (w 0x1b3c49589150c46 0x208c3fe8e170d96 0xacc0358c3b064e 0x248c36a882d0ee6) (w 0x23b455a825904b6 0x1bfc54047098726 0x24442da86ea97eb 0x24ac335882314d2)))) (q (q (q (w 0x213c2a086b30cfa 0x96412d82b300e6 0x30ec19d891f064e 0x38dc48a882d0ee6) (w 0x21e448286d511f2 0x23b43848923156a 0x1ae45fa8e170726 0x23e419d891f0a82)) (q (w 0x241461d83271c2e 0x1c2443c8073109e 0x1b5441687730566 0x23b455a825904b6) (w 0x2a0233ec9230726 0x2f8c62146b99c4a 0x320c2fa85f31142 0x1b3c1018245122a))) (q (q (w 0x23f4377840308ca 0x208c53487fd1232 0x30ec193882b157a 0x1c2443c8073109e) (w 0x1b5441687730566 0x2ad412c825b1246 0x2e241cb839311da 0x24ac12b805d1236)) (q (w 0x1ae448885b50d96 0x1761cb86cb1256 0x1b5441687730cfa 0x248c1c988ed156a) (w 0x20b43b9805c8cfb 0xe4c4768ab50daa 0x38d448f405d9246 0x19f402e88f90676)))))) (q (q (q (q (q (w 0x1b5441687731876 0xe4c4768ab51246 0x188448a405d9846 0x19f603981808727) (w 0x30ea35cc6c91255 0x2452384c6310676 0x2a06476862f0d9a 0x2ad6314826f1b01)) (q (w 0x2fd612d8b3d0d71 0x308e3ca88030c41 0xa5c5ad8e2706e9 0x36aa621c2c30526) (w 0x385e59e8e13949a 0x387e1378b471c3d 0x2432712c629120a 0x96c5fa83870282))) (q (q (w 0x1af469e890897eb 0xe8c5764e35920a 0x247c31888ed1c6f 0x248a71cc3ef0cb6) (w 0x1c8c2b04e359c6a 0x38ee1f78aec8e47 0x11a271ec2751731 0x384c1c34e3f846a)) (q (w 0xc9c664884e9c27 0x1dcc1598c3b00e6 0x96412d86d5105a 0xfbc1d188ed1502) (w 0x23d4201840f11f2 0x248c486887900ba 0x2cdc5648e329503 0x24242d5856d14e6)))) (q (q (q (w 0x211c35e89050dde 0x23d45408d470f32 0x2a06491890d00ba 0x96c5408b71118d) (w 0x38d4488805d11ea 0x2dc61f78ae89503 0x1ae64868a810d71 0x86c0bd80ef0aad)) (q (w 0x24242418afd1142 0x38d448886bd120a 0x5041c387970e9e 0x23d449188790d72) (w 0x241235cc25b00ba 0x1efe36a86290f7e 0x1dbc4118709123e 0x247a484c795149a))) (q (q (w 0x2a0636a87bf0c62 0xce440a873100e9 0x12441598c3b0cf2 0x19e631786210c46) (w 0x1ff438486c7122a 0x2a0441688230ee6 0x2cf449586c9121a 0xe9447688f91212)) (q (w 0x96c35c8173074e 0xb2c12c8007000a 0x1ae602e88f51246 0x1c002825b0cf1) (w 0x20b43b982cb04b2 0x213a002c8230ffa 0x146c2a085f50452 0x15744828647163a))))) (q (q (q (q (w 0x96c31086230cd6 0x20ac55e88230ffa 0x50400288ed156a 0x38d448886c9121a) (w 0x1e641c3892b0d26 0x17447a8923105a 0x2dc447c87bf04b6 0x208c3df40059246)) (q (w 0x1b1c48a4007949a 0x2cf2002c92b000a 0x2dc447c800704b6 0x248c02e88f5000a) (w 0x241470f88ec800b 0x1b5431480078c62 0x9664918005123e 0x245404b826f1885))) (q (q (w 0x18c4315890511da 0x248c48d82570c52 0xb2e002891f0d72 0xc9c47c83ef08cd) (w 0x247c35c8c3b0e12 0x351c2018773000a 0x248c12c882d0f32 0x19e6165805d11ea)) (q (w 0x213c1488e271b19 0xc9c708833f057a 0xfec45082211956 0x246c12b83c516b6) (w 0x247c35c8e351222 0x96c1c3812f000a 0x19e4476826f0596 0x1e646a3840d118e)))) (q (q (q (w 0x23d44918259105a 0x38c46b7425980ba 0x248c33c88ed04b2 0x96471d88f884b3) (w 0x96635c867911da 0xb2e1f786b915d9 0x30ec201832708cd 0x20b43cc87731a8e)) (q (w 0xb2c4768a810c62 0x1ae402e88f507de 0xb2e4918005123e 0x247c5408c490e11) (w 0xb2c47c8923000a 0x504364890c800b 0x208c71286d48cf3 0x144768bf5149a))) (q (q (w 0x96443c82cb11f2 0x16491805d11ea 0x1a9c65586551475 0x96619f85250452) (w 0xb2e13786450c1d 0x293441186d51245 0x213c1938bae8d73 0x23b2484ce231876)) (q (w 0x231c4848a8195da 0x1dcc6a38403083a 0x24ac36a882d0f32 0x23d41f786f91246) (w 0x2a02484c00500ba 0x1b5441687730e12 0x2a06491890911f2 0x2f9255ac8010c41))))))))) (q (q (q (q (q (q (q (q (w 0xe4a58eca5b0cda 0xe4e12d866b0d0e 0x15742c4859f0b95 0x320c34d85f50bee) (w 0xa4c48a86210c46 0x100c05c8393064a 0x28d42258387118e 0x1ff455e88ed109e)) (q (w 0xcec19f87b10f32 0x20b4411882b064e 0x1b9c49186d51956 0x88448c88fd04b6) (w 0xe4c599892a8727 0x2d6c1fd88a10442 0x242447c8a81078a 0x23d448d825704b6))) (q (q (w 0x95e71a891100ba 0x208c3fe86cd1c29 0x248c0a086d5121a 0x103c47c83a510f2) (w 0xe4e02e88f504b6 0x23b41d3867910f1 0x1b5441687730e12 0x24ac37c88f91246)) (q (w 0x1ae46a383870726 0x17447a825b04ae 0x385c4954257800a 0x1c0437a892311f2) (w 0x23d412d8257123e 0x1c2a12bc00500ba 0x1471a89230f7e 0x96c59e8a4d1046)))) (q (q (q (w 0x24ac02e88f50882 0x241471c82ca80bb 0x247c491863111da 0x248a12dc0050e02) (w 0x17437a891f000e 0x95c314825b11f2 0x2d443764005800a 0x176279848c800f)) (q (w 0x249a12bc3a71b19 0x36ba002c0051c32 0xf7c576425b846a 0x109c5f542cb8746) (w 0xe4e69383eb1712 0x155a1efc57b166d 0x1a046eb43eb8906 0x19e62cb8c6a8b97))) (q (q (w 0x1a0603b87311485 0x504343cd5b18b9 0x1c261d48e3e8d73 0x2443dfc34717c1) (w 0x21e62bc8552909f 0x16a2450c5090c0d 0x16d45ba48c789c2 0x23d628d85f491db)) (q (w 0x158247cc6bf1245 0x123c25f48fd825e 0x1447c88f0920b 0x22166b98884800b) (w 0x36ea17ec4f705f9 0x1be46bf48f18ae2 0x24260908df891f3 0x2172486c57b1bb5))))) (q (q (q (q (w 0xe644aa485d8aee 0x245637a8dd49223 0x214248cc3a71bd1 0x8340f64851840e) (w 0x246e2ba8b1683db 0x2a4a41bc4d3106d 0x1934405491f9932 0xe4e37d83929017)) (q (w 0x2692491c6fb1961 0x88c5d849278e06 0x25561168cf69257 0x17a24d2c22f1801) (w 0x26922f3c5e709a6 0x25443745e987ea 0x20c4e049a59292 0x3e462b4a819292))) (q (q (w 0x301c49c4a93800a 0x11f6002847c962f 0x1b925bac281070d 0x14fc30344f389e6) (w 0x2f8609a85629763 0x5f25f5ca6302f5 0x1b2c5194bf58282 0x158261dc9851803)) (q (w 0x352c1c24c43826a 0x1dd43f585c89893 0x1fae0948cde8b93 0x1fac2ab84ab0aa5) (w 0x80411581b698af 0x5141c34c6b83fe 0x19ee185867a9907 0x143878741020d)))) (q (q (q (w 0x1d0608e8d1a820f 0x32c60a8810d032d 0x33262de85b713fd 0x332446d85b511d5) (w 0x337e35d8a1e9993 0x33de1d281211239 0x346e42585a110e1 0x51c693c5c70ac1)) (q (w 0x352e35d89fc9a8f 0x20c26b9c52513ad 0x21ac00b80110036 0x228645086009aff) (w 0x5040a28149020d 0x10ac1ce8394820f 0x36ee2b585509b5f 0x1a7c35282e31015))) (q (q (w 0x33ee1118cfa85c7 0x78418f82f91c11 0xc7e0fd8adb03be 0x7e256dc5bf0dd5) (w 0x4ec6934dd58476 0x4ec2e085609a4f 0x375e3e084968b83 0x142df85c315e1)) (q (w 0x14ec29980109bb7 0x37e633386dc9bd3 0x38262fa84e10be5 0x9f2548c0051521) (w 0x14387427d800a 0x1c4600287108e1f 0x1c4a38dc0050e35 0x1438c4713800a)))))) (q (q (q (q (q (w 0x1df6002877c8e33 0x1de23acc0050eb1 0x1438b4779800a 0x1c9600287248e2f) (w 0x32fa166c0050599 0x145784cbf800a 0x32d60028cb495e3 0x4c21eec00507b9)) (q (w 0x146474131800a 0x260028008991f 0x107a64fc005193d 0x144e2441f800a) (w 0x160028264938b 0x99638c87690515 0x231c708c7770fd1 0x385619a8af0918f))) (q (q (w 0x1c3c3954e1798f6 0x1d8a395c0770e1f 0x5045f54e198e32 0x2082711c0fd1c3f) (w 0x281400d8011002e 0x389e38d84c69c4b 0x112c22884051969 0x334e1108cd29c63)) (q (w 0x1b52719c6bd1115 0x188240cc819104a 0x1b5414088230ffa 0x9342b986069c6b) (w 0x2e1612f8b849c73 0x1f9c2d24e3b8c4e 0x12942b445a58e7e 0x1c440a547e78d9a)))) (q (q (q (w 0x38fe09d8bea8297 0xe641b94e41841a 0x2ce62ba8b389c87 0x39162d985ad0f8d) (w 0x2f4e08e839b17a5 0x10341c287451469 0x16662cc8d908e8b 0x121408f857b0ab1)) (q (w 0x36461cc8e1a946b 0x391e50d835f1289 0x1b7a724c6bf143d 0x1af450f4e4b8ca2) (w 0x116c35d8c0c9c9b 0x366a22aca1f08aa 0x288a606c6510c6e 0x39344f34e4f8d76))) (q (q (w 0x394e08c88949ca3 0x1ece3e387b3092d 0x279a5c1cb831059 0x395e0908e558d7a) (w 0x258a72cccdf1445 0x39c0ce4e5b8d7e 0x5643d24e5d8336 0xa041c14e5f829e)) (q (w 0x18ac3178e469cc3 0x398e72489629c8f 0x399672a86511b35 0x1afc5118c8912c5) (w 0x287c733c6510d76 0x39ae3808e4e9cd3 0x3952736ca1f1cd2 0x287c30b86490906))))) (q (q (q (q (w 0xac4130860f0c26 0x251450d862d0ca2 0x19242418e509cdf 0x27547328a1e8c93) (w 0x192630b86491ca3 0x1b544118a4b1a4d 0x289c0b189f711c6 0x39c36587a50da2)) (q (w 0x9e472f8c7f1c02 0x136426a84cf05a6 0xa044bf83950c5a 0x396a72fc27b128a) (w 0x184c50f8e5f04ee 0x192650d86510c92 0x39ba72fc75102f9 0x39b422a83270c92))) (q (q (w 0x287a22ac46108be 0x11543b788290daa 0x25147368a1b0c5a 0xa0415a44559cd2) (w 0x288c5f38e4a88bf 0x54c3d2464985ae 0x2f9c37c8e4a9cd3 0x399a736c2d71446)) (q (w 0x287c66f8a230df2 0x149440c8aaa9cdf 0x391c73387031c4a 0x13541ae8d7f064e) (w 0x289c33684cf09b2 0x11541af8a1b1cde 0x115666f8a1f1446 0x375a40cc1410e51)))) (q (q (q (w 0x18dc5074d7f8e36 0x1b3c507445588aa 0x115622a89d49baf 0x287c22a8e6513a9) (w 0x27546068e5488ab 0x391e32886dc981b 0x10630780410c19 0x157a737c1450ac1)) (q (w 0x4743d24e71891e 0x17c6354e73821a 0x6da73ac01300c6 0x1eda73bc119021a) (w 0x1845b6406380c6 0x504672406180ca 0x356c2b24065844e 0x31cc3d347b78b6a))) (q (q (w 0x19441fe4ce5889e 0x356e35f896307fb 0x352729ce531179 0x296c5074e79815e) (w 0x39f613687a49cf7 0x103c73fc6c9144d 0x2b0e56184489d03 0xdcc1bb81190801)) (q (w 0x2cf2741c2d905a6 0x3a1641687990502 0x1d2743c6cb144d 0x5242b1470f8e1e) (w 0x89c2274e898926 0xd8c32089d49d17 0x115416b82d3054e 0x88472944559ca2))))))) (q (q (q (q (q (q (w 0x115432289449ca7 0x1e9222ac9d51ca2 0x2d0672e8d211682 0x3a36085814d1b19) (w 0x3952747ca3b1955 0x10344714e918af2 0x1bcc36585db12fe 0x1b52749c6530806)) (q (w 0x1b444bf4e95905a 0x3a6613e82b09d2f 0x3942681c4031a05 0xaec1504e9b8c86) (w 0x15f44ea42bb80b2 0x3a7e3388af09d3b 0x1bc2729c2271ca5 0x16d40a0840f122e))) (q (q (w 0x1edc30e8b529d43 0x5042078ea10b6a 0xff61fe89448f6f 0x238c45e80911681) (w 0x854110889510d6 0x2d0610182270452 0x1c6255fcabf08a1 0x245c5664ea3975a)) (q (w 0x2f8a48bc40f0282 0x399c4cc4b4d969a 0x39ac4cc4ea5943e 0x39ae7528a1f1436) (w 0x2f22752c6410d65 0x194c7524ea782be 0x286c4ea84550ca2 0xa42758c8e9d53)))) (q (q (q (w 0x33c15a8181009e 0x16e419c8073019a 0x17dc2fa886b0b12 0x2af4754851b0a82) (w 0x20ac3a887730e7a 0x26dc32586d5105a 0x89c37a8a27128a 0x288c37f8a051cd6)) (q (w 0x225450f8a1b19be 0x18a4732402993aa 0xa650f89d50052 0xa466f86dd1445) (w 0x3a6c50d40298ca2 0x39963148d5a809f 0x396a014c04f0051 0x13e32886e307f6))) (q (q (w 0x10243764e6b943e 0x86473588bc9d37 0x15c45ea4e6b912a 0x3aa627d855e97ab) (w 0x1944755c3fb0dc5 0xf1432886e29d5b 0x20b43d88e6b08a2 0xcec50f86310daa)) (q (w 0x287c7278029128a 0x399e3818e669d5f 0x1cc2934eb1943e 0x3ad629f85fe9d67) (w 0x3abc4cc8eb11c9d 0x290a757ca05143e 0xfd43714eb18eb2 0x89c10d8999117a))))) (q (q (q (q (w 0x1a543754eb78ca2 0x1c2c5f38e628d2b 0x194416b8e470dc6 0xa42f686e70d26) (w 0x287c35d8eaf1446 0x3abe3288de69cc7 0x1b2c4fb8d3712fd 0x5045ba4d378d92)) (q (w 0xa043638a0e96eb 0x27dc4bf8141070e 0x398c51386cb0d92 0x225436a882d0f32) (w 0xa450f89450c62 0x4d409f871a9cc7 0xa45f18dd69d73 0x3a4e37b8e929baf))) (q (q (w 0x13e10c804f1179 0x3a5a733ce671331 0x37646ad4e979d02 0x375e5348dd69ab7) (w 0x287c7318d5b1046 0x289c207897f1bb3 0x375c4bf4e939d26 0x398c6ad88231c0e)) (q (w 0x289a6ebca1f112a 0x292c7498dd71a6e 0x22547318d5b1046 0x288c50f8e67143e) (w 0x375e63988229a6f 0x3a5c50f8e631ab6 0x27dc73386c9144e 0x288c5028a1f1a6e)))) (q (q (q (w 0x3a1a69bca1f0d76 0x2ff436a4d5b9bb2 0x22540a08a1f17fb 0x287c7328e629bb3) (w 0x399e39787789ccb 0x208c749ca6917c5 0x287c75dc6d51d2f 0x36c6a680ae9d7b)) (q (w 0x25411c83f50ada 0x146c43586e313aa 0x279c75b85f516f2 0x289c20e8e4d11c6) (w 0x2af474089990d92 0x1b546ec882b13ee 0xb4c6ad897f1cca 0x398c22a8651099e))) (q (q (w 0x225450f8d370052 0x348c74342d39446 0x37644bf86cf141e 0x208c53482d313ee) (w 0x34de0148a1f0daa 0x39fc50f8dd70da9 0x1aec73282d31a6e 0x303450742d3943e)) (q (w 0x16845d54c0d8c56 0x169427086a49757 0x26dc3258219088a 0x1a7a222c029112a) (w 0xcdc6ed84e109d2 0x104c204844508a2 0xa44db864b0dd2 0x20a440d882d0f62)))))) (q (q (q (q (q (w 0x16fc2e18a1f0daa 0x13c225444585a6 0x20b43d88445009f 0x289c50f88950daa) (w 0x194437183c50d96 0x393472387031332 0x2662222ca051446 0x169672387031cd6)) (q (w 0x72c0bd80e30349 0x3ab445e8df301de 0x1df43aa8e4912c6 0x10242d28451066e) (w 0x398c014864b0826 0x20b43ae87510f62 0x16fc50f88950daa 0xb4c3658a270b8e))) (q (q (w 0x266432886e3078a 0x11140278e470e06 0x1b8c38183c51332 0x281451186511c8e) (w 0x225436a882d0f62 0x372c4cc404f943e 0x391c37b8703144e 0x20b43cc804f12fe)) (q (w 0x288c44a8a1f0daa 0x1ec677404f940a 0x21ac0ed81130f4a 0x86411188e3117a) (w 0x225422a8203041a 0x365450741cb9cc6 0x112c3d38a690d9a 0x72c368897f081e)))) (q (q (q (w 0x35342a983c51332 0x391c2b586e30e06 0x1b245138e4d13ce 0xa4328804f13ee) (w 0x3a1a027ca051446 0x12c1c341cb8b6a 0x1cbc03b44458282 0xa9c4db864b1c8a)) (q (w 0x169601182d31cc6 0x167c397c1370dc5 0x279e32885210bee 0x5fc12c84450b49) (w 0x39b40a0899902f6 0x16d40e58a2712fe 0x20b43a8879905a6 0x3adc4f388291036))) (q (q (w 0x287c36a882b157a 0xa4511804f112a 0x392c364870a8397 0x1104740844b078a) (w 0x3adc01485ed0d26 0x2f9c37142d3912a 0x1b444bf82d31332 0x194416b81cb13ee)) (q (w 0x287c36a882d0f62 0x287c72d804f1446 0xa60148a1f181a 0x180c300853f0b05) (w 0x72e27086a6809f 0xa2169c4030895 0x1df2014ca1f0d76 0x65a2d2c4130812))))) (q (q (q (q (w 0x3a744ea8ddf1ce6 0x55411b80290736 0x2256014841511c6 0x208c53486cf1cf5) (w 0x2f9e44a8a1f0daa 0xf14435821d0895 0x1bfc35a8e4b0a86 0x20b43d88be71436)) (q (w 0x115432886530daa 0x225475688bd143e 0x1c0c32446b59332 0x28ec22448959446) (w 0x3a4453c4be78ca2 0xa404883a7143e 0xcfc4a2886b1ba6 0x1ec43cc8be70676))) (q (q (w 0x2f9e44a89991446 0x238a606ce95143d 0x30343cc8be714ce 0x288c35a897f081e) (w 0x391a35ac8951332 0x288c35a8a1b0dfe 0x27dc4a98e548d6b 0x1ad650f80290d6a)) (q (w 0x2f3c73982570541 0xe540ff86cf1cea 0x136426a82d905ae 0x225601481550736) (w 0x95c0c9807f0185 0xa41d384d505ae 0x13645b681fb1cee 0xb5c16c843f0052)))) (q (q (q (w 0xa472b8a1e8187 0x287c35d86b485b3 0x1ad650f8a051cb6 0x289c5028eaf1c9d) (w 0x38b235aca1f0d6a 0x281422a86510ca6 0xff2502c6b50c52 0x27545028a1b0c62)) (q (w 0x396c35a8629143e 0x29a456643fd943e 0x8cc44a46b59046 0x2de4672886b0806) (w 0x393a44ac3fd0052 0x88472988bd160e 0x1ad44bf839b112a 0xa419d8b4f11c6))) (q (q (w 0x20ac55e882d0f62 0x287c1fe8a270daa 0x39641f786e28d6b 0x179432886b51332) (w 0x156c26c84d50bda 0x1ad61fe8a270b6a 0x15042fa822910d5 0x3a9444ac3fd0a36)) (q (w 0x11543288653140b 0x1b544158abd0b6a 0x275450d8a1f07fa 0x299e4a286b5144e) (w 0x337c51187010c91 0x1ad450d8a671332 0x22543594649928a 0x194c50289d48d6b)))))))) (q (q (q (q (q (q (q (w 0x20ac55e84550ca2 0x283c75e8a1b0daa 0xff451385b50d9e 0x38544354895943e) (w 0x8cc2818e0919ca 0x30c1858b610406 0x238c5c186f11392 0x330c6a3840f025e)) (q (w 0x110464a889512fe 0x179401489b70c96 0x156c26c84d50bda 0x208c5348a4b0b6a) (w 0x289c36a882b157a 0x30e3248a1f07fa 0x30c4cc8cf71ca9 0x396c50f80290c92))) (q (q (w 0x191c35a40c3943e 0x136622a86510ca6 0x1cba324c6cb0185 0x258c1fe86510442) (w 0xcec50f86511d1e 0x194c6f18a1a8ca7 0x38c2329c0c30ca2 0x1c6438783c50452)) (q (w 0xac4130802506f2 0xa04744845f1906 0x26dc32586c7141e 0x1ec4061802902e6) (w 0x292c41687730f32 0x19244bf86d51046 0x286c19d83fd143e 0x393a35ac99905b2)))) (q (q (q (w 0x1cbe50f89450ca6 0xfec7468a3f1cd1 0x88472988bd04ae 0x225601483a707fa) (w 0x2bc43718595026d 0x192c2fa85f30a3a 0xff44f389b70ca2 0x16cc2d68af0826f)) (q (w 0xc1419b8405026e 0x26dc3258cab0896 0x2af44f3882d0f62 0x19244bf86d51056) (w 0x225451d83fd143e 0x194c12c894510d6 0x20a440d89630ca2 0x20b43cc890311c6))) (q (q (w 0x287c324897f0daa 0x12d406d413787fa 0x1e94136809f058e 0x3a34048825702a6) (w 0x8a45a088bd10d6 0x135426782030442 0xe9c1fe85ed08aa 0x39f474144b58052)) (q (w 0x21ac12b814d02a6 0x240c4718cab067e 0x25fc36a882d0f32 0x287c4cc82d90c92) (w 0x35ba267c029074e 0x251425a84cf078a 0x286c09b86b505b2 0x240c47189630052))))) (q (q (q (q (w 0x266436a882d0f32 0x4de50f864912fe 0xa9225ac6511bc5 0x9b416382bd0c7a) (w 0x3a34267c1530f4a 0x22f4435809104ae 0x115416b82210452 0x135601483a707fa)) (q (w 0x24412b814d099d 0xa41d3845505ae 0xb5e26c89d484af 0x2bc222ac59d19a1) (w 0x112c1828335080a 0x1ec44db864b1956 0x19244bf86d5105a 0x102c2274335943e))) (q (q (w 0xf2c1ea8759065a 0x16b422a84c7066a 0x95c43582d70b66 0x12d451182d909aa) (w 0x240c47181370e5e 0x20ac3d88799157a 0x192c4cc86d5105a 0x30c50f83fd136e)) (q (w 0x4de4b1864912fe 0x258c09b86bb1cd9 0x1c4a061c0c3143e 0x1afc06141378292) (w 0x24dc36a40c3943e 0x39544a9802884af 0x396c06189f7143e 0x146c25d4029943e)))) (q (q (q (w 0xb5e17586a68187 0x394216cc2291b25 0x1a92014c0290c52 0x1692196c50509fa) (w 0x6f4224433587a6 0x1c6c2498562837b 0x1bfc57e43cb9d72 0x157c28186ea87fb)) (q (w 0x1ddc3f485a688ab 0x144405984a6896b 0x37ea267c4bd01b2 0x1cc15b44d587de) (w 0x11bc38188dc89b3 0x16761f7839718c6 0x261447483971855 0x18f61fd8ad08b4f))) (q (q (w 0x7da324c02708f9 0x18741c4464b8352 0x349423546518dda 0x245447c85e90de6) (w 0x8bc21983ed0df2 0x1b2c4b545e98052 0xb343ce4653929e 0x1b2c4ee43db87b6)) (q (w 0x1b2c4b946b592e6 0x1dde04087cc8e5f 0x2c1a3cec65b1839 0x25e23d2c1190736) (w 0x2d7423e47e98d96 0x362a23ec6490502 0x1c0c237486b8afa 0xcec61c489587de)))))) (q (q (q (q (q (w 0x238e3658980917b 0xada49bca9b10fd 0x2252015c0230056 0x11a24a2c3a5049a) (w 0x105c37749638856 0x25fe0598068882f 0x25b24ccc3b50ddd 0x1de24dbc8a907ea)) (q (w 0x18524eac3330656 0x1de24f3c65b0c82 0x2c2203c4070822 0x325c4b0430d861a) (w 0x25a46f289648823 0x190430649f792d6 0x1a9a507c65b140b 0x13a40e544e789ce))) (q (q (w 0x72e1968589096a 0xcb652184e7098d 0x264a273c7031419 0x268250dc6f90dee) (w 0x2b12273ca1b09ce 0xa043124a1b8df2 0x288e31a860c943f 0xaca513c1450709)) (q (w 0x320c38d802d004e 0x25ac363895e805b 0x299e3338278947f 0x259254dc33b0d4d) (w 0x2d064af8a751446 0xb6a213c029084d 0xa453e42db8052 0xfa601483e894fb)))) (q (q (q (w 0x2d5a5aec0291715 0xa45c44b578052 0xf8601483e09713 0x2d6a596c0291659) (w 0xa40084b5b8052 0xa0e01482828023 0x6a00bc029002d 0xa4657401b8052)) (q (w 0x2f3e0148c649717 0xe4a5f3c02919d9 0xa449143938052 0xd6601483589247) (w 0x34e248dc0291235 0xa44934c0d8052 0xbb601482ec924f 0x2b5a17dc02905f5))) (q (q (w 0xa47014ad78052 0x30ae0148dfe983b 0xc7a632c0291bd1 0xa412d431f8052) (w 0x32be0148e3a84b7 0x99a014c0291709 0x11925c2c2b105ce 0x444174cd1864e)) (q (w 0x33b60b1839499bf 0x33be45486cb1189 0x212a692c40b0ef9 0x312e6258239045e) (w 0x34de13786430c21 0x337e00d801719bd 0x11a42378351084d 0x356e12e83769a73))))) (q (q (q (q (w 0x11926e5c643057d 0x2b5a6e9ca7d15ae 0x8d438f8d3907c6 0xea437c88f3119a) (w 0x248e4918af48e3f 0x2bd6008801b0f85 0x109c6ebcad708d9 0x1be469c83f307c6)) (q (w 0x335437c89229a73 0x9ac163492387de 0x2b5a12dc3a904b6 0x2b5a6ecc8950596) (w 0x376e23784690846 0xf8c5968ad71351 0x10f46af49a99bb6 0xdd46f1cb5b1bb7))) (q (q (w 0x37ee21e82da9bd3 0x54c05f83c103fd 0x37fe04f80428783 0x1df2701c6390c21) (w 0x18521e3c3c7079e 0x37a270ac6430cb6 0x10f43794de98dea 0x62c48285629c5b)) (q (w 0x8cc425418b825e 0x8fc42649058456 0x1b82482c905113e 0x3c46a4e3b87d2) (w 0x378c6594e478032 0x9bc7214cb38dea 0x39261378e029bc7 0x392e04b857d0331)))) (q (q (q (w 0x1dfa726c0b901a5 0xd5416d477f82b2 0x191c1608e4f8692 0x394e09d8e0a9ca3) (w 0x28472ac1a905b5 0x395e1f481e703c2 0x3ad272cc6cf1329 0x1b2c4984e5b8afa)) (q (w 0x10e421a82da9cc7 0x39963678a16886b 0x30a734c9371105 0x30e0c085f500d6) (w 0x1a2735c645097d 0x72736c291017a 0x39ce008801b002e 0x198465985df0bc6))) (q (q (w 0x2de273ac8a30dea 0xd1c1f44e778452 0x14dc05180db03ce 0xc7e0d3831e9cf7) (w 0x12f273ecb5b0dc1 0x5c57a4e7f89de 0x108e21182da95eb 0x30161f48c0505b5)) (q (w 0x382475c84fb098d 0x5d408085f5189a 0x374a0bac4730b6a 0x3a060f08dd38352) (w 0x3a0e12e8c8b1251 0xe540b1815f0f95 0x37c45ad828f0872 0x33b2743c8fb1222))))))) (q (q (q (q (q (q (w 0x2b5c1634ced852a 0x3a3613782cb0c8a 0x3a3e03f81530325 0x29f218fc14d063d) (w 0x1c26384846f06a2 0x3762211c4290845 0x15f46ef4dd999aa 0x35a62be8d689d23)) (q (w 0x33b4585815f1039 0x37c45c98b5b086a 0x21dc43d889b1222 0x1ed623887b49d2b) (w 0xc7a74ec6750dd9 0x10e4585431f8032 0x3ab613786109d4b 0x3abe2e885d919bd))) (q (q (w 0x14c637f85310c05 0x3ad621a8b7d05b5 0x391a33ac6750d41 0x36be00a825f1b5e) (w 0x391e44d8a5f112d 0x344275bc07f0f89 0x100c6684d11965a 0x55411b819699a3)) (q (w 0x58c0af89c09d7b 0x230407e88989d7f 0x185417e804281fb 0xbf65c686a48087) (w 0x2af42b081750abd 0x56409641758e3a 0xbd25c6c0e70016 0x2f8a17ac37516b6)))) (q (q (q (w 0x1584760c71d108a 0x2a0407383949d87 0x38a415f82c30626 0x9bc6f982a70c8a) (w 0x1b2c5184e29851e 0x2d6c71489d89d8b 0x38a64928a2f1bc6 0x2e62763c6c10d7a)) (q (w 0x3b1c4b34b9984d6 0xe644b34ec78d7a 0x2702763c6bd1d8e 0x3a02764c14d02a6) (w 0x221a57cc3ed15f2 0xb6a740c5330a76 0x206c3ef4df79bee 0x14145fb8d488fbf))) (q (q (w 0x14162e4850109fa 0xb1a2e4c5b70ac1 0x35225fbc6470692 0x85459347218e42) (w 0x239a765c1470b6e 0x17644434ecd9ac2 0x3b461fe8a2e9d9f 0x3422298c5d90a61)) (q (w 0x177c4434ed38362 0x3b5e57e88c09dab 0x3f46604ed98b36 0x3b6e44c83c507f6) (w 0x21ba76ec33f10dd 0x3644374edf844a 0x3b8e02c89c09dc3 0x183a634c07b18d1))))) (q (q (q (q (w 0x2d2a772c65b0c86 0x2d6c5764b4b828e 0x3b9e16182c70622 0x3ba613780970c8a) (w 0x3302775c92513b2 0x230407e8219081e 0xf141f783fb133a 0x1af44ec4eed9132)) (q (w 0x16ac64086f29ddf 0x2ecc19382bf0806 0x86466086f71c46 0x267446080fd1462) (w 0xf141f783fb1dda 0x28bc777864515da 0x22640a0826f0d82 0x284a640c6bd1306))) (q (q (w 0x2dec25c4eef8d8e 0x1d4423c848f0ff6 0x166c6a78d571de3 0x2e7446080fd1aa6) (w 0x2bb41f783fb133a 0x28242c089d90c8a 0x3bac44c81411902 0x28bc2ad89830a96)) (q (w 0x320676386bd0d82 0xdea775c14d1011 0xa92779c11916ba 0xcdc3534ef580ce) (w 0x9bc5898ee69def 0x3be618b86269dcf 0x17272fce5f0fc5 0xddc308860f007e)))) (q (q (q (w 0x1765ca8a58807f 0x2a7a634c35318d1 0x2a7e2d9851d0922 0x3bee45383f512a1) (w 0x320664086bd12cd 0x3f25cacb9502fd 0x9bc65bc0ef196e 0x221c0d68c769dfb)) (q (w 0x123c4378bdb0a7e 0x3524193833f0cd6 0x206c38e81cb0d3e 0x13841c287950f2e) (w 0x239c25a84dd09d2 0x28a45188a6f0b86 0x6ec1fd8de115a2 0x1af45048a2f0282))) (q (q (w 0x113a0d6c5890b56 0x1d6451481cb865e 0xf241e98de10f5e 0x3b6c28084c70e9e) (w 0x355c2d1817b1982 0x16240d688c10432 0x276477e88990282 0x6b635e8a2f1412)) (q (w 0x29be0a08d5d0ac1 0x2ac42a684791d59 0x33060a083850f22 0x226477e8a6f035a) (w 0x1af44ec8645145e 0x16242d18504835b 0x11e432a8e231372 0x184430782191452)))))) (q (q (q (q (q (w 0x2bf446080fd1dca 0x103c2068a310dee 0x28244ec8645035a 0x28bc13788990282) (w 0x360c52e41ad8d7a 0x6b41138a2f1db6 0x141635e88990282 0x17bc40d8ef715e1)) (q (w 0x2e9c70f874d0a02 0x19541bc80ef1aa6 0x37941fd8a290dc6 0x166c2cb85931182) (w 0x140611381410d7a 0x354c5d38ef11371 0x27643228501196e 0x28c428284050816))) (q (q (w 0x17b434382270b02 0x9bc3608a2f035a 0x26744c188990282 0x1c342ad854b0746) (w 0x1af46408ac71d8e 0x6b635e8967054e 0x2702280ce8311f5 0x9bc7724505821a)) (q (w 0x197424086148b13 0x26e62f18ed48b47 0x1a0c16283190de5 0x35bc1f38b5b1c9e) (w 0xcbc33a4319874e 0x29be33586268ceb 0x1a9a563ceb9098d 0x2702640c51b064e)))) (q (q (q (w 0x1b140d64cb7834e 0x355e2438610835b 0xa926aec1531dd5 0x58c3e64d6f8622) (w 0x10347074d8382be 0xc9c3524e0f8b6e 0xc2420f4e238a36 0x89429285f6883f)) (q (w 0x2df621b8b7c9d07 0x260c756c83d11cd 0x3b562e788869d8f 0x12f276dc20d02f5) (w 0x1f12775c06b091e 0xafa778c14f02b2 0x389a77bc25d04be 0x29ba248c4930922))) (q (q (w 0xcfc2274a6f891e 0xd1c16d4efd8452 0x16d4504435386a6 0x1b5c4ce8aad0e06) (w 0x3c0638c85a49dff 0x2e82781c6cf1305 0x13044ec4ba186ba 0x17d4035848f0a36)) (q (w 0x292c3f8818116c2 0x1f643e98ab10ea2 0x5cc2ad85ed0b02 0x2a1c30047d98a96) (w 0xa1c2498ba29e0b 0x27645438bee9747 0x17444434f079412 0x10146924d079a0e))))) (q (q (q (q (w 0xf8c53e8dd69a4b 0x1c2611a870907e6 0x282444c82371e09 0x375c7838d069baf) (w 0x226411b89d9150e 0x171c7204d079412 0x390633286dc9baf 0x1f92782c5b51d89)) (q (w 0xbf473b4f0982a6 0x1f2a17ec525067e 0x372273bc14d02a6 0x124c5304f0b8f32) (w 0x4ec76d4a61827e 0x97477289209db7 0x3c3653e84689dcb 0xada787c1491745))) (q (q (w 0x145c5b64f11864e 0x109a289c6890a26 0x2f7c53e451791f2 0x2dfa344c89508d2) (w 0x83c5f54895844a 0x89433e48f98276 0x8945bc8a3d16db 0x504140872296ff)) (q (w 0x397e72f85609e27 0x4ec2e3820517d5 0x1b428e8c8e9e2b 0x2c9c2fa8679189a) (w 0x1f8c3a8810102fe 0x16d42b08a4b0fde 0x17446de8590989b 0x3c3611e8f0c9b7b)))) (q (q (q (w 0x29f278bc0950f7d 0x198e36f84670cc6 0xe9478cc6c512cd 0x3c7635e8f1b9132) (w 0x3b3278fc1191865 0x11a42378bdf14fa 0x239a766c3ef124a 0x23047668d61046a)) (q (w 0x166c7818ecd9e3e 0x259c790cf1f1182 0x284c78e88990d8a 0x20f44c14f238d7a) (w 0x28c468388e70d9e 0x3c347634f258d8e 0x25142348bdf05da 0x934362896707de))) (q (q (w 0x1b1c5188f231412 0x1af450989251132 0xc4431342ed9e3a 0x1a9413a866b06ca) (w 0x123c32a881b0c1e 0x17c45db8b8f0fea 0xc9c0628525043e 0x14242648e78818b)) (q (w 0x270405981ff0bca 0x26d41ba80e91d92 0x24c1ab83c30366 0x2304062886f1882) (w 0x28a437c855b1492 0xfbc3818a090e02 0x3c0a062c45b0c6e 0x2924460845b9ac2)))))))))) (q (q (q (q (q (w 0x1c0c50480c511ce 0x292652488c0818b 0x29f44c188e71ac2 0x11926b0c9250846) (w 0x3c0a062c3ef018a 0x8d459388e7028e 0x28246b080c50406 0x18dc71e86bd0e06)) (q (w 0x29262cd8a48818b 0x27643628967018a 0x3c745098899035a 0x282477f86d7155a) (w 0x31635e82ed0e06 0x2304473859b08b5 0x1842120c241046a 0x3c92176c60d14ce))) (q (q (w 0x28c222dca090e06 0xe947904a678d8e 0x184222dc89908b6 0x1baa73cc48704ee) (w 0x21142f88ec78d2e 0x3c36525871d0fde 0xabc78ec0270a99 0x1fc413087731562)) (q (w 0x17c46bf83730ff6 0x1bbc34b867306fe 0x15840a28b610dd6 0x34bc2f846979e1a) (w 0x21145588abd0a9a 0x12840408697107e 0x3bc08689c1008a 0x284c73c8a0906ea)))) (q (q (q (w 0xc9c781862913b2 0xe941f78d6108ca 0x284c71e87031412 0x292431487011452) (w 0x252234bc7031412 0x282412086971dd2 0x116c3818aad1dfe 0x31444286d713b2)) (q (w 0x259c1d28a13124a 0x31635e88990d8a 0x906596867f163d 0x360222dc629163d) (w 0x24e234bc62904ba 0x18c445f46ef9862 0x25c589483f914a 0x18c444b4a49920e))) (q (q (w 0x18c44974b1f90fa 0xea477b4d2f92ca 0xa415f4d6190f6 0xb2c1378b9915ae) (w 0x21ec1d48a488053 0xd7c6b082408597 0x25043188a108483 0x121c1388e029283)) (q (w 0x31435e8a1c9493 0x2b5e4238be2818b 0x3c7c460859b1d99 0x380e6838eac9ac3) (w 0x259c78d88991ac2 0x1c541b24d618d8a 0x119c23483950492 0x47447f82750846))))) (q (q (q (q (w 0xd964928c851916 0x260c6b08a8b1461 0x3c6c362896706ca 0x226450e81ad15d2) (w 0x18b45748a2886cb 0x2a5c7748f188e2b 0xd9438a88ff9292 0x27644928899018a)) (q (w 0x123c69686a486cb 0x2cfc5b083270576 0x10ac1ca8ec108ca 0x205c336861702aa) (w 0x148423e42bb9d26 0x1f4c3f7854d0be2 0x23042cd8e930eda 0x5141ba80ef0232))) (q (q (w 0x3b045b085610926 0x11f650e81ad1292 0x239c15d86090dc5 0x17cc23c82030412) (w 0x1f4c3f7859b0a9a 0x1e9474980ef1182 0x11f44c18c851916 0x221478d86c512ce)) (q (w 0x1c0451489d91132 0x23fa15dc7031412 0x3bfc51482bb0c5a 0x27641b28701155a) (w 0x31436b8899124a 0x341c47340c58d7a 0x8d40aa8c248577 0x11f61f78f1886cb)))) (q (q (q (w 0x29b2062c6bd018a 0x3bc61947d38b6a 0x2a2e23e86e091ff 0x28c443852f18ed) (w 0x7840f381ab034e 0x5cc07780fd152f 0x1f8c3a8889510de 0xc9416d4b3f8ac2)) (q (w 0x1bac1e1827b0cd6 0x2cc44381ab070e 0x2d9c63b89c10a5e 0x38f454b836f0222) (w 0x86c46086371cf2 0x22544378b3f1c3e 0x1c743cc8751108a 0x20f42b088e70fc6))) (q (w 0x3c641cb89830282 0x314230845908c6 0x3bfc50989d9124a 0x2a2c55687031412) (w 0x4638dae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017640905964235219188644524998660),(3,170982581846078),(4,207993875794555023565875363844),(6,963870386419851397),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,626467786099205125540203012258),(21,10920940892388331790341),(22,556753465871342752221904209435695251767302),(23,130868728892618215167950853),(24,65288930955623952536486021),(27,972894627433619589),(31,8560244123285746786468),(32,1062977067489263784),(33,623994323909180582197724250245),(39,633893310382786279245698236561),(46,215421214167868895066453123092),(48,5152281744856110891827563379024007),(49,7969822193993922060423),(50,38386973832963681350451225),(67,7084310912915574169664),(97,479164099986032014745596246456036520828948),(98,9334921743859576209432),(114,1878015339741216787),(126,702645112807268373),(131,215421516141055859897210675204),(132,10330559509787811454981),(139,28412966809682178847457300),(152,983009019136208714960300400665),(155,119989097627488584571437060),(165,163424406791147737239764647940),(176,968361341193584760),(181,101167217746053),(182,963870386419859607),(183,954848893111279751),(186,8701468188776658409987367395074069),(197,6937158549382854093999577144295511),(214,761166618121920597),(220,65893578449967793822720146),(222,96716463925149483609071637),(228,240186059803931909357631078412),(229,11806425149670294937632),(232,837758051981418645),(245,28412044404924499362005014),(246,86441664383096057816621070),(288,5192923329041046992418833773699096),(299,4464580475937247166496),(300,911200337936751537397774688273),(301,4705996929728359232140798472691848),(306,252559716987521837668862312452),(307,1315079681447600132),(313,828761848849604741),(316,810742502202318980),(318,2150190453584585897409895756611588),(321,869296994543485073),(324,10846928735012546469894),(325,10847144907794660253702),(326,10847144912193109417990),(335,819750800968704134),(336,1035923583082487942),(337,1035927981128999046),(338,1035927981531652230),(349,1152987481747210264),(357,1044941227764768792),(358,1806001728584532012),(361,1441256888481579040),(363,111225344837124888237309997),(364,11806353092076256960529),(365,102266259734690),(369,61147003104704681136571173945312116802),(374,9335097444174803566724),(378,475426708082689690430409506964),(381,1153060605646979234),(382,34156213156237184156049425),(383,71333560125763489279221905),(387,1720444882952527919),(390,9961593115210722435078),(396,2854842515467903121233029404041251808250855560),(399,67101286662874168936267923),(401,131957436235919),(406,555401969594952438438998576675246869856304),(410,122106193731489567728967709),(425,837766848812695697),(428,76473450290564718738555040),(434,77378373727311667563585689),(448,19647332212727234408218646),(456,6124994650490130194503),(457,77077913200372033191690400),(477,1891545932383084570),(480,4503234736435614099234905578946695),(483,14905446628856040955950),(485,1012738319093439244299231444996),(493,307041168638452088749129302044),(494,307041168527758110209454997532),(495,117111478493332),(496,869298643609600157),(500,1139514621251829917),(501,14295834772),(504,3219781),(510,1139543211976859805),(515,14610298723676822274079),(520,567521729950777396),(523,1720444882952609847),(524,1720444882952609823),(527,311992928795602618697113722910),(529,869299743725289634),(531,1148524020670759074),(534,77380661164111953577566384),(538,860288145685758111),(546,11437373169105750794247),(554,14094852773211955454031),(557,9445872508952139661417),(559,89464348038150891925479432),(561,42040750337272841271112872749009731625),(570,887298196832829572),(571,896305396087570564),(573,178126521466949),(574,1139516821281374293),(575,118761551667401),(582,954875284611965060),(584,2150190460839210870385628521054212),(586,1468220762757849094),(587,1468229558850871302),(594,1035941177416278150),(595,1035945575865442438),(602,2515281263158786803703400460992540),(611,15053020595190753755202),(613,923326993851793540),(615,315820256148460409418912161102249963167880),(616,932334193106534532),(618,1139514621720789020),(619,986377388634980484),(620,89464347790445215033270289),(621,119860593524899),(627,1157564200911634496),(630,118761551700173),(633,1153060606586691772),(634,887303695062114436),(639,1612345848116158543),(640,824258248550875200),(642,6678410487348455309432),(649,5152323844489406599036548953661590),(651,1148557006153965730),(664,9335137992516180377759),(679,1044954424857100437),(691,77077212143019243320033422),(703,4543789653634645879776375574003857),(708,139104395632809),(710,1891563526716874778),(716,106390084249006641368277023),(718,626455997301522404234647830558),(721,1085495067304075428),(722,14905541226988472623148),(723,623980117149097099099533393950),(727,119688342092277903713206338),(728,12986944727088862855199),(733,12986944721041146249247),(736,1540281106178498585),(740,1540284404713381910),(741,77380661380308926490812592),(755,1144037465621446814),(756,5172640913693558607593921521639581),(770,77379554490087314904653984),(798,1148557008301367453),(804,2804215883863232159750),(805,57430876234641815261855886),(808,945879886450987568304639893526),(809,98964502659124),(812,1639378441399271468),(816,140754468872397),(817,5192923329039607952721351776944287),(820,123709756727450),(826,111225861386506744799698991),(827,13503521126143398363182),(828,12987016787981436035104),(829,13503584176538181550119),(830,10330361346455935025169),(832,153825244086824920865227695141825403731972),(835,4685909891719199383574),(836,42540427871878387091561147708734701727),(838,1144046262788341934),(839,1468229559052197894),(840,1144046262788145326),(842,14093884491596496093265),(843,139104395485289),(858,13422805046),(860,4685909891719199383577),(887,1080973873006977129),(900,633901771793477293746580349081),(902,1491011),(903,19948161548430509430849540),(904,1769950938648330244),(905,1787965337157812228),(906,77380587354580271904907305),(907,1751958533056086060),(908,1823994134176776196),(909,1842008532686258180),(910,3514711),(911,631425891714888518797667762206),(912,31435871731111196889497625),(913,423386197419933718),(914,1769972931565568044),(915,3547445),(916,227052842434582),(917,19948751844240868136501252),(919,17114398774),(920,3350793),(923,3318031),(925,3481873),(926,3547409),(927,14352044320389790793794),(928,65288783476248604302254213),(929,12987079838376621506589),(930,2398346975798534316054),(933,3449113),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,1842030525603495980),(941,3514653),(942,3547421),(943,2547999),(944,3252517),(947,3252519),(949,3350823),(951,3481897),(953,3547433),(954,14499618272979467206722),(955,76169742915970285777748092),(956,1783483730447679532),(957,14942340130748496445506),(958,1819512527466643500),(959,7010591510957722378375),(963,2531609),(964,3449141),(966,58337681405931763667304593),(967,2548009),(969,1445725303736819750),(972,3547447),(973,3187015),(974,9445872508950126600368),(976,120897230824728158263427102),(977,3350847),(978,1139511323186667673),(984,3547457),(985,262474119257666047147430658054),(986,3911115110478942609412),(987,38387195238940657437827097),(988,3252585),(990,3318087),(991,62870599741582824055120008),(993,756685010740740136),(994,109960961769604),(995,14610298737421724516418),(996,954843394345042004),(997,864771401797632064),(998,1134987379439861884),(1001,572010484828979222),(1002,2793793),(1003,869295344739147911),(1004,464183698668200981317467315449470528987156),(1005,2810177),(1006,3449175),(1007,3023191),(1008,725166955677581328),(1010,1143994578694602878),(1011,67103352950438944727810182),(1012,140202765713462),(1013,7859209291242790887558),(1014,1080944183911415920),(1019,29319845686888028388589600),(1020,963850593599782998),(1022,3383655),(1024,3449191),(1025,3481959),(1028,819735405523927094),(1029,37480722203628425615786028),(1031,3006791),(1032,1035908187637710950),(1036,1860034478551121945),(1037,3481969),(1038,684627416702812184),(1040,1008886589873487968),(1042,3449209),(1043,14429905059),(1047,810728206269186100),(1048,657604719426961424),(1050,3121473),(1051,557135889458790364289495687303),(1053,314473344153958015459305963568),(1054,69824827285535),(1055,8855193845888011018268),(1063,62870599741582824055185553),(1064,26296534901074886576562205),(1070,1085491219550249096),(1077,68009493660596985775947921),(1084,123709353566356),(1090,548888),(1091,119860593524856),(1098,10330613552982870114321),(1104,1153045214162182304),(1111,7268841412844082880644),(1118,13577312603838974795817),(1123,20605184100368234344513846969725632540),(1130,711649014467035166),(1137,140203839586358),(1142,106390158035981836829073433),(1144,1013428127148531847),(1146,1585381974309847072),(1148,3579091736495462227988),(1150,188026622558295),(1151,1139516820946329621),(1153,1396163717603188767),(1154,725163654659670032),(1156,815235655193903188),(1158,117111478493331),(1160,824258248953725061),(1161,238048428613654),(1162,1148557009375109277),(1163,4685896380920317272089),(1164,99517144965267),(1165,1013428127148482695),(1166,101167217844372),(1167,864760406010101824),(1169,77078356138407532338520233),(1171,76472859994754360032903313),(1173,2398355975300804935697),(1179,7121127828872801714200),(1184,8855473075661977755750),(1186,9335065917328211706009),(1193,118211795656857),(1194,4219216619733235869011128433573952),(1201,77378373745326616365760671),(1207,36573843258872980180303901),(1208,9445818456959444779215),(1215,59847953106111429574983815),(1221,900819991635959871),(1228,1720444882952626235),(1234,905298849701363728),(1236,633901771793477301443631530144),(1238,118211795820692),(1240,7047444454062500708488),(1241,12281757763),(1242,103366442524805),(1243,9334903781686459678748),(1244,1148540514217484408),(1246,3579051193653321211912),(1248,80273342496888),(1250,14647012062339038109700),(1252,1720444883154198590),(1258,14610330271413866733609),(1267,1139543210366369956),(1275,810717210481655860),(1282,132506990485700),(1287,139104395796676),(1293,1157565308945825846),(1295,108202919607636518030991401),(1297,132506990731460),(1299,1396163717401862163),(1306,117111478493317),(1307,1540287703919812687),(1308,8855473083358559150134),(1309,16980475965),(1310,2892057),(1311,98964503052340),(1312,1720444882952577055),(1313,123314603042287727034376258),(1314,12618009843414641926169),(1315,869298094323474580),(1316,127007083274373),(1317,3383639),(1318,3383607),(1319,38385424085766964454301704),(1320,154485544902678),(1321,2287643980713353723924),(1322,1400689309610598431),(1323,3416445),(1324,10330568524683647590420),(1325,1720444884228038718),(1326,103366241099924),(1327,17181942001),(1328,3800421109945612795911),(1329,154487692648470),(1330,188574767759422),(1331,15503179896),(1332,3383679),(1333,7822108621017824526366),(1334,572008835561537558),(1335,1044962118283944007),(1336,1013428127551529110),(1337,968391031363379333),(1338,1067452076055724084),(1339,1067469668241768532),(1340,68010047175512486482985096),(1341,833265441161150488),(1342,869299742987010207),(1343,65289115531152180200521864),(1344,7416248718502241697832),(1345,119305065365528),(1346,119307280253024),(1347,119305065463832),(1348,977380085454241844),(1349,1153060605780754517),(1350,118761551470745),(1351,725145517147291678),(1352,7748194939218750706909761958846508),(1353,14942159953224739758086),(1354,7674552683927042113669),(1355,4077229848987396795502692670775416),(1356,140204712665269),(1357,111225344855152482161532969),(1358,6678405971103772573720),(1359,34155954870289456265691158),(1360,4685968444013859799072),(1361,38387453493361538668937248),(1362,833265447134494760),(1363,119307280056404),(1364,123709622001748),(1365,111225640025578959729721392),(1366,1157494381789249600),(1367,9408668240539762811030),(1368,3416405),(1369,139104396050628),(1370,1896075923242672166),(1371,977386682524008512),(1372,833250047998476328),(1373,3579091739247999762464),(1374,3514721),(1375,29319919527907518755242016),(1376,1445708813008764960),(1377,1391648023146627120),(1378,140200617967670),(1379,2150158273491163044391430960373764),(1380,8191327264457543114887),(1381,977381184965869622),(1382,1720444882952658999),(1383,127557644353669),(1384,140204712927420),(1385,176475777458214),(1386,689132662241525788),(1387,1945624865596563550),(1388,7822288786995836600404),(1389,1720444884026613847),(1390,16980082797),(1391,6198795141428650868776),(1392,900804048113532980),(1393,77077212179048040338997390),(1394,6715303975492518330420),(1395,689132664657707060),(1396,140754468872380),(1397,9371635122109512581172),(1398,103366442524841),(1399,8855126288044705611828),(1400,262470492037476332793191841836),(1401,959370087072440467),(1402,981897982156013608),(1403,7933005284632488460420),(1404,3914960670149358478492977595654292),(1405,140754468479157),(1406,140754468380829),(1407,833250047327371304),(1408,6825997952930667626524),(1409,3416373),(1410,1153060609002676412),(1411,1139511872942481556),(1412,1139527816062607517),(1413,7010591510958125162646),(1414,38387453479834795660148768),(1415,6641553030194527731764),(1416,7822144650911939199040),(1417,1044936279962443912),(1418,21542936680),(1419,1035937876733272169),(1420,76473450290566917828976800),(1421,8302007728899599098006),(1422,4685981958661636341798),(1423,8855193843688987762712),(1424,77380661308242536426627225),(1425,1445725306958438462),(1426,227055460081686),(1427,3579091739247999451158),(1428,4685909891720205828118),(1429,689133764974657566),(1430,1139516821281816738),(1431,72845197092194933510815880),(1432,77380587377133459179020441),(1433,4685765761687045324832),(1434,127556503380101),(1435,118761551634580),(1436,64987179116064012466552977),(1437,118761551200389),(1438,1396185707835744294),(1440,7231934393004308873268),(1441,9371954918370892693659),(1442,5152286701149998147341654684778638),(1443,127557644656804),(1444,711652310518341665),(1445,572004985794387999),(1446,4685981958111276752966),(1447,11806488217657465503775),(1448,3137847),(1449,572008833883758630),(1450,64079746868077093224218708),(1451,1135039063063625924),(1452,623994324093810174514053849224),(1453,1139514621721690274),(1454,851279847053607069),(1455,1932097572764778528),(1456,1540300898059345990),(1457,122060488827037),(1458,139103791849668),(1460,101167217877149),(1461,194072325898302),(1462,10330613552982870097937),(1463,846777897163399315),(1464,1153060609002578101),(1465,29319919527907518889558048),(1466,11437445244293988294681),(1467,1544788004811014176),(1468,12987016787982039646225),(1469,1585381974309830688),(1470,77077212197062438848536726),(1471,34155733495824480477544465),(1472,19647258394216945212899336),(1473,207262103035942),(1474,6004316232610902849048475720794116),(1475,6936818032816711508108),(1476,869298644079460514),(1477,77380587593307341140115618),(1478,7822243731756700311687),(1479,279807093712985204193264795680),(1480,140202430685341),(1481,101167217877140),(1482,19647332181193240051105800),(1483,1265564827779727392),(1484,139103791587497),(1485,4685909895569302077472),(1486,864776896871931929),(1487,10330320812410021150725),(1488,477901681466904744458668204177),(1489,463918594066137095),(1490,1337586683192983560),(1491,3210048751038095368212),(1492,106390158035979087915786269),(1493,12987070831177568067609),(1494,10330424401798990340103),(1495,58337681405931764137058449),(1496,9445746394416194781329),(1497,19647258394216945212899348),(1498,11437274089914821238809),(1499,4685909894469454970912),(1500,10330415389651463372805),(1501,6936696435076882399379),(1502,62870636653085369849487502),(1503,72845455256526777146785932),(1504,111230510303786040438685744),(1505,14497259721),(1506,9371909852130196578344),(1507,716158662482231443),(1508,959354142341644435),(1509,39881383643390443131807643919503704200),(1510,1445708812874547232),(1511,539803519761609985081052635269),(1512,8080520668986331078804),(1513,100617461899397),(1514,8302003221451882365087),(1515,13577871053491706593328),(1516,11806479192864883712025),(1517,71939277553794800009076881),(1518,9445818464106941358256),(1519,1153060604975915181),(1520,1540278906014343187),(1521,1720444884228038750),(1522,1724939137402593318),(1523,7859141737249185743005),(1524,4685896380919645986838),(1525,3468379716618840883220),(1526,37389060829265809130654960225495433358),(1527,9445746394416463552672),(1528,140754468438125),(1529,7969822190145161576581),(1530,10330568524683177787400),(1531,72845197051657589062140040),(1532,544992736026746947),(1533,9445818464106471563440),(1534,544992735825420310),(1535,139103321989308),(1536,138550747054204),(1537,855787295844065437),(1538,626450254497965287935378170004),(1539,1035937873579024425),(1540,138552693194873),(1541,16913170553),(1542,477902286077402023408285507729),(1543,8855473099851636269140),(1544,1139534413736353949),(1545,972894630655205529),(1546,77380587521266241387331744),(1547,9372026932528314458153),(1548,67102393539577835217404049),(1549,62871559003799854343397511),(1550,1013429776953188487),(1551,2576145825245690521095919175467039),(1552,111225861386506744800010288),(1553,1400679964231917606),(1554,77378373727311667563593878),(1555,6936718953624775065733),(1556,8855391997672062066729),(1557,1139540459775082653),(1558,1697892797807722528),(1559,123709353795737),(1560,1080973869852729385),(1561,1139516820946329748),(1562,11437373174605322436639),(1563,11806425149670160670752),(1564,1657386792460812336),(1565,138546921832502),(1566,120410952949917),(1567,968373436358566035),(1568,869296994543140880),(1569,1540282755445891091),(1570,4685909893919564873760),(1571,1396149973036507155),(1572,207262103035926),(1573,725166955476254736),(1574,11602052046341594898694018008136207654134313304085),(1575,869299739899117598),(1576,869298094457921700),(1577,10921089541962830520356),(1578,118761551470749),(1579,7859218308338925453446),(1580,981897982156210240),(1581,1720444884227965007),(1582,1540300898059345942),(1583,1144034165945630846),(1584,62871559003799854209179781),(1585,58337607596435821894566047),(1586,1013429776952729733),(1587,53199119357155448965939336),(1588,52292277418492987725455495),(1589,4503234731298638596562915014361230),(1590,869283249304879120),(1591,1396185707164459033),(1592,84626615338612293112111126),(1593,227057674731582),(1594,106389641581193717604556832),(1595,515043811359123902082040602744),(1596,14429438072),(1597,277330608654923736974124138512),(1598,72539681652918763341316112),(1599,869298094457921684),(1600,13577744987886713667688),(1601,1396163716931960851),(1602,1139516820879220884),(1603,18858582120),(1604,1153060608667033781),(1605,1139516820879220900),(1606,9482446177196128600118),(1607,168797668150216573936684183442075429158916),(1608,1157493281471881280),(1609,210015244607582),(1610,1720444882952659003),(1611,815220810108985408),(1612,1157494381789184064),(1613,17181941869),(1614,14094897809208430420000),(1615,207993875794555024665588318212),(1616,108312969494662),(1617,76170185763930494244798588),(1618,19932323944),(1619,257506036793989633953746812936),(1620,117111143178397),(1621,4464580475937112850464),(1622,972895730300346391),(1623,71939646596761015184359593),(1624,65289927187903518518485139),(1625,77078356138423475055640735),(1626,14905446628855839596585),(1627,5866771765802279403640),(1628,981902380337037398),(1629,1589840493758914615),(1630,972894630990749843),(1631,519972560299795235629690440237428496515116),(1632,38551283412352363048983117469875118100),(1633,1860056469454905366),(1634,9445881514501053358239),(1635,959372835784401053),(1636,1144031963700273247),(1637,210022760964190),(1638,999917878961037335),(1639,2941239),(1640,7121289990347640266801),(1641,12987070831177568362525),(1642,103366442524835),(1643,29319919473846178935898120),(1644,959366236432547868),(1645,72845455265533976401526924),(1646,1080983771162443888),(1647,981897982156111924),(1648,70125667467947571359654023),(1649,72846340893919642727358599),(1650,4685896368825487982624),(1651,38387564200849228897681440),(1652,7564011834922329342097),(1653,72845455265533977341075596),(1654,7010591510957722427527),(1655,85770363125788),(1656,1396151622303997977),(1657,1396172513696210991),(1658,1396172513024851975),(1659,959372835650085017),(1660,7674638256168252850309),(1661,11806208974138261053457),(1662,3088737),(1663,117111478722713),(1664,515044718053547161499015979150),(1665,828762947890700311),(1666,846777897163399321),(1667,1153008923835105304),(1668,557139212270719285252192338054),(1669,1035950524204638342),(1670,65289410679069454651039877),(1671,16980517089),(1672,42540427909016588122503560222932730000),(1673,100616589066280),(1674,140754468438189),(1675,7342659926432953843847),(1676,7010591510958125006983),(1677,9297861653862831333392),(1678,111225344855152483302244369),(1679,65288783381672462371586183),(1680,7969822189595405721735),(1681,14093884491596093440062),(1682,14905446628856175190060),(1683,1540300897387798553),(1684,1540282755446136863),(1685,7969822190145161560199),(1687,8855247895680609230900),(1688,98967321780264),(1689,117110337872005),(1690,140204712665245),(1691,132504305967273),(1692,77078355922229801415622816),(1693,53198824209243672341971077),(1694,15101239497),(1695,123709353959572),(1696,123709488275604),(1697,227054990180374),(1698,1035925232349929606),(1699,1540300897387995167),(1700,1540278906014588953),(1701,138552827387990),(1702,14497259653),(1703,3579051193653321211926),(1704,10330415389651731947542),(1705,10330613566177009647636),(1706,11806208971389683367967),(1707,127556839047301),(1708,12544222866020157857817),(1709,101167217795220),(1710,6715330999293802741814),(1711,9445881516150320775343),(1713,12281954371),(1714,11806353092076257116189),(1715,4464580488032411901977),(1716,68009493665100585403318407),(1717,103366240927877),(1718,68009715161149554038136982),(1719,1035927981732978822),(1720,8302034751047723458720),(1721,1080973868241920017),(1722,9445881514501254799550),(1723,140754468479133),(1724,1139516820744904852),(1725,9445881516149314142367),(1726,1697904892972556313),(1727,30830486412040401280090116),(1728,139104396050596),(1729,9297983259302731743356),(1730,16980222140),(1731,103366241001605),(1732,314466089898014497342797111321),(1733,65289410566464070132859025),(1734,55616823417926319323906193),(1735,11843246591219194896409),(1736,959367338091946117),(1737,11806208975237504303121),(1738,14093884491596093202487),(1739,3468280650071825137689),(1740,67102393472023290648313991),(1741,129757943079113),(1742,14093884491596093464663),(1743,117111478624420),(1744,117111478722729),(1745,118211795820740),(1746,14430150857),(1747,118211795853513),(1748,12987016787982039588881),(1749,27649843304),(1750,118761551274137),(1751,7121267464103368245278),(1752,70125667467947571225632921),(1753,139103321989277),(1754,1153060603633574043),(1755,9335065933273479258265),(1756,11806208975238779346969),(1757,123709488275652),(1758,9445746396066468855967),(1759,11806488200064943972400),(1760,77380144848956864553558185),(1761,139103321989301),(1762,140202833830042),(1763,1153061706366836926),(1764,1396185707835744278),(1765,8892159402627806052516),(1766,111225344864159681416273961),(1767,1860043827621445670),(1768,1720444884026400823),(1769,32071438946930506450836585654959448219),(1770,68010268423848631332905102),(1771,4685864843626015825940),(1772,626465669077045732339084501152),(1773,9445881516150320652447),(1774,65289410679057909309161607),(1775,65289410679070554162667655),(1776,139104395993276),(1777,103366375415977),(1778,17114833137),(1779,140204713017569),(1780,5172640919437026175437630963179668),(1781,65289410679062857581273238),(1782,68008866462291280396451976),(1783,855787295844065427),(1784,846777347407683732),(1785,100617462030484),(1786,981901280825409620),(1787,77075957759925228714320029),(1788,17181941933),(1789,9408699767386824523935),(1790,711647912471830561),(1791,59243416400319521383055493),(1792,981897982155882520),(1793,77375938468815727088820248),(1794,1396163717401862169),(1795,1860034479021023257),(1796,1585320401457225760),(1797,10330415389101976133654),(1798,64382716314351885700243604),(1799,436896996973273119),(1800,12876304794493026664514),(1801,544992733207773206),(1802,1139543210030604452),(1803,152464114477142015958780054190553332850734),(1804,1319590975911280644),(1805,959367887847760005),(1806,1139516820879220905),(1808,9335137999664684212432),(1809,13577744987886713684072),(1810,1008926177124515936),(1811,262470492037476332790507159556),(1812,6789226077374068523128),(1813,572004985794191385),(1814,9445881514501053210783),(1815,4464580457792821968916),(1816,1000352269719158943043713048608),(1817,116558434082840),(1818,4464607518978239553577),(1819,106115490029737),(1820,9445746393866908999833),(1821,1153060604506030237),(1822,139103791653037),(1823,3468379716619243560980),(1824,17181941965),(1825,846777347407683748),(1826,119687567288493311217205314),(1827,1153005075812974616),(1828,127006747828393),(1829,68009493773195772754575508),(1830,53199193144132843315757192),(1831,1085469776657326242),(1832,596747854320938922644857962632),(1833,10330568523584068886553),(1834,6420241645857945133211),(1835,626450254129021398712042291345),(1836,105565398024256),(1837,8302034742798231740561),(1838,7969822190145161552008),(1839,3468379712770348843016),(1840,1396172513494884393),(1841,140199007273000),(1842,139650258681958),(1843,1193512179262144556),(1844,5608377720134768689176),(1845,7969898772232433639560),(1846,59848285192545700758487175),(1847,1540282755446136851),(1848,188029843783767),(1849,981897982155915292),(1850,77078356138400933590827036),(1851,7084265880767993774144),(1852,127556839186565),(1853,42040993758369691959087138203828887688),(1854,1153060604975890594),(1855,71637415024765417651994760),(1856,1013429776952729720),(1857,12987016787981905371153),(1858,13909417045358889328681),(1859,5131925054316298229132587529568320),(1860,1540287703248461831),(1861,11806353092076257017881),(1862,60755643707609416497119368),(1863,55616823422433217687486599),(1864,68009493773203469805756551),(1865,1860056472676524126),(1866,3732416507836414828874306842509336),(1867,1697926886091186270),(1868,3300654586388159899674493626128887334977028100),(1869,1720444884026400827),(1870,1720444884227702831),(1871,18777597050402363529304283675741339692),(1872,38387453493357689371549721),(1873,8215069155850231684807248299835396),(1874,6789226074075533926550),(1875,959367336615452819),(1876,1540282755446349903),(1877,139104060088477),(1879,8302039248048468779060),(1880,2292174757820739162940200808988716),(1881,831924723608170158328480210953),(1882,4503148070659668846165739286274198),(1883,7379458821943284801668),(1884,15089828501747556081668),(1885,4686017992406525075550),(1886,68010047175525681025196180),(1887,824246153117728888),(1888,1544804498760589406),(1889,4685981958111276752918),(1890,12281954424),(1891,14093884491596227657809),(1892,716156463525953656),(1893,3579082729298489434143),(1895,8302039255746660786296),(1896,8892344052960501661816),(1897,557139212270719283052967755910),(1898,9408852910117402280056),(1899,1153060604975448092),(1900,77380587323055073976361045),(1901,10330568530181138620436),(1902,648584324622852145),(1903,648584323548848153),(1904,62870636594528677679530000),(1905,752181411314696312),(1906,139099563647088),(1907,9335097437577800917128),(1908,76471974510504775121125529),(1909,8560226109437797523465),(1910,5131917625768224210786073381888022),(1911,17113743462),(1912,900820541056934020),(1913,55617266207344130883035289),(1914,1035937327917416615),(1915,1044936280432255139),(1916,8560329690578685386918),(1917,9334903780586948034588),(1918,11806425167262682431505),(1919,9482765930569507987520),(1920,2576128482901765028581510140182532),(1921,15503130678),(1922,824224709016805463),(1923,9445656291631885451288),(1924,76772656299278158145814654),(1925,1950128462002315286),(1927,56630687752199),(1928,10921269685947455537160),(1929,3800452665381587591193),(1930,4685864824934183936020),(1931,62871558999301202585575569),(1932,12080578645),(1934,12544200348018799616005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a59fc0ef06e9 0x100c4c187d38282 0x24946208c0d18c6 0x4b25b3c86f0472) (w 0x26d41ba81a9035e 0x239c5b384250786 0x5cc2a588f916fe 0x3c6447ccb3f025b)) (q (w 0x1c045148eff08c6 0x2ab406287031412 0x3c62231c6d71516 0xa44b34b3f8746) (w 0x252431f8b3f0d8a 0x11f42314b67924a 0x118e4ec8a1316ce 0xe1a5b3cdb301f9))) (q (q (w 0x28a43368c239846 0x3140a0828115d2 0x38fc5474c638e2a 0x108c09684690406) (w 0x249457482751452 0xe5c06288ff1916 0x239c5478962825b 0xe5c0968f050b8e)) (q (w 0x4b678c8c631306 0x23fe3658f131305 0x28242db85e911cd 0x16ac49280fd16ce) (w 0x1bcc3358c228bd3 0x5042db88e70866 0x1d3c52c49638b56 0xe244738797040a)))) (q (q (q (w 0x19ac37984030866 0x282460888c11846 0x23fc2d585e912c6 0xa040a0871502e6) (w 0x28c415386cb1306 0x4b60628f19025a 0x25243628e3712cd 0x504761412d825a)) (q (w 0x260c1cb88f88bd3 0x2cfc57645e98bd2 0x31478c85e91292 0x28a477f86d7155a) (w 0x4b43818a090e02 0x14f43ce40c588c6 0x31623e80c4825b 0x118e31886971241))) (q (q (w 0x6c00880170f89 0x2504367893088fb 0x31635e80c48bd3 0x17a234bc78706d1) (w 0x3c622f4c9470c56 0x12045b247158d7a 0x220c53d8ee88f0f 0x1aca3cec93311f6)) (q (w 0x1af44ce48f98692 0x2a444340c5818a 0x2a60f081e70356 0xb6a358c3110d61) (w 0xc7435848ff9806 0x258e13d8a6e8d63 0x183a537c4371bf5 0x14bc06a4b3f8c6a))))) (q (q (q (q (w 0x147e28f85f496cb 0x23fa5b3ceb902f5 0x23fe3718667086a 0x30462ef85e308f9) (w 0x3c02631c77b0b49 0x1ec419d844f0212 0x1b472f4d2d8ea2 0x2d446914d61827e)) (q (w 0x138c4054b519cc2 0x37ee036817e9a47 0xabc15b862d0519 0x104c3b485a505ca) (w 0x5dc22784510e32 0x31343d78771027e 0x5d403280f50202 0x31419d86d7044e))) (q (q (w 0x2fbc75741758b6a 0x201430f42af8c02 0x18b409a855d1a5a 0x9f609a827c989b) (w 0x373270fc3bd07fd 0x8fc0c94d239a46 0x397e19783c69c7f 0x1d1a730c7fd143d)) (q (w 0x1dcc0154ead9c0e 0x19be3378e9e9d87 0x120429b80a309f1 0x3b543004e9f8cca) (w 0x2a1c5d8886e9d9b 0x2764101820d0422 0x2b042284a879412 0x21bc1e285250452)))) (q (q (q (w 0x26e43328e9f0dc6 0x2b0c1b44ac18b56 0x121c59a81949587 0x206c54d4b35811a) (w 0xee01d84f49dab 0x357227ac3a10efd 0x19042d1477f82aa 0x22f631888bc8b47)) (q (w 0x248a6aec24b1cb5 0x1bfc09649238746 0x396e3158c20825b 0x1c3a22fc62f08bd) (w 0x22140a5470f910a 0x2d0636b8b408297 0x19226bfc4731afd 0xe8c746464988e6))) (q (q (w 0x37de5ae8df69d1b 0x3b4a6ecc3a31bb1 0xe9c7744ed38026 0x1c261d487089dd3) (w 0x1eca4d4c39d1351 0x321474347b388e6 0xf0600983c09d0f 0x38a274ac3991d29)) (q (w 0xe8c57c4e298732 0x144e342851295f3 0xa2248c4730921 0x193c33740298c72) (w 0x1a161178dd28cdf 0x39ea17acd5b05e9 0x13f47544dd3812a 0x2a5e1168a9689fb)))))) (q (q (q (q (q (w 0xcb2548cc931521 0x61c0c5432d88e2 0x62e0268648830f 0x31a2238c3ef1bb1) (w 0xe647434649845a 0xf0626983c098d3 0x2be2085c10b063d 0xe8c014431f845e)) (q (w 0x23fe1f488fe8053 0x12e2196cc390659 0x1d1a57cc479091e 0xfec6824dd98e52) (w 0x38062ef8e009a0b 0x296221bc4371715 0x1e43e24b8b94a2 0x97c5ad4e7b810a))) (q (q (w 0x3a1e24e84bc84bf 0x3b72767c5d11d9d 0x2b064dc8ac11d3e 0x1304313850d0d21) (w 0x128414b80691cda 0x153457c8bb680d3 0x196c7558f188a1b 0x1d445b6886e95f3)) (q (w 0x2ea428687fb0a82 0x1f6457c88c10b36 0x31411385b50c82 0x1f663678a128a1b) (w 0x339a286c50d13b1 0x1c2c3678a131db2 0x1604113850d1452 0x11042a5855b1132)))) (q (q (q (w 0x28242da89831e32 0x28a2286c0c51462 0x284c33689d9141e 0x2ac42a684790d9e) (w 0x8845d48aa10fe2 0x3c643d288c10b36 0x3b660628a310b6a 0x3b642868e291291)) (q (w 0x260c78c86d71412 0x230436b8ed08a1b 0x1432768c8990432 0x19b46bf4ed99a1e) (w 0xbac3504edd8ce6 0x206c780c4511dff 0x211c42187b11a5a 0x284c336862d0dd6))) (q (q (w 0x28745f581350d9e 0x3b64514833b137e 0x25246b08a31018a 0x3c644c186d71c52) (w 0x306475a48439132 0x12cc3094c19886a 0x306413a86671c7a 0x3a7c76785ff124a)) (q (w 0x361c75f44b38a7e 0x230443783fb0966 0x34b610182190446 0x1ff43d888171e01) (w 0x1574626861f100a 0x18b43368a610676 0x138c1758c6294c3 0x1ebc6e686a1089e))))) (q (q (q (q (w 0x2ecc3a6874f1036 0x19b43168a6102f6 0x1f642df85c30676 0x375c4738d2d1086) (w 0x287436b8e291292 0x28c478c80c5137e 0x3b64514850d1306 0x1412421c9d91132)) (q (w 0x8dc75e8bf31bbe 0x14162be839b02aa 0x2c34530c66d0fb1 0x1b5c71489490676) (w 0x28c420a8ed91452 0x143428288e7040e 0x260c42187a51182 0x239c2e380c51e32))) (q (q (w 0x260c5188f190a0a 0x14364ec88430a1a 0x31444c89171461 0x3b445c548438a1a) (w 0x1a1c504840f1e32 0x31444c8a310282 0xa6c77c49178a1a 0x38f44e083630942)) (q (w 0x308a5f9c6371cf2 0x3136140866d0c5a 0x2dbc63b8bf31426 0x21bc10c853f1182) (w 0xec419d892b00ba 0x103c1be84411292 0x1a1c5048dd711ce 0x31448b8a291dda)))) (q (q (q (w 0x22640a08f191462 0x103c5c54bf38a1a 0x1f7c3514b8b8282 0x189c24b866b1a92) (w 0x270419382b9008a 0x1e6c1bc811118ee 0x292472488070956 0x19141538a130c66)) (q (w 0x207a15ccaed04de 0x31da255c1411226 0x1a8c1938a970222 0x13a415c866d0956) (w 0x14fc2ff84b509c2 0x88c460886f1982 0x19145c582030432 0x28a47768bf3035a))) (q (q (w 0x16ac2e185bf122e 0x1a1c4738a091086 0x1b5c44c81411bae 0x103c78c89bf143a) (w 0xae651880c50a1a 0x782255c80f0ced 0xfec0188d69196e 0xc611b857d0232)) (q (w 0x357416a831317d9 0x36406a82f106c6 0x43408e89c10166 0x15f40498d8b0a7e) (w 0x32ec5d444b5846e 0x3142da8af91182 0x380a2e1c50d1462 0x28c42e18a090dfe))))))) (q (q (q (q (q (q (w 0x170e28682b902e6 0x211455e8ba91dad 0x282438585b5159a 0x3142208f190b86) (w 0x42343c50d1462 0x7c40d580a71ae2 0xc40f381e11d92 0x8dc2be811907f6)) (q (w 0x120429a84f88063 0x2704769801b0cca 0x2cd424d84a10156 0x19ac31b86271c7a) (w 0x296c376827b1426 0x1e9c5268a690706 0x12d4437821d089e 0x28a419d8441081e))) (q (q (w 0x15f44928ee91292 0x29e01888c1046e 0x61c52d86371425 0x1e5c3cc871d108e) (w 0x3b241c284871a1a 0x15f411b80a7025e 0x28a441e88e70d0e 0x103c78c82b90b86)) (q (w 0x276451880c50a1a 0x1abc33f8b5a814f 0x9dc246853909e6 0x1bfc31a8b3f0c1a) (w 0x333c31140ab8cb6 0x29a0c3c2810706 0x50415d42b99bca 0xae451442bb828e)))) (q (q (q (w 0x123636589828573 0x1bdc15d44b5814e 0x10f463542bb9412 0x199c4438df70182) (w 0x2df408584f70356 0x2b040f381e10dc6 0x230408c83fb0456 0xf0a279c9250b36)) (q (w 0x18b477743c38366 0xdfc0c582b489ef 0x1dcc558844f0a9a 0x17cc3fd87f10f62) (w 0x137446082211576 0x51419d89b91582 0x13dc062812f09e6 0x51c47381411132))) (q (q (w 0x62e78c80a70572 0x10141e980250009 0x114467982b50562 0x1ec43cc8773089e) (w 0xa0411085f30ff6 0x101417283dc800b 0x113c2288cf30562 0x1fec3d887990ee6)) (q (w 0x159a1bfc2810be6 0x2a5c3338363062a 0xdfc114886f0dc6 0x230408c83fb0456) (w 0x62c3638a13000a 0x287436b84f309ee 0x3c641b38441137e 0x4bc4a4833b0d26))))) (q (q (q (q (w 0x22640a388e7028a 0x276425a82bb0282 0x1606282b9014e 0x205c2a6802d0659) (w 0x1ff43cc87731562 0xa0431188050ffe 0x13cc27b86c71426 0x142ae85b30b5a)) (q (w 0x52447388990576 0x4bc25a81470282 0x27640538f19137e 0xae406289490676) (w 0xfec08c8d6a800b 0x166c27988c11d92 0x62e1408eee805b 0xac215dc0a70e46))) (q (q (w 0x284c14083158c5a 0x19e457882e50d8e 0x1014205876f0ff6 0x1745d9874d0ea2) (w 0x26fc50e82271aa6 0x8a433c405d8676 0x9439887b500ea 0x153415a82b1065a)) (q (w 0x2ac43b7881b157a 0x2e8c3c887950f2e 0x1b1c5098281070e 0x17444c84f7005a) (w 0x16dc2d985ad11ce 0x29c78c8a1d0576 0x3144a4833b13b2 0x17625a80050572)))) (q (q (q (w 0xe1a15dc21902f5 0xaec3a38a4d0316 0x144a480c51a0e 0x1bdc57e88c1096a) (w 0x3c64053805d1412 0x22645288eda8317 0x111c1e28ad0865b 0x2a1c1c28a4d0f4e)) (q (w 0x1bdc0c588e7081a 0x1425a805d1412 0x29c06289490676 0x1b5c71440058572) (w 0x504774889880bb 0x1744c189d9124a 0x186c6ec418b9e32 0x284c1138d53174e))) (q (q (w 0x249477486c71132 0x6b402e898313b2 0x3c640538a1d018a 0x3bba15cc0050316) (w 0x1d1c52683870c36 0x341c10c82bb174e 0x3140d6805d1306 0x2304002818b143a)) (q (w 0xae450486f715fa 0x3ba2053cf19014e 0x239c206832d124a 0x1744c1818b014e) (w 0x3c6406289d9000a 0x1761cf8358800b 0x1bdc78388a11d99 0x6341bc40a79412)))))) (q (q (q (q (q (w 0x1dbc158826106e6 0xa043168c350f2a 0x2ba451486c71426 0x92c437833911ce) (w 0x1b2c4c1824d133a 0x89c43a418b8dee 0x1dcc5c241ad8442 0xae63b187fb171e)) (q (w 0xcb61c3878f0561 0xdfe03982231729 0x113a196c2610659 0x196c37141bd837a) (w 0x140ba8a29096b 0x259c1fd8a1d137e 0x1444c80fd0206 0x32d422641759292))) (q (q (w 0x52c38c84150832 0x2c9c3d88a6900a2 0xf143fd87ef176e 0x3dc5d482210b36) (w 0x1e944608375020a 0x14077837d0736 0x3142da89bf143a 0xfec25a414b82e6)) (q (w 0xf2465a81bc889b 0x1c643fd8b730f62 0x4145d482210b36 0x113446044f38b6a) (w 0x28744df80df09e6 0x103c53680050292 0x3140a585b51306 0x11343858afc889b)))) (q (q (q (w 0x37c0a484f31182 0x52c4c1840f14da 0x31422081751e32 0x25245048a310b6a) (w 0x37e0028a1d137e 0x52e0bf806b0979 0xfec36583b106e9 0x110400280ef01fa)) (q (w 0x5d606f8f19018a 0x24946fb89b91c59 0x14945e68efc889b 0x34940de44f38452) (w 0x2afc3fd83d30f62 0x1c4c38c8e450be6 0x1b1c06f44f78442 0x41c76187fa89f3))) (q (q (w 0x1db2286cb270be6 0x41c2ae802b1b9e 0xcb41bc41078502 0xd9c077850d020e) (w 0xa0419d81bb137e 0x28a44a48a130c5a 0xcb605d8b64820f 0x37fa054c0a90142)) (q (w 0x7fc764848704ee 0x2a46fb843d0172 0x41c114886f0126 0x8ac1fd89251582) (w 0x1b2c4c18e0f11ce 0x28a400280ef1e32 0x13e44ec802d018a 0x1b2c4c18e0f11ce))))) (q (q (q (q (w 0x3c646f28a2902ea 0xae2016c0c501be 0x13dc38c86790a42 0x88407b81050676) (w 0xa043168f0f0b36 0xb446086c71426 0x379451486cb1306 0xd9c50e89bf1292)) (q (w 0x37c00280c51e32 0x8c4301402d9412 0x37e29986028153 0x35fa083c40f16a1) (w 0x158c13f82810b8a 0x29345258c350ac2 0x5d61e284470f4e 0x3f40818afd12cd))) (q (q (w 0xb2115c0051132 0x17b468342b99a1e 0x111e1158173005a 0x2a1405381750315) (w 0x10340a381730bda 0x41407b820711ce 0x1b2c57e89831182 0x239c115802d000a)) (q (w 0x28a419d8f19088e 0x29e06289490572 0xf141038c1f0fb1 0xe6c3d283751182) (w 0x29c518883d1306 0x31415c8a290676 0x8ac4a4800501de 0x29e78c844711ce)))) (q (q (q (w 0x3afc2598d850159 0x221a062c23107f6 0x21bc74f8a97106e 0x260c207814106fe) (w 0x270416d8c1d018a 0x79c0d581a70352 0xcec492823103c2 0x1f6c2b040c587f6)) (q (w 0x8342e38415089e 0x3144ec40f78276 0x9d413b80f711ce 0x226407e83fb06f2) (w 0x1bdc518800501de 0x2524381899d0676 0xb405386ff1452 0xc44ec40c59e32))) (q (q (w 0x1e944c1883d11ce 0xb405386f71462 0xa7a018c0c51e32 0x126c28c86270182) (w 0x3b4c00d852b0a26 0x3b3c4358d691382 0x18dc73c87871d92 0x284a07bc505046e)) (q (w 0x1e9c53480f714b6 0x14144c1840f037a 0x25244ce833b01de 0x1c0c37b8a3113b2) (w 0xb405386ff1452 0xc446080c51e32 0x29844c140c5800a 0x105441e8207161a)))))))) (q (q (q (q (q (q (q (w 0x230406288e70b8e 0xcec37b8a310062 0x28a44a48703133a 0xb601680a70dfe) (w 0x2972018c5411e2d 0x2a9407e80a787f6 0xb4153800501de 0x3de5ad8374818b)) (q (w 0x3bc78c80c51239 0x251a002c02d000a 0x281a016c62b0c5e 0x23ba062c93f0c62) (w 0x258c378410588c6 0x292c2da8b611706 0x21aa0bac82314d2 0x79c0568d5d03e2))) (q (q (w 0x8dc08c83fb03c2 0x1635e80048317 0x11da0f8c40f02e9 0x6cc2c8422b8942) (w 0xdfe30c855e8573 0x257a223c1630fc9 0x118e35f89650c56 0x12ce44b809713ad)) (q (w 0x13de4eb862b13a1 0x2faa27cca4316bd 0x1a3c2af4505826a 0x4fc2b0450d8f7a) (w 0xf42ac454d8a1a 0x120c5a3857705da 0x4942ab45678c6e 0x14cc2ff45c38916)))) (q (q (q (w 0x159e2b389d88b8b 0x5ea30cc5b5147d 0x309a30dc5f5147a 0x120c5a382ed007a) (w 0x3b3c30046358c6e 0x1c0c54788e717de 0x21ba33fc99d1412 0x19fc303820b0a7e)) (q (w 0x267450487030aee 0x321c0c0420b8406 0x1b3c35f894e8d0f 0x1afc4a8468f9e06) (w 0x256424189568d5f 0x25aa3b6c6bf1682 0x1afc4ac478f8d8e 0x1b54318876c8f23))) (q (q (w 0x1e5635f896a8edb 0x21fa3cdc6190ac1 0x397c22747bd8d7e 0x34c23edc5a50896) (w 0x15dc5d847df8eda 0x27c09281e68fff 0x201605d81fe824b 0x18dc5a348078bb2)) (q (w 0x7fc28480d8901f 0x122430948438176 0x1afc4ae46138cca 0xabe2bb82ae90d7) (w 0x1e82489cc5d1461 0xc4c16d42cd859a 0x245e19b85a48f43 0x1df24b1c271159d))))) (q (q (q (q (w 0x114251fc3c907a6 0x163248bc44b122e 0xf643be458d8b7e 0x1b1c4c34a51879a) (w 0x245c16483c694c3 0x17442c847db8fb6 0x2a3e03d897e950f 0xaba3cdc79b12b9)) (q (w 0x80c466879b0e06 0x1d44525817b1a8e 0x50430b882d1046 0x20ba157c00512b2) (w 0x189c25083eb0226 0x1bac10d866b114e 0x9ec3a8884502f6 0x158439187e30e3a))) (q (q (w 0x292469e895d0c32 0x18fc00289590282 0x185c34786bf12ae 0x25aa3cdc6bf0f1e) (w 0x29260a086c71986 0x1afc4a882af12ad 0x208c35f8a490f1e 0x185c002879b0fbe)) (q (w 0x44c5dd42af8d1e 0x301408989c08f37 0x258c3138293052e 0x158c335848f1732) (w 0x239c49282030dda 0x1c7442386391182 0xaec20787970f32 0x5ec1578dc91db6)))) (q (q (q (w 0xabc4ce868f0282 0x2a5e2998df49493 0x141578a4913d5 0x29346e4899c9493) (w 0x1a3c0a08a490e8e 0x5045924a49855e 0x2aee36389ee954b 0xf3c1b482df08a1)) (q (w 0xabc5248a6685bf 0x2b062da8aa49493 0x2b3e13086390581 0x19fc3a3841d1c0d) (w 0x2764105857702f6 0x140a085ed13d6 0x39540fe420b8882 0x142e2858509064a))) (q (q (w 0xd0431987b90f05 0x1a7c1b4830105c2 0x98433586910d46 0xb043138785102e) (w 0x18fc25086551582 0x28a428585450dc6 0x1b84051851b0e02 0x2cc53e80d301b2)) (q (w 0xd744e082970c92 0x239c1fa81250f36 0x89410788c110de 0x5ec03582030436) (w 0xa9c0a0861702fa 0x27ac49286e70882 0xd061058a09000a 0xd04319cac10e8d)))))) (q (q (q (q (q (w 0x2924533820b1412 0xabc4b3868f055e 0x142b389ea8417 0x29346e48a668683) (w 0xd045048d530e8e 0xabc3478141133a 0x317453345678416 0x19fe0a087471496)) (q (w 0x276446083f50c69 0x19fc0bd82030436 0x144f583411412 0x1a3c10582af0282) (w 0x292c62e420b8ace 0x21fc35f8898855f 0x22a2105c20b0683 0x1b3c4b945678d9e))) (q (q (w 0x19fe35f8a088c6b 0x136c00b801b08e9 0x27aa244c48b0912 0x89c12b448b8d7e) (w 0x1e0e239855e8d23 0x79c04f81a70f91 0x1cf43fd47b983c2 0x4fc6fd4a49819e)) (q (w 0x2be63f788f495db 0x27ac5048d3f13b1 0x1e5c38e8c5d000a 0x50435f899d1b92) (w 0x50462e4b0d81de 0x19434c86d4966b 0x2cfe20781751d42 0x18fc59f8d3f12b9)))) (q (q (q (w 0x144ac80ef12ae 0xac13f8008967f 0x1dcc0de8389144e 0xcec41687b10f32) (w 0x2cfc49787df1a5e 0x50430b800512ca 0x6f6207837d0e1a 0x2cd413fcd0f12b9)) (q (w 0x5041c287970e3a 0x259c4a881bd081e 0x6f6347820b161a 0x5043738a651225) (w 0x49476f49138b6a 0x11402589c102fe 0x8bc3cd872304ca 0x244c20d841d11ce))) (q (q (w 0x1c340a08ac10e8e 0x36cc50485b506fa 0x27ac1fa8617054e 0xd2c72b4265800a) (w 0x2254117886f08ca 0x244c201841d11ce 0x36cc50483f50282 0x16d45928747124a)) (q (w 0xebc4a48db31412 0x3bc35f88c104ca 0x1a3c0de814106fa 0x82c07980ff01f6) (w 0x3bc1f58956837b 0x82c0de800512b2 0x82e3a3817e837b 0x28c2132c4091969))))) (q (q (q (q (w 0xebe0de86c70d7e 0x1722347c30f17ad 0x111439545c98276 0xfaa489c70d1262) (w 0x142c2a24a2781de 0xebc0de878e8a17 0x1e3e1df83fe837b 0x395a2dfc5bf0ac1)) (q (w 0x6f41a04b0d845a 0xcec19f88528683 0x26842e388d0967f 0x2cea5a0c5ab1b6e) (w 0x2cc06a4b3b823e 0x1a631f806896a3 0x11241b48327159d 0x18231fc7b10e4e))) (q (q (w 0x189c1608547068e 0x18e430983c10bfe 0x2b3437685ab0cd6 0x11042bc836904c2) (w 0x28c4207863f108e 0x2a1a030c983052e 0x3641dd8e81033e 0x1d9443787250166)) (q (w 0xa2c193833f066e 0x1ea459e84490606 0x1e145818789149a 0x2874153861700c2) (w 0x260c20780451452 0x351c47380691462 0x103c1e8863f0fc6 0x27044c188c1052e)))) (q (q (q (w 0x63c0c686bf1462 0x3bc087811f0236 0x11041d583410af2 0xd042bc86cf0aa6) (w 0x239c3f18d4680c3 0xa5c03f8a790c7e 0x151c2ff418d881e 0x2042d586130782)) (q (w 0x348453c8a69159a 0x239c3d38261046e 0xcec42884491586 0x103c1e8818d1292) (w 0x28a44c189c11182 0x47c08d86bf1462 0x154c2bc80ef021e 0xd042bc86cf00c2))) (q (q (w 0x63605a80d280c3 0xeee20e814714d9 0x13b42d58ecf11ce 0x9343818db70c0e) (w 0x1afc518899d1306 0x1841a085790d9e 0x15e4034895680c3 0x47c417818f0756)) (q (w 0x2d2c4668441021e 0x30b2034c96b129e 0x215459f87df043a 0x1a40cd8d2100fe) (w 0x2b544b285790c2e 0x43c08f882f000a 0x2d2c466840f0682 0x8dc4b58967129e))))))) (q (q (q (q (q (q (w 0x25ac1a08b4b119a 0x1e41c84069929e 0x29942b280b50536 0x10740a38b2d0a8e) (w 0x3abc46686e11a7a 0x181c45084ed0b56 0x254458787031b6e 0x43c08f882f00d2)) (q (w 0x25ac47983410af2 0x154c3678061129e 0x2702030c3410af2 0xf443a240698d7e) (w 0x1afc4c188c111ce 0x47c08d806902a6 0x15e42a9812f021e 0x2d603086cf0682))) (q (q (w 0x28c44c18be911cd 0x1a40a98b410d7e 0x4bc2bc810f023e 0xd0436780b510f2) (w 0x2cec417406980c2 0x2d2c466814d02a6 0xd2c23640b58af2 0x60c0c285471362)) (q (w 0x36b469e8b2d015e 0x343708df90aa6 0x181c45084ed1d5e 0x254458787031b6e) (w 0x23cc4b5894f016a 0x156c2bc806100d2 0x2572006c6cf0682 0x1542006c00d0cfe)))) (q (q (q (w 0x32030c4db08ea 0x3413f867f1a1e 0x1a62458958801b 0x1ca205ac005001a) (w 0x37640bd41838502 0xe1c1ec841e830b 0x9fe07d8bea831f 0x6da14dc1410436)) (q (w 0x2f40ff81f70b1e 0x35342a9810f08ea 0x14542f241b78aa2 0x382a1c8c1fb03ee) (w 0x107e44c813b14c6 0x9ec1c3812f036d 0x4ec13f41b7864a 0x7dc5a181fe84ff))) (q (q (w 0x25aa224c0b91086 0x50444a451596e2 0xd7c1d186628b1f 0x2934481461387de) (w 0xe940908c328c7f 0x3860708d968cc7 0x6c008812b0aad 0xbea33fc6650912)) (q (w 0x1a5c0c042fb887a 0x1c9e0908a468d2f 0x35d23a2c5e31bb5 0x33b43e547658862) (w 0x1f7e1f78e368f13 0x1c823f1c6bf12c9 0x1afc4ab48438502 0x21e654c8d3d10a3))))) (q (q (q (q (w 0x37146178dad0f1d 0x6323c7c57915a2 0x934450418d80f2 0x1a2c3b249b18af2) (w 0x371c6178e1e8d17 0x15e445085fd0486 0xfbc3ca45d78bae 0x291e35f86528ecb)) (q (w 0x4aa531c52b0bf9 0x63423a4a6581ce 0x2cb401d810f0696 0x37e46bb85531a9a) (w 0x13b42a385510dc2 0x15e412689b10c0e 0x107c460403b924a 0x6e60dc81e4831b))) (q (q (w 0x7962068ead1db5 0x10b220fc6cb12e9 0x93402e442d873a 0x6dc0c8844880bb) (w 0xc9413d8387025e 0x22e410d88908323 0x26c61808a3e836f 0x17da536ca3f1c61)) (q (w 0xca42274a878b3e 0x29b6536840b0653 0x228a561c0f91d71 0x2db2451c87b0436) (w 0xab41054ac39586 0x10da105c7231582 0x125a156cd7b0e8a 0x187418585030956)))) (q (q (q (w 0x524378838316c2 0x5262da8c5d081e 0x33ea185c11b07bd 0x10de63d8af107a6) (w 0x29345258a690291 0x1b541558b528957 0x103c67284ab1046 0x327421b45038b6a)) (q (w 0x2af42fa8e090e86 0x3254416882b0f62 0xca2391c5b514d2 0xfbc69843298826) (w 0x35c17c8d008e8b 0x263455b8b3685f3 0x2c3e1a782da959f 0x2eb40bd80f9191d))) (q (q (w 0x10f44684b3b8282 0x2cf62d585b70de6 0x212259fc21b14b1 0x21225a0c89716f2) (w 0x12ea5a1c875043e 0x2d7e2bd80931ce2 0x1b2c57884051261 0x251c4a683370a42)) (q (w 0xc1618289351286 0x245c34d8adb0ef5 0xc3c350491788a2 0x2dce4058af116cb) (w 0x1f8a3a2c7451265 0x2df652f899b07de 0x2cec2a88a89126d 0x104400286cb129e)))))) (q (q (q (q (q (w 0x255c24189510dae 0x20b43a885950d7e 0x17d428e8e090be6 0x292c3c1882b157a) (w 0x24de31886d51046 0x2e167398d3518b1 0x24de49b86bf1df5 0x33fc54e8b3b1589)) (q (w 0x135464b898d0b2a 0x1d4436b893707de 0x147470485f3105a 0x1e0c4158abd0bea) (w 0x18c436a88231496 0x1d963b289a0926f 0x15746114937926e 0x1bcc3358a1f943e))) (q (q (w 0x186432985170502 0x1ff435f895111e6 0x16ac31886d51046 0x19ac1408a1e8c33) (w 0xb6c3638b3d132a 0xfbc1f388fb158a 0x208c3fe8df90c32 0xd9230cc6310daa)) (q (w 0x18643b24365873e 0x194e36388b88c33 0x1afc50fc4d51df5 0x2df430c8936953b) (w 0x15ec2a846198e8a 0x371c2a289378906 0x2cb414180b91a02 0x23cc42a88cd0a2e)))) (q (q (q (w 0x19946fc83e307de 0x33fc4c645458dba 0x39a42a28951167b 0x6ec10d821f0412) (w 0x80c36b86bf143e 0x1b8430c8a5f0eca 0x305c68e88728a8b 0x24c2614619945a)) (q (w 0x390417c47658af6 0x235217cc0b90472 0x28d41cf82491bbe 0x213443b857b121a) (w 0x11b25bec8cf11ae 0x21fa5c7c249073e 0x253c2148b8f1a4e 0x23325cac34b0776))) (q (q (w 0x21541a58b9505f2 0x2af42fa8b790a36 0x1b54411882b1496 0x25944798d2f165a) (w 0xfbc1fa85b50d7e 0x108c1a58b8e85f3 0x1b9c2ad8190971f 0x332c41687990172)) (q (w 0x1b544118a690b6a 0x10bc1b2846d129e 0x21fc42a88cd0696 0x86c10f8209165a) (w 0x1afc50f88f31a5e 0x80c1f783e307ea 0x64652f854505f2 0x263417cc48316bd))))) (q (q (q (q (w 0x25b45f18e5888db 0x1afc50f87431676 0x147442c846d1106 0x17d47048b790a36) (w 0x292c5348abd0be6 0x20b4411882b0ea2 0x26242da86d70daa 0x362a59dc631132e)) (q (w 0x263455b8b5f91fa 0x21644688121172b 0x86c10f82091106 0x292c35f8a1f12a2) (w 0x16d400286d51046 0x6444cd8b3b0c62 0x6462a28a5f0e8a 0x39bc5bc80231225))) (q (q (w 0x292c55e817f167e 0x208c41587990ea2 0x5041be85b5105a 0x21147638b288a8b) (w 0x151436a85610e3a 0x15162da89470282 0x1b82105c1410415 0x198c4b241918322)) (q (w 0x1ac78847458d7e 0x2cee66a88f29227 0x2e8e4b28cff13ad 0x1f8a5d3ca5f0d7e) (w 0x2ea611088bf15fa 0x1d443948c7108a1 0x50441688230f62 0x2eee36389409763)))) (q (q (q (w 0x2ec436a8bcd805a 0x2e9c44b894711c6 0x6441e28a2d1752 0xa046114ba794be) (w 0x1d0c64e877a9763 0x20ac5348abd1c12 0x1b5419885a51046 0x2f5e2da8cab04ae)) (q (w 0x2fa601686cf1281 0x259457e88bf17ae 0xf1428189810d7e 0x2ea44a38a191376) (w 0x2e9e0c88a5f174e 0x17d449c851b05f1 0x24bc67f89389753 0x14c5494beb8d7e))) (q (q (w 0x292c3948b3f0aca 0x349441688230ea2 0x32ac12b86d5066e 0x22945e68e630282) (w 0x24d41e28d3115fa 0x2a1a5f6c87d1286 0x10144158af1157a 0x95c36a8337060a)) (q (w 0x22941808bcd1956 0x24c46988afd16b6 0x2fb42d985ad0d96 0x23bc4a1894d17d6) (w 0xf140c88a5f126a 0x18c46554305974e 0xf145f58bcd8676 0x2fb65e68d3097d7))))))))) (q (q (q (q (q (q (q (q (w 0x17d43a183371d61 0x29a455e8451192a 0x20b4411882b0f62 0x2fcc5f486d497e7) (w 0x229418085451262 0x21f45f68afd16b6 0x250c18285b517d6 0x297c5e6893511de)) (q (w 0xc165d383c50322 0x2fa64528afd1a61 0x1afc56a83df12ad 0x1ef45f5c221000a) (w 0x943874bed844e 0x3a24158870f9906 0x1b1c45c828108be 0x2fb457e88c519de))) (q (q (w 0x1e6411382290442 0x20b44118a4b0ee6 0x2fb6318833b0daa 0x2fae0c88beb0609) (w 0x22a43678e931171 0x16d44118beb15fa 0x20b43d88bed1b7e 0x2fa419d86310daa)) (q (w 0x2e9c1e283050442 0x2f8c4484beb8322 0x2fac43a8afd0682 0x208c5348bed0b6a) (w 0x8845f486310daa 0x6445d38305044e 0x33fc4e741918dc2 0x22dc57e886a860b)))) (q (q (q (w 0x6441f7886a974f 0x2fae0c8886a97d3 0x114410c8305111d 0xf140628beb162a) (w 0x281c5f489930676 0x2e9c0c8893f14be 0x9413341918322 0x117c3bc82b10ec2)) (q (w 0x1b82182c6710502 0x19b45d841918322 0x189c31b89ce8ec3 0xe1c2b2827b091e) (w 0x1ba47034ba78282 0x1954350866b174e 0x208c525882d0f32 0x280436a88291036))) (q (q (w 0x672374c1410ec2 0xcdc6924ba788c2 0x3a2a5d8c4510896 0xcd61108cab066a) (w 0x1c8c20983071d15 0x1a4c37a894d178a 0x1ec44a189350ab6 0x8844118a69105a)) (q (w 0x28fc34786e297d3 0x8846558e8b078a 0x60401081c68d1f 0x2fae3ae875101f2) (w 0xf143bd85211781 0x2fb61108cab0d1e 0xee40e68beb0139 0x7362908a86813b))))) (q (q (q (q (w 0x8b46308c1b0f85 0x1f414c897e97e7 0x49417987c306c6 0xc9c65583c50dc6) (w 0x8b44988bc917e6 0x232c247812f0282 0x231c2e0855f0ac2 0x17d449c851b0a3a)) (q (w 0x1436b8e090be6 0x251c4528943126a 0x16a2179c2270882 0x2b0c63d43639c22) (w 0x17d464e84c718ba 0x16d410d87431c12 0x2cc23080d88b53 0x198c4b544619a42))) (q (q (w 0x225a331c5b50df2 0x3ae2561cc990b52 0x28645614bf380e2 0x14842cf85f09587) (w 0x2e7e0388b9e982f 0x208c60dca691939 0x289260ec82b157a 0x22f450c4c1f9926)) (q (w 0x318e75c8562984f 0x2af41948743197d 0x30741e987b114d2 0x2f5c41688231056) (w 0x2f5e11085b50daa 0x292c534874b0b51 0x104c21b87a70f56 0x31ec19c8ce50812)))) (q (q (q (w 0x89c2da87430bea 0x19dc75c88148827 0xca45cf86eb0ac2 0x1ec43a88a4b14d2) (w 0x16d420987fb0fde 0x104e5eb862f044e 0x13ec42087dd16c1 0x10de2da85f5193a)) (q (w 0x1fbc5258a6908a9 0x114221bc5b5086e 0x2a4422ac3d30662 0x29a441286d50c5e) (w 0x1fec3f787f30f62 0x13142da82211c12 0x1ec42ca8bec898b 0x1b54414881b105a))) (q (q (w 0x24c47498d128fbb 0x214c5d4887d0a8a 0x20ac5258abd16f2 0x2f144a686d51046) (w 0x1c044a3855b0df2 0x1fce2f681911266 0x120c67f8a3505d9 0x21f42a285e885db)) (q (w 0x25343f9862905da 0x24cc38086f91272 0x24ba2a2c5ed0322 0x151445286bf1952) (w 0x1aba2a2c9390906 0x2cf42f681910e02 0x17a62f681910e02 0x1fce455811b159d)))))) (q (q (q (q (q (w 0x1acc25e82611225 0x2634241864113ce 0x2b6c2af866b091e 0x17a444185a9118e) (w 0x30742f985f50a36 0x324464c89970b6a 0x1b5c34987010cb6 0x15142f68191000a)) (q (w 0x292c41687730ea2 0x20ac55e882314d2 0x1d144cd45a98daa 0x277417c88728bd3) (w 0x11b6236885885f3 0x157c2b080510f65 0xbe43a2cebb0d67 0x147423686f9183e))) (q (q (w 0x165428d85e90a4a 0x29a452585f30bea 0x1b544158abd1046 0x198e35f86628bd3) (w 0x198c4c68cff0d5d 0x2e9c67c45e98bd2 0x1f942538511023e 0x243404984610976)) (q (w 0x21cc11a84830af6 0x118637c8cc913ba 0x21cc31b84830ec9 0x118637c846113ba) (w 0x12ee4cb86f91449 0x4d45cf84910d65 0x157c2b08e690822 0x20b43a886d70d7e)))) (q (q (q (w 0x17cc2ca88231496 0x104636a882b157a 0x14742088c930e89 0x17cc2fa8ac30b2a) (w 0x20b43a886d70f06 0x2af44118a691496 0x10462f486d51056 0x3c403683cb1afd)) (q (w 0x3ae42b1817b02fe 0x1d445cf88231496 0x1c32036c4c7105a 0x39a425d806d1ac6) (w 0x16d42d985ad0d7e 0x1b5436b85e90822 0x11b437c82f880db 0x7dc0d4828285f3))) (q (q (w 0x1f9405f807d01b2 0x313c092879b18be 0xfd46368e9f11d6 0x24b4439813b0282) (w 0x1be444e88c513ba 0x312c57140bf825e 0x23444b685e30176 0x3a7c09d814118b2)) (q (w 0x263442c88831156 0x4bc17c80bf0e16 0x149446385870ac2 0x1b5c64c84bb0a3a) (w 0x146c3c185ed000a 0x323466387e285f3 0x275c18588970282 0x2c221e5c6d7117e))))) (q (q (q (q (w 0x10464588851074a 0x156431b811b1171 0x1044241857b0972 0x50466389728973) (w 0x22c44e888890682 0x98462984bc8a23 0x178e241880f0c6e 0x3ae414680710569)) (q (w 0x14442f188910282 0x125c3b487c10972 0xf2c5f1869b0a1a 0x1584187848f00a2) (w 0x231c4e48adb0abe 0x1b9c6498c1d0e16 0x17cc2fa851b05f2 0x1dcc00286d70f06))) (q (q (w 0x208c5348a4b105a 0x1b436a882b157a 0x17b40c885450b52 0x263418588aa851b) (w 0x146c292846105f3 0x5cc44283630bee 0x16b42d980050ab6 0x16d425d86d71932)) (q (w 0x3641a58b0c8797 0x5ec05d807d01de 0x49405f8c5f0fca 0x17dc439851b1d3e) (w 0x8bc3cd83631d06 0x24b44e383f516c6 0x22744628cc913ba 0x142ad86d70df2)))) (q (q (q (w 0x20ac55e882d0ea2 0x16b42d985b50b56 0x36418b8bda817f 0x3bc035848f161a) (w 0x1d440bd817f0ac6 0x2ec4118a4b105a 0x11840a08a1a88c3 0x312c28d8e9f18b2)) (q (w 0x2d8c74185f710b2 0x220c45588d106c6 0x262447d870b131a 0x326425d83cb017e) (w 0x16d42d985ad0b6e 0x16a4036828d0b56 0x17b40c880050dae 0x1b544158abd0a8a))) (q (q (w 0x231418589dc80db 0xa3608d8558817f 0x1405f86f90fe5 0x12745ed43cb8b6a) (w 0x2f3c3cd8c5f0fca 0x18641fa8b6318da 0x1be44628cc913ba 0x16dc2da85ab0ab6)) (q (w 0x11862978460892f 0x2d8c6258141170a 0x22ac46888591436 0x23ec385898d1106) (w 0xcf433583cb092e 0x13a4353869f064e 0x1a4c29081cd0bee 0x16ac2da85b71932))))))) (q (q (q (q (q (q (w 0x206c03684dd1c12 0x1b544158829157a 0x15142f681910dae 0x18a417686ee80db) (w 0x196c6cd898c8797 0x82c4c044978e02 0x25041e58b1f0d9e 0x18bc64c85b5092e)) (q (w 0x151403686290c62 0x1b62f681910dae 0x2bba105cc550681 0x1c0400283df0d7e) (w 0x12ee18588be8973 0x12e638084b913ad 0x266c2a2c483141d 0x17b40c884b9131a))) (q (q (w 0x14dc2978c5e8973 0x17a649b89dc8b53 0x316c35946198df2 0x208c5348a4b0b2a) (w 0x1b544158abd182e 0x100c0cf83908cc7 0x1acc2c389c90b1a 0x17b42ad85f10a3a)) (q (w 0x198c2b0812f183e 0x209410188d71d26 0x1be460f82091496 0x2af460b882314d2) (w 0x257a0cfc6d51056 0x24dc0cf43918d7e 0x17b40c884b90c32 0x16d42f4419f80da)))) (q (q (q (w 0x17b40c886f9033e 0x156435f8ad4833f 0x1044002857b0906 0x1b2c1d5419f833e) (w 0x48408f87cb1a42 0x24340028ab7172a 0x10ec1d54411931a 0x39dc69080b303fe)) (q (w 0x243451a8cff0f96 0x216446884110b56 0x1c2c101821f0412 0x2adc4c685ed0322) (w 0xa3445543ab800a 0x263455b84830756 0x1425c8693033e 0x1b544118a4b00da))) (q (q (w 0xa362da8e92833f 0x119403e8c8116a1 0x155c08a836f103a 0xfbc0578a7d0caa) (w 0x9dc13a860d0f0e 0x224440786370682 0x227443b8483051a 0x228c5a188971112)) (q (w 0x80c0dd821b0412 0x15821d5c7010df2 0x275c2da828d0a22 0x1c0437c8a4b13ba) (w 0x1f8a208c5ed0322 0x1c0445f8557024e 0x12e624185ed0322 0x23142ab81270f29))))) (q (q (q (q (w 0x120c2f681910df2 0x6dc56085668a23 0xe422b3c8751d26 0x159c1468ca90682) (w 0x104425c85110906 0x644414881b0756 0x1b54411819f0bda 0x18dc346428d80da)) (q (w 0x36425e8bdb0696 0x1f9405d807d093a 0x16a474f812518be 0xfd45b188730f36) (w 0x332444e88c5044a 0x120c14685ab0b6a 0x1be438083ab0822 0x80c2f681910ab6))) (q (q (w 0x20a440d882300da 0x1c2a146c19f0daa 0xeae2418a1b141e 0xdf41d88b090d5d) (w 0x26344418b9d0756 0x17b40c8819f051a 0x32a441f419f80da 0x120c58f83410436)) (q (w 0xb437783cb1282 0xa362f681910e02 0x24cc31884971335 0x1b40cf8629051a) (w 0x238a036c5ed0322 0x16542f9419f94da 0x202c5b2428d8b5a 0xf4c1e487590757)))) (q (q (q (w 0x2f34521851d089e 0x206c41687b10676 0x2af470485f51052 0x2772208c6d51056) (w 0x275c5eb84978dea 0xa3436b8e090822 0x274c36a882b157a 0x1dec536872e8973)) (q (w 0x277437a89d7039a 0x274c25c85b50b66 0x1ec42f681911272 0xa340b98885105a) (w 0x1b436a882b157a 0xeac51f4511926e 0x1b1c50843ab87a6 0x64437a89d68acf))) (q (q (w 0x1e94428458d8bda 0x2fc45884ab12e6 0x163428886d51046 0x16d44ee458d80da) (w 0x187413182b08bd3 0x255c1e3850d0e32 0x7a40a1898b0f4a 0x1444e98173110a)) (q (w 0x2ec6354143861e 0x235c3cd81a91822 0x4bc350847d0286 0x15842af86550cca) (w 0x161c20186e303c2 0x46c11f844f078a 0x217c19d8bcd118e 0x147449c89d31162)))))) (q (q (q (q (q (w 0x1b5c2f985f51c12 0x20b43b987b1000a 0x5cc44288231496 0x1a4c38582590a22) (w 0x16342f681910882 0x20a440d882b157a 0x1f120a1c06d0daa 0x494286c1ff02a6)) (q (w 0x2c341e2843d0172 0x235c5e6811b0216 0x24e448388b110be 0x50c2d585b7120a) (w 0x1634349870b04b2 0x1b422085ed0322 0x144436a88291036 0x2fa443e4143926e))) (q (q (w 0x292c3c189d70972 0x225225cc6d51046 0x28642638c7d1d72 0x225c5cf8ea90a23) (w 0xa344168751128e 0x292c3c18e090bea 0x1b544158abd1046 0x64425c8483141e)) (q (w 0x12e603681430bda 0x125e4eb85b5092d 0x1636247855d0295 0x67a2f8ca0f092d) (w 0x157424982bb1526 0x110438587510f62 0x28644a389bb00da 0x67e2f68191112e)))) (q (q (q (w 0x20b40cf884311c5 0x251c44b84410e16 0x1b5424b84830be2 0x64403681430972) (w 0x17c438585670bda 0x64425c84970906 0x67e03684410bda 0x5fc2b2804d191d)) (q (w 0xee45f58eb90576 0xcdc51f8af10d22 0x290c3bd868f065e 0x1ec436b894310fa) (w 0x20a440d882d0ea2 0x292c3c181cd051a 0x17d428e85f31046 0x13636a882b157a))) (q (q (w 0x1e0c0268c270821 0x206c4118a4b0dae 0x20ac55e828d1052 0x24c2026c6930daa) (w 0xcbc3658a3f1762 0x20b43d885f70fba 0x73449a89430ef6 0x104636a882b157a)) (q (w 0x28fc578809d0d21 0x20b43ae832f066e 0x73439f87330ef6 0x27636a882b157a) (w 0x27465583ab1d15 0x21f43bd84110bde 0x1ec436b89351286 0x2af412c81cd105a))))) (q (q (q (q (w 0x1b54414881b1056 0x2dcc365870c813b 0x2f3422783d30792 0x16cc04e8c270676) (w 0x1a4c0e6870b009a 0x64436b828d033e 0x1ec403684410bda 0x206c4158abd105a)) (q (w 0x1360a186d51052 0x255a04ec4831409 0x161445886bf18aa 0x196c04e85ed0ab6) (w 0xeae0a088e2833f 0x67c38588970ac2 0x50c22085ed0322 0x1b44118a4b009a))) (q (q (w 0xbcc429419f8daa 0x208c525806d10fa 0x1494349804d0286 0x20ac55e85f5033e) (w 0x399c03a42f38daa 0xad4158802505ca 0x22242f188910c3a 0xac0174075891e)) (q (w 0x11ec17482e500e2 0x1e7c1f887250e22 0x170409a81410842 0x144350830f00ea) (w 0x1b8c2b0855f0caa 0x113c46383c5076a 0xbcc19d88bd179a 0x149428e870b0dce)))) (q (q (q (w 0x1e0c28d819f0d26 0x1b5c2f985f51c12 0x11042f68191000a 0x20b43b987b100da) (w 0x20ac55e88231496 0x50c36a88291036 0x10ec498402f809a 0x1184097814103fe)) (q (w 0x1b5474f8af50176 0x8b42d58b6311de 0x251c12c88531272 0x2f1445288cb0dea) (w 0x17b40c8855b10fa 0x1b54414881b00da 0xbc2db804d0286 0x196c04e85e880a3))) (q (q (w 0xac5b640758dea 0x17dc29485110672 0x26ec39f83630f9e 0x8b4230419f9432) (w 0x20b43a8889510da 0x137466e83ab1242 0x23945b189d7033e 0x1d438588bf112e)) (q (w 0x11042f680050dae 0x2af441687730ea2 0x16cc2d586d51056 0x19ea03ac5b70b5a) (w 0x108415886a10502 0xb9417587a31026 0x2dcc521877b0592 0x30620cfc521076a)))))))) (q (q (q (q (q (w 0x158c371812f0cce 0x22b4469885b0fc2 0x67c239870d1202 0x113c1e28bc104b2) (w 0x1d419d88bd179a 0x16cc2d685b700a2 0x13401785ab0b6a 0x17b40c886d70286)) (q (w 0x20b43b987b100da 0x20a440d88231496 0xf7c49c402f8daa 0x884452804d8236) (w 0x1122028c06d005e 0x5545e484351cf6 0x2c344b982cf069e 0x235c42f84ab0236))) (q (q (w 0x156c4ee88b1120e 0x85410186d51046 0x1b401782290442 0x2742f681910dea) (w 0x12ec4eb40758cb6 0x1b4017822100ea 0x27649b88b080eb 0x50e37183fb10a1)) (q (w 0x20a440d8a9b0caa 0x3044286419f8daa 0x50c36d86650f36 0x10f40cf851b152a) (w 0x235c42f8b0d0172 0x8a410a8203120e 0x17b422086930e16 0x27408d83df0236)))) (q (q (q (w 0x1d42f681910442 0x146036802f00a2 0x22241f581270f79 0x884113805110ea) (w 0x2b7a017c06d005e 0x24e42bd8b370d7e 0x140c31a4051800a 0x1b449b8b1713ba)) (q (w 0x17b40c886f50d26 0x22c2028c02f00a2 0x1b402882211b36 0x14632d802f0c52) (w 0x29a4548404d809a 0x1db4020882305ba 0x10dc28189730f4a 0x1a4c314806d000a))) (q (q (w 0xf7c58b86170cb6 0xbc02680bf0236 0x6ec2f681910dea 0x3aac020404d80a2) (w 0x235c42f8b0d059e 0xf7c02682150452 0x1b432d80510236 0xf2c01781050c52)) (q (w 0x366c49c4041805e 0x13632d802f0c52 0x277426284370825 0x268c44488b113a6) (w 0x1340d686291b36 0x1a4c020802f00da 0x196c2f681910dea 0x2c5c2c2820a809b))))) (q (q (q (q (w 0x196c0268d9b0ab6 0x10401786290bda 0xb45dd870a8083 0x17b40c88041009b) (w 0x106017806d0882 0x1bd432d8d9b13b9 0x1042da804d0c52 0x6440368441005e)) (q (w 0x379428a402f8bda 0x290a020c6bf0e02 0x1362fa85f30b2a 0x2332028c11f1e11) (w 0x19b456d406d8e12 0x4160a9801c80eb 0x2442248b2d08c9 0x47c3bf414386ba))) (q (q (w 0x25c70688cf0336 0x22a44b98acb0412 0xea40a1419f8406 0x6b61d380f68287) (w 0x82e08d884f1cad 0x2d3c4e483071c2d 0xad66498419082a 0x377c72e811f0f95)) (q (w 0x2adc4b680971c1a 0xb261538ab9131a 0xb9646b830b113d 0xba6454830b12e5) (w 0x217c458811b1b19 0xbcc2bd8dea85e7 0xba617483a102aa 0x241c42f820b1161)))) (q (q (w 0x3dc4d88bb08417 0x4841d3877b05e7 0x238446488cd0a3a 0xce60b9888511ca) (w 0xd3e4eb8aef07bd 0x255c04887bf0359 0xeae1ef890710be 0x2ec451f840b0395)) (w 0x4844b081cb8ef6 0xd3c28e85250756 0x146c0b98885000a 0x69f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,170982581846078),(4,207993875794555023565875363844),(6,76776124638478873618284631),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,9335092938925975871650),(21,10920940892388331790341),(22,1080956277666685031),(23,9335011860384760733783),(24,72845197011121893276901521),(27,972894627433619589),(29,5192923328738557202037199812632696),(31,8560244123285746786468),(32,1139543209828925561),(33,623994323909180582197724250245),(38,8276094662233603991441753449431069),(39,633893310382786279245698236561),(40,628937921123621407858061623422),(46,76473450434684854616735897),(48,539807146981925818914944630916),(49,7969822193993922060423),(50,38386973832963681350451225),(52,14228553812),(54,5192923314532018416419396139778078),(58,14093884491596093415511),(67,7084310912915574169664),(78,117108458594332),(83,1139510222869733524),(84,9445746397715199418525),(85,626470506182443389038359912610),(90,9372085527155850346583),(95,1144031413609152540),(97,479164099986032014745596246456036520828948),(98,8855446054064213532768),(111,9445746397715132317841),(112,28412155085388391460806675),(114,1878015339741216787),(123,9334881263145949872276),(126,702645112807268373),(130,48060557402966272989233180),(131,38387564200847577683779625),(132,10330559509787811454981),(133,8191075032089131950227),(139,28412966809682178847457300),(146,7859159740101682143365),(150,1139543211977023664),(152,983009019136208714960300400665),(155,119989097627488584571437060),(161,23204159841824259475334532553310488840102766362769),(164,7748727313278246299640854676512823),(165,5679649156072255238051612384763926),(176,968361341193584760),(181,101167217746053),(182,963870386419859607),(183,954848893111279751),(186,933476915841682148304714448951),(193,1860043274644168726),(194,2029313002487754702868),(195,3837386676580274069545),(197,42041399413999077335795134928254083204),(198,47153715315652583687102495),(199,421971072472991200474520751224708365787158),(200,77380587516760990008942679),(207,35394427801801714195252262492432678945),(214,76471236595699232925753492),(219,8486204919017993150497),(220,4422043195277604745055464609431692),(222,9335092931777203462169),(228,240186059803931909357631078412),(229,435580207154399965940830382033066233430045),(230,12987016787980898795549),(232,837758051981418645),(242,3210026233039891406868),(245,28412044404924499362005014),(246,86441664383096057816621070),(248,933476915841682148304714473527),(261,42041156034987051155802285138310823952),(277,8523301094991194112132),(288,5192923329041046992418833773699096),(299,4464580475937247166496),(300,911200337936751537397774688273),(301,4705996929728359232140798472691848),(303,1139514621721690279),(306,122106193731489567728869417),(307,1315079681447600132),(313,828761848849604741),(316,810742502202318980),(318,144296839149656700434263349706304727998468),(319,28412966733120985584869401),(321,869296994543485073),(324,10846928735012546469894),(325,10847144907794660253702),(326,12986944727088997072925),(333,29319919505384022590332953),(335,819750800968704134),(336,1035923583082487942),(337,1035927981128999046),(338,1035927981531652230),(342,633902378470253115977070035103),(343,1860056471602651158),(346,4259877915452774124416484145857348498836955167),(348,122060489056415),(349,10330469431197724491796),(356,527420491410633656279897735222),(357,1044941227764768792),(358,311992928758686608703401328670),(361,1441256888481579040),(363,111225344837124888237309997),(364,11806353092076256960529),(365,102266259734690),(367,96725429056282854917668884),(369,61147003104704681136571173945312116802),(370,959353592316411932),(372,527413539755124975233730314256),(374,9335097453522061688985),(377,36906484806233394823755741399127237530245073731613),(378,58035486826500206351319188),(380,959372284014362652),(381,9445881522745309937823),(382,34156213156237184156049425),(383,71333560125763489279221905),(386,27039129639532290126366874156616943123035725332521),(387,1720444882952527919),(389,117111478526105),(390,9961593115210722435078),(394,89464680079540369936924708),(396,2854842515467903121233029404041251808250855560),(399,58337349278957948676317332),(401,131957436235919),(404,11806488200064071442464),(406,62569327476838052316414088),(410,549949476640233586785370303199881065635865),(412,131653070910964026206950612662314643268126282510051057364002652189),(416,1139537711398584407),(423,1078501956902617302687522173612807929556490845100974730594971619164189),(425,837766848812695697),(428,76473450290564718738555040),(433,2515281262251981731506388558430236),(434,9445602261084432228505),(447,12618072903707244871767),(448,19647332212727234408218646),(456,126455917781094),(457,77077913200372033191690400),(471,76473081297118850762317849),(477,572008835561480223),(480,67103020661321796974485639),(481,986392784616775839),(483,14905446628856040955950),(493,307041168638452088749129302044),(494,307041168527758110209454997532),(495,117111478493332),(496,869298643609600157),(500,1139514621251829917),(501,14295834772),(510,1139543211976859805),(515,14610298723676822274079),(523,1720444882952609847),(527,140201960308790),(529,869299743725289634),(531,1148524020670759074),(534,77380661164111953510400169),(538,860288145685758111),(539,572010484829118496),(546,11437373169105750794247),(547,76773541770015293968515198),(548,345764107516461582118808967110381446242440),(550,5192928279893476526369305500295288),(554,11806208965891655467037),(557,9445872508952139661417),(559,89464975227449398050234376),(560,282128004514465004022591403315533585149146907189387286),(561,1080990366486700137),(566,6937111509776833715774514392465424),(568,9335065917328211648672),(570,887298196832829572),(571,896305396087570564),(574,119860593524936),(575,118761551667401),(580,119861063303365),(581,14227767349),(582,17113743414),(584,262474421489161483201370275844),(586,1468220762757849094),(594,1035941177416278150),(595,1035945575865442438),(597,124826276852661674932969527),(601,1080956828496298008),(602,16980517052),(611,15053020595190753755202),(613,923326993851793540),(615,315820256148460409418912161102249963167880),(616,932334193106534532),(618,1139514621720789020),(619,986377388634980484),(620,89464347790445215033270289),(621,119860593524899),(627,1157564200911634496),(630,118761551700173),(633,4169401060404111065105),(634,855784545856987271),(635,1080990367828877417),(636,8702163913194689032935436039241760),(638,188022327484495),(639,1612345848116158543),(640,824258248550875200),(642,3468379716618840866835),(645,179609784548849560122135236162977962310730160736018574),(649,591805161882311353947127013526),(651,1148557006153965730),(655,12986944728737727643665),(664,9335137992516180377759),(674,139104395894985),(678,122416357268346466149736473),(679,1044954424857100437),(703,4543789653634645879776375574003857),(708,139104395632809),(710,46527685886543914835876999038440308761),(711,84628386433217748785111057),(716,106390084249006641368277023),(718,626455997301522404234647830558),(721,132504910110884),(722,14905541226988472623148),(723,623980117149097099099533393950),(724,9371927889075674161278),(727,119688342092277903713206338),(728,12986944727088862855199),(733,12986944721041146249247),(735,1540300897656692758),(736,1540281106178498585),(737,14295474309),(738,8302034751047723122833),(740,1540284404713381913),(741,77380661380308926490812592),(747,5192928275964799771119674895728793),(755,1144037465621446814),(770,77379554490087314904653984),(777,633901773564405263816883191967),(781,29319919473846178935914516),(793,10367642179909596930073),(794,15503786038),(798,1148557008301367453),(799,1860034479222349855),(804,6383334645262242160775),(805,57430876234641815261855886),(808,945879886450987568304639893526),(809,140198202359836),(812,1639378441399271468),(816,140754468872397),(820,123709756727450),(823,279808000370424893023302664236),(826,111225861386506744799698991),(827,13503521126143398363182),(828,12987016787981436035104),(830,10330361346455935025169),(831,626469296776954381997331153048),(832,153825244086824920865227695141825403731972),(834,3914970574576477838236887830208667),(835,4464580457792821952520),(836,42540427871878387091561147708734701727),(837,9445881507353221144751),(838,1144046262788341934),(840,36573843402994766265679897),(842,14093884491596496093265),(843,18135842811238431282331656),(855,105565196853312),(856,9445818463007429484711),(858,13422805046),(860,4685909891719199383577),(884,2642943220130588887588711625398952447483125785),(887,1080973873006977129),(900,77380587377125211902304409),(902,1491011),(903,6287762395322985626488614850469894),(904,1769950938648330244),(905,1787965337157812228),(906,1474645),(907,1751958533056086060),(908,1823994134176776196),(909,1842008532686258180),(910,3514711),(911,631425891714888518797667762206),(912,31435871731111196889497625),(913,37729214876955908336548127140268671842114783649817),(914,1769972931565568044),(915,959372836119945369),(916,227052842434582),(917,19948751844240868136501252),(919,17114398774),(920,3350793),(923,3318031),(925,3481873),(926,3547409),(928,65288783476248604302254213),(929,12987079838376621506589),(933,3449113),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,1842030525603495980),(941,3514653),(943,2547999),(944,38387564205356124442271766),(947,3252519),(949,3350823),(951,3481897),(953,3547433),(954,14499618272979467206722),(955,76169742915970285777748092),(956,1783483730447679532),(957,14942340130748496445506),(958,1819512527466643500),(959,716156463525953590),(961,188022797295683),(963,139103791849673),(964,3894693116733389137702011645493312),(966,58337681405931763667304593),(967,631425892895655804092420554905),(968,116560313131092),(969,1445725303736819750),(970,139650057355385),(972,3547447),(973,7859159740101816459411),(974,76471974546533565092659224),(976,860289795288826018),(978,1139511323186667673),(984,3547457),(985,32040297760945562395926534),(986,3911115110478942609412),(987,38387195238940657437827097),(988,4300336349791824989207301058510932),(990,98966248038424),(993,756685010740740136),(994,109960961769604),(995,14610298737421724516418),(996,954843394345042004),(998,1134987379439861884),(1001,4685909891718998056985),(1002,2793793),(1003,869295344739147911),(1004,12281905254),(1005,1000352270494138392211066626080),(1006,23111343989204657725614952206841401729672812929049),(1007,139101174407337),(1009,131953475919984),(1010,1143994578694602878),(1011,67103352950438944727810182),(1012,140202765713462),(1013,7859209291242790887558),(1014,1080944183911415920),(1019,29319845686888028388589600),(1020,963850593599782998),(1022,3383655),(1023,9445746392766927339665),(1024,3449191),(1025,3481959),(1026,67103020796430335752716433),(1027,68009715161141307633746065),(1028,819735405523927094),(1029,37480722203628425615786028),(1031,127007888842916),(1032,1035908187637710950),(1036,1860034478551121945),(1037,3481969),(1038,684627416702812184),(1040,1008886589873487968),(1042,3449209),(1043,14429905059),(1047,810728206269186100),(1048,657604719426961424),(1050,3121473),(1051,557135889458790364289495687303),(1053,314473344153958015459305963568),(1054,69824827285535),(1064,13423247481),(1070,1085491219550249096),(1077,123157382897760),(1084,9408979012006949953657),(1090,548888),(1091,119860593524856),(1098,10330613552982870114321),(1104,1153045214162182304),(1105,734172511369699361),(1111,7268841412844082880644),(1123,20605184100368234344513846969725632540),(1130,711649014467035166),(1137,140203839586358),(1142,106390158035981836829073433),(1144,1013428127148531847),(1146,1585381974309847072),(1148,72846562344937562890952873),(1150,188026622558295),(1151,9334876755697226473629),(1153,1396163717603188767),(1154,725163654659670032),(1156,815235655193903188),(1158,117111478493331),(1160,824258248953725061),(1162,1148557009375109277),(1163,34896919883389291963243666509662550370031545843744),(1164,99517144965267),(1165,1013428127148482695),(1166,101167217844372),(1167,864760406010101824),(1169,9408979020801700700329),(1171,76472859994754360032903313),(1173,2398355975300804935697),(1179,14295834777),(1186,9335065917328211706009),(1193,118211795656857),(1194,4219216619733235869011128433573952),(1201,127557644394629),(1207,36573843258872980180303901),(1208,9445818456959444779215),(1215,59847953106111429574983815),(1228,1720444882952626235),(1234,905298849701363728),(1236,77380587377132908953485472),(1238,118211795820692),(1241,12281757763),(1242,103366442524805),(1243,9334903781686459678748),(1244,1148540514217484408),(1246,3579051193653321211912),(1248,80273342496888),(1250,14647012062339038109700),(1252,1720444883154198590),(1258,14610330271413866733609),(1275,810717210481655860),(1282,132506990485700),(1295,1139514613868953628),(1297,132506990731460),(1299,14295834645),(1306,117111478493317),(1307,1540287703919812687),(1308,8855473083358559150134),(1309,16980475965),(1310,2892057),(1311,14905446628856040898589),(1312,1720444882952577055),(1313,123314603042287727034376258),(1314,12618009843414641926169),(1315,98964503207990),(1316,106690655276233193636855816),(1317,3383639),(1318,3383607),(1319,38385424085766964454301704),(1320,14905446626656480772125),(1321,2287643980713353723924),(1322,1400689309610598431),(1323,3416445),(1324,10330568524683647590420),(1325,1720444884228038718),(1326,103366241099924),(1327,17181942001),(1328,127005807853622),(1329,9445746397715736682697),(1330,6641530511650326749316),(1331,15503179896),(1332,3383679),(1333,7822108621017824526366),(1334,1000352269719158940293994381341),(1335,1148522919883980959),(1336,1013428127551529110),(1337,968391031363379333),(1338,1067452076055724084),(1339,1067469668241768532),(1340,68010047175512486482985096),(1341,833265441161150488),(1342,869299742987010207),(1343,65289115531152180200521864),(1344,7416248718502241697832),(1345,119305065365528),(1346,119307280253024),(1347,12986944721041012031517),(1348,977380085454241844),(1349,1153060605780754517),(1350,118761551470745),(1351,59848063818106017361830023),(1353,14942159953224739758086),(1354,7674552683927042113669),(1355,68010121088617062100770900),(1356,140204712665269),(1358,1139514617694257180),(1359,34155954870289456265691158),(1360,4685968444013859799072),(1361,38387453493361538668937248),(1362,1860038328989442073),(1363,119307280056404),(1364,123709622001748),(1365,111225640025578959729721392),(1366,1157494381789249600),(1367,9408668240539762811030),(1368,3416405),(1369,139104396050628),(1370,1896075923242672166),(1371,977386682524008512),(1372,833250047998476328),(1373,127007821119572),(1374,3514721),(1375,29319919527907518755242016),(1376,15237582615368918556697),(1378,140200617967670),(1379,2150158273491163044391430960373764),(1380,8191327264457543114887),(1381,977381184965869622),(1382,1720444882952658999),(1384,140204712927420),(1385,176475777458214),(1386,689132662241525788),(1387,1945624865596563550),(1388,7822288786995836600404),(1389,1720444884026613847),(1390,16980082797),(1392,900804048113532980),(1394,6715303975492518330420),(1395,689132664657707060),(1396,140754468872380),(1397,9371635122109512581172),(1398,10330568516987066195975),(1399,8855126288044705611828),(1401,959370087072440467),(1403,7933005284632488460420),(1404,1855597951952076832),(1405,140754468479157),(1406,140754468380829),(1407,833250047327371304),(1408,6825997952930667626524),(1409,3416373),(1410,1153060609002676412),(1411,1139511872942481556),(1412,1139527816062607517),(1413,7010591510958125162646),(1414,76470978287233507569860753),(1415,8892168410377017901201),(1416,7822144650911939199040),(1417,1044936279962443912),(1418,21542936680),(1420,76473450290566917828976800),(1421,8302007728899599098006),(1422,4685981958661636341798),(1424,77380661308242536426627225),(1425,1445725306958438462),(1426,227055460081686),(1427,3579091739247999451158),(1428,4685909891720205828118),(1429,689133764974657566),(1430,1139516821281816738),(1431,72845197092194933510815880),(1432,77380587377133459179020441),(1433,4685765761687045324832),(1434,12618144956902162227225),(1435,118761551634580),(1436,64987179116064012466552977),(1437,103366442377268),(1439,84628386433217747979804692),(1440,871582328814543361366133309464),(1441,5756068777312087449624),(1442,5152286701149998147341654684778638),(1443,127557644656804),(1444,711652310518341665),(1445,572004985794387999),(1446,4685981958111276752966),(1448,62870046294216368882516103),(1449,572008833883758630),(1450,64079746868077093224218708),(1451,1135039063063625924),(1452,623994324093810174514053849224),(1453,1139514621721690274),(1454,851279847053607069),(1455,6937118935300231758651388607578199),(1457,122060488827037),(1459,1012719580152844812904445411332),(1460,101167217877149),(1461,194072325898302),(1462,10330613552982870097937),(1463,846777897163399315),(1464,1153060609002578101),(1466,11437445244293988294681),(1467,1544788004811014176),(1468,12987016787982039646225),(1469,1585381974309830688),(1470,64382421049289885391978512),(1471,34155733495824480477544465),(1472,19647258394216945212899336),(1473,207262103035942),(1475,6936818032816711508108),(1476,869298644079460514),(1477,38386604798997516255436820),(1478,7822243731756700311687),(1479,633883637537207662087389782161),(1480,140202430685341),(1481,101167217877140),(1483,1265564827779727392),(1484,139103791587497),(1485,4685909895569302077472),(1486,864776896871931929),(1487,10330361346456203501573),(1488,477901681466904744458668204177),(1489,1080981018825850932),(1490,1337586683192983560),(1493,12987070831177568067609),(1494,10330424401798990340103),(1495,58337681405931764137058449),(1496,1000352269977598010409483690016),(1497,19647258394216945212899348),(1498,11437274089914821238809),(1499,4685909894469454970912),(1500,10330415389651463372805),(1502,62870636653085369849487502),(1503,72845455256526777146785932),(1504,111230510303786040438685744),(1505,14497259721),(1507,716158662482231443),(1509,39881383643390443131807643919503704200),(1510,4464621008333759127584),(1512,8080520668986331078804),(1513,100617461899397),(1514,8302003221451882365087),(1516,11806479192864883712025),(1518,9445818464106941358256),(1519,1153060604975915181),(1520,1540278906014343187),(1521,1720444884228038750),(1522,1724939137402593318),(1523,7859141737249185743005),(1527,9445746394416463552672),(1528,140754468438125),(1529,123615875086324775648419849),(1530,10330568524683177787400),(1531,72845197051657589062140040),(1532,544992736026746947),(1533,9445818464106471563440),(1534,544992735825420310),(1535,139103321989308),(1536,138550747054204),(1537,855787295844065437),(1538,626450254497965287935378170004),(1539,1035937873579024425),(1540,138552693194873),(1541,16913170553),(1542,477902286077402023408285507729),(1543,8855473099851636269140),(1545,972894630655205529),(1546,77380587521266241387331744),(1548,4503148070054836992469201363058833),(1549,15238595941778422620192),(1550,1697926885017247776),(1551,210023767433310),(1552,111225861386506744800010288),(1553,4058752127205888016406),(1554,77378373727311667563593878),(1556,8855391997672062066729),(1557,1139540459775082653),(1558,1697892797807722528),(1559,123709353795737),(1560,1080973869852729385),(1561,1139516820946329748),(1562,11437373174605322436639),(1563,11806425149670160670752),(1564,1657386792460812336),(1565,138546921832502),(1566,120410952949917),(1567,968373436358566035),(1568,869296994543140880),(1569,1540282755445891091),(1570,4685909893919564873760),(1571,1396149973036507155),(1572,207262103035926),(1574,4685981958108659130390),(1575,869299739899117598),(1576,869298094457921700),(1579,7859218308338925453446),(1580,981897982156210240),(1582,1540300898059345942),(1584,62871559003799854209179781),(1585,123625283020393905364606980),(1586,1013429776952729733),(1587,53199119357155448965939336),(1588,76471310414200724954185792),(1591,1396185707164459033),(1593,227057674731582),(1594,106389641581193717604556832),(1595,515043811359123902082040602744),(1596,14429438072),(1597,277330608654923736974124138512),(1599,869298094457921684),(1601,1396163716931960851),(1602,1139516820879220884),(1604,1153060608667033781),(1605,1139516820879220900),(1606,9482446177196128600118),(1607,168797668150216573936684183442075429158916),(1613,17181941869),(1615,207993875794555024665588318212),(1616,108312969494662),(1617,76170185763930494244798588),(1618,19932323944),(1619,257506036793989633953746812936),(1620,117111143178397),(1621,4464580475937112850464),(1622,972895730300346391),(1623,71939646596761015184359593),(1624,65289927187903518518485139),(1625,77078356138423475055640735),(1627,5866771765802279403640),(1628,981902380337037398),(1630,972894630990749843),(1631,519972560299795235629690440237428496515116),(1633,1860056469454905366),(1634,9445881514501053358239),(1635,959372835784401053),(1636,1144031963700273247),(1638,999917878961037335),(1640,7121289990347640266801),(1641,12987070831177568362525),(1643,29319919473846178935898120),(1644,959366236432547868),(1645,72845455265533976401526924),(1647,981897982156111924),(1648,70125667467947571359654023),(1649,72846340893919642727358599),(1651,38387564200849228897681440),(1652,7564011834922329342097),(1653,72845455265533977341075596),(1654,7010591510957722427527),(1656,1396151622303997977),(1657,1396172513696210991),(1658,1396172513024851975),(1659,959372835650085017),(1660,7674638256168252850309),(1661,11806208974138261053457),(1662,3088737),(1663,117111478722713),(1665,828762947890700311),(1666,1139511872942481561),(1668,557139212270719285252192338054),(1669,1035950524204638342),(1670,65289410679069454651039877),(1671,16980517089),(1672,42540427909016588122503560222932730000),(1674,140754468438189),(1675,7342659926432953843847),(1676,7010591510958125006983),(1677,9297861653862831333392),(1678,111225344855152483302244369),(1679,65288783381672462371586183),(1680,7969822189595405721735),(1681,4103505915361204218941152340773624211686391849),(1682,14905446628856175190060),(1683,1540300897387798553),(1684,1540282755446136863),(1685,7969822190145161560199),(1689,117110337872005),(1690,140204712665245),(1691,132504305967273),(1692,77078355922229801415622816),(1693,53198824209243672341971077),(1694,15101239497),(1695,123709353959572),(1696,123709488275604),(1697,227054990180374),(1698,1035925232349929606),(1699,1540300897387995167),(1700,1540278906014588953),(1701,138552827387990),(1703,3579051193653321211926),(1704,10330415389651731947542),(1705,10330613566177009647636),(1706,11806208971389683367967),(1707,127556839047301),(1708,12544222866020157857817),(1709,101167217795220),(1711,9445881516150320775343),(1714,11806353092076257116189),(1715,4464580488032411901977),(1718,68009715161149554038136982),(1719,1035927981732978822),(1721,1080973868241920017),(1723,140754468479133),(1724,1139516820744904852),(1726,1697904892972556313),(1728,139104396050596),(1729,9297983259302731743356),(1730,16980222140),(1732,314466089898014497342797111321),(1733,65289410566464070132859025),(1734,55616823417926319323906193),(1735,11843246591219194896409),(1736,959367338091946117),(1737,11806208975237504303121),(1738,14093884491596093202487),(1740,67102393472023290648313991),(1741,129757943079113),(1742,14093884491596093464663),(1743,117111478624420),(1744,117111478722729),(1745,118211795820740),(1746,14430150857),(1747,118211795853513),(1748,12987016787982039588881),(1749,27649843304),(1751,7121267464103368245278),(1752,70125667467947571225632921),(1754,1153060603633574043),(1755,9335065933273479258265),(1756,11806208975238779346969),(1757,123709488275652),(1758,9445746396066468855967),(1759,11806488200064943972400),(1760,77380144848956864553558185),(1761,139103321989301),(1763,1153061706366836926),(1765,8892159402627806052516),(1766,111225344864159681416273961),(1768,1720444884026400823),(1769,5131957245894737787974504175272081),(1770,68010268423848631332905102),(1773,9445881516150320652447),(1774,65289410679057909309161607),(1775,65289410679070554162667655),(1776,139104395993276),(1777,103366375415977),(1778,17114833137),(1779,140204713017569),(1780,5172640919437026175437630963179668),(1782,68008866462291280396451976),(1783,855787295844065427),(1784,846777347407683732),(1785,100617462030484),(1786,981901280825409620),(1787,77075699505508196780597405),(1788,17181941933),(1790,711647912471830561),(1792,77077249176143168443449368),(1794,1396163717401862169),(1795,1860034479021023257),(1796,1585320401457225760),(1798,64382716314351885700243604),(1801,544992733207773206),(1802,1139543210030604452),(1804,1319590975911280644),(1805,959367887847760005),(1806,1139516820879220905),(1808,9335137999664684212432),(1809,13577744987886713684072),(1810,1008926177124515936),(1811,262470492037476332790507159556),(1813,572004985794191385),(1815,4464580457792821968916),(1817,116558434082840),(1818,4464607518978239553577),(1820,9445746393866908999833),(1821,1153060604506030237),(1822,139103791653037),(1823,55616380669045303128760456),(1824,17181941965),(1825,846777347407683748),(1826,119687567288493311217205314),(1827,1153005075812974616),(1828,127006747828393),(1829,68009493773195772754575508),(1830,53199193144132843315757192),(1831,1085469776657326242),(1832,596747854320938922644857962632),(1833,10330568523584068886553),(1835,626450254129021398712042291345),(1837,111225861422538290866479152),(1838,7969822190145161552008),(1840,124825649627337669183201321),(1842,139650258681958),(1844,5608377720134768689176),(1845,7969898772232433639560),(1846,59848285192545700758487175),(1847,1540282755446136851),(1848,188029843783767),(1849,981897982155915292),(1850,77078356138400933590827036),(1852,127556839186565),(1854,1153060604975890594),(1855,71637415024765417651994760),(1856,1013429776952729720),(1857,12987016787981905371153),(1858,13909417045358889328681),(1859,70125372315538792245166215),(1860,1540287703248461831),(1861,11806353092076257017881),(1862,7416460411876467294344),(1863,55616823422433217687486599),(1864,68009493773203469805756551),(1865,1860056472676524126),(1866,453140764507470868012605882392),(1867,1697926886091186270),(1868,3300654586388159899674493626128887334977028100),(1869,1720444884026400827),(1870,1720444884227702831),(1871,1139523419156750481),(1873,8215069155850231684807248299835396),(1874,6789226074075533926550),(1875,959367336615452819),(1881,831924723608170158328480210953),(1883,7379458821943284801668),(1884,15089828501747556081668),(1885,4686017992406525075550),(1886,68010047175525681025196180),(1887,824246153117728888),(1888,1544804498760589406),(1890,12281954424),(1893,3579082729298489434143),(1895,1013432525396369528),(1898,128452537784660947901095977),(1901,10330568530181138620436),(1902,38387564236863727164506116),(1904,62870636594528677679530000),(1905,752181411314696312),(1906,139099563647088),(1907,9335097437577800917128),(1908,9334957824339279626393),(1909,8560226109437797523465),(1912,900820541056934020),(1913,55617266207344130883035289),(1914,1035937327917416615),(1915,1044936280432255139),(1919,111225344864159680141066285),(1922,824224709016805463),(1925,1950128462002315286),(1930,4685864824934183936020),(1934,12544200348018799616005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c3bd8d5b05e5 0x149442a88690242 0xd3c1198ba30a3a 0x2214017828d0672) (w 0xbce70485f502e6 0x66219cc8fd0325 0xd3e2bd809711fa 0x22c41d080911c7d)) (q (w 0x215a1d5c97310be 0x6641d08b01047e 0xeac2bd8097032a 0x6561538561025e) (w 0x235c1d081551b19 0xd3e1a7897310be 0x1aba1e5cb5f1319 0x234442c83cb0242))) (q (q (w 0x884104821f156e 0xf2e36a88231496 0x1b21f8c7011b81 0x3b942c487010d7e) (w 0x2cb2036c02f0d26 0x104612d82c50526 0x8541dd8041123d 0x5c2020c6930dae)) (q (w 0x36c20b8c29701d6 0xfc44c68ab70906 0x130a1f8c6430cb6 0x120c2bd84138c8a) (w 0x10560b984b313ae 0x292c2368cf710a1 0x2af42fa851b1046 0x106601786d51056)))) (q (q (q (w 0x120c2bd80970825 0x105429284188827 0x146c209800507e2 0x1b544158abd0bea) (w 0x5244ee4415805e 0xbca20cc6931bca 0x105431f84190d7e 0xbc2fa851b0826)) (q (w 0x292c41687990f62 0x20ac55e882314d2 0x348441742f38daa 0x233442a890d146a) (w 0x105635f89571512 0x1086232840318e5 0xf2c67b83a90829 0x141798209043e))) (q (q (w 0x10641f842f3805e 0xf2e0178413000a 0x8fc1058d2911ad 0x22c41e58d7310be) (w 0xbc2fa851b0826 0x5246f280be8797 0x1a4c020806d05f2 0x20ac55e82f30796)) (q (w 0x1e644118a4b14d2 0x29fa020c6d5105a 0x243404b8a35020a 0x1b61d488b10af6) (w 0x241c34280a50f89 0x3a3c0f381e10f36 0x1b408d83f507be 0x2a3a036c3a905ca))))) (q (q (q (q (w 0x42c26881530522 0x34c2848507013e 0x2c3405c83471796 0x241c105885f0122) (w 0x8a404e811b07be 0x34a4172806d05f2 0xbcc1e582030082 0x20b43cc802f0bda)) (q (w 0x2af44118a691496 0x108a020c6d51056 0xa5427a82bd04d6 0xce408f810f0f8a) (w 0x217c048824906ba 0x141f8898d1ae6 0xe8428d8413120e 0xf4416984f4814b))) (q (q (w 0x47c0878ae10f8a 0x4146f98850820b 0x29441687b1000a 0x10428d841312e6) (w 0x292c4158abd0bea 0x41601786d51046 0x379405f8c1d0569 0x1ec40b988850d26)) (q (w 0x17d44118a69105a 0x2fe4158abd1c12 0x22c408d8d730329 0x23fa085c51b0826) (w 0x2fc46b81551d4a 0x29408288b10216 0x104c48389730742 0x292c01785f50a36)))) (q (q (q (w 0x1b544158abd1046 0x50c41840a58082 0x1f5c08f810f1b5e 0x2df41a7842b02aa) (w 0xa9c55c81730ab6 0x67c00282c90d96 0x17b40dd8209043e 0x1410182a71572)) (q (w 0x217c04f8ef0817f 0xf7c1d581e712e6 0x84c04e811b07ea 0x1416480bf00da) (w 0xba4172406d8406 0x1b410a82210452 0x292c02080a50406 0x10601786d51046))) (q (q (w 0x1042036c70114bd 0x29631c809106ba 0x2fe4ab8cf71319 0x2352082cdf312e5) (w 0x67c6ef801d0412 0x397408f811b0efe 0x15ec04b8e0d0336 0x51409b410b8406)) (q (w 0x33dc38f896a826f 0x232409081ac8287 0x28fc5d84145919a 0x33120cac77b0293) (w 0xbec379419f8df2 0x82e67e86d4835b 0x233a109c3a706ed 0xe9c584426b8d96)))))) (q (q (q (q (q (w 0x50c3ce8950856b 0xbc15386bf017e 0x1042db85b502e6 0x1dec1e38bb08287) (w 0x191c09083188593 0x235c46488cd012e 0xe9c6f442d38dea 0xb96483895715c2)) (q (w 0x1a4c36b8a8d13ed 0x1416982e50af6 0x6560e6819485a7 0xe9c5848301113e) (w 0x2384466814511ca 0x6520a2c173110a 0x2c2407b88b10602 0x275c4ab8ae1074e))) (q (q (w 0x221400289d3120e 0x386c3f6419582e6 0xe9c0cc814d02a6 0x3832172c96515de) (w 0x21a409083a70466 0x7340e542e992c2 0xe9c18588a685e7 0x2b5448282f99c1a)) (q (w 0xb9412c82e905e6 0x5140ca857b012e 0x2214017800505a6 0x16cc2da85ab02e6) (w 0x1ec402085b70b5a 0x206c4158abd105a 0x1afc0a186d51052 0x255c15a88b0828b)))) (q (q (q (w 0x80c1108ad505f2 0x140a186bf028a 0x1447064143805e 0xea411a8a7f1cba) (w 0x2fda028c0970af6 0xbcc3f28a2d04da 0x1ec455e814d02a6 0x20b441580f70332)) (q (w 0x25ac57586d5074e 0xc2c46282210d7e 0x15ec04b80511342 0x332451289dd125a) (w 0xbc002855b0286 0x16cc2da8173110a 0x13d207bc0410b5a 0x43c572882f0876))) (q (q (w 0x253a0a1c121023e 0x1dfc0aa84851826 0x15ec04b81430332 0x1afc57f826b0e5e) (w 0x16dc01782a7000a 0x13d20a1c0f70082 0xf443f282570806 0x231408f810f15d6)) (q (w 0xc2c4d0810b0332 0x25c02883a102aa 0x33244ee89870af6 0x1042da80f70286) (w 0x10601780050ab6 0x234410d8d35113d 0x5046a840f790ee 0x1a7c27483628217))))) (q (q (q (q (w 0x3fc079871a8287 0x265c6bc8960828b 0x13ec2ca8c8e832b 0x17d42f98e090aca) (w 0x39142918a86856b 0x1c443968077056a 0xad601180f10e26 0xb4e6bc8d35114d)) (q (w 0x287c1698a5d12a1 0x3bc2228195056a 0xa9c36b817b02fe 0x6560a0837d0e1a) (w 0x34d4235835d1095 0x2972169c4330df2 0xb4c4558951024e 0x83c1128a1f01ee))) (q (q (w 0x2af40ca82030436 0x20ac3cc87511496 0x39a436a882d1046 0x10401786d70d7e) (w 0xab470040f78dce 0x21ec37a86611966 0x1c3414682f2832b 0x49c05342ad86fa)) (q (w 0xab4172c87505a7 0x65444b851d055b 0x20b43d8802f0bea 0x21dc449882b157a) (w 0x3dc36a88230c7e 0x65635f804110fe 0x225a174c87b1965 0x16ac2d982e9055a)))) (q (q (q (w 0x224c43b887f032a 0x18fc41687b1005e 0x1b544158abd1046 0x65635f804101ee) (w 0x1cac0e180c91955 0x39bc2fa85f30012 0x208c525837d0e1a 0x8c36a882b157a)) (q (w 0xad46f28a188193 0x292c01782a70dae 0x5fc4158abd1046 0xab636a882d0ea2) (w 0x23344728915113d 0x23cc71d88a685d3 0xbe457e8e7485f3 0x22fa17cc6f51bb6))) (q (q (w 0xba417c8965014e 0x3bc31f870d055a 0x1e6422280c90b56 0x1d446a9817f1046) (w 0x6540a086d5105a 0xa9c07b837d0d7e 0x1caa156c005005e 0x2f02174c02301e2)) (q (w 0x1cc43928a43066e 0x227c1fd80770e5a 0x1de15388cd11c2 0x8b42308dd319bd) (w 0x229c4ab885516c6 0x187432942f991e6 0x2af40a185f685f7 0x1a04414881b1056))))))) (q (q (q (q (q (q (w 0xbe405388bb05f6 0x158c184840500ee 0xba40048c83188e 0x16cc2d682ad04b2) (w 0x111401180c90b56 0x5046a9817f01de 0xa9c00286d7032a 0x1d443cc870d005e)) (q (w 0x208c31f8a4b105a 0x3dc36a88291036 0x21fa03bc6bf06fa 0x1dc113822105ca) (w 0x10401780f70d7e 0x326380861280ef 0x8e407bc35d0841 0xfbc53d80c91682))) (q (q (w 0x21dc55e86bf10fe 0x1b541dd88231056 0x21ec441802f054e 0x10403b889d0b6a) (w 0x50e04a8e8c8193 0xad4462831f0f29 0x3324512892d1342 0x3bc22285610b6a)) (q (w 0x292c55e817b02fe 0x208c41587990ea2 0x3240a086d5105a 0xbc153855b0dae) (w 0x32603b837d0e1a 0x29ec58480f71685 0x208c35f887f07de 0x80c01782a70daa)))) (q (q (q (w 0x22742da88830192 0x208a07bc04100ee 0x3dc0cac6d5154a 0x16a4278850a855b) (w 0x1b8406c80d30e02 0x1ec32480b304f6 0x38143f283870806 0x1e6c5b1835d024a)) (q (w 0x2684462887307ea 0x16ac2da8cc9125a 0x1b544168799055a 0x3dc0a0821b044a) (w 0x17b42ad80c90406 0x7c203dc077005e 0x157c30e88910c72 0x16d42078b830de2))) (q (q (w 0x292c03b802f113a 0x1ec36a882314d2 0x29c4b540c98082 0x111415a88c50d7e) (w 0x2cd40bf80ef144a 0x32411381411aa6 0x1e643a88a4b157a 0x1b5441688231056)) (q (w 0xdf4386807700f6 0x1de01782a70dae 0xbc4418e1d10fd 0x1afc02080771102) (w 0x191424184bc80f7 0x3b9a064c48f014f 0x1b2c44040f78c8a 0x20720f8c0770082))))) (q (q (q (q (w 0x120c44442ad822a 0x1afc43f826f1c2a 0xad60208897005e 0x3da172c6cf1121) (w 0xbf442482e9812a 0xb941cc866d1112 0x21fc0f8889d056a 0x104440802f0d7e)) (q (w 0x1ef203dc07b00ee 0x33b415641f18082 0x7c41cc8d911d2a 0x16dc44e88770876) (w 0xbc36b807b0b6a 0x1ee03b80411102 0x291a0f8c3991611 0x2d32156c0770dce))) (q (q (w 0x146c42a80950192 0x3a4c3f785f516f2 0x2544036896512ae 0xbc15686bf12d6) (w 0x32602083410722 0x254156ce71014d 0x259412c885512ae 0x206c01786bf1bca)) (q (w 0x146c4118a4b1052 0x1b544158abd0bea 0xc1c19a42b58192 0x1ec414687230ef6) (w 0x292c3c18a69105a 0x20ac55e8e091046 0x23fa172c4370daa 0x23cc36b8a7511f2)))) (q (q (q (w 0x231c56d866b12ca 0x259432382e5114e 0x253c2f985f50a36 0x1b5c0028a69086e) (w 0x38244ab8e2b119a 0x292c3c1882b157a 0x25ac74b86d51046 0xbc15a8c1f0d7e)) (q (w 0x1b544118a6900ee 0xd041c8807b0192 0x1dc52340c98082 0x238a064c0c90b6a) (w 0x32215ac0771bca 0x123c31242f99532 0x1a6c19780a70512 0xa9c02687dd0ed6))) (q (q (w 0x146c2f988230ffa 0x215c04a85f50a3a 0x2af4414881b04b2 0xa264b986d51056) (w 0xa24169c2d31151 0x292c2b0813f056a 0xbe456286d51046 0x1ec01780c900ee)) (q (w 0x1b2c4be42898d96 0x2dc2144c0770512 0x1b5c4b68981191a 0x372a15ac0c900ee) (w 0x2d6c727828f04de 0x1b5c280839907ce 0xbe601780c91bc6 0xbc17c8e1d1335)))))) (q (q (q (q (q (w 0x215a15ac0c9056a 0x25b447b8b790286 0x3a4c3f7414392e6 0x1dc01789870286) (w 0x50e14482b50192 0xbe60178e1d0191 0xbe44c682e910b1 0xe6415a85f50a4a)) (q (w 0xba60648143005e 0x1fbc7498e1d1341 0xbc15a814305d2 0xb4a0a1c2890192) (w 0x307c03b898705ca 0x50c36a882314d2 0x1ec01780c90512 0x2c2c12f8394856b))) (q (q (w 0xe641e286910806 0xad2169cde304bf 0x4bc169898717c6 0x1b544118a6917fa) (w 0x1dc01782890286 0x1e220a1c0c900f6 0x3644634843b022a 0x9ac3ef896d0732)) (q (w 0x1f5c08a87e484d7 0x261c4d08d9118d2 0x25ca135c26b1992 0x1dc064826f1b3e) (w 0x111a144c6cb005e 0x10d467642b582be 0x364415a82d285d3 0x9ac1448cc9130e)))) (q (q (q (w 0x156c0a185b50b6e 0x32403d8077005e 0xa4017414397f2 0x1dc4bd88f70192) (w 0x1b1c4bd426b8286 0x204a144c14300ee 0x2b6c18786770a9a 0x1b5c17288c71392)) (q (w 0x10dc0a1897d000a 0x17d44118a691496 0x20ac55e8e090be6 0x261c135896d0daa) (w 0xad603d80770512 0x1a544548675147d 0x245c385854d15fa 0x17d470482b50d26))) (q (q (w 0x292c5348abd1036 0x208c41588290f62 0x25b421b86d5105a 0x17b4144898704d6) (w 0x25f40a180c900f6 0x29844bd426b80ee 0x1dc13585b50286 0x50c70e899484d7)) (q (w 0xa26367802f0192 0x1b3c45c82e5142d 0x208c53486cb183e 0x97c37042b58daa) (w 0x1b2c3858bfd025e 0xa2422082b50d26 0x7c40a1807b0bda 0x32601780c904d6))))) (q (q (q (q (w 0x3242da86cb1cc9 0x1c32064c14304d6 0x3260a180c91366 0xd044118e9312f5) (w 0x1b841d18c8d0daa 0x16d43248a7d08ca 0x1e6c1ae89871012 0x233c42b8d35024a)) (q (w 0x23dc4b688a9136e 0x1dc020802f0dae 0x83c10d82270406 0x50e03d80c9044a) (w 0xd6445f425f8d96 0x21b2135c2031146 0x2c641ce88e51742 0x80c1ce826b07ea))) (q (q (w 0x80c018898c84d7 0x25543558c2a8513 0x395c71d8113010e 0x21644cd83610512) (w 0x9ac47d88ab11a2 0x89c1018041005e 0x324112820f0436 0x1e32043c14300f6)) (q (w 0x2152135c873189e 0x2a7435f88cd1742 0x3aec4d04289873a 0xbc12f80870512) (w 0x83c10d82270406 0x50c03d80c9044a 0xfd41ce826a810f 0x16d436588c51342)))) (q (q (q (w 0xe745d0425f8406 0x265443388df07ea 0xd0412f8087036e 0x80c03b8041005e) (w 0x894107821b044e 0x1060a1807b0192 0x2e7444f87d719b1 0x10426a81f11be2)) (q (w 0x89c10d820f0286 0x106017807b0192 0x1043158de50fc5 0x2ca428d83f080ef) (w 0x1ee0178005028e 0x2cbc25f831d1de9 0x2b2c22d8483012e 0x1c0430b862912e6))) (q (q (w 0x2cba043c3a906be 0x196c59680970d62 0x21c03d8ae911ae 0xbc00283a90e12) (w 0x391c38080410c52 0xb2c31586d70e02 0x1e5401780410c52 0x18ac3f1407b80ee)) (q (w 0x2adc5e1898c810f 0x14043807b1106 0x371c2a4407b8082 0x104c28b857b09da) (w 0x34e412486f909ee 0xbc2f686c70752 0x2242043cde50082 0xb2c04340c98682)))))))) (q (q (q (q (q (q (q (w 0x3240208629005e 0xeec50b408780f6 0x2ba20a1c97b11be 0x50c38086290482) (w 0x1c0477b87091992 0x104314855b06be 0x6de01780c90752 0x29fc2838153094d)) (q (w 0x15ec04b8413097e 0x156c27b81430906 0x12fa0a1c3a90c52 0x25c48684830456) (w 0x2fa0a9c9630af6 0xbc31481530d7e 0xbc16581430082 0x6dc06480410c52))) (q (q (w 0x277205fc07b010e 0x2fc2da8cc900a2 0x324017855b010e 0x54c4c6405180f6) (w 0x1aba03dc8fb0c52 0x1b4231405180a2 0x1440b981bd0082 0x1b1c1c840518d5e)) (q (w 0x203c12e8152810f 0x23cc0a98956817f 0x21a0a1c3910d7e 0x2be4209407780ee) (w 0x25ac4ab85b50956 0x14401786bf129e 0x1dc3de80410c56 0x1440a180c880a3)))) (q (q (q (w 0x1460208629005e 0x1afc53a8d9b12ad 0x10434986290dae 0xe4431587e300ef) (w 0x1040288173037a 0x21e2c4802e80a3 0xfbc064c70115d1 0x3854241898d0287)) (q (w 0x1420a9c02f04de 0x368427b4087810e 0x26344838028836f 0x6f60db826f101e) (w 0x21c0288041005e 0x224431588968457 0x1046cf84f68483 0x3b9a12fc02f04de))) (q (q (w 0x22241d389191d6e 0x1b1c4ee426b8c52 0x258c407826b0d72 0x18a4017826f04be) (w 0x120c4b9425f8082 0x8ac12f8a391c92 0x1040178051010e 0x21e0a9807680a3)) (q (w 0x2740a9c30b10a1 0x14411382210f7a 0x21e0178589010e 0x10401781b708c5) (w 0x235a0dbc087013b 0x87c483885f014a 0xb12052c3a90412 0x2c4c0c9825b02e2))))) (q (q (q (q (w 0x1994056809106ba 0xfd40f381e10dc6 0xea405288b10236 0xd045cc80bf00f6) (w 0x156c0db81bd12c6 0x80c0208629005e 0x90203dc08700a2 0x22c2048c4f7126e)) (q (w 0x258c05f826b02a6 0x89c04882210c52 0x104043805100f6 0x203c13540a5805e) (w 0x2941a0826f12c6 0x21c03d82270122 0x104314802f00a2 0x393c14782be80a3))) (q (q (w 0x9bc6f183e716b6 0xbc77280770732 0x1a4c02880410c52 0x9bc1a0402f813a) (w 0xba020c80f017e 0x273c017c0510d9e 0x1144549826480a3 0x1ec410c818104ae)) (q (w 0x1de36a882d0ea2 0x1ee687854500a1 0x26344288dc300a1 0x195472d89dc810f) (w 0x11441e286e515a2 0x20b441487b11036 0x30bc44486d50432 0x24e44eb88b10676)))) (q (q (q (w 0x1ec377885115fa 0xada048c08700a2 0xb9c2938451018e 0x1dd440587d105d6) (w 0x396c6e684e309fa 0x292c534881b15b6 0x208c41487b10ee6 0x19b419d86d5105a)) (q (w 0x268c4eb89d313ba 0x1b5c04886f71272 0x14403d86ef005e 0x2a4c51f4091810e) (w 0x24604889d0813b 0x2440178d3d127d 0xbc67f886a814b 0x2b60178091111e))) (q (q (w 0xb9c3e88eb3056d 0x138c27e880b0eea 0x20b43b98e5b0d4a 0x2b6c414881b1496) (w 0x1b544118a690cda 0x25e40a08760817f 0x8e435f895d0b3a 0x2fc193833d10ca)) (q (w 0x264c2738d2711ba 0xbc50189af0dae 0x2fe36a88231496 0x195435083050fd1) (w 0xf141e483d30dc6 0x1ec4501821908a2 0x20a440d882d0ee6 0xfaa063c33b0daa)))))) (q (q (q (q (q (w 0x257406388b7024e 0x2fc220870b0d7e 0xb40178a070322 0x29403d8091015a) (w 0x2802016c0911a7a 0xbc048802d1a7a 0x1c6409b8cf4805b 0x1ee2028d250ef2)) (q (w 0x35f2048c1471985 0x1e640a0840f0ca2 0x2964118a69105a 0x33b4585815f0f89) (w 0x235c1cc8d911cfa 0x235c21a8973120e 0x1592056c973120e 0x52205fc13f0926))) (q (q (w 0x31e10c82bb1526 0x1fb209bc1411d12 0x390c08a826905d2 0x86412b83c51be2) (w 0xe646c881f1117e 0x24844c0896511ca 0x1e3c24485588293 0x2b4437b85790bae)) (q (w 0x1820a9cde70cce 0x1e3c087811f002e 0x1bdc2bc81530bae 0x379c333866515a2) (w 0x9bc090821280c3 0xb435f888f12ba 0x30bc4ab410f805e 0x54e08786bf126e)))) (q (q (q (w 0x43c0a98d3d1111 0x9bc6cf89ce821f 0x54e01786bf12ba 0x255a0afcd3d1319) (w 0x1afc0af8dc31a7a 0x13da0b8c02d02a6 0x34f44eb41b79a7a 0x3c419f872a837b)) (q (w 0xaec07c817f1872 0x3a240a08219026e 0x22c20f8c37d0e1a 0x34f44ab89dd0c7a) (w 0x308c14281f10427 0x292c3a887b1054e 0x6f4414881b1046 0x1b5441681411a1e))) (q (q (w 0x4dc10941f182a6 0x1c340f8864f0ce2 0x20b43a887b106fa 0x6f436a88231496) (w 0x255a09bc1531a1e 0x1ad2082cd3f020a 0x4de0a981371a7a 0x37cc08a8ced0fd9)) (q (w 0x25942018d910732 0x5260a4898111ca 0x255c42a853f014d 0x49c69e88b0837b) (w 0x123c0358223037a 0x350c15d817d02f6 0x157474941bd81de 0x19b408281bd0c3e))))) (q (q (q (q (w 0x4dc71580a50292 0x208c3a887fd0d7e 0x54c68786d5105a 0x6dc0878171005a) (w 0xb601681531a1e 0xb45008d3d13a1 0xcf426c40a5805e 0x4de2078e06821f)) (q (w 0x86403b813f02fd 0x1de36a882d0ea2 0x22c44eb8219186d 0xb041b582c48293) (w 0x1b8c305837882a7 0xd04030800c82e3 0x522030c0a5005e 0xf1468786ef162a))) (q (q (w 0x103c61641499272 0x275c4ee86d50676 0x5246f08ad10dde 0xec458488b10432) (w 0x222449c844106fa 0x11040308635185e 0x21e02880a5010e 0xbc006887900c1)) (q (w 0x22c2006c051014a 0xf141fd87a71b72 0x4140b8840f026e 0xd9c0af8c2f1112) (w 0x14436389dd1b86 0x294043800d1c92 0x5041938bb280c3 0x1b6c1b680ad057e)))) (q (q (q (w 0x22c410c80ef078a 0x2e2c4b940ad824e 0xa5c10c80ad1bc6 0x45409387c51162) (w 0x2774715806101de 0x30bc444815f0d8e 0x341378dc30c1e 0x21c31c89631732)) (q (w 0xd02006c0a500a2 0x29431b804105da 0x1041764051801a 0x18600680a50c6e) (w 0x139c3748cd11c0d 0x1b6c32d8a071326 0x80c10c86d51046 0x1b3c45b897914b2))) (q (q (w 0xfac077812706de 0x223c36a882d0ea2 0xbc0c8893f018a 0x120c306865b0082) (w 0x3440780510c6e 0x3469e8061014a 0xbe380899c801b 0x10611082291095)) (q (w 0x36ea028c71b0099 0x17642e240618912 0x27b442e89da810f 0x74c0da40a59416) (w 0x2b60f780eb077e 0x39e44e040c58dc2 0x151a075c8f1095a 0x34f426684d314be))))))) (q (q (q (q (q (q (w 0x37e407583fe820b 0x6c40d985690dc2 0x8f41188669018a 0x27aa075c5fd0c02) (w 0x343c2a34149820a 0x144fd80eb02bf 0x17f426684d30292 0x57a075c6010476)) (q (w 0x39220b8c4cd09a6 0x278c49d8caf0952 0x18a431586310cd6 0x206c1f386d50d46) (w 0x1eac3d68959104a 0x37e41e284510d7e 0x19544f4851b0dc2 0x14f44f4833f0dba))) (q (q (w 0x344c7886102be 0x64626684d3000a 0x17f4300823b02e1 0x25bc73c895882e3) (w 0x278c2b4862b095a 0xcfc0d881ef09ae 0x27a433488f10d9a 0x22cc4c7886113be)) (q (w 0x8ec07581911216 0x18041018231047a 0x5c62fe81710a7a 0x4140b886bd01d5) (w 0x3ae30085fd0476 0x7441ff836b0331 0x1b846fc83bf0c22 0x15a425484ad095e)))) (q (q (q (w 0x17f40758669018a 0x1292062c6010486 0x2b40da85690026 0x19a20b8c6e1077e) (w 0x5c20ccc6011b6a 0x3ac30084d30d9a 0x27ec0b8c1990cd2 0x9420ccc6bd000a)) (q (w 0x19a437081d31516 0x18040cc853f13f6 0x1af400280eb0bfa 0x1406289fa8333) (w 0x57c0cc8db70d7a 0x133426981990496 0x2642062c5fd0c02 0x7420afc98f001a))) (q (q (w 0x154c4ad859107ce 0x103420f4199801a 0x1b840cc89ca8363 0x3140b8860101d6) (w 0xefc0e841718d7e 0x27ac2a985910333 0x3ac30081710dc2 0x14fc0a44171818a)) (q (w 0x1eb43188ed48367 0x3ba40dac4511276 0x9444c783ff067e 0x242c430820308ba) (w 0xcfc0da41b7878a 0x80c128898f1c96 0x2bec3c841b590c2 0x6640d981b7036a))))) (q (q (q (q (w 0x164405683bf03a6 0x27a4075851b0c02 0x37e4062853f020a 0xf142fe81710a7a) (w 0x2b636e86550dc2 0x27a2062cafd0f21 0x256a075c62b1a1e 0x342b581058d7e)) (q (w 0x3160568afd018a 0x80c10b804f10c1 0x343c841719116 0x1642082c1050333) (w 0xe6421a8b0b03de 0x6d609b87a68367 0x54a0dbc40f0896 0x6b418e83170c8a))) (q (q (w 0x6cc4ba81b713de 0xf1403580731276 0x1b844858b5b07f2 0x54e006823b10c2) (w 0x20ac4f180eb0da9 0x5fc4f7874f0d8e 0x6b60068141036e 0x24ec03b863114ed)) (q (w 0x25d436581b313de 0xf1436e8153035a 0x2d6c4d389e507f2 0x1b5c370800d1216) (w 0x3ac0d8825680ef 0x38ac4f786c713c6 0x13c0c840eb801a 0x3ac46c80770c06)))) (q (q (q (w 0x222c459858302e2 0x57c06280ad001a 0x41437083c51b86 0x277c2bb89cc80ef) (w 0x272a03bc0ad00ee 0x2b403b85710ad6 0x31636389e280ef 0x1de0568aa900ed)) (q (w 0x3ae4ac800512b5 0x2bec4ad86bf13f5 0x3435f80ea820b 0x1c0c368810482a7) (w 0x226413f8966820b 0x2bec46088e70b8e 0x93411e82030e06 0x4140a98a31020a))) (q (q (w 0x1c0c36586d115f6 0x3400287c882e3 0x6b600289ea8323 0x6b40d8c57713b1) (w 0x63447341b3820a 0x18046de85ab12ce 0x4140b88afb0366 0x2cb20c6c1730e06)) (q (w 0x249444c8149171e 0x1b841f981710c0e 0x6343818105000a 0x27ac687803a8293) (w 0x52201dc7031132 0x414002818d1506 0x1b4457d810502a6 0x5263818d770e06)))))) (q (q (q (q (q (w 0x54e4ac800d12cd 0x54e0a986bf0359 0xfbc13a842308d1 0x22820b8cc8b072e) (w 0x35dc36e867f0362 0x5240b88153001a 0x3449241718e06 0x34f44ec418d9216)) (q (w 0x9ec55a41ad801a 0x38740cc41b19082 0x54a0ccc1ad13d6 0x1dbc0874153835a) (w 0x27a43a689e30c5a 0x98457481790d9e 0x321464583ef01de 0x66449d807302a6))) (q (q (w 0x222c46c88610276 0x80c11e824f035a 0x54e381818d02e2 0x298a0b8c7031c81) (w 0x1b444fd41798ba6 0x4160a98104831b 0xe7422b8b0b1659 0x66635e89c082a7)) (q (w 0x27ea0d6c6bd1131 0x4140d9c0050d7a 0x175430141058da2 0x15c42e98604836f) (w 0x746413890e837b 0x74e48780051215 0x32e20f7c63113d1 0x15446fa80050da2)))) (q (q (q (w 0x136c00d801108ea 0x15f47488bef1142 0xe7c12681490e06 0x5742f541f1820a) (w 0x30545968365184a 0x180445086070a8e 0x93436581490e06 0xe7c493805d03e2)) (q (w 0x122c0754149820a 0x11a41f780eb0d8a 0x5242b98d110852 0x1c0c02e89a9124e) (w 0x176082824d073e 0x17602e882703a5 0xec0a4800d03a1 0x5cc02e854b0af2))) (q (q (w 0x260a01dc1f1020a 0x11d46dd405d8d7a 0x37d400b801b09b6 0x151a082c53b18ca) (w 0x4140348d0f09da 0x38e430088a10b9a 0x15cc12687030e2a 0x2b2034c70315f6)) (q (w 0x1af46fa41498b9a 0x221c23a81d18aa2 0x4400b801b09b6 0x6f42b9814917de) (w 0x1a6381824d00d2 0x1c0c2b8814903a1 0x52423a84d1110e 0x1e420e8c7030ae2))))) (q (q (q (q (w 0x5e400b41d38d7a 0x1c0c2b8814903a2 0x29c411e816883a3 0x74400a84db037a) (w 0x15c40a480690076 0x6c00881710e06 0x16e433986f082d3 0x40478e818082e3)) (q (w 0x1fc455887fb0ea2 0x5fc011817a8203 0xa1c24987208047 0x7b43af8c34837b) (w 0x166400480470096 0x1fbc070802302fe 0x16dc31f81e50e8e 0x1b0c51740478282))) (q (q (w 0x3861f18dee8097 0xe0a0e8c1271a81 0x1b243f241e58606 0x7c635d87cc83db) (w 0x25d2109c6bd0f91 0x57a10fc977000a 0x174403b422b8d7a 0x1d64406865880ef)) (q (w 0x1400689e08483 0x256c00680ea8497 0x93e35d892881d7 0x3c48782518322) (w 0x242a12dc019002a 0x54128425f8d7a 0x946492800f0032 0x1f2435f895311e5)))) (q (q (q (w 0x5400780190ff2 0x21ec49282510d7a 0x9963208b4684a3 0x9ae47983ef1675) (w 0xdda13fc6cd0ff1 0x97612e801519b2 0x2492142c6bb1381 0x640cc4287849e)) (q (w 0xa264858015001e 0x6443fc8da5120d 0x5400c800f1382 0x23cc1d2826a856b) (w 0x270415a825e84d7 0x93c00a8019001e 0x5400c800f1382 0x89c19d8ca6849f))) (q (q (w 0x27040c8827e84bf 0x3e00a8019001e 0x9fe19f822308a1 0x2f5215ac2230cf9) (w 0x59c60c42cb8a7e 0x15cc0ab8b1a85a7 0xb9e366881085cb 0x6643e442e994b6)) (q (w 0x204217cc56f05db 0x18ac36a42fb9d26 0xbf64e086cd1022 0xbf44118a6905d1) (w 0xbf636487e5081e 0xbf617e86d11011 0x574595841d1011 0x18ac75d415d8ab6))))))))) (q (q (q (q (q (q (q (q (w 0x16ac36689c11022 0xc0417c85688603 0x576127847702ba 0x27043e2856d0425) (w 0x11dc23a8e6a8427 0x40c41742f9849e 0x155473987c9063e 0x5fc41880ef042e)) (q (w 0xbe4035809502fa 0x1d8441687c30ea2 0x134423a84d70daa 0x3164315824f0996) (w 0x132c26b84d105fa 0x11dc2b4812f11aa 0x84c23e85ab049e 0x93c26584d709a2))) (q (q (w 0x20743688809083a 0x1b3440889c102ba 0x40c36682fa8207 0x204431586d51046) (w 0x2b5a081c9c10d9a 0x40c174415d8f32 0x270431582e68207 0x208c534810282fb)) (q (w 0x7b40be89c10daa 0x5f605081dc8207 0x2b1a0eec1350e55 0x15620f6c51d0b5a) (w 0x6440f842138af2 0x132c0818cb91382 0x40e12784d709a2 0x6462ec82370781)))) (q (q (q (w 0x140f8c6c1145d 0x1002173c9eb042f 0xba61de82cf0862 0x226a056c6f70159) (w 0x4646f642f98d76 0xbf603e8b5085f7 0x86436c8835186d 0x2e9415b430187ae)) (q (w 0xc1619d83148607 0x86c0618cad02f5 0x27746d289ee8187 0x128403e84bc860f) (w 0x15dc2ff430b8a82 0x46e08d8212862b 0x259a109c5d50fcd 0x14242a443178d76))) (q (q (w 0xa040ae83868633 0xc76005812a82bb 0x1f1a18fcbe50dd9 0x2cb457441318262) (w 0x82c2fb432f869a 0xcd632f8a228417 0x3aa197c701065d 0x259c0e989671b4a)) (q (w 0x16f410785f481d7 0xd3e03c8b508673 0xfaa169c22d05a5 0xc5c4b441138226) (w 0xda075c95701d6 0x4c18e4037823e 0xc5e2078690823f 0xc7636a8f0b1059))))) (q (q (q (q (w 0x2e1a1acc0b301ad 0xd2e1a5828307c2 0xb621b0cc490da9 0x103c58e42d9881e) (w 0xe0e207844e86cb 0x39c01980570f91 0x5640a787c881cf 0xef417787a08723)) (q (w 0xe7e29b82fc85df 0x8b414184250c95 0x2960528a2a8743 0x27aa1d4c2470ffd) (w 0xeee35d83ab8d82 0xef64f786bd1461 0xefe46c86bd11cd 0x28aa1e0c1030fd9))) (q (q (w 0x1aec4f643c78d76 0x6ac2e88dd48797 0x2e2413a8c5087c7 0x83444f43f18846) (w 0xfe635e89e887e7 0x263a1ffc6bd1275 0x48c1e044118d7a 0x1444644138222)) (q (w 0x84446e44159116 0x144fd441990ca 0x1b144f5442193d6 0xcd624183348847) (w 0xe0c193812d0155 0x2c146fa40ab8432 0x22cc1fd82310a62 0x6d446c80ab00ee)))) (q (q (q (w 0x14006890b1c56 0x2ae0b983410dfe 0x5cc1a086ff16e1 0x263c0558aba836b) (w 0x2ae0068005036a 0x8f41f787030d11 0x132426685e4836b 0x2e7c5768712886f)) (q (w 0x109c364825a8877 0x196c320860e84b7 0x17c18d829e888f 0xa7e31385190d9e) (w 0x85a22bc1a903f9 0x1bf434542178d7a 0xb630b802c88b7 0xa2056c5cf0159))) (q (q (w 0x8ec403400f801e 0x11762bb847e8053 0x3820bcc57102f1 0x8ec16540e1884a) (w 0xc2e31d830a8597 0x4121f8c42907e1 0x193412041058a66 0x11861168c188483)) (q (w 0x1ee21a5c2450695 0x13844634463845a 0x79620d81e488db 0x28aa179c22105e5) (w 0x3a3220dc94b0c62 0x18ac50a4473812e 0x174405444779456 0xdfe1bf86ea8153)))))) (q (q (q (q (q (w 0x69c23dc0110781 0x18bc49d447f8356 0x504593448593c6 0xfec0f34493844e) (w 0x1296208899c892f 0xe12253c6371aad 0x28c1cf44a9876a 0xf8405081e2873f)) (q (w 0x364a217c42f14fa 0x16c10944ab843a 0xb942b982370336 0x150c66d405b82ae) (w 0x1400689e28427 0x1464190868c85cb 0xc860b284a303fe 0xf04209809f092d))) (q (q (w 0x230a256c247187e 0x24ea016c8b3005a 0xe0a257c94b001a 0xd92259c223067e) (w 0x27f21b2c62d0502 0x18b461044b98d9a 0xa046d0894a8977 0x27b435f89691c26)) (q (w 0x9bc4b444c38d7a 0x394451544c58d7e 0x276c4a586a104de 0x206c49482810c3a) (w 0x208c52585631052 0x1e64641827b0282 0x2852264c6d5105a 0xb5426484cd8d8e)))) (q (q (q (w 0x25a446180091bee 0xb741e783d305d6 0x267c35e89291386 0x2a4c07983dc85ab) (w 0x110c16a877d0e32 0x101420589c31442 0xb564cf840d11d2 0xaa414584c313b5)) (q (w 0x1de438c87671906 0x1144202840b0efa 0x1ac3cc844505aa 0x28cc3a8802302fe) (w 0x5041b08e2f063a 0x20b43d88a211386 0xa2e4cf82270daa 0x37dc116803113b5))) (q (q (w 0x3c407988c312d2 0x21c4515872b1252 0xcc467d83371296 0xb54228828b05ba) (w 0x5fc011806b088a 0x1ec43cc875111d2 0x38bc519882d081a 0x89c18e86d506c2)) (q (w 0xc60a089c3133e 0x1d1c3a887fb1835 0x1ee679807a8517 0x5760a085b502b9) (w 0x276a046c08d0eed 0x4541f542a98af6 0x203c04487cd04f2 0x276c241830b066a))))) (q (q (q (q (w 0x252c3178a150836 0x24a43f5855685ab 0xf41f542dd8906 0xb5425e82dd04f2) (w 0x203c24183350616 0x15043178a150c52 0x30244a5841b13b6 0x1f3401e8b3685ab)) (q (w 0x243404684bf0942 0xf6241880f0af6 0x2364a5862f0999 0x23451986330b1d) (w 0xf444d82d510e2 0x85c4f686cf130a 0x276c4a5862f142a 0x34f4505408d8c52))) (q (q (w 0x276c10b89ed011a 0x252c3178a150972 0x282c5608daa811b 0x27b401e889b1a7a) (w 0x261436689fd042e 0x2343638a330d9e 0xb5628e87c6807b 0xb762408e7f0c19)) (q (w 0x1c6c185ce450099 0x12aa198c0090e26 0x1b244fe4335962a 0x30241548a8c866f) (w 0x15d46ee42a9945e 0x4cc717436182b6 0x1ec453687191526 0x1b544168751173e)))) (q (q (q (w 0x5c4179440d8432 0x1e04343806f0686 0x28fc38b87191526 0x2af41c189c903ca) (w 0x4cc3d8879914d2 0x20ac1e483d3027a 0xc5c18e882d1046 0x79620782270daa)) (q (w 0x1af42628b4713d9 0xd0e3668a14862f 0xc7409e840d03c9 0x6020f2c37d0e1a) (w 0x338218ec17b17e6 0xa0418f440d8942 0x106e1ad8b0e863f 0x1e9c3d78abd1835))) (q (q (w 0xf5c2d087f6888b 0x103c6b244b98442 0x13260508bbe898b 0x1242266ce1904cd) (w 0x291409d8c430046 0xc52248c5b7041e 0x208a118c5db0462 0xf0c60643159032)) (q (w 0x134e35e89de8787 0x3aa26ac32f0259 0xfbc07544d99712 0xc7e207831e89b7) (w 0xc5a270ce230981 0xc5e00689db0c8a 0x200c02684ff18f5 0x3ae42fa87431c12))))))) (q (q (q (q (q (q (w 0x20a40398071157a 0x1b5471786871056 0x34f450585b50436 0x230c4e18a2113b6) (w 0x226c4a5808d198e 0x28cc63f80ef0552 0x1f3414e8a150d96 0x24a45c48af3136a)) (q (w 0x360c2d3429d872e 0x3c54273c98511d2 0x3bc3658a33053a 0x24a45c48c7f136a) (w 0x261466388c3072e 0x2ff214ec2a91136 0x4bc69984e70b8e 0xe5c36583951466))) (q (q (w 0x19b405244e7930a 0xacc62e862100d6 0x208c3b98a4b0ffa 0xaca052c6d5105a) (w 0x2940bb84e9994a 0x9ec2a58c3b04c2 0xddc154889b09ce 0x2964c2839701de)) (q (w 0x28520bbc2391a75 0x261421486cf014a 0x29614e894b011a 0x32f411c85770891) (w 0x252c03989db10e2 0x13a2224c2a91136 0x360c22444e984f6 0x112603584290f9a)))) (q (q (q (w 0x1cc224817710e1 0x252c13084e900d6 0xa6404682a91136 0x328a0bbc3110636) (w 0x1b2c0bb4449822a 0xe5c14c844906ee 0x23a478a8c3a82ef 0x10a427380a502ee)) (q (w 0xaa444d808d053a 0x156c4c28cc71186 0x1b444fe40a5945e 0xf2052c985014a) (w 0x130c50a403d8c6e 0x27f401ec141007a 0x234154889b135a 0x5de22480a513b6))) (q (q (w 0x293c515806b10b9 0x23a409c8205189a 0x230c154889b11e2 0xa043648a3303a2) (w 0x276c4a586cd142a 0x30a102c177014a 0x15b42418751157a 0x276c416882b093e)) (q (w 0x3bc09388c30daa 0x30e154889b1416 0x81406189ad13b5 0x276a061c177011a) (w 0xaa444d808d007a 0xf605280c313fa 0x28ba052c5d901bd 0x153c1bd40c3807a))))) (q (q (q (q (w 0x7f40eb8cea81bf 0x17f20bbc0b9045a 0xd2c72642058dfe 0x20dc06c422d87c2) (w 0x29f422b42998a66 0xda14ec28306ae 0x20468f40378312 0x2040a683c08103)) (q (w 0x27f410b89ec829b 0xfbc197846e8697 0x10a64e285ae87c3 0x236222bca5518dd) (w 0x1b041a5446f907a 0x139e03986868987 0x27a2274c5d116c5 0xf02276c00d000a))) (q (q (w 0x13c66868cb106c2 0x28a44fc84ed078d 0x15d411a84f0878f 0x36941fc44f5874a) (w 0xf1e51489d7078e 0x13ee1d2857509e1 0x8b227ec6bf01d5 0x3aa116c089013e)) (q (w 0x85c4464397872e 0x1aec1a545019116 0x141e35e89ee8a07 0xe52285c6bd1165) (w 0x278a02bc05900ae 0x331c075450d8d7a 0xd2c18b803c8a23 0x1aec368803d93fa)))) (q (q (q (w 0xaa444d431781d6 0x148e35e89e08a2b 0xc5a293c6bb1415 0xc5e1e380eb0286) (w 0x27ca294ce0906c5 0x92c4f8454985ca 0x153635f83168497 0x15922a7c00513e1)) (q (w 0x1e6c081455396ee 0x310c21d4555824a 0x157629d86068ab3 0x157e45980051169) (w 0x2d52180c5a10601 0x27fa2b1c8b30246 0x4541bc4565842e 0x15ee2d685608acf))) (q (q (w 0x7fa2c2ca691ba1 0x153c4f0458f8472 0xdd61ba80ea8a9f 0x16f420e82091735) (w 0x6e60dc81e68413 0x7f21a7c233069d 0x5f221ec0b9087a 0x69c21e8df716ba)) (q (w 0xbc4057417d8222 0x11ea178c0d901aa 0x157221ec01b002e 0x27c2a3447b848e) (w 0x11fe005847f03be 0x389a2a3c6731545 0x144c8455d8cf2 0x16545934591931e)))))) (q (q (q (q (q (w 0x2dac19c45998b5a 0x105a19cc5bd083a 0x14d421e459d8b5e 0x2db451e8e828a6b) (w 0x292c534837e8b4f 0xc16140830486ff 0x3aa15cc5dd0571 0x109460145a987da)) (q (w 0x1aec4a443ed87da 0x171654c84fc884b 0x1aec2e3c6bd095d 0x175e4da80ea8b9f) (w 0x24f22e7c5cf1279 0x252421284af1b4a 0x161441144258a96 0x7460e880ea8b0b))) (q (q (w 0x812093c12701d5 0x46407542058a72 0x1fec63a86d88a73 0x5ec3a4875114ae) (w 0x1b4421f45e39766 0x279221fc5830d92 0x6d22f4ca21001a 0x351c05a88d90746)) (q (w 0x92c55d890b0dce 0x74a05ac00d0ab6 0x17ae064800d07de 0x17c614083150da9) (w 0x27ba0a1c14301d5 0x3ac491861308de 0x1448587010d7e 0x92c48584d488df)))) (q (q (q (w 0x156c36a88231582 0x11c40e944d5800a 0x13544f48c4d0b8e 0x23640a086d7047a) (w 0x208c560824b107a 0x156c00289e30daa 0x374430e831483a7 0x208c53481d30b22)) (q (w 0x278c2ad86d51ace 0xf9c27e41d3800a 0x1bfc0968e4f15d2 0xc562ad87b70496) (w 0x27a418a846f0b21 0x278c0e9862b090a 0x74e002890b0ab6 0x3c06481ef1275))) (q (q (w 0x74c1a0800507de 0x104c602400f82e6 0x86414b82930abe 0x1a641c084af0406) (w 0x189c4f4827b0c62 0x92c247866b0156 0x38f459a8d491ba2 0x1e5c3cc871d108e)) (q (w 0x3c2c8840f070a 0x242c2ad86d70c52 0x1441e88d90282 0x3e0b981d30682) (w 0x2ae36a81371045 0xa7c3358bf10d41 0xc9c29585d90936 0x8f403b846b1bea))))) (q (q (q (q (w 0x1e1c201824b0e06 0x236431b8e071582 0x20a440d8823107a 0x2ac11583ef0daa) (w 0xd042ad800f000a 0x2d203bc17303a6 0x2d652580051582 0x2d403b85eb13d1)) (q (w 0x1b5441180ab0456 0x142ad81d3001e 0x1de1d280ea801f 0x2c140518ceb07d1) (w 0x1bfc29880a91bea 0x2ae11d890b0a86 0xd5c5de81f3085d 0x3c4ba40b594fa))) (q (q (w 0x2b5421a84150b06 0xfec0f181e10142 0x27bc4f586bf01d6 0x30f405489df0dee) (w 0x242c11d81bb0356 0x35c189843e826f 0x2b540f981a905fa 0xfec24b81e30826)) (q (w 0x8ec0dd80b501d6 0x104a05ac0a31216 0x10d458680a105fa 0x277c00789750872) (w 0x242c2b8857d0a02 0x1e414c41d38476 0x46458681e108c6 0x2ec1fd823b1216)))) (q (q (q (w 0x146436785128233 0x12b425181650642 0x2ec0e981190b06 0x122c07580b51bea) (w 0x17ec2fc89ef13d6 0x2d611d86f70e06 0x180c059816503fe 0x175461e8105095a)) (q (w 0x160a082c0ab0476 0x2a5a08cc5f91b32 0xd3c2c141ef8a76 0x7bc2ec843d0146) (w 0x180c05a81188457 0x2ac11d81ef0456 0x2d605980eb020a 0x2bf40fe85fb026d))) (q (q (w 0x2cc05a85d10356 0x118a05ac0eb0476 0xf8c21e41198826 0x3c4ba81630052) (w 0xe7c4f5888b03a6 0x2cc05a853f0afa 0x27bc08289df0232 0x8ec07583fb15a2)) (q (w 0x7ba05ac48b0156 0x3a7c21e410596c6 0x1744055823b010e 0x17fa043c9cb016a) (w 0x21c11d80b5020a 0x2ae1fb80ea810f 0x3aa05ac26901d5 0xddc075410586e6)))))))) (q (q (q (q (q (q (w 0x4de13980ea8233 0x3aa090c12101d5 0xdec07541d386f2 0x4ae1b3812a83df) (w 0x3aa091c12301d5 0x43407541118222 0x45608a80ea821b 0x3aa08ec11d01d5)) (q (w 0x4a4075422b86da 0x8ee1b780ea8253 0x3aa11ec3a301d5 0x9b40754269874e) (w 0x9ce1cc80ea84db 0x3aa14bc39b01d5 0xf9c075429987ca 0x9be13780ea853f))) (q (q (w 0x3aa13ac27501d5 0xd9c1d6427784ee 0x9e61b38278862b 0x3aa190c36b01d5) (w 0xfec075434186e2 0xd5e58380ea869f 0x3aa1b5cafd01d5 0x2f7c075436d96ba)) (q (w 0xdc65c980ea86df 0x3aa1b9cb5b01d5 0x24440754377987e 0xdee61980ea86f3) (w 0x3aa1ccc91d01d5 0x322c075439b990a 0xe9665480ea8747 0x3aa1d3ca9901d5)))) (q (q (q (w 0x336407543ad97ce 0xf9e68680ea87cb 0x3aa1c9c39301d5 0x5ac07543e996d2) (w 0xfbe4a980ea82d7 0x3aa1fbc90901d5 0x37cc07543fb94e6 0x10fe62b80ea885f)) (q (w 0x3aa1fec3fd01d5 0x1d0407544639962 0x11c66c880ea88df 0x3aa242cbd301d5) (w 0x1e94075448b928a 0x128e74680ea8937 0x3aa256ce4901d5 0x37dc07544af9a6e))) (q (q (w 0xbd617a80ea89ab 0x3aa27ecb6f01d5 0x3bcc07545139bc6 0xfe01f80ea8a63) (w 0x3aa2afc58901d5 0x38f407545899612 0x176668280ea8b8f 0x3aa226c44d01d5)) (q (w 0x1c9c07545eb9cf2 0x17ee3ef80ea8bf3 0xeba0c5c18b01d5 0x3dc07543af86ce) (w 0x97612e80ea81ef 0x3aa2fec36714c9 0x2bcc07542fb85f6 0xfc61f880ea8bff))))) (q (q (q (q (w 0x3aa0dac1b501d5 0xd9c08f44138826 0xd9e69980ea823f 0x3aa24bc49701d5) (w 0x13ec07542a98552 0x145628a80ea89f7 0x3aa1f0c3e101d5 0x13d407544f189e2)) (q (w 0xf601e80ea89eb 0x3aa06fc0df01d5 0x112407545678ace 0x158e2b180ea8893) (w 0x3aa300cc8901d5 0x30c075447388e6 0x5f60be80ea8187 0x2b62075c3ed01d5))) (q (q (w 0xfb64ef88d9107a 0x1816006800511b1 0x352295c52b0a69 0xa640e940d58112) (w 0xc4418d80d88533 0x28c2123c36d048e 0x3b6c4ce4311891a 0x146c2928ee08637)) (q (w 0x14d41d0886e8a6b 0x14d611789250a4a 0x1332303c4331461 0x74c07782bb026a) (w 0x284c31682b104c2 0xcec3b98751137e 0xc245768b9f0d9e 0xf141e483d1059a)))) (q (q (q (w 0xcec61b8455089e 0x7a43738a1d1452 0x1d443d8899d1306 0x33b417782be8613) (w 0x9cc13782950a26 0x1d2c2ac42ef8c86 0x13363d387ab1496 0x13346b284550b49)) (q (w 0x16d4110877b0f8e 0x14122acc59f0b2a 0x1de457687131526 0xca45cf84090b4a) (w 0x11141458d6508aa 0x10262da82210ab2 0x1d0c222ce09197d 0x1d441458a690ff6))) (q (q (w 0xa2e19484550e8e 0x28a2282c0f10a09 0x18b43ec45599bca 0x1d6432a830f0d42) (w 0xf141e489830dc6 0x13428e81cb1d16 0x16542ac833b186e 0x11542f985f51c12)) (q (w 0x1fec5188cd3145e 0x1d343a8828b1036 0x26fc50e84cd0876 0x165416a428b8a0a) (w 0x1fec2f985f51c12 0x1de4473840b0612 0x30dc74583c9080e 0x26fc50e86930676)))))) (q (q (q (q (q (w 0x28ba16ac4550882 0xa2c16a8cd30ab2 0xb56249848c8517 0xf02184c00f1395) (w 0x136c5ff430f834e 0x13364f586bf0927 0x2b542acc8fd0afd 0x277c2f6823500ee)) (q (w 0x277c2f685588c17 0x37d429782f08ab3 0x100c0ff83c3086e 0x2cc4bf827b1706) (w 0x4741fb8a6b0942 0x24c30581bb0ab2 0x8d437380771216 0x278c26d85ed11b2))) (q (q (w 0x18c436a88231d26 0xbc62fd893b13d6 0x21846148add1a39 0x1b54414881b05e2) (w 0x136c4f489eb0c62 0x236427a85fb1276 0x10de35d89ea85e3 0x18c436a455993da)) (q (w 0x24ec525882313d6 0x27a42ac85fb05e2 0x5341fb819685e3 0x2a9a040c3e70102) (w 0x236411a808105e2 0x6d44f085b500ee 0x1dc485883d11b2 0xbc636689de8103)))) (q (q (q (w 0x11cc49d45fb8102 0x17ec4f1883b067a 0x10742de88610a4a 0x13ec46c8b110492) (w 0x27ac04089df09ea 0x2064f484411216 0x30a124c6d11309 0x142c46040c38d7e)) (q (w 0x260c10b818c89f7 0x21bc6208c66831b 0x197450242d185a2 0x9bc30a44818902) (w 0xd3423345fb8c8a 0x2b4c16c434d8df6 0xb663c982d88c17 0x2732307c2211169))) (q (q (w 0x6721efc12107be 0xf7c26946138a72 0x1aec04643df93f6 0x2612105c20b0c2f) (w 0x16d466b46198d76 0x185e30b86868c43 0x86c44c8b9716d9 0x2264504886f1292)) (q (w 0x49c1f546259182 0x18ce49b8b430c4f 0x89431ac6bb10e1 0x82e10586bf0c66) (w 0x86c11283a51095 0x150435f84830c66 0x22940398616874b 0x139c4a5463390ea))))) (q (q (q (q (w 0x18cc2d08515011a 0x155c07781271a36 0x120c10583a50d7e 0x2acc2a0851b126e) (w 0x17ea105c6410906 0x7641f543a58d7e 0x120c35f84ae83b3 0x149a105c20b095f)) (q (w 0x149e2b684e78496 0x82e5e185770416 0x149e5e185770a4d 0x18ce26880831d0d) (w 0x18ee32f82750c29 0x196c35d808d0329 0x196c29382f90b6a 0x196c6a54195926e))) (q (q (w 0x352a31ecbc30ada 0x196c5e1856d032a 0x1edc01e899e832b 0x226c35f84ad142a) (w 0x196c0ca863d0d76 0x2f0c2b689370906 0x120c1d281958a4e 0xacc7758622874b)) (q (w 0x20b441187730ffa 0x27cc31782810daa 0x18bc2f842b3927a 0x12b435d8a14895b) (w 0x3417c800d084a 0x185413083a50566 0x24dc24181951446 0x82c5e1856d0c82)))) (w 0x32b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,170982581846078),(4,207993875794555023565875363844),(6,139102516093015),(7,626461740363005135755424489497),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,1261025489527685125),(20,8301967182756440096913),(21,10920940892388331790341),(22,47152682302493003382161436),(23,1157564208629350464),(24,5111642626576471521407304114561049),(27,959350843404001413),(29,139103321989303),(30,9298122889581065871412),(31,8560244123285746647092),(32,702640713217089569),(33,623994323909180582197724250245),(35,170157302114651187086601204246794580754457),(37,16912416821),(38,8276094662233603991441753449431069),(39,633893310382786279245698236561),(40,479136350120297425260026517543042636890116),(43,855785096552194183),(45,68010010381126072934850713),(46,12214509622),(48,1013429777355940046),(49,7969822193993922060423),(50,38386973832963681350451225),(52,1139534415212847257),(54,16980517057),(58,14093884491596093415511),(59,106115288473652),(61,421967749342211455522532582621320298250244),(64,42041703669950173182053850314432766004),(67,76472860080309007312625748),(70,1134999473396588649),(72,15237582609869884022815),(78,2150098845719558013830939430526982),(82,9445746389465640984721),(83,7859249834636969582728),(84,9445746396065931976861),(85,103915459944500),(86,1148557008301678808),(90,95119098552372),(95,12618036868861837647879),(97,9298118385984391315577),(98,140201960456276),(99,3568500366793346693032449944603238202729480198),(100,139104395731132),(106,62871558931734012827369605),(111,70125704383946569150660660),(112,1139516821147476115),(114,1878015339741216787),(115,954846144130785364),(117,869297543091298356),(123,9334957825988546854964),(126,702645112807268373),(128,13023815693936053395461),(129,80273342496881),(130,103366442385460),(131,38387564200847577683779625),(132,10330559509787811454981),(133,84628017354219986402648089),(134,84122639949876),(135,89464680084040120937947153),(136,86321663205428),(137,117111478526099),(138,117107988783156),(139,28412966809682178847457300),(140,101166076821556),(141,1013427027301343385),(142,84122639835188),(143,702645114753835061),(144,117108257234996),(145,86321663090740),(146,7859159740101682143365),(147,117108525670452),(148,117107988668468),(149,5756068780064155664437),(150,1139543211977023664),(152,381133865048022566926482073413704879431705),(155,828757449729155124),(161,139104395730996),(162,15089733919008555704326),(164,9445872500154771898583),(165,5679649156072255238051612384763926),(166,4868313155728683744143699696869508),(169,626455997522892336470261244054),(174,314470925933356879279032705049),(175,9335016377178527531072),(176,968361341193584760),(180,626465669999504545310672756929),(181,101165606936628),(182,963870386419859607),(183,954848893111279751),(184,14093884491595690663998),(186,933476915841682148304714448951),(187,4888610422728648514998616997470353),(188,1153045214095073481),(190,5172564143276018035603335202086964),(193,1860043274644168726),(194,2029313002487754702868),(195,3837386676580274069545),(197,42041399413999077003695193706546102324),(198,8053760054),(199,421971072472991200474520751224708365787158),(200,8301967165713808564359),(202,8892290020758076203063),(204,80273342496853),(207,9408979019154379514015),(214,10201243672),(216,1724970473886646375),(217,16980295765),(218,76472859994754358623592500),(219,9445746393866908729503),(220,539800194736035733280776142988),(222,3837386685925652897799),(228,240186059803931909357631078412),(229,435580207154399965940830382033066233430045),(230,12987016787980898795549),(232,1013428127953821748),(233,103365100077108),(236,959377234233401501),(238,1764733055693061634021262897496068),(242,2576165633193640785307732891901977),(245,28412044404924499362005014),(246,153825244086837302079562842845804893495300),(247,846777896022474804),(248,16912416853),(258,9335137992517187469517),(260,4685909894467307167773),(261,1085484622212046969),(265,72846082454832482526281868),(267,712789),(271,1139528367697477686),(277,103916265185332),(278,4077242232316872354533981060997253),(280,77077322994646862515134621),(285,101715899752500),(286,106115288604724),(288,4575283464424686731308),(291,4564057201005875482563798098837556),(292,138552894521398),(293,1139533865389334624),(295,163),(296,1335320),(299,4464580475937247166496),(300,911200337936751537397774688273),(301,1148524020670759033),(302,959367886638841884),(303,2292169806059659504054935750869000),(306,132505446981796),(307,1315079681447600132),(308,101716168220724),(309,1139516819536814132),(310,92919806599220),(311,11342749748),(313,101717107875892),(314,11611185204),(315,11074052148),(316,774711505958502453),(318,144296839149656700434263349706304727998468),(319,11806425149670160539665),(321,869296994543485073),(322,80273342496893),(323,2064547),(324,1736867),(325,3925366758742624969128931772894290464366370841),(326,12986944727088997072925),(331,101717107744820),(332,842263300809064500),(333,29319919505384022590332953),(334,4503172830366779974592985813885070),(335,139100906020916),(336,1035923583082487942),(337,1035927981128999046),(338,1035927981531652230),(340,138548733771828),(342,846815369845845438140689137751),(343,1860056471602651158),(346,10330469437794794242065),(348,120410953179295),(349,10330469431197724491796),(356,3568273057008844520987282489614878585668354080),(357,1013428127148531857),(358,311992928758686608703401328670),(360,477897147109520365625875038224),(361,549710363957796167558068674705),(362,631385691389224118321794261017),(363,111225344837124888237309997),(364,38386973733878991050555409),(365,102266259734690),(366,1044947826982305928),(367,96725429056282854917668884),(369,61147003104704681136571173945312116802),(370,1139537157682937943),(371,14228062295),(372,9408974489714014150812),(374,116558031536260),(375,72844532901309793610817588),(376,127007820791892),(377,479170744036687511012086748975743252226077),(378,58035486826496356852596788),(380,138548666638360),(381,68008866462291280396353588),(382,62871558931741709610090631),(383,71333560125763489279221905),(384,309519165960682786820964196377),(385,257506036793989633953746829320),(386,89464680079549716725309476),(387,139652406165588),(388,626461737632859972556747628569),(389,555406626740450912682315862942615488167965),(390,9961593115210722435078),(391,8855153314043402436740),(392,8456699958),(394,864792845495762997),(395,869295341517537332),(396,8855446084306689687696),(397,84631891463228132818100244),(398,1012719580152844817852717539348),(399,38387453524891682856165417),(400,103916265316404),(401,131957436235919),(404,11806488200064071442464),(406,62569327476838052316414088),(407,1139543209829343394),(408,263407994123709836569747424195309331632810708187529220),(410,36573843258877927512842257),(411,140204644991062),(412,4685909887870237401113),(416,103914923008052),(417,138552894521446),(421,138552828133500),(422,77077913200375332196516015),(423,139100905775156),(425,837766848812695697),(427,1139511871331794996),(428,62870636594538024132509831),(432,7933005276386017091719),(433,2515281262251981731506388558430236),(434,4685981958109330333737),(435,117110337478708),(437,140754468184116),(438,851275997957562420),(439,1153060604707446836),(440,101166680801332),(441,1139514621251829812),(442,103366442254388),(443,968361341596360756),(444,824251650474549300),(445,1139516820946059316),(447,15237582619768039129175),(448,19647332212727234408218646),(449,11806488200064608370720),(456,7822243730107432730708),(457,77077913200372031916605492),(459,106115288719412),(460,101166412365876),(461,1139516820878950452),(463,61964864567030738534408327),(464,477898356109135971996419629198),(465,1139516820879081524),(467,140204712665140),(468,9445746392766927315089),(469,14228103288),(470,7859141733400089698356),(471,9335092916379678318617),(477,1736829),(478,17047388286),(479,14228373534),(480,131951194325124),(481,542276074888402492169013944465),(483,1966192),(485,138552693170260),(493,307041168638452088749129302044),(494,307041168527758110209454997532),(495,117658012532788),(496,633901773564405265465680855092),(497,68010157743385838343037070),(498,959348643239198748),(499,65289410679057909309022260),(500,101166680875060),(501,14295834772),(502,529902417003885827552403161143),(503,118211795427380),(504,869299743725207604),(505,5829873724570430832665),(507,689132665597231156),(508,131955623403632),(509,968391031362986036),(510,1139543211976663092),(511,116559507824680),(515,14610298723676822274079),(516,172881056634404904272801227475779668123673),(518,70126220906302428157190279),(520,116561118437440),(521,1080950232232017972),(522,1139528367697231896),(523,1720444882952609847),(524,8264852992934283845665),(525,1085469776657268881),(527,140201960308790),(528,139102583947384),(529,14228062261),(530,117111478616104),(531,1148524020670759074),(532,21103644608692608973194863281422131204),(534,77380661164111953510400169),(535,100616656551988),(538,860288145685758111),(539,14228103252),(541,8052809885368284702762095335383058),(542,131956026753228),(543,7859218308337650155572),(546,34897276695311305196193266727534132517329560764448),(547,139104395796644),(548,9298118361792853803060),(550,5192928279893476485829761893859380),(554,11806208965891655467037),(555,572010482681241625),(557,1148541613930717359),(558,123709353992393),(559,89464975227449398050234376),(560,549700692145365843257385468049),(561,65289927187891973176582196),(566,2515281262251981731508037960089628),(567,65288783381669163299807284),(568,959367337286344756),(569,7416460405278927691828),(570,887298196832829572),(571,9298240003512342618217),(573,9445746394416463192209),(574,119860593524936),(575,39881079407247598168028128976189948037),(576,16174915785),(578,100615582687284),(580,119861063303365),(581,9335065917327875973172),(582,17113743414),(584,56830176156968597781785874137180528665),(585,139103321989172),(586,1468220762757849094),(587,9334773163559008436276),(589,1139511321576022068),(593,7416460405278927552564),(594,14228652096),(595,127007083233413),(596,1396149423549374486),(597,11806208975237504278545),(599,1085484621674913913),(601,96718751551107551914565649),(602,16980517052),(604,4612122911576070422557),(605,111225861386506744732450857),(609,138552828133461),(610,96718751479049958212427805),(611,15053020595190753755202),(612,72845455256526777952116878),(613,923326993851793540),(614,1139534415011520596),(615,315820256148460409418912161102249963167880),(616,932334193106534532),(617,117661972242518),(618,77075441242078467832651828),(619,986377388634980484),(620,869298643609600052),(621,139101174472756),(624,61149193859985030140541259505046765672),(627,123159664599136),(628,123709756268701),(630,1139542655241158743),(632,594276508784246998313030852660),(633,4169401060404111065105),(634,72543482182159084234678324),(635,1080990367828877417),(636,8702163913194689032935436039241760),(637,14228357148),(638,846777895552704564),(639,1612345848116158543),(640,117661972496408),(641,138552828133497),(642,3468379716619109343251),(643,139652204839033),(645,116558702518300),(646,126458065264742),(648,959372835784204340),(649,103366375317556),(650,138546787024920),(651,1148557006153965730),(655,12986944728737727643665),(657,123159530381408),(659,117111478231136),(660,3925099952609621029030692009547774545323360284),(661,1080987620258488521),(664,55617007907890002828402740),(666,32070850690196588342734580315711086673),(668,86321931657268),(674,139104395894985),(675,314470925711982435748956061728),(676,1139537163924217958),(678,106115153993840),(679,1139533865390080096),(681,29319919527919614054105110),(682,527419282152768146927441199217),(684,16913170516),(686,3925084980185476497832361012339828235668865028),(687,139104395534388),(689,7822090597270244720668),(690,139652339056725),(691,959370085729984564),(701,1540284404982276118),(703,4543789653634645879776375574003857),(706,1697926885889548343),(708,1139527816062410804),(710,46527685886543914835876999038440308761),(711,67102504287595721525436558),(712,1139528367697559616),(716,3579078225696647258134),(718,8032780027623381437812186888495159),(721,132504910110884),(722,14905541226988472623148),(723,34155733486817281222803473),(724,106115556941876),(727,119688342092277903713206338),(728,12986944727088862855199),(733,12986944721041146249247),(735,1540300897656692758),(736,1540281106178498585),(737,14295474309),(738,140204712665209),(739,139103791587380),(740,1540284404713381913),(741,77380661380308926490812592),(743,117659019452456),(747,103366442131508),(748,1139511871331835956),(753,20771479586612698466441764311471931412),(755,1144037465621446814),(756,558512881428783188),(757,127556838793268),(764,959372836119715892),(765,1062960026132750388),(766,5756068781163868618805),(767,959370087072161844),(768,1153060608667033652),(770,1139497575264215070),(771,869299742114300024),(773,314466088827968227580324397073),(775,7895909078421643730977),(777,65288783381671362859958324),(779,76168525286683553191591944),(780,138550679904310),(781,29319919473846178935914516),(784,314466089639706018971379728392),(786,4543675746224889486489819124727828),(787,117111478526004),(793,4706034073672857895523257934823556),(794,138548129767440),(797,1085495066699866164),(823,279808000370424893023302664236),(828,12987016787981436035104),(835,4464580457792821952520),(843,18135842811238431282331656),(860,4685909891719199383577),(902,1491011),(903,6287762395322985626488614850469894),(904,1769950938648330244),(905,1787965337157812228),(908,1823994134176776196),(909,1842008532686258180),(910,3514711),(916,227052842434582),(917,19948751844240868136501252),(923,3318031),(925,3481873),(926,3547409),(933,3449113),(935,3514649),(936,3547417),(938,3318043),(939,3350811),(940,1842030525603495980),(941,3514653),(951,3481897),(953,3547433),(954,14499618272979467206722),(956,1783483730447679532),(957,14942340130748496445506),(958,1819512527466643500),(963,139103791849673),(972,3547447),(984,3547457),(985,32040297760945562395926534),(986,3911115110478942609412),(987,38387195238940657437827097),(996,954843394345042004),(998,1134987379439861884),(1001,4685909891718998056985),(1002,2793793),(1003,869295344739147911),(1005,1000352270494138392211066626080),(1020,963850593599782998),(1022,3383655),(1024,3449191),(1026,67103020796430335752716433),(1031,127007888842916),(1037,3481969),(1040,1008886589873487968),(1048,657604719426961424),(1090,548888),(1091,119860593524856),(1098,10330613552982870114321),(1111,7268841412844082880644),(1130,711649014467035166),(1142,106390158035981836829073433),(1146,1585381974309847072),(1151,9334876755697226473629),(1153,1396163717603188767),(1165,1013428127148482695),(1173,2398355975300804935697),(1179,14295834777),(1208,9445818456959444779215),(1228,1720444882952626235),(1234,905298849701363728),(1238,118211795820692),(1244,1148540514217484408),(1246,3579051193653321211912),(1248,80273342496888),(1250,14647012062339038109700),(1258,14610330271413866733609),(1299,14295834645),(1307,1540287703919812687),(1309,16980475965),(1312,1720444882952577055),(1313,123314603042287727034376258),(1316,106690655276233193636855816),(1317,3383639),(1318,3383607),(1320,14905446626656480772125),(1321,2287643980713353723924),(1323,3416445),(1324,10330568524683647590420),(1331,15503179896),(1332,3383679),(1333,7822108621017824526366),(1334,1000352269719158940293994381341),(1335,1148522919883980959),(1339,1067469668241768532),(1340,68010047175512486482985096),(1342,869299742987010207),(1344,7416248718502241697832),(1345,119305065365528),(1346,119307280253024),(1354,7674552683927042113669),(1359,34155954870289456265691158),(1360,4685968444013859799072),(1363,119307280056404),(1365,111225640025578959729721392),(1366,1157494381789249600),(1367,9408668240539762811030),(1368,3416405),(1369,139104396050628),(1373,127007821119572),(1374,3514721),(1375,29319919527907518755242016),(1376,15237582615368918556697),(1380,8191327264457543114887),(1382,1720444882952658999),(1384,140204712927420),(1386,689132662241525788),(1389,1720444884026613847),(1392,900804048113532980),(1395,689132664657707060),(1396,140754468872380),(1398,10330568516987066195975),(1399,8855126288044705611828),(1403,7933005284632488460420),(1409,3416373),(1424,77380661308242536426627225),(1425,1445725306958438462),(1426,227055460081686),(1427,3579091739247999451158),(1430,1139516821281816738),(1432,77380587377133459179020441),(1433,4685765761687045324832),(1436,64987179116064012466552977),(1439,84628386433217747979804692),(1442,5152286701149998147341654684778638),(1443,127557644656804),(1444,711652310518341665),(1445,572004985794387999),(1448,62870046294216368882516103),(1449,572008833883758630),(1451,1135039063063625924),(1452,623994324093810174514053849224),(1457,122060488827037),(1459,1012719580152844812904445411332),(1462,10330613552982870097937),(1466,11437445244293988294681),(1469,1585381974309830688),(1471,34155733495824480477544465),(1472,19647258394216945212899336),(1478,7822243731756700311687),(1480,140202430685341),(1485,4685909895569302077472),(1486,864776896871931929),(1487,10330361346456203501573),(1493,12987070831177568067609),(1494,10330424401798990340103),(1495,58337681405931764137058449),(1497,19647258394216945212899348),(1498,11437274089914821238809),(1499,4685909894469454970912),(1500,10330415389651463372805),(1505,14497259721),(1507,716158662482231443),(1510,4464621008333759127584),(1512,8080520668986331078804),(1516,11806479192864883712025),(1518,9445818464106941358256),(1520,1540278906014343187),(1521,1720444884228038750),(1530,10330568524683177787400),(1533,9445818464106471563440),(1536,138550747054204),(1537,855787295844065437),(1538,626450254497965287935378170004),(1539,1035937873579024425),(1541,16913170553),(1543,8855473099851636269140),(1549,15238595941778422620192),(1560,1080973869852729385),(1563,11806425149670160670752),(1565,138546921832502),(1566,120410952949917),(1569,1540282755445891091),(1570,4685909893919564873760),(1571,1396149973036507155),(1574,4685981958108659130390),(1582,1540300898059345942),(1584,62871559003799854209179781),(1585,123625283020393905364606980),(1595,515043811359123902082040602744),(1596,14429438072),(1597,277330608654923736974124138512),(1601,1396163716931960851),(1607,168797668150216573936684183442075429158916),(1613,17181941869),(1615,207993875794555024665588318212),(1616,108312969494662),(1619,257506036793989633953746812936),(1621,4464580475937112850464),(1627,5866771765802279403640),(1636,1144031963700273247),(1638,999917878961037335),(1643,29319919473846178935898120),(1649,72846340893919642727358599),(1651,38387564200849228897681440),(1652,7564011834922329342097),(1653,72845455265533977341075596),(1654,7010591510957722427527),(1656,1396151622303997977),(1660,7674638256168252850309),(1665,828762947890700311),(1668,557139212270719285252192338054),(1669,1035950524204638342),(1671,16980517089),(1674,140754468438189),(1675,7342659926432953843847),(1676,7010591510958125006983),(1681,4103505915361204218941152340773624211686391849),(1682,14905446628856175190060),(1685,7969822190145161560199),(1690,140204712665245),(1694,15101239497),(1698,1035925232349929606),(1701,138552827387990),(1703,3579051193653321211926),(1705,10330613566177009647636),(1706,11806208971389683367967),(1708,12544222866020157857817),(1711,9445881516150320775343),(1714,11806353092076257116189),(1718,68009715161149554038136982),(1719,1035927981732978822),(1726,1697904892972556313),(1728,139104396050596),(1730,16980222140),(1732,314466089898014497342797111321),(1733,65289410566464070132859025),(1735,11843246591219194896409),(1738,14093884491596093202487),(1742,14093884491596093464663),(1745,118211795820740),(1746,14430150857),(1747,118211795853513),(1748,12987016787982039588881),(1759,11806488200064943972400),(1766,111225344864159681416273961),(1773,9445881516150320652447),(1778,17114833137),(1790,711647912471830561),(1796,1585320401457225760),(1808,9335137999664684212432),(1810,1008926177124515936),(1813,572004985794191385),(1815,4464580457792821968916),(1817,116558434082840),(1818,4464607518978239553577),(1821,1153060604506030237),(1824,17181941965),(1833,10330568523584068886553),(1840,124825649627337669183201321),(1846,59848285192545700758487175),(1856,1013429776952729720),(1857,12987016787981905371153),(1858,13909417045358889328681),(1860,1540287703248461831),(1861,11806353092076257017881),(1864,68009493773203469805756551),(1865,1860056472676524126),(1867,1697926886091186270),(1868,3300654586388159899674493626128887334977028100),(1869,1720444884026400827),(1870,1720444884227702831),(1871,1139523419156750481),(1873,8215069155850231684807248299835396),(1874,6789226074075533926550),(1875,959367336615452819),(1884,15089828501747556081668),(1886,68010047175525681025196180),(1887,824246153117728888),(1888,1544804498760589406),(1890,12281954424),(1893,3579082729298489434143),(1895,1013432525396369528),(1902,38387564236863727164506116),(1905,752181411314696312),(1919,111225344864159680141066285),(1922,824224709016805463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec04680c30061 0x34293893705f2 0x15b42a28d4a8063 0xc625780311786) (w 0x15b44bb800d0c31 0x119a018cbc30062 0x12f2046c23b0d52 0x1844035823b1a2e)) (q (w 0x10d40b182ef0c2e 0x190431d820b049e 0x149c5ce80ef0906 0x49c0188693062e) (w 0x3002061c6bf07d6 0x267c06188e91c56 0x24dc44d89fd0892 0x1a4c18b8bc30ada))) (q (q (w 0x1aec1f580310d7e 0x168402340318a8a 0x11c408a89c0808f 0x168431240c3885e) (w 0x282407781271182 0x24dc28d854107d6 0x9bc5e180310aee 0xdfc15b420b84ca)) (q (w 0x310c221871900e2 0x1dcc2da8b9b0b4a 0x1d4457687ef1496 0x1b641ea82270ff6) (w 0x26fc76287f114ae 0xace13089fb143a 0x15b44fd8f050be5 0x28242a58a83044e)))) (q (q (q (w 0xacc5e185770062 0x183432a854b1506 0x25243678a130ada 0x120c320826504de) (w 0x2f0c2bb80311412 0xbbe31388c08567 0x2824159837f8b42 0xace5e180310aee)) (q (w 0xe5425e85ff1dc5 0x1b64097848f078a 0x1fc452b8b27176e 0x168410d85b51756) (w 0xfc41cb88c11d8a 0x1954159899d0a22 0x1904241824f0c1a 0x15dc504854b1506))) (q (q (w 0xc44fd826504ee 0x82e1058bc30ada 0x2d24023c0471d95 0x109c537899d11ce) (w 0x2a0c20187d31462 0x89c02342b3937e 0x15dc1bf8a08808f 0xa8a1d2c0311786)) (q (w 0x1ab41928519093a 0x221c22686c70182 0xacc30684811372 0x93c26a86831722) (w 0x9bc49b804711ce 0x190431d89bf04ca 0x260c35c8a310906 0x2a0c2b689fb0416))))) (q (q (q (q (w 0x2f0c2bb8a090a96 0x2f8438c40478062 0x29b45d680230b1a 0x20cc3d887511496) (w 0x183432a86d91072 0x11c46082d507ae 0x89c35c8a31074a 0x2a0c0a08a1d137e)) (q (w 0x260c132826f1292 0x27ec24186410416 0xc42bb8a090ada 0x232023c54b1786) (w 0x1bcc30683eb09b2 0x239c51886fb1bb6 0xacc2d585b70b6a 0x18ec105898304ca))) (q (q (w 0x15b44fd84830c82 0x2f0c01885771412 0x2362a5824f126e 0x1fec24787510295) (w 0x86c2d085f30aa6 0xbbc4fd81410c82 0x120c023899d011a 0x28242b6820b1306)) (q (w 0xc42a58a830aee 0x8945bd40479786 0x21bc44a87510ff6 0x9bc4a480470a82) (w 0x82c4c1814104ca 0x15dc504856d13f6 0x2f0c2a580311506 0x15dc0188a0906fe)))) (q (q (q (w 0x2acc51740479786 0xc43208483008e 0xc42a2804a808f 0x34f45044031808e) (w 0x22644ce8227008f 0x203c509408d926e 0x28a44a4827902ba 0x11c49b88990062)) (q (w 0x3065e1856d13f6 0x11ac38283af0da5 0x3041ae80d303b6 0x7dc09381631306) (w 0x6ac1f58a7d1462 0x1f421e82d11722 0x93c00580b3073e 0x17b404682030062))) (q (q (w 0x83c473822510de 0x2264023821b1182 0x2f0c2b689fb126e 0xf0411685548183) (w 0x28c40ae898281a7 0x25244dc81631426 0x29c14e83a10c6e 0x14bc24e8c77097a)) (q (w 0x2cc1cf807d0182 0x28a4241824f01a6 0x21bc04682030062 0x230410788e7044a) (w 0x24dc44c80470436 0x44c5e1856d13f6 0x2264023821b1182 0x44c540408d926e)))))) (q (q (q (q (q (w 0xd417b8279054e 0x2f0c25b8b470c1a 0x7ea060c6270906 0x34e2d585b50c0e) (w 0x329c1b4832b14a1 0x165438d877b04c6 0x17cc02680bf0a3a 0x26411c80d319ae)) (q (w 0x28744df82a70c5a 0x7343a38a4b1606 0xebc50987510ff6 0x6043a486c3145e) (w 0x26644c80fb00d6 0x67c28b83230401 0x36a431085ab1462 0x239c04c89a50a4a))) (q (q (w 0x17f406e80e90b92 0x93c019811f0256 0x1d443fd87471496 0x6043618a2f075e) (w 0x230407d806b011a 0x22640188a290182 0x2692019c3eb126e 0x26741e88c3704fe)) (q (w 0x6043a787af0066 0x2304035808d01f6 0x28a449b88990182 0x5045c040338062) (w 0x2a042b38983078a 0x23c13780c3067e 0x28a44a489a50106 0x23449b88990062)))) (q (q (q (w 0x704741408f80d6 0x1cec55e82b5019e 0x1eac3d687af0e96 0x3a0a04cc5250676) (w 0x14940e181bf1492 0x71439d80ce8187 0x30c0c085a70e9a 0xcec292809904fe)) (q (w 0x30e0e683308133 0x3e43b8813f157a 0x18b412f82b70606 0xec413086cf1426) (w 0x26fc2a585ff0ace 0xcec1538899143a 0x30a069c0dd133a 0x2af45cf818115da))) (q (q (w 0x30dc3d587af0e96 0x270406e80d3078a 0x264437808900fa 0x26fc2a5899d011e) (w 0x2304035808d143a 0x28a449b88990182 0x28c2044c0330062 0x1a7415b408f9b3a)) (q (w 0x18b413085f70db2 0x28bc50981190b42 0x2661cd86cf072e 0x2dd45098ac114cd) (w 0x6043a38a4d1306 0x24dc44c806b144e 0xf1404c40c3811a 0x15c4e081150bfe))))) (q (q (q (q (w 0x30c1f8839706ce 0x1d4452b876f0ff6 0x289c0c087490e9a 0x2304035808d049e) (w 0x28a449b88990182 0x22604480330062 0x1094322826f0c21 0xce24180330112)) (q (w 0xcc044cda513f5 0xfc41cb83948067 0xce01980468133 0x1fbc05f8b9f00a1) (w 0x3a4c76085050e8e 0x11c50e89bf0b6a 0x23044a486cb1462 0x27ec3678a130a22))) (q (q (w 0x23401984a30da2 0xc451489371132 0x3c41984051849e 0x2cfc5cf81cd0183) (w 0x1ca4061c7470fde 0xdd206ec28101a7 0xf0207cc1270b52 0xc44d683fb022a)) (q (w 0x18b40de80dc823f 0x52e08a83ea81bb 0x28c44608ac10185 0xb745ab86c70b12) (w 0x52c4e080450942 0x120c2a586370bd6 0x23450e8899137e 0x252449b80511306)))) (q (q (q (w 0x28a4019824f0946 0x37446040c38062 0x5040618a1301f2 0x26fc0188a290a96) (w 0x260c0468a1d1132 0x128c4a4893700a2 0x11c0448033049e 0x1ebc3fd82f280a3)) (q (w 0x1d3c3a885ad0187 0x49c0bd81171182 0x50454f83eb01de 0x28a40468a1d137e) (w 0x27ec028899d0062 0x226469e8a091b4a 0xc0451740dd926e 0x19544a486e11182))) (q (q (w 0x1c2c1378341024e 0x1b2c30883eb0c1a 0x154425880dd1306 0x28a424184a11426) (w 0x2824028899d0062 0x123c49b88991a7a 0x7b206ec24f087e 0x12e42f18abf0cae)) (q (w 0x28bc2d083d70602 0x182412f86e300e2 0x282450e89bf04c2 0x28a44ce833b0c52) (w 0x73418540f9820a 0x2af421d831d0297 0x1eac3d781350e96 0x3e41e28c371766))))))) (q (q (q (q (q (q (w 0x26fc32289490676 0xc4514808d143a 0x36944fd8051133a 0x24dc44c8d3d1412) (w 0xfac09388c101de 0x5761a0861081f3 0x5ec15883c904f9 0x1d443b98455186e)) (q (w 0x1a9c038881f0f62 0x1b8c130865504be 0x12e4517815d01be 0x28744df833b0c5a) (w 0x3bc504899d1452 0x2d6206fc1271182 0x120c2fd80f709de 0x19453340f78062))) (q (q (w 0x37c50986cf1306 0x146c07b89490676 0x120c1f580f9097a 0x24dc44c80311452) (w 0x1444ce8033011a 0x36944fd8d3d1412 0x146241855101ba 0xa040de814101a5)) (q (w 0x252450e89bf1306 0x8f44a4862d1132 0x1ebc3fd82f3133a 0x2a7c2cc874f0ea2) (w 0x26fc4c18141167e 0xb32032c899143a 0x12ec338866f0b82 0xf2437186550d42)))) (q (q (q (w 0x115461b81cd145e 0x1ebc3fd8bd9089e 0x1d3c3a88a4b1036 0x28744df87470e9a) (w 0x28a44ce833b0c5a 0x99c1e48e9881a7 0x1ebc3b88455186e 0x52a06ec33b0c5a)) (q (w 0x1c643b180dd157a 0x5ec18e81350876 0x25244ce80d3173e 0x1941be8273072e) (w 0x270440780451426 0x45411d822b1182 0x152c07781270252 0x1440468a1d137e))) (q (q (w 0x36944fd89371132 0x11c1f580311452 0xc74576814480a3 0x34e2e0849080cb) (w 0x45a025c04b00a1 0x146c30d40dd81fe 0x23406e848f014e 0x14402380ff0066)) (q (w 0x38ea06ec9371132 0x3a943eb8aaf0e16 0x4ec4c188e7052a 0x93c06e812f0282) (w 0x17b449b88990062 0x12c08989c1008e 0x76437040dd803e 0x39b405e8439168a))))) (q (q (q (q (w 0xc4127870b1c76 0x12c02385ed0066 0x260c473839d0d96 0x226409781410276) (w 0x29a05ec55b126e 0x1d4424787fb11ea 0x37405e8023022e 0x14407f8033011a)) (q (w 0x270402389371132 0x28c205ec01f0226 0x29a41ed8d351332 0x1d1c1958333133a) (w 0x1a5c5dc8ca704be 0x2524316807104c6 0x23450e81bb017a 0x28a402380ff0dae))) (q (q (w 0x1441d78a130062 0x2f649b88990096 0xcac3fd87590099 0x329c3a883d9079a) (w 0x1c41318b9f0d2e 0x28744df89490c5a 0xab206ec89901fe 0x292c3fd85f50a36)) (q (w 0xcc04687470ea2 0x10ac5d740df808e 0xf444ce839d06ba 0x54c21640f7878a) (w 0x28c455684cf133a 0xee45f183531aca 0x1d5c28d81a50766 0x73c02685f50b16)))) (q (q (q (w 0x1d6c55e87a9038e 0x1e143c58b0314d2 0x1bc43780f706d2 0x4bc4c180250042) (w 0x5ec085818111ce 0x120c12780df1ca6 0x1b5c0198a1d137e 0x19142ad80ff0006)) (q (w 0x284c05e88c101ba 0x11c44c804b075e 0xc4514808d00a2 0x63c1b44003926e) (w 0x1d1c1308b03149a 0x2cfc52986110e92 0x110436589830282 0x30a010ca31143a))) (q (q (w 0x9659f874f0ea2 0x28744df899d091a 0x1d1a05eca2901fe 0x50459f89490306) (w 0x1b2c01089830c8a 0x2340188483017a 0x1441d78a1301fe 0x16b42d989371132)) (q (w 0xc2da8a310b6e 0x21ba05ec04b008e 0x13ac193852f0196 0x17dc32282c50c66) (w 0x14844a4830d087a 0x9ec140873709ba 0x102c1c38d250592 0x260c18a814114a6)))))) (q (q (q (q (q (w 0x28744df8483049e 0x284c000801f0066 0x44c2d685b3075e 0x16dc47385ab16c6) (w 0x1d3439d8747149a 0x2c0c16f87510ff6 0x1d3c3d7808d0e92 0x2f44608d35133a)) (q (w 0x12c00185b51462 0x3fc0188a29008e 0x602889371132 0x260c00081411aa5) (w 0x230469a899d0d96 0xc2da8a31017a 0x226407f804b008e 0x60448051126e))) (q (q (w 0xa0401086451291 0x23041c381e90007 0x1b2c69a898302da 0x1441d78a130906) (w 0x5ec3a38a4d0096 0x22640238da513f6 0x28c4046812f126e 0x3943aa81a08043)) (q (w 0x240c202807b1a4a 0x293454f8a53004a 0xb7c3a38a4b0af6 0x1d24581874f0f5e) (w 0x2674188802582f6 0xebc509812f0042 0x46d289fb0096 0x28740468051008e)))) (q (q (q (w 0x28a44df89371132 0x1d1c5258c5d0062 0x27ec023808d02f6 0x4bc49b88991b4a) (w 0x211456d83628043 0x2c9c3f7871d1c12 0x16d43368b250ac2 0x289c010407b953e)) (q (w 0x234513817a8043 0x22649b88990e8e 0x22405ec1410919 0x24dc44c8da513f6) (w 0xb3c230886e8113 0x1edc71d8da91306 0x224518870b0b6a 0x28a402385ed049e))) (q (q (w 0x27ec1d78a130062 0x24dc44c80511b4a 0x12c4ce87ef0042 0x239c513831a8113) (w 0x1d1c6d289fb0112 0x772044c9371132 0x60461b827f027e 0x230407d83d102f6)) (q (w 0x2344df899d0112 0x24dc44c800100a2 0xc45148da513f6 0x132044c7470f4e) (w 0x28c42da80c396ce 0x3ec08589830d96 0x1440468a1d137e 0x27ec49b88990002))))) (q (q (q (q (w 0xc451480471b4a 0x239a065c7ef0e8e 0xf0409d80b70a6a 0x161c21e812500f6) (w 0x14742368e9f048a 0x17cc6d485f510de 0x34d41fa8a310b6a 0x22406588c10226)) (q (w 0x28744df854b0fde 0x11c36b8033011a 0xebc50980311452 0x24dc44c804b00a2) (w 0x860108da513f6 0x29a45148d35011d 0x260c365808e8113 0x16dc001408f8282))) (q (q (w 0x1b2c4c1829b070e 0x3ec04782af1462 0x23424180891182 0x284c0188a29008e) (w 0x22640258051075e 0x29346d289fb126e 0x3b12001c02114d2 0x36944fd8021055e)) (q (w 0x289c0124089808e 0x940448982804b 0x40468a1d137e 0x284c0188a29008e) (w 0x36944fd804b075e 0x22640288003133a 0x27ec05e8025926e 0x22649b88991b4a)))) (q (q (q (w 0x1f6c56d84f90f5d 0x28c42da808f8cda 0x4d475c87190112 0xc4ce8025027e) (w 0x28744df802114d2 0x28a40238001011a 0x27ec1d78a130062 0x226402580511b4a)) (q (w 0x28dc2634003926e 0x4ec47389b909ba 0x2fc0008c430e36 0x12c02883af1426) (w 0x24dc44c8a1d137e 0x16ac0238da513f6 0xc2d585610006 0x15ea010cda513f6))) (q (q (w 0x23c5188021017a 0x28a40468a1d133a 0x1c6438d8a690062 0x2fc4df80011886) (w 0x1441d78a131496 0x27ec00185ab0096 0x24dc44c80471b4a 0x28a45f18a308043)) (q (w 0x1232012ca690b56 0x1343fd87510216 0x840128d351182 0x292c05f8c430e36) (w 0x40468a1d137e 0x284c0188a29008e 0x22640258051075e 0x16ac6d289fb126e)))))))) (q (q (q (q (q (q (q (w 0x3ec06140218006 0x28744df8d351182 0x1d1c000804b00a2 0xc451480210fde) (w 0x24dc44c8da513f6 0x23402380030b56 0x101c0798712804b 0x3a7c4dc88e70636)) (q (w 0x30dc22788c1079e 0x26fc576833b0516 0x16ac6d4886f143a 0x161c21e4089933a) (w 0x152c0dd8e9f06c6 0x132047c6d70062 0x230407d82bb1d72 0x2524053850f011e))) (q (q (w 0x26fc012899d0112 0x1440008033143a 0x17cc3a387a70096 0x146c6d4886f1c12) (w 0x843f785f50a3a 0x36944fd89371132 0x28a400185ab011a 0xfaa000c0470062)) (q (w 0x4c005808f0256 0x2e49b8d0b0a1e 0x14d425d870b1935 0x1ec05d8327025e) (w 0x2304089808f18ee 0x29c4a48065009a 0x451885e70016 0x17d4437851b0a3a)))) (q (q (q (w 0x205c2f98e091b52 0x16ac01087470fde 0x27ec1d78a130006 0x17b402586d71b4a) (w 0x2340198051008e 0x28a44df8899143a 0x601889370a96 0x25242e78da51271)) (q (w 0x79a001c94907fe 0x1312005c09f0246 0x36941de40139b1e 0x3451840218d92) (w 0x844ff800513de 0x116c22e8886804b 0x2b442bb8b2d015a 0x942e28421124a))) (q (q (w 0x6cc26640218042 0x3444c4025926e 0x96012888d082a 0x3694019c1ad1115) (w 0x5a2012c02500d2 0x5e438185710292 0x108a023c7030cca 0x1c0c36f84db0d7e)) (q (w 0x134a023c0471b4a 0x11c0128021001e 0x276469e80470842 0x4841f640218d7e) (w 0x6d41bd846906de 0x6cc13580770916 0x136c3818069049a 0x8424940258042))))) (q (q (q (q (w 0x27042848a948043 0x7fc0d581a70bca 0x175c4e0404783ee 0x2494752836d09fa) (w 0xde2026c27319da 0x1360268ebf0246 0x156c17c800d0829 0x194368888c80cb)) (q (w 0x22635d889880f7 0x25d2046c5130005 0x14431408f8d7a 0x9bc00140a790c2) (w 0x2f626989fa8177 0xa05fc3ef07bd 0x1aec50440c3858e 0x136c36082a88197))) (q (q (w 0x37e35e8a0881bb 0xaa2072c6bb0551 0x1dc08e837b0776 0xa1415440f3817e) (w 0x934034857308c6 0xe6400140f780ee 0x3ee086837481f3 0xf7c05f80f70a45)) (q (w 0x3cc07b8a0901e6 0x37c4f040f387be 0x39205fc0bf01bf 0xd844ec40f789b6) (w 0xaa435d8077049a 0xf7c07980bf00d2 0x2fe086811880d3 0xdd2079c70107c1)))) (q (q (q (w 0xfbc4e540ff80ee 0x202085c3df0d7a 0x27bc36889750192 0xf7c08584db0bf2) (w 0x1b2435e86bb0552 0x50c07240c987be 0x166c104818c8217 0x8d446088e70227)) (q (w 0xbc19780f31662 0xbe49280770882 0x1dc08985d91181 0x239c51885f913d6) (w 0xf7c27a89d880ef 0x1a401780770192 0x3242fc89eb1462 0xaa42fc83aa805f))) (q (q (w 0xd8423189c080d3 0xbc03440778aea 0xfbc1d5402f8192 0x21ba034c4db0552) (w 0x1a401740f388de 0x2702017c0c907be 0xba034c15102b6 0x2762017c3df0d92)) (q (w 0x28bc36089eb0096 0x32624485568097 0x44e4f085b711b1 0x3fa08bc93713b1) (w 0x10dc15440dd81ba 0x3dc07f412589b6 0x3fc06e8125022e 0x3de10b802e81bb)))))) (q (q (q (q (q (w 0x25e44f08195139d 0x44ec40ff941a 0x4961f3814c8003 0x392094c03b01c9) (w 0x1af40948975004a 0x2b9a012c0dd0242 0x9421082a90d82 0xbc2ad80dd0242)) (q (w 0x1b0435d8ae6804b 0xe9c154412981ba 0x204072412b8252 0x3740908ae712ea) (w 0x6c404c413b8d26 0x4ec2da8b8d17c6 0xef4336821713c2 0x474081862d0256))) (q (q (w 0x37408681210a72 0x94017817304a2 0x42c57340258006 0x37401283c701ee) (w 0x2b840b9825108e6 0x96017821701ba 0x2aea017c07f0005 0x25d409482a90102)) (q (w 0x3dc01289e30d9e 0x2b8434980dd0242 0x2bba012c0dd01ee 0x3dc4f580250216) (w 0xa012c0dd0242 0x1774712407f8586 0x15b408f8ac90bc2 0x1afc35e89e11b4e)))) (q (q (q (w 0x2cc65b40818496 0x90206ec1ff03f6 0x81c42640f789c6 0x3cc4e04103843a) (w 0x22bc08d839081e7 0x42e0a78159003a 0x218208dc6bd11b1 0x21da094c86f0d7a)) (q (w 0x21d2095c219040e 0x223a095c12b07e6 0x4ee5a488dd041a 0x43400e820711a9) (w 0x81c1df413f823a 0x21320a2c57909f6 0x227c46a821d010a 0x74042884a8297))) (q (q (w 0x53c0a582070422 0x80c0cb8d2b033a 0x1e408184fa803b 0x48409f8b8d0336) (w 0xa5c1018145003a 0x13ec10e8128803b 0x15c21c82f50242 0xa5c00e844100f2)) (q (w 0x40e21081f080f3 0x64c0908ae10d7a 0x644748805b00f2 0x740aa82970406) (w 0x4340cc83f680b7 0xa5c0c98079823a 0x1af4443410d82aa 0x4fe26584d109ae))))) (q (q (q (q (w 0x6bc07d83710801 0x1af44e0842101da 0x2142b985790882 0x13ec10e81291396) (w 0x1e475e85790afa 0x740aa805b021a 0x39200ec2970406 0x1e600e805b8936)) (q (w 0x39602b83710869 0x270401ac0350231 0xbec5e3807901ca 0x5cc128829702aa) (w 0x2a1203cc01d0a72 0x80c0cb85ed0d76 0x126c1548539052e 0x4fc08540ed803a))) (q (q (w 0x5640b98251090a 0x844079410d829e 0x42a079c20311ce 0x84408d410b8d7a) (w 0x42c04280370252 0x5640a7818901e6 0x5cc128829701da 0xde03c801d0376)) (q (w 0xdc0dd810d0325 0xa5c00e85390406 0x208410a88d4803b 0x1e66fe8418806f) (w 0x5640a78485006d 0x64a01bc01d02aa 0xa5c101811d006a 0x2f1c4104035806e)))) (q (q (q (w 0xa5c29c819301ca 0x273a042c17304a2 0x219414b81930126 0xd404288b7043a) (w 0x21600e8203006e 0x2374042812101bd 0x1af456a4085803a 0x37e11085391182)) (q (w 0x88402080931161 0x21406f82030326 0x16c020c297006e 0x10e405c804680b7) (w 0x16c473886f01ca 0x5cc128856f075a 0x65c0c98229003a 0xdc04280df0406))) (q (q (w 0x11e02086cb052e 0x16e14b86d10afd 0x1e40728bc71061 0x64c020804700b6) (w 0x80c042822901be 0x740b98251052e 0xaa201ac035006e 0x85445b849b0196)) (q (w 0x7600e8035040e 0x19444681d11c65 0x740f4820d0276 0x23a42c4811a806b) (w 0x346201ac0350d76 0x46421c8ca102c6 0x9741d68ea70aae 0x140a01bc1bb024e))))))) (q (q (q (q (q (q (w 0x1b4401a803706ae 0x11e35e85628083 0x194446405b82c6 0x75429d8b5080f3) (w 0x16401481f7002e 0x21605984e9071e 0xe54065c3e90869 0x541118129010a)) (q (w 0x10402d804700f2 0x7410186d1006e 0x139a00ac0350376 0x743688079044e) (w 0x89c44c4015802a 0xd600e80151412 0x14cc29d853f08fd 0x48c04f8cf90426))) (q (q (w 0x5ac75f40378172 0x239c10688988083 0x7400a8041013f 0x54111886e8083) (w 0x37e00a801d1132 0x39600a801d1131 0x15c76780a316a1 0x2cc264843508c2)) (q (w 0x221a076c543124a 0xa842748ceb0146 0x1b3c1ca8029009a 0x2702079c0ed0a86) (w 0x10d41b6813709fa 0x3b4079810b8872 0x249408540ed924a 0x2f1c01b89c081e7)))) (q (q (q (w 0xe5402682a11a8a 0x3b420980f30d9e 0x2141238374806f 0x3a04065839500ae) (w 0x249401b80b307c6 0x37c072820d11ce 0x80c00a80350082 0x230410c8898802b)) (q (w 0x1af435d802c806b 0x1e410c88b9116a 0x5436786d1006a 0x342854015803a) (w 0xb646186d1116a 0xb400e86bb0069 0x1ec00e80350432 0x2262016c01d006a))) (q (q (w 0x21a01ac01d00f6 0xb3c47f40378d7a 0xdc2104041805a 0x361421e40378252) (w 0x49c5e88c051ada 0x10d40b1834f006e 0x78401c830e806f 0xd3c209849703a6)) (q (w 0xe436880368073 0x88c101804107fa 0xde127802d006a 0x48c16980a103bd) (w 0x59c0d584d71a12 0x78a01cc5d506ee 0xdb405084c903e6 0x1062a18439086a))))) (q (q (q (q (w 0x300c0518ceb05b5 0x3740598ecf0992 0x150c00589c11d7e 0x28c767404d8082) (w 0xdb40bb80b90426 0x4440f040578a86 0x15c0268079834e 0x7da020c86f0082)) (q (w 0x49c023805b0166 0xd62026c1bb03c2 0x6ec093804703aa 0x58c0148016808f) (w 0x1af42ab87c88053 0x79c051802908ea 0x6ac0d4841b008e 0x1e40058543009a))) (q (q (w 0x79c02381e28053 0xa421a80a106b6 0xe340fb40298a86 0x10d405c821303ae) (w 0x7e2023c0ab06da 0xa2026c1fd0716 0xd41118041008e 0x18d41018015005a)) (q (w 0x88c01682030082 0xdc1438037006a 0x49c05480c88053 0x1c1c0168203014a) (w 0xa422086cb006e 0x1744059804c8083 0x11fc21e83c10356 0xea405280410a76)))) (q (q (q (w 0xb410181271d4e 0xdc00a80290e0e 0xe2020c4410d96 0x1744027804d0166) (w 0x6dc2c140398356 0xe421e847b0a76 0x7410180a5049e 0xa43658707005a)) (q (w 0x10400a8441006e 0x7d406a84ca802b 0xe7c20981df034e 0x29421e86030146) (w 0x80c00a853f0152 0xa4383824f005a 0x5622086cb006e 0xdc00a863510dd))) (q (q (w 0x282a00ac0350446 0xa635d89cf0102 0x2822016c34f0dc5 0xd411380150052) (w 0x282429389ce802b 0x1aec04f40298a46 0x46a01bc01d002a 0x23a430288db03a2)) (q (w 0x27c01a820d006e 0x7400a813b0256 0x14f43208e20802b 0x25dc006821e803b) (w 0xde1278474806b 0x135c268800d110d 0xe63e6824f0996 0x11f2020c55f0005)))))) (q (q (q (q (q (w 0xdc01c87f91b46 0x93c26584d709a2 0xe63238002806f 0x14aa023c2170bd1) (w 0xf942b1404d8a7a 0x15e218834c809f 0x3a02dc57509e1 0x8346aa400f801a)) (q (w 0x6600c817c80f7 0xa040c62f063d 0xd54001408586a2 0x29605a8002813f) (w 0xa054c3450005 0xd7c00140ab86ba 0x3263218002816b 0xa065c6390005))) (q (q (w 0x8f400140d58c8a 0x37e1a4800281bb 0xa072c3470005 0x25c0014095812a) (w 0x22e0458002812f 0xa041c0830005 0x9cc00140ed84da 0x42e147800281e7)) (q (w 0xa086c2910005 0x9c400141118526 0x46e14a80028233 0xa090c2690005) (w 0xaf40014123857e 0xe16080028257 0xbb209bc2a70761 0x184201bc6bb006e)))) (q (q (q (w 0xdc4e0413b8176 0x263449b898e806f 0x5161138caa827f 0x36220a5c0dd08cd) (w 0x37c16d414d8b7a 0xc4c1ca409f813e 0x121c021414f8216 0xe426040438232)) (q (w 0x175446c4119812e 0x15406b415193be 0x344e5405581b6 0x36e193800281af) (w 0x107409c80070709 0x47407681ee800f 0x30c6b7807e81db 0x54e052825a823b))) (q (q (w 0x16416d80a50185 0xc44ed4059821a 0x55601889dc814b 0x4400b801b006d) (w 0x5e2e989708023 0x6e010803b12e5 0x48a01dc4cd131d 0xb8416b405980b2)) (q (w 0x57635e89ca82b3 0x164061808b006d 0x14e4298829901be 0x2ec09080bf0192) (w 0x37e6f28c0a80b3 0x36405180b70879 0x2a426a405580aa 0x10cc1178465010a))))) (q (q (q (q (w 0x28e01d8c0a810b 0x36a05bc51d0b75 0x90c30940db84f6 0x36407284d482c7) (w 0x25417e80b30142 0x1fc086811c8143 0x1b2c04b81210a62 0x1afc0ae80d50176)) (q (w 0xa06cc6bd1216 0x9ec247861d09c2 0x240358c8317c2 0x3a2452c802302fe) (w 0x20b43a887990282 0x20a440d88231496 0x2ec06a862b0daa 0x89c0dd89a7083e))) (q (q (w 0x278406c85811116 0x277c4c786bf02ba 0x1af44f189e90d92 0x25c090816281b3) (w 0xf140e940e58afa 0x9ec001832708a2 0x3bc004806b1906 0x1ec452c802302fe)) (q (w 0x2ec41687510f32 0x208c5258e890282 0xf02001c62b0daa 0x176c02780190086) (w 0x14fc04a80870142 0x88c106886111b2 0x222c0dd890b0406 0x107a004c0d501ca)))) (q (q (q (w 0x269c06a80090006 0x39444581bb13d2 0x263c35f815d01b2 0x1af44f186c913be) (w 0x32ac1e281048007 0x35405d80c3064e 0x25c4f189e90c56 0x88435f812102ba)) (q (w 0x263c00188b313c2 0x88414640098d7a 0x1340568c0a8033 0x1fc08e80670982) (w 0x48404b80d50176 0x10e0ae857d0d7e 0x15f411b812514f1 0x1b2c0218008809f))) (q (q (w 0x31c20583848013 0x107c021c1411d12 0x1e643a88a4b010f 0x1b5441688230f62) (w 0xc45980091116 0x27944c789e90c56 0x1b244ef89e3134e 0x472001c0df0d7a)) (q (w 0x30a004c07f00ce 0x212033c0ab012a 0x34a042c5a901ba 0x2364089820f1c12) (w 0x30204ac9e113ca 0x86c59f81cd0046 0x6f404a80851166 0x2af436489df0282))))))))) (q (q (q (q (q (q (q (q (w 0x208c41587511496 0x93c4f086d5105a 0x278c31589a713ca 0x1afc012888b078e) (w 0x25d405186bd0006 0x21635e80030882 0x21204ac21b0399 0x20c15240858d96)) (q (w 0xe402b80c30246 0x2d40a58153016a 0x1a4c18b80dd0df6 0x15042ef825280af) (w 0x2f7435b8bfb0022 0x136417486831abe 0x9437d85cb0726 0x37402b85a909b6))) (q (q (w 0x21435f8039016a 0xe144815d0006 0x72c28e85b30be9 0xe61108019039a) (w 0x2364056804d1641 0x15e48189cb154e 0x31a001c6c70005 0x1e1a042c779138a)) (q (w 0x16c409840a18c6e 0xdd2051c679016e 0x1bdc1b540ab8826 0x9d433382fe815b) (w 0x1c3c22f40b5869e 0xcec1408e89060a 0x292c41687730f32 0x31431886d51046)))) (q (q (q (w 0x206c12c86cb12ea 0x27b431886d51052 0x5cc35f8025131e 0x27a436489df13c2) (w 0x2de35d86bd0006 0x4dc1e280ef06e9 0x110419d81451aa6 0x50435f882d0ea2)) (q (w 0x222c36a86cb12ea 0xc4f48631016e 0x1af436489df13c2 0x2dc1d3898e816f) (w 0x2de35e86bf13da 0x148452187b318c5 0x1aec05b40c18a3a 0x1b2c02b8974816f))) (q (q (w 0x1bdc2f686c913be 0x1b5441687990076 0x1af44f48631016e 0x21c28640578006) (w 0x1afc05688b30d8e 0x1d4452580571116 0x20b441187b10f32 0x18c44d389e50daa)) (q (w 0x27b401d86c913be 0xc35e89e9016e 0x1c40158bf48007 0x379435d800280af) (w 0x170c1e040039816 0x2b62dc8546810f 0x1b1405bc00113d5 0x31e11f8b38818b))))) (q (q (q (q (w 0x8140a480170021 0x2af405140178dfe 0x28e42388450ea2 0x1862e685d300c1) (w 0xb6a069c0e1006d 0x93c53e40d9849e 0x38612784d881bf 0xa0a089c24f06e5)) (q (w 0x93c1f84123849e 0x4c612783a0824b 0xf0a0a2c24f0835 0x93c04c4149849e) (w 0x52e1278af68133 0x27a02cc24f00b1 0x18400b409f849e 0x126408c40178ad6))) (q (q (w 0x2772030c5750a5a 0x1b444b941198d92 0x28bc000842082a7 0x13602682308003) (w 0x3452037c06f0e31 0x58e22c80df08a6 0x19b403a8d230975 0x14bc00840758676)) (q (w 0x5a629485f282cf 0x16002803b0a9d 0x1d4a062c6bf0189 0xb8477f416b938a) (w 0x5de2a48a1482db 0x5e6461800d1169 0x28ca01dc03b13d9 0xd44c2417d866e)))) (q (q (q (w 0x5ec0248686806b 0x12636a882d0ea2 0x278a0c1c03b13c1 0x6264e881771b4a) (w 0x2012026cb910099 0x14dc0b3418d8bc2 0xcf429280ce82cf 0x272a0c7c073044a)) (q (w 0x27d20c8c9cd042e 0x6c4e74047808e 0x4d4037401b931a 0x1260bd81810092) (w 0xc1a037c0d71399 0x29423b40d78d92 0xdc03e8054826b 0x59c091805598c2))) (q (q (w 0x46608c89cc80fb 0x1520c9c00313dd 0x15944f7405582ce 0x33a400841678006) (w 0x3246c0419597a2 0x6660628040832f 0x38d20cdc0c507dd 0x152c037419d8cda)) (q (w 0xaa400683de833f 0x183a0cdc0c50336 0x103c385844f06d6 0x68606285ed0dce) (w 0x45a0d3c0c50059 0x11dc0f241178336 0x1b4446186cd130a 0x226c01889ad024e)))))) (q (q (q (q (q (w 0x27f40be8a21022e 0x28aa0cdc9db018a 0x4d401886d51d2e 0xd4367817713b6) (w 0x45c44d85b50d72 0x5da0d4c19b0ab6 0x1b2c01a41ab8d8e 0x6be06a8b46835b)) (q (w 0x6c606280bb13b6 0x6ce0bb880f13b5 0xf7418280c102b1 0x15ec01c82610816) (w 0x3a2c2548023175a 0x292c55e881b03de 0x1ec43cc87510ee6 0x208c415882901de))) (q (q (w 0xf1436a8e2f105a 0x2f34318833b026e 0x270c1be81410362 0x226c11384411442) (w 0x294515819b022e 0x6a451981ad018a 0x276a011c19b0ab6 0x1b5201cc9fd1b4a)) (q (w 0x18ac060c66d0b0a 0x156c0528a2b0366 0x56606280bb0072 0x23a40bc804d13b5) (w 0x1d445258cf10086 0x20b441187b10f32 0x28844e1862b0daa 0x6ac519855b1416)))) (q (q (q (w 0x28cc0528a2b0087 0x8c08b889b02b2 0x3b72026c0390ab6 0x35f4623838900a6) (w 0x1e640a0840f0b0a 0x1d4419d877300ae 0x14e31886d5105a 0x28ac02980431465)) (q (w 0x156c011804d014a 0x8e08b889b0072 0x112c717811b1a05 0x3e41e280ef0892) (w 0x1ec400a80f3011a 0x1b3c09a86d5105a 0xe42ad8023006a 0x10e06281171136))) (q (q (w 0xbac35284ff00e9 0x30ec19d84bb0cda 0x276c0188a2b186e 0x1ff4534881b0086) (w 0x20b441188290f62 0x540bb81350daa 0x156c01180350d9e 0x8e06289c30072)) (q (w 0x67201cc12703a5 0x2941a18a2b0c62 0x9240d889fd02fa 0x156c01e404393fa) (w 0x3140218023133e 0x127c04184be8047 0x120c08f856d01aa 0x19b42c2403d818a))))) (q (q (q (q (w 0xe14666861e8087 0x211c42087991002 0x136c06e8104809b 0x314020802280a7) (w 0x13dc06089d08083 0x275c00681190d9a 0x14c4c64057807a 0x2ec011804100ae)) (q (w 0xf40a980c5007a 0x152c0d7806e807b 0x314011803d0176 0x95c6818e2e807b) (w 0x45c6d288888083 0x4dc2c488b080a7 0x274c1be844103ca 0x1c043004057818a))) (q (q (w 0x1b346038057131a 0x196c018815501fe 0xdf4364854b002e 0x15c08c4017818a) (w 0x284202bc00d1b4a 0x1d6318862f0d9a 0x3a4a01cc0c50071 0xdf43868c4d0852)) (q (w 0x20c36689d08107 0x22c410d8095173e 0x2af44118039014b 0x46426d89d31056) (w 0x20b43a88da5001a 0xe606280750daa 0x21c0ca81650319 0x294062812706ee)))) (q (q (q (w 0x43c06f885f0472 0x235c01c826104ea 0x274c4c6845709b6 0x1dcc55e8da50232) (w 0x208c41583c70ea2 0x3436a8057105a 0xe6062801700ea 0x1b5402186cd0311)) (q (w 0x35c6d289d70036 0x14c00b80750072 0xf401181170a96 0x5c6d28152802f) (w 0x14840b68240802f 0x37341948bcd0976 0x1ec400a833b1d36 0x206c4118a69105a))) (q (q (w 0x31433686d51052 0x31432d802c8037 0xc40cf8022805b 0xcec0d04031802e) (w 0x344fc854b02be 0x10e06286268073 0xadc4e2859d13a9 0x8ec0a4405382fe)) (q (w 0x1ac19680110aae 0x2bc431823900a6 0x98413b80df021e 0x203c31b80a10b8e) (w 0x7345cf808302ee 0x136c02188b50436 0x11c22b88db0072 0x1dcc3a887b11356))))))) (q (q (q (q (q (q (w 0x2af44118a69105a 0x27e431886d51056 0x5c446803d0062 0x120c08b8023001a) (w 0x163c6644039818a 0x2645f1805f0b56 0x86c431817b025e 0x45445a810f006e)) (q (w 0x494130827701de 0x57c1d1839b0a22 0x152c36781770036 0x29a441687730ea2) (w 0x27e431886d51046 0x5c446803d0062 0x1b9c08b8023001a 0xe4037401b818a))) (q (q (w 0x5c2a5801b006a 0x2e7c042401b8046 0x22d41da83d30816 0x16245e68bad1d16) (w 0x57c09b82270676 0x1d443d889ab0a96 0x223431886d5105a 0xe9c062837d001a)) (q (w 0xf401889f9008e 0x3400d89ff022e 0x6b406280170046 0x8c006801b13fe) (w 0x34f4037401b802e 0x5c00d89f10a96 0x2762006c023001a 0x314006801780a2)))) (q (q (q (w 0x31414f8ae8801b 0x3141ef888c8037 0x3635d800c8047 0x5a018c6c913f5) (w 0xca006c0c5001a 0x5e062800d0242 0x27c03182b904a9 0x1fc08e801119c6)) (q (w 0x25c2d180090186 0x32405d80610d9a 0xd62ba80c500b2 0xe601b808b0239) (w 0x2ec0068035007d 0x3142f684410192 0x5c0cc85150112 0xc6201ac0c50046))) (q (q (w 0x56c260856901a2 0x390401c80090186 0x1b3406a809700b6 0x15d406280bb017e) (w 0x43408981048013 0xf6062802f00fe 0x3b403f81110225 0xf401b80390116)) (q (w 0x57201ec0c5017e 0x244ec803f801a 0x1c2c01180170a2a 0x3142f68441006a) (w 0x5e00683ba8013 0x32c01e40098012 0x8c3648008806b 0x302a004c00d0066))))) (q (q (q (q (w 0x14541d58023801a 0x2362021c0c5001a 0x16ac2de856902ae 0xa040c3848f16a6) (w 0x27bc4f1840f0c5e 0x15d400680478d7a 0xfc006808f0d9a 0x31c16c886e80a3)) (q (w 0x314223827700d2 0x111c19084b480a7 0x10c02889d9018a 0x11a021c6c90012) (w 0x3400186cd0aea 0xfc006808f008f 0x14600683aa807f 0xa04518853900a5))) (q (q (w 0x31436486cd1426 0x130407d814a80a7 0x2ccc0498541078a 0x11042f681e904aa) (w 0x15e06282030aea 0x239c119860b10dd 0x1dc140805300ae 0x1b3413b840f1426)) (q (w 0x145436484471462 0x2764062864100a2 0x24021803f1306 0x34019800d017a) (w 0x240238e328067 0xfe00684d3001a 0x1af437686cd181d 0x30c436a882314d2)))) (q (q (q (w 0xcc01f840f001a 0x134c01f81190012 0xfe006808f001a 0x1b34021c3651425) (w 0x260c0048c791452 0x26019803f13f6 0xce00680250821 0xfe0068e33018a)) (q (w 0xce06280090065 0x3a4c2dc85ef05c5 0xcc71940478cda 0x944ce4033801a) (w 0x2401980539132 0x6646054009818a 0x5d41724033801a 0x15e20786d51d0a))) (q (q (w 0x211c3d88a3b1b7d 0x15c5a98acd0556 0x196c20785b50c82 0x342ad86bb0696) (w 0x23c2ad800d0322 0x156c0198167001a 0x272a02cc009001a 0xd2c10b803d01aa)) (q (w 0x48405d855b001a 0x64201ec6bb018a 0x18c417280570c6e 0x1aec1a584ed020e) (w 0x141c2da855b001a 0x2402c803d011e 0x24032800d0006 0x26004800d05ce)))))) (q (q (q (q (q (w 0x3140048053007e 0xc35c89ee8013 0x278a01ec08f0d7a 0x794317803f8d9a) (w 0x27b44f281a71166 0x27bc34986bb14ee 0xcc4ef800d0006 0x1af4004800d007a)) (q (w 0xdaa019c00d011e 0x18ac01f4053818a 0x1c2c02988b303ca 0x27a44f285ed0882) (w 0xc4f786bb13da 0x1af400689df001a 0x2401e8033011e 0x50c1e54033801a))) (q (q (w 0x344c780c5001a 0x323c2d7851e807b 0x2eb444a8b6d138a 0xcc35e803c807f) (w 0x37405d8104807b 0x341e584db018a 0xac64f4057818a 0x31419e8b6d112a)) (q (w 0x15602a89ca8057 0x8bc61e81650262 0x16fc0b440598166 0x277c0a085b51836) (w 0x2184005803700b2 0x1d444f28bad0056 0x208c525882d0ee6 0x18c436a882b157a)))) (q (q (q (w 0x1e40dd86d713d2 0x27bc22b88d9045e 0xae06284db0006 0x37c0c68d850021) (w 0x30f40b28131016a 0x1e400580370166 0x2e06284db045e 0x2184005830913bd)) (q (w 0x115c46c802b044a 0x8c02b800313de 0x278a005c00d131e 0x272c023800f05e2) (w 0x2c45985950b3e 0x20a440d882313de 0x27a402b86310daa 0xcc4c780230dae))) (q (q (w 0x240068003007a 0x314075400b8e1a 0x30f41bb80548023 0x27ba015c0c5001a) (w 0xaa023c0030612 0xae11c80110246 0x271438980f11c5d 0x2e7c5d685f30b5e)) (q (w 0xac459821b039a 0x3a0c430804713be 0x1d4455e80230016 0x18c436a882d1056) (w 0x263c22b88d900ae 0x1c344f789e513d2 0xf4019800d0006 0x42401f400b8012))))) (q (q (q (q (w 0xae2cb8593044a 0x412005c6bd0015 0x31406e80bb0b52 0x30f4008807c8067) (w 0xf6062822f06ee 0x2e006800b011d 0x28ba01fc00d0756 0x2c514803f005a)) (q (w 0x1b042238a2e805b 0x28a400689eb0176 0x1c40b5403f818a 0x4c1db80e3034a) (w 0x137c0e489bd1a9e 0x17dc2dc8c7b09ca 0x31142cd814d0be6 0x4e207892b0436))) (q (q (w 0x1d445368c471d45 0x1fec08087b10f32 0x86c50e803f0026 0x344f5859b081e) (w 0x85c018401393b2 0xc6518800d13d6 0x1b402540138026 0x260c009899d1452)) (q (w 0xb407e88c10e1a 0x344f5800902e6 0x14c0f840138016 0x17b434986e70e16) (w 0x72a016c00d13d6 0x9c33c8d590faa 0x4cc09e872b0202 0x166c11382bb0302)))) (q (q (q (w 0x1fec33c81ca804f 0x9c3a787510f5e 0x14740564027844e 0x3f42cd84f3004e) (w 0x103c622802d1182 0x27ac0b9899d044e 0x4ea013ca1d001a 0x1fc45588d5908f2)) (q (w 0x19c2cd886f1d06 0x27ac01980dd1182 0x31406a80bb001a 0xb40138030805b) (w 0x1c3400489830026 0x4242ae40278016 0x1d2c55e8c4702e2 0x1ebc0228a4d14d2))) (q (q (w 0x311405587a70f56 0xcec20781370706 0x27ac3868441044e 0x4c3498a1d001a) (w 0x2c4c1800902e6 0x28c520402d818a 0x3a72019c20f0b7a 0x104c02280b1061a)) (q (w 0x33c066809b0372 0x1dd4534873b0e6a 0x165c3a3874d0b72 0x169c5b68b7f0b26) (w 0x894039833d0a4a 0xddc008803d10de 0x27ac01988e7187a 0xd3c3498a1d001a)))))))) (q (q (q (q (q (w 0x68c0f5403f818a 0x311452184170eae 0x107419c85bd0146 0xaa022c139041e) (w 0x1ce439d874b0fea 0xae0dc809b031e 0x1cf4067809b0371 0x14940158e830ff6)) (q (w 0x21bc1128073067a 0x30f41bb8011007a 0x3bc07a804511ce 0xd3c016899d007e) (w 0x1c3410b8a2f13f6 0x260c50e800d13d6 0x2401380130d26 0x14406281bb0016))) (q (q (w 0x4600580310016 0x344f580330061 0x7343da402b943a 0x2af40b88d590212) (w 0x1ebc5348ab10e96 0x31143d387a90f56 0xcec10d840f0706 0x230450e899d0062)) (q (w 0x260c00980270022 0x2c00689eb0012 0x125473087ee805b 0x1c442d787bb012a) (w 0x16e4099813d138a 0xa043168aa1030a 0x7c2538a130cda 0x344f5859b143a)))) (q (q (q (w 0x16ac673401f8436 0x58c36681fb1426 0x7c0b0803701d2 0x86c0e9810502de) (w 0x169c437823909b6 0x239c4fd86c91462 0x3f4460859b0056 0x3140b9800d13d6)) (q (w 0x2cc06980d8803f 0x2a842d581ff0172 0x5843668a130cda 0x7c13a827701be) (w 0xb436482391462 0x86c10b8a2f13f6 0xac47385a710de 0x4407e88c10b36))) (q (q (w 0x9c0b9800d13d6 0x1c3400489830026 0x27ac36080c50016 0x2c4ec800b001a) (w 0x2e062834e8013 0x44a008c0c501c1 0x3141d14013818a 0x9e06283fc803f)) (q (w 0x126a015c0c50909 0x3142e3402d818a 0xce06285ea8063 0x145201ec0c50315) (w 0x3141fb403f818a 0x11e0628098808b 0x92025c0c50175 0x3140904025818a))))) (q (q (w 0x56062801480a7 0x2fa02ac0c501e5 0x3140464057818a 0x16e06280f880b3) (w 0x13a02fc0c501c9 0x246c01c404f818a 0x12c029805701aa 0x12c02980348073)) (w 0x28240048028806b 0x8c51740298012 0x5e00b80291a1e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362312824),(1,17114497145),(2,9335016388171966111808),(3,572017629506822169),(4,1491041),(5,16980091037),(6,213),(7,76471974253766605508370457),(8,12953559214),(9,16980091054),(10,12281454625),(11,1974454),(12,12986944727088997343261),(13,140754468872379),(14,1139543212849635529),(15,139101174423716),(16,139103321989175),(18,1581209),(19,139104395993245),(20,1835190),(21,12282175621),(22,139100503122073),(23,84121834545192),(24,16980443309),(25,15570903173),(26,1139537711532810280),(27,9798992004),(28,69521536631058779862147112),(29,1013426472713093184),(30,5132006764404184204552635950506116),(31,16912449560),(32,30575955995043200218480272827339710484),(33,69517920641329981825671209),(34,84122639843412),(35,106115154362518),(36,67297846660913313321876668535915315217),(37,1351720),(38,7768712588865959335808663523147831),(39,72543851117035610623385736),(40,1024120),(41,12416393256),(42,12416639016),(43,101166076862611),(44,12617965608),(45,12349243432),(46,12214509622),(47,1013420427614298152),(61,11806208971389683359769),(63,8560118003803140194344),(64,38387859380282902230523945),(72,15237582609869884022815),(75,110511187370024),(78,2150098845719558013830939430526982),(80,139103724740809),(83,1139528367697166352),(84,106114751782952),(91,983124),(94,14363033686),(96,38387859393794253418668087),(97,8560118009300698333224),(106,15638011944),(109,8560027915310200061991),(115,954846144130785364),(123,4575283467173465800748),(129,117661972234325),(133,100617059360808),(148,14228258832),(149,6789194543930004275240),(150,1139543211977023664),(159,105563384610880),(162,132503634845841),(167,6789226075175448133672),(168,8302039252440206442526),(182,13577312605488242204717),(193,954831297166606400),(201,116556689252436),(203,139104395493416),(267,712789),(357,1013428127148531857),(371,14228062295),(404,11806488200064071442464),(410,36573843258877927512842257),(421,138552828133500),(448,19647332212727234408218646),(456,7822243730107432730708),(478,17047388286),(485,138552693170260),(508,131955623403632),(516,172881056634404904272801227475779668123673),(518,70126220906302428157190279),(528,139102583947384),(539,14228103252),(546,34897276695311305196193266727534132517329560764448),(554,11806208965891655467037),(594,14228652096),(597,11806208975237504278545),(601,96718751551107551914565649),(605,111225861386506744732450857),(609,138552828133461),(635,1080990367828877417),(640,117661972496408),(645,116558702518300),(646,126458065264742),(678,106115153993840),(684,16913170516),(712,1139528367697559616),(936,3547417),(958,1819512527466643500),(972,3547447),(984,3547457),(1037,3481969),(1090,548888),(1142,106390158035981836829073433),(1234,905298849701363728),(1332,3383679),(1333,7822108621017824526366),(1339,1067469668241768532),(1363,119307280056404),(1365,111225640025578959729721392),(1374,3514721),(1398,10330568516987066195975),(1425,1445725306958438462),(1445,572004985794387999),(1498,11437274089914821238809),(1541,16913170553),(1543,8855473099851636269140),(1549,15238595941778422620192),(1563,11806425149670160670752),(1596,14429438072),(1671,16980517089),(1733,65289410566464070132859025),(1738,14093884491596093202487),(1865,1860056472676524126),(1869,1720444884026400827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2011c4210695 0x1af40c1400180a2 0x18e004800d00c3 0xfe2032c00d0949) (w 0x5c514800d002e 0x3402e8974802f 0xa401c89ca80bb 0x344458035001a)) (q (w 0x2262033c6bd007e 0x226401a89d90072 0xd6014803f00ce 0xd601a80510d76) (w 0x1af46ca81510099 0x156c336862b000e 0x1842b8850d081e 0x2400680170052))) (q (q (w 0x21ba003c6bb006a 0x844ce84b30596 0x846ca899c8073 0x269406d403f945e) (w 0x1e64259807b176a 0x267401f88470f62 0xe201fca2f0042 0x103c01f88e71646)) (q (w 0x1b045178021133a 0x35400389eb1426 0xa40258017001a 0x30400b4007806a) (w 0x5c34984f700c6 0x3428686bb000e 0x1e366800713b2 0xd64f18c0f0101)))) (q (q (q (w 0x5c349800d0d7a 0x240068061000e 0x1c02180168073 0x844ce40078072) (w 0xa401c8007145e 0x8635d80078d9a 0x344458025027d 0x27ac3608006804b)) (q (w 0xe02003c00d0042 0xc9c13d8147040e 0x13c061807f11b2 0x17c04b840f0a16) (w 0x12c280802500a6 0x344e580d513be 0x8400783ca8043 0x1af400689df1396))) (q (q (w 0x1c01480170d26 0x3400381028043 0x112010c021016e 0x9629f8d8b081a) (w 0xf428584ab014e 0x1e9c5a588d914d6 0x277c007888b081e 0x9419a81288073)) (q (w 0x2364535803d0a16 0xc401980390122 0x222c0508637154e 0xec007840f006a) (w 0xa434980090696 0x277c01080170c62 0x1aec00689cb000e 0x600380010d7a))))) (q (q (q (q (w 0x27aa003c00d0179 0x3435e80098326 0x31e44fd400f8002 0x2410b8001001e) (w 0x602e8001001a 0x344f4819713d9 0x1b44000400f8096 0x8635e8022802f)) (q (w 0x3e006800f002e 0x12c0158057006d 0x10da011c00100aa 0x1b040078025801a) (w 0x53c095400f801e 0xac0118391005e 0x42c02a804b001a 0x10444540238002))) (q (q (w 0x42c4f5862b0046 0x3bc02c83c50026 0x54007805500b6 0x3400086cf13c6) (w 0x82007c00d0ab2 0x1b040078017001a 0x7c2c8400f801e 0x3c0258001001a)) (q (w 0x39c0234013802e 0x44054810b0256 0x164025800d131e 0x3c000805500b6) (w 0x5c00984c2801f 0x3da007c00f001a 0x3a6c55584bb02da 0x29a440d8c370652)))) (q (q (q (w 0x20b441188290f62 0x4316833b002a 0xef2008c66d001e 0x5c0034013801a) (w 0x306c00c8444800f 0x278200cca690b6a 0xca422a80191a1e 0x208c41587b1157a)) (q (w 0xb445986d5105a 0x27a44f28007002a 0x1b3c4f1800f0c5e 0x246058001001a) (w 0x221400689eb1116 0x22ca00cc007042e 0x1b8c1e2800b0812 0x2af44d389e511da))) (q (q (w 0x278c31786d51056 0x3c00086cf001a 0x1df404e80488017 0x115474d84510252) (w 0x6c3358327028a 0x1bfc00e812d1166 0x29dc00589e1004e 0x272c4f489e50696)) (q (w 0xca44118a69134e 0x1d4457680090f62 0x278c31786d5105a 0x3400b89eb0d9e) (w 0x640008015000e 0x1c10b8025001e 0x2c35d80108017 0x27ac004862d0daa)))))) (q (q (w 0x4367800d13c6 0x1c10b800b001e 0x160028c0a8013 0x42a6800900c9) (w 0x3a4c2da80048017 0x18bc36a88230016 0x156c00486cf13c6 0xc009800f0002)) (q (w 0xb9c35e8007001a 0xd000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h36 h44 h58 h59 h64 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z4134,Z776,Z776⟩,Z1550,(R Z2484 u110 110)⟩,⟨⟨Z176,Z3924,Z176,Z176⟩,Z945,(R u114 Z1750 114),Z2840⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1129,(R u37 Z1969 37),Z3305⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4061,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),(R Z2272 u124 124),Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z793,Z4158,Z793,Z793⟩,Z1579,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z287,Z3941,Z287,Z287⟩,Z985,Z1801,(R Z2881 u64 64)⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,(R u85 Z1170 85),Z2025,Z3335⟩,⟨⟨(R Z642 u5 5),Z4078,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1428,Z2345,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,Z815,Z1606,(R u114 Z2685 114)⟩,⟨⟨Z346,(R Z3958 u124 124),Z346,Z346⟩,Z1038,Z1869,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1203,Z2056,Z3412⟩,⟨⟨Z689,(R Z4098 u124 124),Z689,Z689⟩,(R u85 Z1487 85),Z2395,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,Z883,Z1650,Z2793⟩,⟨⟨(R u1 Z411 1),Z3975,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z551,Z4044,Z551,Z551⟩,Z1227,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3491⟩,⟨⟨(R Z720 u110 110),Z4115,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1529,Z2426,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z781,(R Z4138 u124 124),Z781,Z781⟩,Z1557,(R u114 Z2580 114)⟩,⟨⟨Z180,(R Z3928 u36 36),Z180,Z180⟩,Z957,(R u114 Z1755 114),Z2851⟩,⟨⟨Z484,Z3995,Z484,Z484⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R Z3313 u124 124)⟩,⟨⟨Z600,Z4065,Z600,Z600⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z797,(R Z4162 u124 124),Z797,Z797⟩,Z1584,Z2647⟩,⟨⟨Z293,Z3945,Z293,Z293⟩,Z995,Z1845,Z2889⟩,⟨⟨Z505,Z4014,Z505,Z505⟩,Z1187,(R Z2034 u36 36),Z3341⟩,⟨⟨Z647,Z4082,Z647,Z647⟩,Z1437,Z2354,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z820,(R (R Z1628 u28 28) u64 64),(R Z2698 u124 124)⟩,⟨⟨Z372,Z3962,Z372,Z372⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z532,(R Z4031 u124 124),Z532,Z532⟩,Z1215,Z2061,Z3433⟩,⟨⟨Z693,Z4102,Z693,Z693⟩,Z1503,Z2406,Z3666⟩⟩,⟨⟨⟨Z139,Z3912,Z139,Z139⟩,Z920,Z1655,Z2803⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1084 21),(R u37 Z1913 37),Z3231⟩,⟨⟨Z559,Z4048,Z559,Z559⟩,(R (R Z1309 u25 25) u28 28),(R Z2218 u105 105),Z3505⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,Z1536,Z2433,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,Z4150,Z785,Z785⟩,Z1561,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z184,Z3933,Z184,Z184⟩,Z968,Z1782,Z2856⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u85 Z1156 85),(R u101 Z1997 101),Z3319⟩,⟨⟨Z611,Z4069,Z611,Z611⟩,(R u123 Z1386 123),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,(R Z4166 u124 124),Z807,Z807⟩,Z1588,Z2665⟩,⟨⟨(R Z326 u5 5),(R Z3949 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1011 u28 28),Z1852,Z2907⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,Z1193,Z2045,Z3359⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,(R Z1445 u124 124),Z2386,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z399,Z3966,Z399,Z399⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z542,Z4035,Z542,Z542⟩,Z1219,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3439⟩,⟨⟨Z698,(R Z4107 u36 36),Z698,Z698⟩,Z1512,Z2412,Z3690⟩⟩,⟨⟨⟨Z155,Z3916,Z155,Z155⟩,(R u114 Z925 114),(R u37 (R u1 Z1666 1) 37),Z2813⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R u85 Z1105 85),(R u101 Z1935 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z564,Z4052,Z564,Z564⟩,Z1331,Z2254,Z3514⟩,⟨⟨Z763,Z4124,Z763,Z763⟩,Z1540,(R (R Z2456 u44 44) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z789,Z4154,Z789,Z789⟩,Z1569,Z2600⟩,⟨⟨Z188,(R Z3937 u124 124),Z188,Z188⟩,Z979,Z1796,Z2866⟩,⟨⟨Z497,Z4005,Z497,Z497⟩,(R u85 Z1166 85),Z2009,Z3325⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1422,Z2341,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,Z1596,(R u114 Z2677 114)⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,Z1020,Z1865,Z2911⟩,⟨⟨Z518,(R Z4022 u36 36),Z518,Z518⟩,Z1199,Z2051,Z3394⟩,⟨⟨(R Z670 u69 69),Z4094,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1461 21),Z2390,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z836 1) 21),Z1639,(R Z2778 u50 50)⟩,⟨⟨Z404,Z3970,Z404,Z404⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,Z1223,(R (R Z2169 u110 110) u122 122),Z3454⟩,⟨⟨Z709,(R (R Z4111 u36 36) u124 124),Z709,Z709⟩,Z1517,Z2417,Z3715⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,Z930,Z1712,Z2830⟩,⟨⟨Z470,Z3987,Z470,Z470⟩,(R u85 Z1110 85),(R Z1957 u110 110),Z3294⟩,⟨⟨(R Z586 u28 28),Z4056,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1339 u89 89) u122 122),Z2262,Z3521⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,Z1544,Z2467,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z4135,Z777,Z777⟩,Z1553,(R Z2485 u110 110)⟩,⟨⟨Z177,Z3925,Z177,Z177⟩,Z946,(R u114 Z1752 114),Z2841⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,(R u21 Z1130 21),(R u37 Z1970 37),Z3306⟩,⟨⟨Z593,(R Z4062 u124 124),Z593,Z593⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2273 u124 124),Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,Z4159,Z794,Z794⟩,Z1580,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z288,Z3942,Z288,Z288⟩,Z986,Z1809,(R Z2883 u64 64)⟩,⟨⟨Z502,(R Z4011 u124 124),Z502,Z502⟩,(R u85 Z1171 85),Z2026,Z3337⟩,⟨⟨(R Z643 u5 5),(R Z4079 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1431,Z2347,Z3612⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,Z816,Z1608,(R u114 Z2686 114)⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1039,Z1870,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,Z1205,Z2057,Z3417⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,(R (R Z1496 u89 89) u125 125),Z2399,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,Z897,Z1651,Z2794⟩,⟨⟨(R u1 Z417 1),Z3976,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z555,Z4045,Z555,Z555⟩,Z1230,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3495⟩,⟨⟨(R Z721 u110 110),Z4117,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1530,Z2428,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,Z4139,Z782,Z782⟩,Z1558,(R u114 Z2586 114)⟩,⟨⟨Z181,Z3929,Z181,Z181⟩,Z959,(R u114 Z1758 114),Z2852⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R Z3315 u124 124)⟩,⟨⟨Z601,Z4066,Z601,Z601⟩,Z1373,(R u37 Z2285 37),Z3569⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z804,Z4163,Z804,Z804⟩,Z1585,Z2652⟩,⟨⟨(R Z294 u69 69),Z3946,(R Z294 u69 69),(R Z294 u69 69)⟩,Z996,Z1846,Z2899⟩,⟨⟨Z506,Z4015,Z506,Z506⟩,Z1189,Z2042,Z3351⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,(R Z1442 u124 124),Z2382,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z821,(R (R Z1629 u28 28) u64 64),Z2700⟩,⟨⟨Z377,Z3963,Z377,Z377⟩,(R u21 Z1049 21),(R u101 Z1890 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z533,Z4032,Z533,Z533⟩,Z1216,Z2117,Z3434⟩,⟨⟨Z694,(R Z4103 u36 36),Z694,Z694⟩,Z1504,Z2408,Z3668⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,(R u114 Z922 114),Z1656,Z2806⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),(R u37 Z1914 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z560,Z4049,Z560,Z560⟩,Z1325,Z2250,Z3506⟩,⟨⟨Z747,(R Z4121 u124 124),Z747,Z747⟩,Z1537,Z2434,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z786,(R Z4151 u124 124),Z786,Z786⟩,Z1562,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z185,Z3934,Z185,Z185⟩,Z969,Z1785,Z2859⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,(R u85 Z1157 85),(R u101 Z1998 101),Z3321⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R u123 Z1387 123),Z2330,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z4167,Z808,Z808⟩,Z1589,(R (R Z2671 u36 36) u50 50)⟩,⟨⟨Z331,Z3950,Z331,Z331⟩,(R Z1013 u28 28),Z1858,Z2908⟩,⟨⟨Z515,Z4019,Z515,Z515⟩,Z1195,Z2046,Z3372⟩,⟨⟨Z660,Z4089,Z660,Z660⟩,Z1447,Z2387,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,Z825,Z1633,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z400,Z3967,Z400,Z400⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z543,Z4036,Z543,Z543⟩,Z1220,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3445⟩,⟨⟨Z700,(R Z4108 u36 36),Z700,Z700⟩,Z1514,Z2413,Z3707⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,Z926,(R u37 (R u1 Z1672 1) 37),Z2814⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R Z3261 u125 125)⟩,⟨⟨Z565,(R Z4053 u36 36),Z565,Z565⟩,(R (R Z1336 u89 89) u122 122),Z2256,Z3515⟩,⟨⟨Z764,Z4126,Z764,Z764⟩,Z1541,(R (R Z2458 u44 44) u64 64),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z4155,Z790,Z790⟩,Z1571,Z2604⟩,⟨⟨Z247,Z3938,Z247,Z247⟩,Z981,Z1797,Z2869⟩,⟨⟨Z498,Z4006,Z498,Z498⟩,(R u85 Z1167 85),Z2011,Z3327⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1423,Z2342,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,Z812,Z1598,Z2679⟩,⟨⟨Z335,Z3955,Z335,Z335⟩,Z1021,Z1866,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,Z1200,Z2052,Z3395⟩,⟨⟨Z671,Z4095,Z671,Z671⟩,(R (R Z1470 u25 25) u61 61),Z2391,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z842 1) 21),Z1641,(R u114 Z2790 114)⟩,⟨⟨Z405,Z3971,Z405,Z405⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z3199⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,Z1224,Z2170,Z3456⟩,⟨⟨Z714,(R Z4112 u36 36),Z714,Z714⟩,Z1524,Z2418,Z3716⟩⟩,⟨⟨⟨Z173,Z3921,Z173,Z173⟩,Z936,(R (R Z1733 u36 36) u50 50),Z2832⟩,⟨⟨Z471,Z3988,Z471,Z471⟩,(R u85 Z1111 85),(R u37 Z1959 37),Z3299⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4058,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1340 u122 122),Z2264,Z3522⟩,⟨⟨Z773,(R Z4130 u124 124),Z773,Z773⟩,Z1545,Z2478,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z4136,Z778,Z778⟩,Z1554,Z2486⟩,⟨⟨Z178,Z3926,Z178,Z178⟩,Z954,Z1753,Z2849⟩,⟨⟨Z477,(R Z3993 u36 36),Z477,Z477⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R Z3311 u124 124)⟩,⟨⟨Z594,Z4063,Z594,Z594⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2274 u124 124),Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z4160,Z795,Z795⟩,Z1582,(R Z2619 u59 59)⟩,⟨⟨Z290,Z3943,Z290,Z290⟩,Z988,Z1814,(R Z2884 u64 64)⟩,⟨⟨Z503,(R Z4012 u124 124),Z503,Z503⟩,Z1180,Z2031,Z3338⟩,⟨⟨(R Z644 u5 5),(R Z4080 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1432,Z2351,Z3613⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z817,Z1614,(R u114 Z2689 114)⟩,⟨⟨Z353,Z3960,Z353,Z353⟩,Z1040,(R u37 Z1873 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,Z1213,Z2058,Z3424⟩,⟨⟨Z691,Z4100,Z691,Z691⟩,Z1500,Z2400,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z906 u50 50),Z1653,(R u114 Z2796 114)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3977,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u21 Z1081 21),(R u37 Z1909 37),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z556,Z4046,Z556,Z556⟩,Z1231,(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨⟨(R Z722 u110 110),Z4118,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1532,Z2429,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,Z4140,Z783,Z783⟩,Z1559,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z182,Z3930,Z182,Z182⟩,Z962,Z1760,Z2854⟩,⟨⟨Z488,Z3997,Z488,Z488⟩,(R u21 Z1143 21),(R u101 Z1988 101),Z3317⟩,⟨⟨Z603,(R Z4067 u36 36),Z603,Z603⟩,(R u123 Z1377 123),(R (R Z2299 u41 41) u61 61),Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,Z4164,Z805,Z805⟩,Z1586,Z2654⟩,⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,Z999,Z1850,Z2900⟩,⟨⟨Z507,Z4016,Z507,Z507⟩,Z1190,Z2043,Z3352⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,(R Z1443 u124 124),Z2383,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,Z822,(R Z1630 u64 64),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3964,Z378,Z378⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z539,Z4033,Z539,Z539⟩,Z1217,(R (R Z2139 u41 41) u44 44),Z3436⟩,⟨⟨Z695,(R Z4104 u36 36),Z695,Z695⟩,Z1506,Z2409,Z3670⟩⟩,⟨⟨⟨Z149,Z3914,Z149,Z149⟩,Z923,Z1657,Z2811⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3981,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z561,Z4050,Z561,Z561⟩,Z1326,Z2251,Z3508⟩,⟨⟨Z749,Z4122,Z749,Z749⟩,Z1538,Z2435,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,Z4152,Z787,Z787⟩,Z1563,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z186,Z3935,Z186,Z186⟩,Z970,(R Z1787 u36 36),Z2862⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,(R u85 Z1158 85),(R u101 Z1999 101),Z3322⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,(R Z1388 u89 89),Z2333,Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,Z809,Z1591,(R u114 Z2674 114)⟩,⟨⟨Z332,Z3951,Z332,Z332⟩,(R Z1014 u28 28),Z1861,Z2909⟩,⟨⟨Z516,Z4020,Z516,Z516⟩,Z1196,Z2048,Z3384⟩,⟨⟨(R Z665 u69 69),Z4090,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1449 21),Z2388,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,Z827,Z1634,Z2753⟩,⟨⟨Z401,Z3968,Z401,Z401⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z544,Z4037,Z544,Z544⟩,Z1221,(R (R Z2167 u105 105) u122 122),Z3447⟩,⟨⟨Z702,(R Z4109 u36 36),Z702,Z702⟩,Z1515,Z2415,Z3708⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3918,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u114 Z927 114),(R u101 (R u65 Z1692 65) 101),Z2815⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,(R u85 Z1107 85),(R u101 Z1938 101),Z3292⟩,⟨⟨Z566,Z4054,Z566,Z566⟩,(R (R Z1337 u89 89) u122 122),Z2258,Z3517⟩,⟨⟨Z765,Z4127,Z765,Z765⟩,Z1542,(R (R Z2460 u44 44) u64 64),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z791,(R Z4156 u124 124),Z791,Z791⟩,Z1572,Z2613⟩,⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z1798,Z2875⟩,⟨⟨Z499,Z4008,Z499,Z499⟩,(R u85 Z1168 85),Z2019,Z3328⟩,⟨⟨Z617,(R Z4076 u124 124),Z617,Z617⟩,Z1425,Z2343,Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,Z813,Z1599,Z2680⟩,⟨⟨Z343,Z3956,Z343,Z343⟩,Z1036,Z1867,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z520,Z4024,Z520,Z520⟩,Z1201,Z2054,Z3399⟩,⟨⟨Z683,Z4096,Z683,Z683⟩,(R u85 Z1475 85),Z2392,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z862 65) 85),Z1644,(R u114 Z2791 114)⟩,⟨⟨Z406,Z3972,Z406,Z406⟩,Z1076,Z1905,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,Z1225,Z2188,Z3458⟩,⟨⟨Z718,(R Z4113 u36 36),Z718,Z718⟩,Z1525,Z2421,Z3719⟩⟩,⟨⟨⟨Z174,Z3922,Z174,Z174⟩,Z943,(R (R Z1735 u36 36) u50 50),Z2837⟩,⟨⟨Z472,Z3989,Z472,Z472⟩,(R u85 Z1112 85),(R u37 Z1960 37),Z3300⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4059,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1341,Z2267,Z3524⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,Z1546,(R Z2482 u110 110),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z780,Z4137,Z780,Z780⟩,Z1556,(R Z2487 u110 110)⟩,⟨⟨Z179,Z3927,Z179,Z179⟩,Z956,(R u114 Z1754 114),Z2850⟩,⟨⟨Z480,(R Z3994 u36 36),Z480,Z480⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R Z3312 u124 124)⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2276,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4161,Z796,Z796⟩,Z1583,(R Z2643 u113 113)⟩,⟨⟨Z291,Z3944,Z291,Z291⟩,Z989,Z1817,(R Z2885 u64 64)⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,Z1182,(R Z2033 u36 36),Z3339⟩,⟨⟨Z645,Z4081,Z645,Z645⟩,Z1434,Z2353,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,Z818,(R Z1627 u28 28),Z2692⟩,⟨⟨Z371,Z3961,Z371,Z371⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z531,Z4030,Z531,Z531⟩,Z1214,Z2060,Z3432⟩,⟨⟨Z692,Z4101,Z692,Z692⟩,Z1501,Z2401,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z908 u50 50),Z1654,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z434 65),(R Z3978 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z3211⟩,⟨⟨Z557,(R Z4047 u124 124),Z557,Z557⟩,Z1288,(R (R Z2196 u41 41) u59 59),Z3501⟩,⟨⟨(R Z723 u110 110),Z4119,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1533,Z2431,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,Z4149,Z784,Z784⟩,Z1560,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z183,Z3931,Z183,Z183⟩,Z967,Z1765,Z2855⟩,⟨⟨Z489,Z3998,Z489,Z489⟩,(R u21 Z1144 21),(R u101 Z1995 101),Z3318⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R u123 Z1385 123),(R u101 Z2317 101),Z3572⟩⟩,⟨⟨⟨Z61,Z3866,Z61,Z61⟩,⟨Z806,(R Z4165 u124 124),Z806,Z806⟩,Z1587,Z2656⟩,⟨⟨(R Z298 u69 69),Z3948,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1010 u28 28),Z1851,Z2906⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,Z1191,Z2044,Z3353⟩,⟨⟨Z656,Z4085,Z656,Z656⟩,(R Z1444 u124 124),Z2385,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3898,(R u1 Z100 1),(R u1 Z100 1)⟩,Z823,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,Z3965,Z379,Z379⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,Z1218,Z2158,Z3437⟩,⟨⟨Z697,(R Z4105 u36 36),Z697,Z697⟩,Z1511,Z2411,Z3689⟩⟩,⟨⟨⟨Z152,(R Z3915 u124 124),Z152,Z152⟩,(R u114 Z924 114),Z1658,Z2812⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z563,Z4051,Z563,Z563⟩,Z1328,Z2253,Z3512⟩,⟨⟨Z751,Z4123,Z751,Z751⟩,Z1539,Z2437,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4153,Z788,Z788⟩,Z1566,Z2594⟩,⟨⟨Z187,Z3936,Z187,Z187⟩,Z972,(R Z1788 u36 36),Z2865⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,(R u85 Z1159 85),(R u101 Z2000 101),Z3323⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1421,Z2340,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,Z810,Z1595,(R u114 Z2676 114)⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,(R Z1015 u28 28),Z1864,Z2910⟩,⟨⟨Z517,Z4021,Z517,Z517⟩,Z1197,Z2050,Z3388⟩,⟨⟨(R Z669 u69 69),Z4092,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1455 21),Z2389,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,Z830,Z1635,Z2767⟩,⟨⟨Z403,(R Z3969 u36 36),Z403,Z403⟩,(R u85 Z1068 85),(R u101 Z1898 101),Z3158⟩,⟨⟨Z545,(R Z4038 u36 36),Z545,Z545⟩,Z1222,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3449⟩,⟨⟨Z705,(R Z4110 u36 36),Z705,Z705⟩,Z1516,Z2416,Z3710⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3919,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u114 Z929 114),(R u101 (R u65 Z1698 65) 101),Z2829⟩,⟨⟨Z466,Z3986,Z466,Z466⟩,(R u85 Z1109 85),(R u101 Z1941 101),Z3293⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,(R (R Z1338 u89 89) u122 122),Z2260,Z3519⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1543,(R (R Z2461 u44 44) u64 64),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z792,(R Z4157 u124 124),Z792,Z792⟩,Z1577,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,Z983,Z1800,(R Z2880 u64 64)⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,(R u85 Z1169 85),Z2020,Z3333⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1426,Z2344,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,Z814,Z1601,Z2683⟩,⟨⟨Z344,Z3957,Z344,Z344⟩,Z1037,Z1868,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z521,Z4025,Z521,Z521⟩,Z1202,Z2055,Z3403⟩,⟨⟨Z688,(R Z4097 u124 124),Z688,Z688⟩,(R u85 Z1481 85),Z2394,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3906 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z868 65) 85),Z1647,(R u114 Z2792 114)⟩,⟨⟨(R u1 Z408 1),Z3974,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z550,Z4043,Z550,Z550⟩,Z1226,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3465⟩,⟨⟨(R Z719 u110 110),Z4114,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1527,Z2424,Z3721⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,Z944,Z1749,Z2839⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,Z1128,(R u37 Z1961 37),Z3304⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4060,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1358,(R Z2270 u124 124),Z3525⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,Z1547,(R Z2483 u110 110),Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
