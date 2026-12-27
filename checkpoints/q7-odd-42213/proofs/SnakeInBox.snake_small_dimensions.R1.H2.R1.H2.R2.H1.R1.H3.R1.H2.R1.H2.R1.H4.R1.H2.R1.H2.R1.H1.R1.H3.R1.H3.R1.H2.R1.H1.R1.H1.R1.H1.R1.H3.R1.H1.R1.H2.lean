import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 106113677861009) (lf 14295834821) (lf 1957999)) (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 2039992)) (node (node (lf 117108257235091) (lf 138550545711156) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 1761367) (lf 3293443)) (node (node (lf 981886983952621714) (lf 136353669906516) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138605) (lf 17114456223) (lf 3473729))) (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 10773096719422698307588) (lf 127007486173319) (lf 9372026984762366017742)) (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 62128917192783) (lf 1711436585126035516)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 846777897163571364) (lf 53332555817045) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356244535) (lf 15235326117) (lf 3293515))) (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 936859236700815496) (lf 132507192107185)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 132506252353741) (lf 17249067247)) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (lf 136901614182553) (lf 123709890977949) (lf 3227943)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 66528037642343) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 123155772080156) (lf 22541666164743) (lf 22541666164743)) (lf 101716168335497) (lf 1679437) (lf 137454121795762)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 8043744303020015894674) (lf 141304224751809)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 9298167940976811278492) (lf 3424565)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773776) (lf 117111747289221) (lf 69826572574799)) (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 14027448519) (lf 16980599003)) (node (node (lf 86321931657349) (lf 1597494) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 118211594469526) (lf 3449251)) (node (node (lf 33537050976269) (lf 126458199326806) (lf 33537050976269) (lf 33537050976269)) (lf 139101174472877) (lf 1144034166482518174) (lf 3178821))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (lf 12148088997) (lf 8486466157489704943750) (lf 1974385)) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 62128917192777) (lf 141304224653533)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 68725718605853) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 131956831289446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356211743) (lf 15168209060) (lf 3391829))) (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 647245) (lf 1153054011731837136)) (node (node (lf 7674638256168252850312) (lf 17046986878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 132505178546321) (lf 1153061709118554302)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 4228341787) (lf 123709890928845) (lf 3457321)) (node (node (lf 53328528793629) (lf 139654620758136) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 828759099802173604) (lf 5167947789) (lf 991287)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 828750302635278472) (lf 13422649416) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311917) (lf 15101288607) (lf 3359031)) (node (lf 88521357631633) (lf 565315) (lf 13429788191944845393964) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 1630279) (lf 140203907735783)) (node (node (lf 110511187435657) (lf 12080930868) (lf 110511187435657) (lf 110511187435657)) (lf 11879686309) (lf 1695943) (lf 16846119099)) (node (node (lf 117108257235077) (lf 15033172022) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 16846135515) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 136353804124246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971869) (lf 193520556802080) (lf 3408201))) (node (node (node (lf 13221568645) (lf 10200989720) (lf 13221568645) (lf 13221568645)) (lf 12148056197) (lf 12101532526851584983048) (lf 13577312605488510992464)) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (lf 12819243183) (lf 101553310987325458780586000) (lf 1153060609606910140)) (node (node (lf 47832447000599) (lf 15772155968) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 68725987057741) (lf 3293467)) (node (node (lf 34636696870935) (lf 16107044971) (lf 34636696870935) (lf 34636696870935)) (lf 69823350956063) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 1679555) (lf 1153054011731607728)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 8855446076609906933904) (lf 141304359002305)) (node (node (lf 1261021641035644936) (lf 1925187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 123709890863261) (lf 3195179)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 62129453998121) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 98966650126366) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802157192) (lf 15906513101) (lf 843863)) (node (node (lf 29138736029701) (lf 116560312827956) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 121510330785989) (lf 9482770504547611443392)) (node (node (lf 10404369013426366930962) (lf 138551887888456) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810909) (lf 15101190303) (lf 3359035)) (node (lf 106113677910161) (lf 1728707) (lf 139104396091597) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 127008023060679) (lf 140203907735727)) (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 16040714383) (lf 208915598770268)) (node (node (lf 117110136348821) (lf 16107044918) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995749) (lf 1794203) (lf 3326221)) (node (node (lf 121506840682645) (lf 15033262176) (lf 121506840682645) (lf 121506840682645)) (lf 9298023808194401697948) (lf 17248821457) (lf 3539273))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 30239321546759) (lf 110514274869385) (lf 13577312605488242360368)) (node (node (lf 113811198828687) (lf 1925283) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 123709085573265) (lf 2089087)) (node (node (lf 84023517546404981246148614) (lf 139650862661696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614280857) (lf 68725718556701) (lf 3522845)) (node (node (lf 10551816850933027094542) (lf 16912449643) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 106115691405471) (lf 130857387704486) (lf 3318163))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331913224) (lf 1794255) (lf 2056371)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 62125695639569) (lf 14295916691) (lf 141304358904033)) (node (node (lf 88520954929289) (lf 16644595832) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026805) (lf 139103053652125) (lf 3326251)) (node (lf 53328528777241) (lf 141300197630113) (lf 1941739) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 109961766567966) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 13758931085) (lf 25233924200)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 132503030800529) (lf 120960574963860) (lf 3219847)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 17114554527) (lf 3350935)) (node (lf 123705863938201) (lf 11953832472922519257092) (lf 16980484269) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 117111478853765) (lf 69826572574823)) (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 1695823) (lf 17181909176)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 188022327394326) (lf 3326211)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 1144037465285902542) (lf 3506497))) (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 127008023044231) (lf 8855513644349823500462)) (node (node (lf 112709673787525) (lf 13422362659) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488437388) (lf 53331750395977) (lf 141304224768237)) (node (node (lf 30238247673875) (lf 13087801408) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571348) (lf 68725987057755) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 139653010145376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244511) (lf 15906414757) (lf 3342667))) (node (node (node (lf 4764803079) (lf 15771828248) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 110514207752328) (lf 141303419363537)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 123709085556881) (lf 17249067199)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 864792845361676440) (lf 139103053766869) (lf 3309863)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866527) (lf 62129454243913) (lf 3490145))) (node (node (node (lf 40133852209159) (lf 126454307012636) (lf 40133852209159) (lf 40133852209159)) (lf 97318121808009) (lf 6241787981) (lf 1040505)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 1744981) (lf 141304224686273)) (node (node (lf 720660063086346376) (lf 117661166649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221977629) (lf 9298167940976408625308) (lf 3473717)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 68727060930637) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 13758931077) (lf 69826572574767)) (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (lf 4094009381) (lf 1712335) (lf 16980598971)) (node (node (lf 99516339658901) (lf 13422362678) (lf 99516339658901) (lf 99516339658901)) (lf 169328817643556) (lf 1794139) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 14362173526) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 1843297) (lf 3227973))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (lf 11342749829) (lf 1646665) (lf 62129856946281)) (node (node (lf 918828892453732493) (lf 14362001443) (lf 918828892453732493) (lf 918828892453732493)) (lf 3154436111) (lf 53331750363153) (lf 141304224653501)) (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 53332555767885) (lf 3473689)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956087) (lf 129757540286628) (lf 3424597))) (node (node (node (lf 4764917767) (lf 139648178307096) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 745551) (lf 1153054011731837104)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 8855446076609906966728) (lf 141304359002361)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 1414164371881811994) (lf 139103322218709) (lf 3506473)) (node (node (lf 18144022437905) (lf 139654889193596) (lf 18144022437905) (lf 18144022437905)) (lf 1441187619047702576) (lf 57731273269289) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 7315628109) (lf 1040487)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 186923151433748) (lf 141303956119745)) (node (node (lf 828750302635262088) (lf 15772221512) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723839311901) (lf 15101255887) (lf 3408183)) (node (lf 106113677910173) (lf 581699) (lf 16980517101) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 118211393167559) (lf 132507192058063)) (node (node (lf 110512261177481) (lf 442403) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 16040714439) (lf 9372081034554964132026)) (node (node (lf 117110136316053) (lf 15435874358) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 14832853147) (lf 3178761)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 139100905906333) (lf 1585320401323032608) (lf 3424585))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 12101532530700077023240) (lf 13577312605488510992432)) (node (node (lf 87420906365063) (lf 15435874339) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 123709085573321) (lf 1153060609606779068)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 136902151184565) (lf 53332555702301) (lf 3391773)) (node (node (lf 10551681742394114621454) (lf 16108052592) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 34638576148511) (lf 127008828350631) (lf 3391835))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 1794253) (lf 1153054011597390000)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 8855446076609772716176) (lf 141304358969585)) (node (node (lf 1261025489527685128) (lf 16107044931) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845856923) (lf 139103053717709) (lf 3244331)) (node (lf 53328528793617) (lf 141300197728433) (lf 66527500509225) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 10603642910) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483373) (lf 14027432077) (lf 843831)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 117112149942421) (lf 3162371)) (node (node (lf 87421711769747) (lf 139651399532616) (lf 87421711769747) (lf 87421711769747)) (lf 95509714816837451367415836) (lf 17114603679) (lf 3391803)) (node (lf 123705863954577) (lf 1859779) (lf 139104396091565) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 118210990497927) (lf 140203773452495)) (node (node (lf 7379454317793297612932) (lf 548899) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11611185293) (lf 1712209) (lf 208915598770236)) (node (node (lf 117110136283269) (lf 16643981366) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 14698569883) (lf 3522833)) (node (node (lf 121506840682637) (lf 15772418144) (lf 121506840682637) (lf 121506840682637)) (lf 9298023808194401632412) (lf 141302345474257) (lf 3162443))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 114912455614601) (lf 13577312604388730732592)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 123709085556937) (lf 210015244632126)) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3359007)) (node (node (lf 10805829787) (lf 16913358972) (lf 10805829787) (lf 10805829787)) (lf 140200686117051) (lf 127008761233574) (lf 3375457))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 101716168335525) (lf 1794243) (lf 1859795)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 14698602707) (lf 141304358904001)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026781) (lf 9298167940976811344076) (lf 3457327)) (node (lf 53328528777233) (lf 7121298999747529801888) (lf 1958123) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 116558836432926) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 15906611405) (lf 2097401)) (node (node (lf 83418980732527781374738436) (lf 15772057652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607889) (lf 117112082825364) (lf 3227907)) (node (node (lf 120407060603027) (lf 14227955796) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 17114521807) (lf 3375425)) (node (lf 106113677893777) (lf 11953868503918561476612) (lf 15906480301) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 85771570872336) (lf 548869) (lf 548869)) (lf 123708011454609) (lf 13490495621) (lf 62129856897103)) (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 7449747535) (lf 17181909176)) (node (node (lf 117108525670547) (lf 12885426230) (lf 117108525670547) (lf 117108525670547)) (lf 837768498751226002) (lf 14430134471) (lf 3350935)) (node (node (lf 18143888236565) (lf 139652204838996) (lf 18143888236565) (lf 18143888236565)) (lf 139101174472885) (lf 1144037465285836958) (lf 3522881))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 11611218085) (lf 7896134315035445444742) (lf 9372026984762365821102)) (node (node (lf 95118293082253) (lf 13423108168) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 62127843418185) (lf 141304224768221)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 828761849185206420) (lf 53332555816989) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 15435915366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956091) (lf 15839543492) (lf 3359055))) (node (node (node (lf 1543626759) (lf 131951596797976) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 114362699792520) (lf 141303419347153)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 132505178579089) (lf 17114816751)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 1116998273120764072) (lf 121510733455517) (lf 3408169)) (node (node (lf 18144022470673) (lf 139654083887216) (lf 18144022470673) (lf 18144022470673)) (lf 864796144299262110) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 131951865233436) (lf 40134925950983) (lf 40134925950983)) (lf 101716168319113) (lf 6241755205) (lf 991335)) (node (node (lf 46730922074131) (lf 139649252048936) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 828750302635278484) (lf 123158724870216) (lf 828750302635278484) (lf 828750302635278484)) (lf 68723839311925) (lf 15101288663) (lf 3506485)) (node (lf 53330676293649) (lf 9445602263833815416992) (lf 68727060930605) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 303139) (lf 14295801989) (lf 110620845065368920025317422)) (node (node (lf 110512261111941) (lf 11274616867) (lf 110512261111941) (lf 110512261111941)) (lf 7315234853) (lf 16040730831) (lf 17114816731)) (node (node (lf 117108525703317) (lf 14227767350) (lf 117108525703317) (lf 117108525703317)) (lf 169328817643540) (lf 190221686366234) (lf 3514795)) (node (node (lf 85837127537679366701088780) (lf 15772336214) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103915996946589) (lf 193520556802128) (lf 3293509))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 12101532530700077023300) (lf 62129722695761)) (node (node (lf 918828892453707908) (lf 14362632278) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122137102) (lf 62127843385361) (lf 141304224522429)) (node (node (lf 30238247673863) (lf 126456722931776) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 68725987057749) (lf 3490073)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 35738356146207) (lf 15839297700) (lf 3490133))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (lf 1035923583015338118) (lf 12175328519692063703106) (lf 1085498367919390896)) (node (node (lf 1812111379) (lf 11274731560) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 8265082710607389065360) (lf 141304359002353)) (node (node (lf 18143619751945) (lf 15436636262) (lf 18143619751945) (lf 18143619751945)) (lf 12819341499) (lf 123709890928797) (lf 3522857)) (node (lf 35736342749209) (lf 1441187619047702560) (lf 66528037642313) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 828755251310133384) (lf 14027432133) (lf 1040471)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 186922681532436) (lf 9482770506747171700960)) (node (node (lf 32437673631771) (lf 131954818023496) (lf 32437673631771) (lf 32437673631771)) (lf 33538661785629) (lf 17114603735) (lf 3506487)) (node (lf 88521357598865) (lf 1614019) (lf 16175177933) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 109960827043856) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 127007486189767) (lf 132507192058031)) (node (node (lf 110512261243017) (lf 1335350) (lf 110512261243017) (lf 110512261243017)) (lf 11879686285) (lf 13893165199) (lf 2072701)) (node (node (lf 99516339626117) (lf 876598) (lf 99516339626117) (lf 99516339626117)) (lf 101716973740197) (lf 1794259) (lf 3211529)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (lf 7084401006900703232156) (lf 193520556703776) (lf 3457353))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 12101532530700077006856) (lf 111225344864161882050265136)) (node (node (lf 96217938927759) (lf 15436374118) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 132505178595529) (lf 1139548160517701820)) (node (node (lf 30238650327047) (lf 136352327729216) (lf 30238650327047) (lf 30238650327047)) (lf 101716973658265) (lf 68725987057693) (lf 3440925)) (node (node (lf 10551816850933027127318) (lf 16643981419) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 34638307647519) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 13355835527) (lf 10469425180) (lf 13355835527) (lf 13355835527)) (lf 10920940888539839889416) (lf 1925325) (lf 2056419)) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 14430150867) (lf 141304358969569)) (node (node (lf 1261025489527668744) (lf 16107724912) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3260715)) (node (lf 53330676293663) (lf 141300197728417) (lf 893035) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 14832738501) (lf 712759)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 121510330671253) (lf 3187075)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187765) (lf 17114554583) (lf 3178813)) (node (lf 88521223381137) (lf 1613893) (lf 132507057627309) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 131951059927056) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 127007083520135) (lf 140203773452463)) (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 53331750412361) (lf 208915598639164)) (node (node (lf 6641530511650192507012) (lf 16912449590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973625493) (lf 16846119067) (lf 3178773)) (node (node (lf 103914386137229) (lf 131956428636256) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808193998979228) (lf 1153045214430625952) (lf 3244363))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 114362699792580) (lf 141303419363565)) (node (node (lf 82209907429036952849055752) (lf 16107462768) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226767) (lf 132505178579145) (lf 141304358985967)) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184553) (lf 123709890978005) (lf 3522847)) (node (node (lf 12819095707) (lf 17046683755) (lf 12819095707) (lf 12819095707)) (lf 106115691307167) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 116558702215196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 1925339) (lf 1859763)) (node (node (lf 14161240211) (lf 15771959336) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 14430134419) (lf 141304224751857)) (node (node (lf 101715631349909) (lf 17046683715) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311931) (lf 8265136760400524181660) (lf 3211569)) (node (lf 53330676293661) (lf 9445602264933595545776) (lf 1925347) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 117658348077086) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 14832738445) (lf 17181909176)) (node (node (lf 86321931657363) (lf 131953475846196) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 990909030104334484) (lf 3252619)) (node (node (lf 120409073885339) (lf 15772319828) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 14430101663) (lf 3408193)) (node (lf 123705863938193) (lf 117111747322053) (lf 139104127393965) (lf 3359103))))) (node (node (node (node (node (lf 548883) (lf 86871082516496) (lf 548883) (lf 548883)) (lf 8264866511433774596240) (lf 14295867589) (lf 62129856897071)) (node (node (lf 110510650499205) (lf 136350046027806) (lf 110510650499205) (lf 110510650499205)) (lf 3288702989) (lf 12322920481182758518798) (lf 17114833147)) (node (node (lf 117110136283283) (lf 548918) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 14430036119) (lf 3416479)) (node (node (lf 51129237069845) (lf 123159664394326) (lf 51129237069845) (lf 51129237069845)) (lf 106115557073053) (lf 1144037465017401502) (lf 3547567))) (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 8486430125394151096454) (lf 9372022478413690945710)) (node (node (lf 112710479126669) (lf 14227767331) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 62128917192781) (lf 139105067180221)) (node (node (lf 17044108140551) (lf 116561118134336) (lf 17044108140551) (lf 17044108140551)) (lf 846776247694688404) (lf 68725718605909) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 15772467302) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356211759) (lf 15839543460) (lf 3244369))) (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 127005338427527) (lf 114362699776136) (lf 141303419347121)) (node (node (lf 7674638256168252850316) (lf 17046683683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 132506252353737) (lf 17114718399)) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (lf 1116994424494424216) (lf 139103053766813) (lf 3424553)) (node (node (lf 35736342749213) (lf 138555109113976) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 66527500755017) (lf 3539297))) (node (node (node (lf 22541666164741) (lf 136349911810076) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 7315497029) (lf 991319)) (node (node (lf 29139004465171) (lf 12080037940) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 186923151433796) (lf 141303956250849)) (node (node (lf 828746454143238280) (lf 126457259802696) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738221912093) (lf 17114603739) (lf 3522869)) (node (lf 88521357631641) (lf 1597507) (lf 13429734148749316948012) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9664118800) (lf 1335429) (lf 1335429)) (lf 319523) (lf 7822338331541218279556) (lf 110621361574202983892762670)) (node (node (lf 92919001391241) (lf 12080021539) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 14027448463) (lf 17114816699)) (node (node (lf 99516071190661) (lf 14362001462) (lf 99516071190661) (lf 99516071190661)) (lf 169328347742228) (lf 1810651) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 1585320401323032608) (lf 3375433))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 12101424440460528091144) (lf 62129722499121)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 62128917192721) (lf 1153060609606910172)) (node (node (lf 47830433718279) (lf 12885778496) (lf 47830433718279) (lf 47830433718279)) (lf 106115288703145) (lf 53332555767837) (lf 3522841)) (node (node (lf 17044242358287) (lf 139653412798566) (lf 17044242358287) (lf 17044242358287)) (lf 69823350956079) (lf 1892455) (lf 3539285))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 1695949) (lf 9445818464107209818288)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 8855446076609906966672) (lf 141304359002337)) (node (node (lf 1261025489527685140) (lf 876611) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12685107355) (lf 139103322218701) (lf 3162411)) (node (lf 53328528793625) (lf 1441187619047604256) (lf 66528037642281) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 14832771277) (lf 1040439)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 1531274456545656852) (lf 9482770506746634698944)) (node (node (lf 50029859676187) (lf 136352864600136) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 15101255839) (lf 3522871)) (node (lf 106113677910169) (lf 1630403) (lf 16175177901) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 113812943986823) (lf 140203907735759)) (node (node (lf 6198790635083801870468) (lf 12885426211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 1958095) (lf 68726792364093)) (node (node (lf 117108525670533) (lf 1925174) (lf 117108525670533) (lf 117108525670533)) (lf 101716973740181) (lf 2056411) (lf 3178765)) (node (node (lf 103914386186389) (lf 126458870415456) (lf 103914386186389) (lf 103914386186389)) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3490121))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 114912455614661) (lf 13577312605488510795824)) (node (node (lf 96217938911367) (lf 1925155) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 114912858284177) (lf 1153060608667254972)) (node (node (lf 84023517438318590189256710) (lf 138551351017536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280873) (lf 68725718556749) (lf 3490077)) (node (node (lf 10551816850933027127310) (lf 16644923512) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 96114251522628260181950494) (lf 130857387704518) (lf 3293533))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929608) (lf 1695939) (lf 2056403)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 14698586323) (lf 141304358969537)) (node (node (lf 101715094462613) (lf 16643981379) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 139103053717661) (lf 3309867)) (node (lf 35736342732825) (lf 141300197695649) (lf 909419) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 15906480325) (lf 2039929)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 120960574963908) (lf 3195139)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 14698602655) (lf 3277119)) (node (lf 106113677893785) (lf 46734143692805) (lf 16980484301) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 127008023109831) (lf 131407143362735)) (node (node (lf 9887797121270329483268) (lf 1335363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 17046683702) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 1810525) (lf 3211543)) (node (node (lf 121506572181645) (lf 136354475212896) (lf 121506572181645) (lf 121506572181645)) (lf 1564735) (lf 1892579) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 936859236700815496) (lf 132507192107217)) (node (node (lf 114910844690577) (lf 16643981347) (lf 114910844690577) (lf 114910844690577)) (lf 16040583343) (lf 114912724066449) (lf 17249067259)) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184537) (lf 139103322218715) (lf 3178789)) (node (node (lf 7010483411371519295630) (lf 17047576702) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117039) (lf 1071983720075411622) (lf 3440993))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 14698569875) (lf 141304224751841)) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3391797)) (node (lf 35736342700049) (lf 9445602264933595545760) (lf 2056427) (lf 3539313))) (node (node (node (lf 110511187370119) (lf 123155906297886) (lf 110511187370119) (lf 110511187370119)) (lf 1925295) (lf 15906480269) (lf 17181909176)) (node (node (lf 99516071190675) (lf 136351522422836) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 120960574849172) (lf 3260675)) (node (node (lf 981886983952629915) (lf 131955623329876) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 17114521759) (lf 3440961)) (node (lf 123708011454621) (lf 13758963909) (lf 9298240007368015970476) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c4e6c3a90799 0x244c2e08918939f 0x1ad42ab886693a3 0x1efa4e9c35706c6) (w 0x275e39489d58fce 0x89c19449d98b22 0x6824eec11513b7 0xa024efc2990536)) (q (w 0x724f0c3bb077e 0x140a4f1c07f0116 0x54c39287110f62 0x279e07a830c93cb) (w 0x1c944f4c7ff0ed1 0x27ae3fa87f28e4b 0x27be34c89ed8f7a 0x11d40d449f18b22))) (q (q (w 0x19c00449f388f2 0x17ac35749f580c2 0x6024fcc68913ef 0x27ee0d181ab069e) (w 0x1f440f82d511c1 0x41400e49fd80ee 0x27fe27b84f90076 0x1aba500c65709f1)) (q (w 0x50400e4a038d0e 0x100c27d4a05827a 0x1f5a504c11b140f 0x282e318869913d6) (w 0x140a506c0ed0619 0xd044674a0f8256 0x1b2c5014a11926a 0xee41de82809427)))) (q (q (q (w 0x28560f78168877b 0x285e34386d10d65 0x1a1250cc11309f1 0x1f9c39a46858672) (w 0x1fd43be47358ec2 0x287619f8a109437 0x287e36b86cb126d 0x287c4e586e11271)) (q (w 0x287419d88e0943f 0x1a1c3594a119422 0x288e1c28a169443 0x1ff4512c7ff0f75) (w 0xce44704a278b2a 0x1b2c33d4a29866a 0x28b63f387609457 0x23cc438857f1205))) (q (q (w 0x27243688934945f 0x1b22518ca1f138e 0x1fd43d44a338c22 0x233251bc7bd146b) (w 0x28e641889050676 0x16ea512ca250f61 0x1f143e14a3b8832 0x165451fc783147b)) (q (w 0x290e50d875e9483 0x1d7c18743c98792 0x1422523c707148b 0xcf44234a498832) (w 0x2846508882d1066 0x1a72525c7e70f55 0x1fd43de47f98ff2 0x293e1fe84f6949b))))) (q (q (q (q (w 0x28a4465834111fd 0x294634386b09453 0x1dea529c7ff0ef5 0x79c0df4a5593d2) (w 0x4de38f813694af 0x13fa52cc2e90501 0x178435a4a5b87fa 0x44c4864a5d8a3e)) (q (w 0x17ac35b4a5f91ce 0x1cde386873694c3 0x298e48181131309 0x11343ab87b90f41) (w 0xc041914a6584ea 0x29a6083801c94cf 0x72535c2f707b9 0xf041f14a6d8836))) (q (q (w 0x1c143ac4a6f83de 0x135427c475984ea 0x29ce33689c894e3 0x58a53ac39f079d) (w 0x1f843904a7783ce 0x29e62ab84f88e43 0x29ee2a2855508bd 0x29f6221846d0889)) (q (w 0x7253fc7f50ebd 0x1ada4acc8c112b2 0x1d92540c5590be2 0x2a163d68a838f8a) (w 0x165a543c4ed061e 0x41427f4a89946e 0x13b2545c3fd0aaa 0x2a363de87070f52)))) (q (q (q (w 0xf423feca530ff9 0x2a242774a539486 0x2a463e287ac951f 0x2122549c6cb0cf9) (w 0xfbc5364a958a5a 0x2a5e17b827094db 0x1f963bf87e70fc9 0x239254cca350fc5)) (q (w 0x17ac3254a9b8682 0x1d5e3ab8274953b 0x2a7e46c8341133d 0x117a550c24504dd) (w 0x9c2551c50f08ea 0x5aa552c2e90446 0x72553c1f70216 0x51409f886f10ee))) (q (q (w 0x281443e486f8286 0x21be43788ad128a 0xf9243bca8d0b29 0xc12502c1f70716) (w 0xcf4199824904fa 0xe42d44a8d8426 0x28b43fb4aa98076 0x2aae34e830d145b)) (q (w 0x2ab6076853506e2 0x1a7253dca7b13fd 0x2ac61898aaf945a 0x1692534c11b14d1) (w 0x143c22f847b08ea 0x101c22f4ab392d6 0x7406a86610a2e 0x2acc27c84f70076)))))) (q (q (q (q (q (w 0x25ac212896109aa 0x16cc02d821307de 0x2ace29a869c92d7 0xe6c223802f064d) (w 0xff427f855308de 0x135c26c845f003a 0x14443304ab58cbe 0xff400e845f0602)) (q (w 0x2ad427d84f90806 0x45c27f4ab594d2 0x117c00e855507fa 0x2ade53d84d709b2) (w 0x117c55cc55514b5 0x11bc27f4abb89ae 0x117c4f183fd088e 0x13ea4f1c4d709b2))) (q (q (w 0xfbc4f18abd8802 0x444080801c93c7 0x278e1f789e3157f 0x273c560ca430619) (w 0x6fc42f887d06c6 0x2aa400e80d301fa 0x24a4070815702ba 0xce4479890f067e)) (q (w 0xd0412482b70572 0x2440b1487d8426 0x7940ea881710de 0x1b4c4ca486f8382) (w 0xf3416b83ab131e 0x19bc4ca4aa987a2 0x169a562c6cb1587 0x2b2610c8ac78bc2)))) (q (q (q (w 0x1d7c3f9830b0d42 0xd94554877d0e0e 0x2b1656289930a5a 0x13ea565c0a10181) (w 0x2a8c27c4acd881a 0x2afe55f8aa389f6 0x9f428b86bf0d25 0x29541964acf84fe)) (q (w 0x2b4626a8abe94ab 0x239a569c4710b49 0x2b4256ac8310672 0x18ea56bc213122e) (w 0x13da56cc2531592 0xabc1ed4adb880e 0x3f400e4add856e 0x1b5c4c24adf8212))) (q (q (w 0x1ef42c94ae1924e 0x1a84571c7f30e0e 0x14d42548ac715cb 0x1b2c3698849108a) (w 0x7741b1866f1096 0x96c4128831105e 0x20e44168a7b066e 0x284426a82131086)) (q (w 0x1fca573c6770d02 0x2bae1e68ae99436 0x2bb63af87f50e89 0x1dfa577c10902d5) (w 0x17fa578c7470fce 0x14642c14af388ee 0x13e257ac1bf0922 0x278a352c6610d4a))))) (q (q (q (q (w 0x278e02d8213082a 0x9d438e87ef0e9d 0x2b041e84af781f6 0x2bee20085a895f3) (w 0x1a443304afd8432 0x29ec08c8aba95ff 0x92413b827d156a 0x14d4557830a956b)) (q (w 0x20bc57e8abb86e2 0x2c06337884a95fb 0x2bf44248b038d96 0xccc19b8ab495fb) (w 0x20c255ac6810426 0x209455a867b15fa 0x84c1f78415156e 0x2bf642185b300b6))) (q (q (w 0x2a8a582c6751061 0x2a361a18a8d01aa 0x117c12785170cc2 0x20f420f84d515ce) (w 0x16cc02d83ef160a 0x19ec3408afd1086 0x2a3626a8a8c960f 0x1a4a584c55315b5)) (q (w 0x2c0c585c6d704fa 0x198441883430492 0x2b9c26a824f151a 0x2c1c2278453084a) (w 0x16cc02d821307de 0x1a0433d8afd1086 0xd0c585824895cf 0x174456c4b038426)))) (q (q (q (w 0x209a56cc4a905ae 0x2c1441e4b0783aa 0x2c2e3378830960b 0xfbc21284d514f5) (w 0x212a586c05b0426 0x1f6c56c4b0f9616 0x1e04384870b0e8e 0x8642d3470b8efe)) (q (w 0x7741b583d095b3 0x1c2c2488b0d104a 0x1b4c424884505ae 0x20e442182350d96) (w 0x20b419988330cf6 0x2b545808681066e 0x16cc3408ae7060e 0xec41e7470b95fa))) (q (q (w 0x1e4a57ec1d515cf 0x2c4e3df8b118fce 0x2c5e2ca8b158866 0x2c662f083f50b49) (w 0x17fa58dc699085a 0x2c762d285a9053a 0x17fc14b829d04e1 0x2c860bc81a8963f)) (q (w 0x1d1a591c38f0501 0x2c9e3ec8b258fce 0x2c8a594c51f09f9 0x178434d4b2386fa) (w 0x2cb63f9869c9657 0x27b434e4b2f8e0e 0xc2a598c59713db 0x2c6434c4b3386ca))))))) (q (q (q (q (q (q (w 0x1fd43c84b3589ce 0x2141384b378f52 0x2ce63658b0e810b 0x169a59dc5f70b49) (w 0x1a2c3304b3d8bee 0xe4c1404b3f8606 0x1c14381439386fe 0xa5c3238af28e07)) (q (w 0x8a42d382710b52 0x1a343304647866e 0xcf413d86ef060a 0x2c02382cb1f0bfe) (w 0x343824af38da6 0x117c58e84db081e 0x96c34047058c8e 0x11dc5a0c5a91603))) (q (q (w 0x84c2c583ef0e0a 0x2c0658085a69687 0x20c44218af31686 0x2b1c34c4b458856) (w 0x1c1c3d484e6968f 0x17c21787911693 0x21242968411168a 0xfd45a04b459076)) (q (w 0x2bcc4224b41968a 0x16cc4188b410952 0x2bce385883d083e 0x16c5a0c2130491) (w 0x2d2e3698b0e968b 0x1e2637a878907f1 0x2c1641c84191609 0x74533c10314cd)))) (q (q (q (w 0x174458d4b4d93ba 0x10444248af3105a 0x10ac21285010b66 0x1fcc02d849107de) (w 0x1c243c987bd0e0e 0x2114254858d0f7e 0x20b65828b391696 0x2122579c66f15a9)) (q (w 0x20ec416852d1672 0x1a24330470b8e16 0x14bc07b84ea905b 0x2c6e1fa85a8960b) (w 0x29343af4b3989ce 0xc3a526c30d0b2e 0x1c1c3af85a90432 0x1c2e385867a9697))) (q (q (w 0x2d3e2c88a3f0799 0x2d46473867511e5 0x1eac38487f70d31 0xf825aac4eb16a7) (w 0x19d44824b5786ae 0x2bae575869c96b3 0xc34521ca430799 0x2d7607a84ea96b7)) (q (w 0x16425afc4a90b2d 0x28942c84b6193da 0x1a6a5b1c1cf141e 0x1df438387f3158e) (w 0x2d9e33a890c96cb 0x2da6157825f0491 0x1a6a5b5c68f0501 0xd941e88b6d95d2))))) (q (q (q (q (w 0x2dc6337890e96df 0x2bd44394b73932a 0x165408f81310382 0x1ec43df8a0f0a06) (w 0x1e3c3c987110e12 0x12a403885d10866 0x247a3c7c58b0822 0x283e33687b18cea)) (q (w 0x27925bac66f1231 0xabc12449e58256 0x2de63e2879696ef 0x95c2198b7b8e96) (w 0x2df616b85d10952 0xc2a5bfc66f1219 0x1df4383875f15b2 0xd945b783d10bc2))) (q (q (w 0x1cbe387872e95b3 0x2dfc4c24b8182aa 0xf8c1c383bc9707 0x54a5c2c1eb07ca) (w 0x3bc4294b87823e 0x2e2e33789029713 0x292c3fb4b8d91ce 0x17841fa869909d2)) (q (w 0x279a5c7c5a70b52 0x2e461b28aaf955e 0x2e4e37e86fb0011 0x2aaa5cac219171d) (w 0x2e662968b9786ca 0x13be34c8b1909dd 0x1c2438687f70f5a 0x2e5418787610eca)))) (q (q (q (w 0x2cdc2174b1981ea 0x16cc58c4b3789d2 0xf7258cc70b0a5a 0x5525cdc2b7055e) (w 0x7842cb4b9d93b2 0x2e8633788cc973f 0x74349851d01bd 0xc5418e82310cc2)) (q (w 0x239a5d1c27f04fa 0x178434c4ba58cde 0x2ea61ab869c974f 0x26525d5c06b02a5) (w 0x2ebe48f8bad8cea 0x103a5d8c66f1215 0x169c326823108da 0x2e1a5d9c6990bc2))) (q (q (w 0x136c3838ba30e4e 0x17b434c845f0fe6 0x1a542d285a90bc2 0x139a5c3c27f0d72) (w 0x2e8e3fb87090f56 0x1c45c383f51766 0xd0c33788cd1216 0x14b427182130492)) (q (w 0x2bfa5c3c1e3078e 0xf41194bb389b6 0x84c5bb8b86976b 0x1ae434a83c70dde) (w 0x1efc2c84b778b16 0x17843264b878e12 0x2ede2cb86990936 0x2dda5dcc11f029d)))))) (q (q (q (q (q (w 0x16cc2da805b07de 0x19ec385841f0832 0x2ddc19b8ba496ef 0x2dde385852d1722) (w 0xf3a5ddc4670d31 0x1f242f34bbd858a 0x2efe226879b0dea 0x1c343f987c3176d)) (q (w 0x14b43be87830e0e 0x2f0607084e8976f 0x27562cb89d50e8d 0x1dba3a6c70f0e99) (w 0x2c4c217476f8e1e 0xc0400e4bc38b2e 0x277619189dd178b 0x1a025e3c2430501))) (q (q (w 0x17442194b7796ee 0x2f2e0388bc98952 0x239a5e6c175034d 0x3d41874bcf96ba) (w 0x1eac3378bce97a3 0x178434c87f70e12 0x1d9a3d5c52d0b4a 0xbd4065470f8e1e)) (q (w 0x11b423c880f119a 0x7040f0805f00e2 0xf45478b37081e 0x3d448c8b8f0952) (w 0x2414473890b0dd2 0xfbc3d583f50cde 0x1d9e29684e30822 0x1d9a3d5c4a9166d)))) (q (q (q (w 0x19ec38584190b66 0x31440e476796ee 0x126c25484ab08f2 0xf42cb840f0136) (w 0x2b742d285a70382 0x1a7434c83570bc2 0xabc15c87bf0fee 0xc8c1188bc495bb)) (q (w 0x2f2448c4bcf8652 0x1ba420880710cde 0x2b7438487931742 0x1ba429684e307de) (w 0x16c10982490666 0xc423b840e95bb 0x8a432385a70b52 0x2f4e13e82488c8f))) (q (q (w 0xc0422986610d26 0xf400e840f09ba 0x84c1f785a50b4e 0xabc0624bd580b6) (w 0x2b7412488110572 0x126c2558031006e 0xfd423b842f081e 0x16c109841107de)) (q (w 0x1e44038824f09c6 0x178434c87f30e0e 0x19bc482442f8a5a 0x114c58e86e915bb) (w 0x84c124827d0d26 0xc0433086b90d2a 0x16a4118801d09ba 0x10bc4674bd78426))))) (q (q (q (q (w 0x9dc2ff86e9124a 0x191c5eb84770492 0x16c10983ef0bb2 0x1064271870b0b66) (w 0x1d9c5bb867b0d2a 0x103c22a8bd4885f 0x16942d3803d0452 0xfbc35c8767085e)) (q (w 0x1a5420c84e30b66 0x1d9e5898596885f 0x1c425481e11785 0x249446789331022) (w 0x27564ea825096ef 0x2df440e82d50956 0x27525ebc1e300e2 0x205416b806b095e))) (q (q (w 0x27560f18bd712da 0x202c254806d1785 0x78c4ea88d311be 0xae415780c516ee) (w 0x1a3c36b86d30502 0x11b423c866117aa 0x26c26e830108aa 0x8a4116801d081e)) (q (w 0x169c1fa803d0432 0x84c20883ef0b4a 0x237a22ac05b046a 0x27542cb88d30952) (w 0x12a45cf480b83c6 0x202c49289331022 0x11c415c82af018a 0x1a3c2ff828108fe)))) (q (q (q (w 0x8d410986d70da6 0x47c06f480b8bb2 0x14740aa815301c2 0x17b449c845f03c6) (w 0x1c45e489c50dd2 0x1ef4405897311ca 0x1fcc38387270f22 0x137418086610d32)) (q (w 0x8b4118801d0136 0x84c20883ef0432 0x17842ec869500b6 0x208c2558bc28a3b) (w 0x239406281e300e2 0x1b4c322893912e6 0xae415785ff0dd2 0xc401b824904ee))) (q (q (w 0x16a41fa8477081e 0x11542ec86470a3a 0x16c109841107de 0xfd45a544558d2a) (w 0x27145e487ab0f22 0x3d45cc89390dd2 0x25cc472890300e2 0x3d4522451d8a5a)) (q (w 0x23a45be88fc8c8f 0x86458d47ab80e2 0x1ea432384e91017 0x78c499464781ea) (w 0x1c9c3c881551792 0x1eac07a86470e0e 0x232a323c52d00e2 0x24923d5c8cf1722)))))))) (q (q (q (q (q (q (q (w 0x191c4778a459722 0x147436b86d30f56 0x17c5a1451d8a5a 0x169c2d483f5166e) (w 0x1982323c4e30822 0xa0426e868f0606 0x1eae1158225003a 0x1bbc49984a90c8e)) (q (w 0x16c109858b07de 0x1b4c49c46479262 0x3d45228b910c8e 0x13aa323c52d0d2a) (w 0x1ef4522c7070f52 0x2cde29685971637 0xa0400e83571641 0x8ac23d847f0d42))) (q (q (w 0x16a458e85e1053a 0x139a590c6950b4a 0x3bc4298b2107ea 0x1ea43f98b3701c2) (w 0x12a42cb87bd0e0e 0x240c0f186d311fa 0x191c47788fb11d2 0x14b402d821307de)) (q (w 0x191e20882350a3a 0x191c590c33d0d01 0x10bc22a851d0486 0x1c2c2d982350822) (w 0x14b420f841909c6 0x12a4216442f8cf6 0x14763a9827488ab 0xa02323c79d0899)))) (q (q (q (w 0xdec140479d86ea 0xcdc4ee838d871a 0xc8c1138bc493bb 0x2ba43504b378652) (w 0x1f6e3ee87da9687 0x165c31d8b4b8f82 0x2e7e589842c96ef 0x2f0e36586d31385)) (q (w 0x2f0c4e586dd1389 0x2f160388b7c9787 0x3d44818337166d 0x11dc3824bd581c2) (w 0x96c13085a70b52 0xc43824bd78426 0x169c2d48477081e 0x2f5e5eb86808e0b))) (q (q (w 0x2f0c3698bc511c6 0x26ec4e5867b143e 0x162c20883ef12e2 0x107c20c85b3046a) (w 0xa0426e8b3e97b3 0x2f6e1158225003a 0x21ac5eec52f151d 0xdc33083510352)) (q (w 0x117c20784db0076 0x17dc1fa8bd50502 0x1aac35486a30bf2 0x90c5ed85a70b52) (w 0x25cc2548bc511ca 0x2f0c36581e3137e 0x84c20883ef143e 0x10642d9805b046a))))) (q (q (q (q (w 0x2f562718bd9083e 0x2f663af87f50e4d 0x9525eacbd50cf5 0x17445e487990e9a) (w 0x2494467893300e2 0x291e5238726919f 0x233c5d88bc516e9 0x2f545d084110432)) (q (w 0x1b8436e825b085e 0x1c2c11a84190cf6 0x2f7e017809a97b7 0x2a725edcbdb0d01) (w 0x2dd436e867d04be 0x1bd439f8220953b 0x2f52110c0090de6 0x16d4385842f153a))) (q (q (w 0x2a7619e867c8e7f 0x1b745ba4be18dc2 0x1e563ee879497c7 0x3d45c44be58e56) (w 0x36e06d83049713 0x5525f3c66f122d 0x78c43b4be597ca 0x205243bc66f120a)) (q (w 0x21dc40ac4a9095e 0x6a405d8b89018a 0x117c01d85770a32 0xfd420780370996) (w 0x2cf42ec86ab0d52 0x98419b85a70b52 0x162c1f7868104be 0x106427185b300b6)))) (q (q (q (w 0x2f841218bdb083e 0x10bc5ea873f0c52 0x233212fc67b0e16 0xf3a39fc905178a) (w 0x19bc39f48778efe 0x10bc5ea82350822 0x2f2212fc25f0e16 0x19ea39fc07117ca)) (q (w 0x97e12f8b898dc2 0x2f6e0aa89d70b2d 0x2f525f2c5f90b4d 0x1064385842f1762) (w 0xfd4276425f84be 0x78c0ec885697d3 0x2f545f1867a97d7 0x97e385825f085e))) (q (q (w 0x225f1ca350e4d 0x2d325f6c6f50de6 0x19bc48e4b4d866e 0x10bc12f8bd517df) (w 0x19d448e425f8e16 0x97c5eac993085f 0x2fce3ee874897e3 0x1e243794bf58e56)) (q (w 0x14bc2c846f38012 0x2fde0ec85908f13 0x19b448286d7123d 0x2fe62968b910cea) (w 0x1ef4129862d0b2d 0x1ea416b87070e8a 0x86411484e7119a 0x17842d285a707ea)))))) (q (q (q (q (q (w 0x239c4f889190a5a 0x19d40f1852d0b66 0x2daa3a2c6d3046a 0x2cbc3be4b6b8bbe) (w 0x247a5fec3d117f7 0x53a3a2c6750e8a 0x13aa5ffc4eb17c6 0x1b5c5ac4c0197c6)) (q (w 0x1d1633687450f62 0x1d12601c20d17a1 0x1b5c561474597f2 0x301619b868097f3) (w 0x19ec3a28b1911e6 0x301e385825f17e2 0x53c0aa812313e9 0x1ea43f984ee9813))) (q (q (w 0x1bec60487270e0e 0xd7413a87530dfa 0x263c16b8bfd06d2 0x250c2968ac30da6) (w 0x24a40f1898b1156 0x92446b82a517f2 0x16c109890f180e 0x2fc433d87450b66)) (q (w 0x922277c70b04be 0x1d1a4eec21313ba 0x78416a8251170e 0x2fe44944ac380d6) (w 0xd406288171586 0xca41808219003a 0xae411a82130646 0x1fcc59a4ac3855e)))) (q (q (q (w 0x54a5c3c52d0f52 0x27d40048bf9825a 0x9d43a986fd0df6 0x1df4554836906ba) (w 0x78c5c387070e4e 0x235c34083331252 0x243c4ee82a50486 0x39407980ef10be)) (q (w 0x2c6447984ef01c2 0x250c455898b131a 0x16cc02d83ef0e8a 0x2fc433d825f0e16) (w 0x1bee0e789e489df 0x1ca237ec66d16e1 0x1d4e3bf87458fce 0x262e1e788f3829e))) (q (q (w 0x277627786cb141d 0x2dca4f2c66d123d 0x13bc12f89dd0d96 0x13be10c825084bf) (w 0x19ea4eec6870d91 0x84c5b4425f84be 0xf4450d87a893eb 0x21523d4c363160a)) (q (w 0x19b44874a0f8a5e 0x2aa633689849437 0x261258cc6751231 0x1b2c5c14b698cde) (w 0x2e1e12f8b738cf6 0x263c46b8bc512c5 0x2bea5f8c66d1252 0x19bc42a4c078b66))))) (q (q (q (q (w 0x4ec067818a9813 0x118438b871f013e 0x1d4422f86f50df2 0x21cc13a85770e9e) (w 0xec41d283af05a6 0xf44012804100da 0xc4c0a78155079a 0x1ccc3af87290f06)) (q (w 0x1f0c38387090e1a 0x12a42ca87bd0f7e 0x246420f836301da 0x245448b88e71216) (w 0xfbc337890f1126 0x1b8436e8c0917d6 0x2dc20c5c6e115ba 0x62c2ab89ff09aa))) (q (q (w 0x301c02d821307de 0xd0c336868104b6 0x19ec3708b870d02 0x19b4494418b8e16) (w 0x4b41698220874b 0x5541e880250246 0x1ca43c18313029e 0x1c1c384870d0ebe)) (q (w 0x16543de87bf0f86 0xd8c0f184a9178a 0x2c34435802581da 0x265420c841f12e6) (w 0x231c11a84110cea 0x2e1c48f89bf12ba 0x287c36589031786 0x1c2c33d86950316)))) (q (q (q (w 0xcdc5918b368317 0x2ad2110c2130486 0x2f144b983af882a 0x2f0c4df822111ca) (w 0x16cc11a8411143e 0x16c53486cb0d2a 0xeba37ac3ef0426 0xebe2d9805b07de)) (q (w 0x13e423a854308bd 0xfbc21284d509f6 0x10441278bf08df3 0xebc37c841f046a) (w 0x16c53486dd0dc2 0x62c37a83ef0426 0x1c26385867b170e 0x93c384827f0491))) (q (q (w 0x2fc2384c05b0426 0x23741d786f9083e 0x16c53482350822 0x88237cc3ef0426) (w 0x1bd438486f917ce 0x1b745c3818b14d2 0x84c1f7867b0dc2 0x235a0c5c70b00b6)) (q (w 0x19bc47242218cea 0x107c26a8aa28deb 0x88446e83ef0df3 0x84c02d8a69119a) (w 0x16a2110cc0507de 0x1c3600e8709881a 0x1c3238bcbb112e5 0x1244212470d8602))))))) (q (q (q (q (q (q (w 0x16c394c3ef0e3f 0x235e13f83af0e67 0x29ec34083330735 0xfbc46b841f09aa) (w 0x9dc0c5805b0426 0x1be246bc27f04fa 0xfbc109805b14d2 0xf400e46f984fe)) (q (w 0x13fc32f84d9064e 0x16c46eca6909f2 0x27fe46b83ef0426 0x312386c3150e19) (w 0x233c4ea80c90336 0x136427d85a30c9a 0x8645ef8231003a 0x15845e7870d064e))) (q (q (w 0x8d420889ff0a3e 0x29a438585b30b6a 0x162c0c58c050426 0x235c15782b90442) (w 0x10942448459089e 0x9fc1d783ef0df2 0x1e3c442419b80b6 0x243a386c41116c6)) (q (w 0x7ac38b870d1586 0xf427e851f0ac2 0x197c1808bdf003a 0xc8c19486d70dd2) (w 0x66c19983db1736 0x109422784590912 0xabc1d788d70df2 0x1c2c13f82b9056e)))) (q (q (q (w 0xfbc109805b14d2 0x8842c5818b180a 0x16c1098c050492 0xdac29a8bfc8337) (w 0x1b4c554422183c6 0x88611082d712fe 0x1be64bf86d31705 0x25d420c8961178a)) (q (w 0x19ec11a84110442 0x97c0cd89830e16 0x301446a42218316 0x88612f819b0442) (w 0x84c121838d1699 0x106433a89748e1b 0x1c5e2088bc512c2 0x25fc3c7c6d316d1))) (q (q (w 0x97c33d82350e2e 0x243438688d50e16 0x16c4be822110ba 0x8860cd825f07de) (w 0x19ec110866f15c1 0x66e12f819b121a 0x88638387f30d31 0x552386c25f16cd)) (q (w 0x2dfc570471781e2 0x1be44b08411178a 0x106433d870b046a 0x1be612f870d12ea) (w 0x25f42c583ef17ad 0x1be446a890d0f1e 0x1c344ba8419083e 0x62c12f85b30cf6))))) (q (q (q (q (w 0x24c453d88568df3 0x198428b8b028e1b 0x24143c7c33d151a 0x16c1f7866f122e) (w 0x14d45b048cf89aa 0x245c1b28a7b10aa 0x19bc0f184d5123a 0x16c10983ef119e)) (q (w 0x1c2c2d9841f0d02 0x233e37c819b0316 0x235e1858ac90d35 0x10924b0c1730349) (w 0x16c10983ef156e 0x233e46786fc93ab 0x27fe383875f0619 0x27564ea84191619))) (q (q (w 0x245c2488aad10aa 0x1be40c5870b123a 0x1764580824894d3 0x16c10989d504fe) (w 0x1fcc46b4a7b8b66 0x1c1e3be87070ebe 0x1fce37c849114f5 0x21323ddc7bb0b29)) (q (w 0x29ee09488d78afe 0x29ec19683a911ad 0x12a43dd87110ed2 0x19d442f841910b6) (w 0x8d443586d310ca 0x1c2c0f18a69119e 0x1c463858aad0fe6 0x1cb43b4ca830619)))) (q (q (q (w 0x275401288688f77 0x104420c841f12e2 0x26ec38586f9046a 0x960c5895b1186) (w 0x2f0c01286751325 0x29a4467818b0e22 0x14d41b88a4c804b 0x1c342548beb01da)) (q (w 0x107c26a892513aa 0x24cc33a89290832 0x24e449b89310da6 0x16c10983ef004a) (w 0x233c37c818b0e16 0x107c5d6402594d2 0x2ab4386c86b13aa 0x287c4df86f90e16))) (q (q (w 0x29a401283c70dae 0x28942ca4025919e 0xbcc06345038a06 0x1c4620684fe85e7) (w 0x160a3f9c401088d 0x1afe24886bf0a2e 0x2d42467c40109ed 0x107c46bc19b004a)) (q (w 0x2e043e34a258cf6 0x1e0c4e78a2e94d3 0x12a42cb87c30f8a 0x19bc48186d311fa) (w 0x14d40ec850106d6 0x1e3c4744a2f9202 0x275442988e7145e 0x1a044b5802511f6)))))) (q (q (q (q (q (w 0x16cc1f7842509aa 0x97c0cd818b0e16 0x16c37c8a250cf6 0x106446b867a804b) (w 0x1d941864025804a 0x24043658b8a8317 0x1a0433d8ad50672 0x132a0cdc0250296)) (q (w 0x7d406080c9014e 0x1be651f859684bf 0x2df2385c0830185 0x2ed42d2478f80de) (w 0x16a246bc5f7167a 0xc140068233081e 0x235c22f86890cc2 0x30423984ca91f7))) (q (q (w 0x136c22f44738192 0x9fc56888d711f6 0xd04124827704fa 0xfbc109841f0d02) (w 0xc1c01285b300b6 0x23ee37e88d78336 0x23ec33d86cb175d 0x2b1448748d791ae)) (q (w 0x23ee0e0866d12ea 0x217c40b808b1595 0x21f40ee81e510de 0xfbc4ba890f158a) (w 0xae420c819b0b66 0x92413f89f513c6 0x1a0402d82130682 0x23ec33680250cf6)))) (q (q (q (w 0x278c5d785b31742 0x16c109824904fe 0x19ec34083410d96 0x940cd88d70832) (w 0xcfc3658baf074a 0x235c20c86810cf6 0x97c41043a5804a 0xae45be805f00de)) (q (w 0xd044fa824911c6 0x106420f89710d02 0x16c2088213046a 0x272c3698bc30b16) (w 0xe940128bef143e 0x2c12410c3a517aa 0x1ea44c1487d9512 0xd0447182d713c6))) (q (q (w 0x2f0c4dd87330d02 0x287c410886903ba 0x940cd83a517de 0xf4407b8ac08e67) (w 0x238c56882d71306 0x1ccc20f86810682 0x26ec02d83ef0426 0x21a40ee83631786)) (q (w 0xe945f78a1f1042 0x66e33d80250336 0xe961b880f71555 0x1cce1b281d516c1) (w 0x7543d4ca430615 0x19bc439482186ca 0xe9452b8c0891af 0x1414567866101b6))))) (q (q (q (q (w 0x9f415c82b711ae 0x84c34083410492 0x14b4183869500b6 0x942d9866d16e2) (w 0x2b445bf48e38336 0x2afc5bf48fb8426 0x84c47d85830a2a 0x12442c5805b07de)) (q (w 0x25ae1a0868091f7 0x84c47d827f0492 0x238e471802500b6 0x23ee1f7841f15a1) (w 0xd4e1a983510cc1 0x1a04182834117a5 0x161c28a813d0cc2 0x141c24886bf0b06))) (q (q (w 0x16cc471805b0426 0x145618380250b16 0x7544868bb70799 0x241456b83650762) (w 0xcfc4fa866f0dde 0x145437e841f0d02 0x162c2da805b07de 0x14560cd8695004a)) (q (w 0x20841e6821916c9 0x160e1b283a903aa 0x1f1425587c30b2d 0xf444f1878312e6) (w 0x14d41d282d5130a 0x79c0f6886b1046 0x161e49c8365137e 0x36c2828acf0cc1)))) (q (q (q (w 0x141613e8143037e 0xc1c2d98213175a 0x1afe15b82b9123e 0x222c35f81c10b0d) (w 0x92447289390b06 0x84c1a0833f123e 0x1a5401285b300b6 0x1eb228ac5150336)) (q (w 0x2c1407b85838ed2 0x145628a86808b0f 0x145436b873316b1 0xf4235fc19b0a5a) (w 0xfd45d186a10c5e 0x258c40b8091088e 0x165c24d84a9095e 0x1fd43be87bd0dfb))) (q (q (w 0x24a41b281d5165a 0x1b4c01286bf131e 0x66c29685150dae 0x1bf629686fc8d7f) (w 0x27d412482b90181 0x244050816b0682 0x704109896310de 0x79440b81dd10be)) (q (w 0x103c050870a8e67 0x113c2448495163a 0x2b7c399842b084a 0x7740f2885f102e) (w 0x1df43de86fd0382 0x24a41b28b2d0fea 0xfbc109898d131e 0x14b4271869500b6))))))))) (q (q (q (q (q (q (q (q (w 0xd3e1a783968dfb 0x5aa385c675101d 0x1c2a399c341012a 0x2b7c0d2476983ca) (w 0x15e42878519109a 0xe5c06484bf08be 0x9f413f82af0572 0x1eb6048821304ee)) (q (w 0x1cce10987330491 0x1ccc070858309d5 0x16c1f784150f5a 0x14b41838695004a) (w 0x1da438f85838336 0x1afc37e805b07de 0x9428a86d30dae 0x7040cd83650b66))) (q (q (w 0x161c2c1473383ba 0x7d42c3884c8b07 0x1c7c012858303da 0x1b5c35f805b07de) (w 0x160e0cd83650a2a 0x1fe22c3c2d507a1 0x12bc38546bf8f8a 0x1afc29687c30b2e)) (q (w 0xd9439985831632 0x1b4c36b86fd0a5a 0x16cc012819b0a2a 0x66c5ac86fc8b07) (w 0x1b5c2c185b3004a 0x25d22c1c5150da6 0x92413f89e316ce 0x10942c182130682)))) (q (q (q (w 0x9402d83ef0922 0xb5c56c45838d02 0x754340834111aa 0x1b4c4bf857f10f6) (w 0x21e425488848d7f 0x27b42c6859103aa 0xd94369852d0afe 0x92413f88fa8dfb)) (q (w 0x16c10986810682 0x1afc570427f804a 0x97c40846bf8d72 0x215c15c805f00de) (w 0x28741d282491792 0x1e4c340834113ea 0x12a42c687bf0fce 0x14b437e8933124a))) (q (q (w 0x106420f827f0d7e 0x145436986d70b06 0x16c20886770426 0x66c012858b0b66) (w 0x160e19c86808a2b 0x214c0ea836b17f9 0x17c2bf825f10e2 0x1e3c5be82b9101a)) (q (w 0x28a44fa824905ae 0x23f447486810682 0x84c11a86d30dae 0x160c477858b0cee) (w 0x52c57946bf8a5a 0x1afc2c186811206 0x23c235fc05b0822 0x107c2c186bf04fe))))) (q (q (q (q (w 0x14540cd80250832 0x1e720cdc51516a2 0x8c4192427f8702 0x942c1819a8a2b) (w 0xe6413d839c804b 0x96012867a8337 0x24441ccc675130d 0x1afe52a83ce873b)) (q (w 0x1a0237ec4191759 0x52c183870b8686 0xbc2fd82328e3f 0xffc22385a50b52) (w 0x1bac38f47338976 0x1c7e33d80251346 0x279c076870d1309 0x24e41b289bf061a))) (q (q (w 0x268c36f89cb0dd6 0x1c3648f867b004a 0x1d843f387f70d35 0x1a0412d8ac70e1a) (w 0x1bac49c83650b66 0x944d186df1396 0x222a386c71f0cf6 0xf441d481c10a0a)) (q (w 0x169a282c91f0796 0xc2c10c85a908ee 0x14143be87f50ebe 0xfbc2278733084a) (w 0x1b7c4e58365060e 0x1a041a088e505ae 0x1bac49c86e7138a 0x2c745da85a68a0b)))) (q (q (q (w 0xadc282871f8bfe 0xd0412482770572 0x26fc02d82130d02 0x212c18386e70dbe) (w 0x944d185b30e1a 0x153443545058cf6 0xd5c1b588dd0e1b 0x21ac24889d48e67)) (q (w 0x1dfc39983d103ae 0x174412b87470fce 0x8d41d7897300e2 0x26fc02d83ef0426) (w 0x160c42586df1396 0x1a0419b88e505ae 0x1b9c4e285051206 0x944d186eb1272))) (q (q (w 0x29c58e43af8cf6 0x126c1fa8823018e 0x10cc21881c103be 0x1f143bf879707a2) (w 0x95c3a3874b0fce 0x271416b89bf00e2 0x75c39581548e67 0x1d2443587dd01de)) (q (w 0x1c42e882570e66 0xb5c20886fd12e6 0x17843194733938a 0xfd424f85a50c1e) (w 0x1f643cb84310866 0x1d1c3a587e70f8a 0x127e03885d104ae 0x1f4424f86fd12e5)))))) (q (q (q (q (q (w 0xda413a87510fe2 0xebc4c2873306ba 0x239415282b905ae 0x27d419b891f0492) (w 0x16bc10982350d02 0x26f42d9805b0822 0x272c3758939118e 0x19ec37389c50dbe)) (q (w 0x141448185831096 0x111a152c0251346 0x169411984710116 0xf2a1d7c3ff0b52) (w 0x15fc43f83a90e0e 0x1c7c22783af084a 0xfbc10988f506ca 0x93c4d0899b00b6))) (q (q (w 0x9dc2c1899d05ae 0x16c10989110492 0x1b4c12786cb0b66 0x1b5401286d71256) (w 0x25da1d7c67b054a 0x3b407a886113aa 0xf4224fc0251336 0x11fc062450591e6)) (q (w 0x1b541ce46fd97be 0xe76012867b054a 0x2c742d486fd0b49 0x1c1e26a84fa8dfb) (w 0x126c25686fd1031 0x1e5c218843307ea 0x174412b874b0f8a 0xe7420c896500e2)))) (q (q (q (w 0xb5c4cd85b30822 0xae415783af107e 0x1b2c36b892b0492 0x93c11a86d3133a) (w 0xa9436a805b0426 0xf42124c0250cf6 0xe921d7c36b03ae 0x301446c44338a72)) (q (w 0x19ec15286d50492 0x1eac38246fd804a 0x1b54365899b0da6 0x1c7e2bf887e8e0b) (w 0x1c145868861139e 0x266c02d83ef0426 0x1b5448886d71256 0xc343af87f50efa))) (q (q (w 0x1bf447a8365093e 0x24ac36589a10b66 0x92446c82430dae 0x1b541ce8419083e) (w 0xe76012867b054a 0xe7441f8a9f0d01 0xa9436a80250cee 0x1a02124c2490cf6)) (q (w 0x11c432542a5867e 0x2fd40aa439d8ca2 0x127e03885d104ae 0x16ce2e8807104ad) (w 0x3bc37ec53909d5 0x196414883208e0b 0x2992399c2970d62 0x16ea0b7c16d02de))))) (q (q (q (q (w 0x187414047478b3e 0xddc1c382808e93 0x1d7e24986248ea3 0xf8a3b0c05102d1) (w 0xdc4188476985ce 0xf9417883bc8f1f 0xb40b2479387be 0x42c194479782d2)) (q (w 0xf9417783bc8f3b 0x131c32847ab87be 0x1f0e0ba83548f5b 0x1f46016802f0651) (w 0x1f9e2e985c912cd 0x219a406c5eb0d61 0x205e070810b0dfa 0x13ea410c0530b75))) (q (q (w 0x2d4c273486f8226 0x237632e832091ab 0x10d2471c3f50869 0x197419248fb895a) (w 0x258e26a886e9253 0x10d2381c7030011 0xb64411497580de 0x107422249bb938a)) (q (w 0x1e163c38784939f 0x19fa4eacb6b0d91 0x152c27c49e38dd6 0xe241bc828093eb) (w 0x287607b86fc86f3 0x13ea512c59f0b6d 0x1e1c39e4a2f8062 0x290e3338a728e7b)))) (q (q (q (w 0x215252ac7e5079d 0x25b252bc91d06d6 0xf92539c5d30b9e 0x16aa53dc38105e2) (w 0x8541824a838caa 0x177e2ef8692860b 0x1882313c5db0c4d 0xfbc21446218bb6)) (q (w 0x188e2ed86228853 0x1092213c3ef084d 0xfc4270442587de 0x103e1f6840e89c3) (w 0x92a126c2130499 0x176c312424b8426 0x17fe2ec85fe8c4b 0x36a119c2110465))) (q (q (w 0x176c3af40db86a2 0x17a62ea85e886a3 0x8fa2f3c5d50bcd 0x83c11e423f841e) (w 0xfee1f483fa847b 0x183a1fcc3e907f1 0x175c306460f8bae 0x1a4e1988aa68c1b)) (q (w 0x278a3afc32f1549 0xe3c3994a8d8666 0x17662ec8b1e8e67 0x223d5c1f10f55) (w 0x1bdc00447018e02 0x2637f80088def 0x9d237fc74f04e9 0x1d6c15642758eaa))))))) (q (q (q (q (q (q (w 0x1d3e3b8834a855b 0x11321a5c7730695 0x1e7c22647558f36 0x1dc63d0844c8eb7) (w 0x121a226c7a30899 0x1ecc28644878f4a 0x1cee3ff873a8a1b 0x121a3a7c7ff0e9d)) (q (w 0x1fd41a544878ffe 0x14363fa850c8697 0x1cb2156c7dd0559 0x1e1c39c472d8f8a) (w 0x1c6e3c3871a8e73 0x1d5237fc7ef0dfd 0x1fc437b47558fde 0x1d063f087408def))) (q (q (w 0x223b9c7e10f15 0x1f4c13a40098fa6 0x1d6e3e9875a84eb 0x1e32398c7b90e61) (w 0x1ee43db47878f72 0x1c063dc87008f17 0x1c623b8c7b90ee1 0x115c00e47198ef2)) (q (w 0xfc61f8801c88af 0x721f6c3ed0039 0xf9c00e4779913a 0xfbe1f7801c87cf) (w 0x721f9c3f30039 0x116c00e445188a2 0x1e3649e801c88b7 0x723cdc9410039)))) (q (q (q (w 0x257c00e479f9246 0x1e8e4aa801c8f43 0x723d2c9450039 0x253400e47b39212) (w 0x1ee641b801c8f6f 0x723e2c9490039 0x216400e47d391da 0x6e00d845e803b)) (q (w 0x117a3eec8a108bd 0x5c22f40118022 0x117e45c87dc802f 0x1de206dc21501b5) (w 0x227c1f3420b8416 0xfce10b83f287cf 0x1e6a3bcc8a50f19 0x22643cf478d9152))) (q (q (w 0x1e7e46487a08f37 0x1e923d0c8bd0f45 0x22543d947a3915a 0x1ece45a87b68f4b) (w 0x1f123dbc82b0f71 0x22443e947b99162 0x76428801c8f8b 0x1f4e1b1836510d1)) (q (w 0x25623eec4c70fe5 0x26dc00880170036 0x3dc1b18af88fc3 0xbfc2f7839a8fdf) (w 0x24a419483250b4e 0x1304324439b8452 0xc0419244c18bda 0x1f941e647f18452))))) (q (q (q (q (w 0x1ffe308864a8feb 0x20de1d883a9123d 0x214643c83a91215 0x16e42f7824316d5) (w 0x167c30887ff0d92 0x22661df83e290b3 0x2d7a44eca530615 0x47c284489f83c6)) (q (w 0xac415e80c09143 0x22962548434857b 0x22a629780ef151d 0x22e60aa8be309d1) (w 0x10d245ec52f01de 0xb9414047678ece 0x48c5c942ef85de 0x1284253844c91db))) (q (q (w 0x3ae07581549213 0x248e2cb8a5d0c75 0x95a3e1c2ff0f85 0xf42195c1530656) (w 0x834129493d85ae 0x51c06f4941841e 0x40c0b9830109ba 0x1d34397832a928b)) (q (w 0x4ec00487228657 0x1dc43e685e88013 0x1c8e29085908277 0x252648f83c110e5) (w 0x25360728121029d 0x1f824aacb1b0b21 0x4a45ff495f8aea 0x86402f825894bb)))) (q (q (q (w 0x2a8e2928590953f 0x13e2552c417087d 0x1aca553c5570232 0x154c5274aa988f6) (w 0x15f42bb87e0949f 0x5c00d879a956b 0x5c3cf479b8022 0xf8255bc9bf0022)) (q (w 0x129c2cb4abf8782 0x18409381529587 0x23b609688ec958b 0x2ca2563c07102a5) (w 0x7ac4034ac981c2 0x14b42cb4acb83f6 0x175434d89b895a3 0x51c0a4895895af))) (q (q (w 0x2b7e1f484e695b3 0x552570c6d114a1 0x1b6c55f4af981c2 0x176c15d8b22957f) (w 0x175434c4b018426 0x2c3614286a09607 0x2afa58cc35d0d39 0x15fc49c4abf83e2)) (q (w 0x3cc0aa4b1f90ea 0x1cbc3f64b2980ce 0x272c2bf8888965b 0x2d3624e8646966f) (w 0x2d4e19386590d65 0x16da596cb2d0cf1 0x2d8e3088b598832 0x21ca5b2c4d509f9)))))) (q (q (q (q (q (w 0x2da648f8b678afe 0x5525b8c03d07d9 0xe8c1e64b7d80e2 0x1845fc4b8186ba) (w 0x2e1e07284ea9707 0x2d92586c2891619 0x13545244b9b87ea 0x2e8e5bc87ea9743)) (q (w 0x2e6a5d7c6110b79 0x46427e4b9b81c2 0x8445b84bb589aa 0xf443f2867896e3) (w 0x1e6e498879a8fcb 0x1582498c3ad079d 0x29425dbc4fb08ea 0x28821c7c38f0be6))) (q (q (w 0x6c1f74bc58d9a 0x18363ea860c9793 0x1d5a5e7c6110b71 0x1e8a5e9c2c7059e) (w 0x263400d8011002e 0x263658984348f47 0x1ddc1db4bd78b2a 0xf3c5788256876f)) (q (w 0x12f41fe843e8eef 0x14242ba804f0fc2 0x2bc620d84d50af6 0x165a5efc7850799) (w 0x2be45b24b15962a 0x2f5c3e383f50e5e 0x1dfc1e64af98b2a 0x1d4c0aa4be38e8a)))) (q (q (q (w 0xf3c3fe86ba8ea7 0x15642a387e08ffb 0x2fc634586b497df 0x2fe639587950869) (w 0xbc417389e113a9 0x297444349d58db6 0x302600980ba980f 0x302e25a84bd0fc1)) (q (w 0x1ac2606c3ab15d5 0x2ca45c94c0f8d16 0x10c2562cac5129a 0x5c5b84c1187ea) (w 0x14d41b58aea9827 0x2db65b683cc982b 0x54c392c7250659 0x26fc00d8ab6982f))) (q (q (w 0x30660948c16956f 0x21e2450c4111141 0x19ea60dc9730afe 0xea460c4c1d8da6) (w 0x307e51f85909833 0x54a610c6cb14a1 0xf3a5fac25717ea 0x16543e387850656)) (q (w 0x14b42c8432b85ae 0xbc417382809847 0x854108832085e3 0xe3e1c789e0984b) (w 0x1652613c6590649 0x30ae0aa8c2993ae 0x1422616c52d1239 0x26342c64c2f8846))))) (q (q (q (q (w 0x104c20d8bc8931b 0x6c00b87a09793 0x41c1f74c319366 0x30d626a8a089867) (w 0xda42f28b4307a1 0x16dc15d8b409687 0x1d1443b4c378b76 0x1ec264844490ef)) (q (w 0x30ee51b84e89873 0x10f261ec48b0889 0x1afa61fc4450062 0x41c27d4c418476) (w 0x311611d87769887 0x177a554caa91841 0x29c0d54c478a22 0x312e30c86c89893))) (q (q (w 0x31362f885531405 0x1892627c3b10ff9 0xb2c4984c51891a 0xfe43c387cc8597) (w 0xea40dc47878bce 0x10b449d47cd8252 0xcb2629c3eb07d2 0x16e262ac1290752)) (q (w 0x1ae462bc5b70492 0x316e1b2869a98b3 0x157a62ec4a90b19 0x1faa2afc56308a6) (w 0x12ac2ca4563947a 0x7743c44c5f83c2 0x11f40cf80ac8f13 0x30c06482950066)))) (q (q (q (w 0x2b624884288067 0x326045810f02d5 0x109a0cfc61113a9 0x144410429580a6) (w 0x20862f6865288fb 0x318629a837116c1 0x2872631c5630b29 0x14b42c887bd146a)) (q (w 0xaec2da824a943b 0x1b444ee424b80b6 0x3196370867e8b6b 0x109a633c07f07e1) (w 0x13742848c698922 0x18e45a5859698d7 0x29ec4f083de98db 0x594027816a98df))) (q (q (w 0x17bc11685a698e3 0x237e2e688de98e7 0x1ad463ac5a309f9 0x31de19186590cbe) (w 0x31e62db80250b71 0x19f263dc59f0b4d 0x20c0b04c7d8da6 0x167c2d24c7f8212)) (q (w 0x320e1fa85e11903 0x1422642c4110e8d 0x100427f4c8789aa 0x322e36e867c9913) (w 0x32361bb82ef1709 0x323e1c58557142d 0x13da648c59f18f1 0x135427b4c9387ea)))))))) (q (q (q (q (q (q (q (w 0x1eae64687aa992b 0xf4247dc06d11f5 0x1982586c369161a 0xec27c4c8d8b3e) (w 0x76445e4c9789ee 0x3266337895c917b 0x7642cb4c9b8d96 0x327e3378906993b)) (q (w 0x2dc256fc52d15bd 0x2dc619483230602 0x13f2650c1e3029d 0x328e08c838316e2) (w 0x13a2652c3a9079d 0x13fa653c0ef0a5e 0x255a654c1170806 0x10542db4cab8cd2))) (q (q (w 0x8a41944cad8c36 0x19a44834caf866a 0x2e8e5d184309963 0xf9e00d801107cd) (w 0x30da659c0f70619 0xa741194cb58b3e 0x7be0f78164996f 0x32e6368838b0d65)) (q (w 0x32ee114832f0651 0x1ac265ec5570d69 0x32fe2fc86870712 0x1422660c78507a1) (w 0x28dc6534cc38922 0x33160e081aa946f 0x1cd61868735031d 0x331e27c847509f5)))) (q (q (q (w 0x16425dbcbb709f1 0x73c2c84cc983aa 0x333616a83ce9997 0x241a667c54909fd) (w 0xc3a668c94b0ce6 0x7541e74cd38e1e 0x1b5c4904cd58752 0x19bc4f3895d06ca)) (q (w 0x189266bc7af0e1e 0x16ec2db8247092e 0x336e211874699b3 0x142424584db002d) (w 0x14402b844514fa 0x337e373867a99bb 0x3366211856d19b2 0x1422670c5eb0b4d))) (q (q (w 0x17ec1194ce380ae 0x339e18d85a699cb 0xc32674c06d02a5 0x13545274ceb86c6) (w 0x33b6524894a949f 0x1354677c10d14f1 0x33ce25a844699e3 0x10742cf82450b75)) (q (w 0x33de1ff843e99eb 0xea467cc1cd0799 0xc0426e80de99f7 0x13e206fc13f01fe) (w 0x5c1f34cfd89b2 0x303e2f58c0e87cf 0x193a1f3c95107cd 0x3840b149518562))))) (q (q (q (q (w 0x340615085fe99ff 0x16a2681c4d91579 0x100421e4d058b3e 0x13dc32b86ae9a0f) (w 0x10fa684c46d08e2 0x1b5464c4d0b8116 0x32c433d89569a1b 0xb6c25686389a1f)) (q (w 0x344e14f85fe9a23 0x255c4838d0d1a1d 0x19d44834cb19962 0x343e16b86389a1b) (w 0x170c4a586c11921 0x16543df8b11085a 0x1bbc1f483eb03c6 0x19ec3148695078e))) (q (q (w 0xfae65889471276 0xe841d3821b15ed 0xc2c1868adf03ba 0x1c3c51a83d10796) (w 0x314c3cc87910f0a 0xd0446882d70ba2 0x160c47583650d02 0x253c44d83eb106a)) (q (w 0x32c44a38007000a 0x3262002c9071276 0x1449080078dae 0x241a002c67b120e) (w 0x33b2003c67b000e 0x135455e81570ce6 0xfae3de858c82af 0x55c49f852d1692)))) (q (q (q (w 0x250c4a383e90686 0x241c1838cb11a1a 0x2b7a0abc005000e 0x32c44a3890719ae) (w 0x38428f8a4c9137 0x13542008abd09ee 0x20d40f1889b127e 0x251c1b2815712d6)) (q (w 0x19ec68689431962 0x55e00280071242 0x16b423d857507cd 0x15ec55e84f7063a) (w 0x2b7a1f3c4d50802 0xf9c49f852d1512 0xf9e2c1883503c6 0x251c1f3815711d5))) (q (q (w 0x1a0400386ef1242 0x1a540028d0d1286 0x1633d86291962 0x1114049807b1969) (w 0x204c49d8cd10832 0x1424d84af0952 0x34344a18cb1128e 0x1d1c66e8c36800b)) (q (w 0x55e26e8a48800f 0x1e2cf8419000d 0x256a1f3ca270d75 0x19ec48380051936) (w 0x204e36e867a800b 0x32a41ac10d14e1 0xccc33e489b814e 0x1a1c1c8880c91a3)))))) (q (q (q (q (q (w 0x252c3088c909243 0x241c00289530ce6 0x327c4ae8cb1128e 0x250e25a8650800b) (w 0x253e20984b51a0d 0x29c24a9c1dd0799 0x100464a4a278226 0x241c0028caa9493)) (q (w 0x241e32d85a4800b 0x29362d48cb70b49 0x4046814a898cb6 0x2bde03f816895bf) (w 0x1aba629c2d71981 0x326634385eb0d9a 0xc9264dc54b09ed 0x114c2c24c9f8226))) (q (q (w 0x32ae14d82328b0b 0xf32658c59f16c5 0x21c21f4cb586ca 0x4400d878c810f) (w 0x1f0a3c6c97d002e 0xad431243c38786 0x8a417f83208f87 0x296616f8a5892fb)) (q (w 0x9be12182e304dd 0xa6465bc03d0465 0x33462d38cc18b4a 0x17ac53086af0caa) (w 0x78c5834cd78dba 0xa041c98bf0960f 0x33762968b4897e3 0x1eda676c5cd0cf1)))) (q (q (q (w 0x210c00880170036 0x12cc25d80169a1b 0x26cc0088c309a2b 0x35418b83049367) (w 0x29de0a08a76862f 0x1652618c3711565 0x1a8268bc4ab03a6 0x29fc1b7830b051a)) (q (w 0x9f41cb428d93d6 0x834599439784ee 0x346633788929667 0x347636b8d1b918e) (w 0xb5c404808f1119 0x294c599480985b6 0x160c529c88f06ca 0x3840b281c11a3f))) (q (q (w 0x2cca690c8091186 0x223c446825115da 0x83410783390682 0x225c02f88091a42) (w 0x230c36988bb1a3a 0x94668c88c70d96 0x59c0e0833914a5 0x294e68e889702c6)) (q (w 0xb5c446834102cd 0x22ec461825114a6 0x346446386d30d96 0x9460708d1d112e) (w 0x22aa529c6d51a35 0x50c576c8930cea 0x348e33a88929a43 0x294c45781d51a3d))))) (q (q (q (q (w 0x346a529cd2110da 0x294e52988c30d96 0x22ec68dc6d31a35 0x347444b8a531012) (w 0x294e33788c69013 0x29fc59988c30d96 0x224c1d4832d0ed6 0x47c690886d041e)) (q (w 0x22323b5cd1d112e 0xf3c16b835713b6 0x27a445d877b079a 0x231c1d4832d0da6) (w 0x4fc68c88930416 0x347444b820f028a 0xce4690886d023e 0x704576876b111e))) (q (q (w 0x1dac447833902d6 0x82e07082511012 0x1bf2128cbe3029d 0x53c37ec727146a) (w 0x20260e383cc8ed7 0x5524edcb2d029d 0x19a44494aed80d6 0x17ac63d48bf917e)) (q (w 0x347e32f832497c7 0x2772690c4d51579 0x44c65d4d258c22 0x17841ab86b49a4f) (w 0x165c31d87e50a3e 0x34a616d84af03ca 0x2d1a5acc59f16b1 0x2c9c31c4b4793d6)))) (q (q (q (w 0x228c2e884a90b66 0x83c64880070c02 0x22cc33a88ab116e 0xb5c36a88af0ce6) (w 0x301444686d31176 0x19bc46386d7112e 0x160c414420f9126 0x31ea107c67b041e)) (q (w 0x11dc20745b38bc2 0x34b636b88d09a57 0x22fa697c52d09d5 0x12ac2cb420f841e) (w 0xcbc1ba897c9a63 0x9fc4f0876892fb 0x223a3b4cc6f14f6 0x13f253dc20f1666))) (q (q (w 0x185c4a14b338802 0x250e36b867a8c2f 0x3162637ca7f14f5 0x14ac5614d338c22) (w 0x34de366880c9a6b 0x300c187820b1051 0x300e107888f041a 0xde269cc65709f9)) (q (w 0xfd46404d3b8c32 0x2a1654284ea9a7b 0x19ea69fc7fb0d39 0x1ba454e4d1b9a36) (w 0x350e374867c9a83 0x294a6a2c6e90cf5 0x294e449867b0dae 0x93c0a5820f0685))))))) (q (q (q (q (q (q (w 0x22ca529c68114a6 0x17442e288a3000e 0x33ec2bf886c9147 0x230c1b28c6f0efa) (w 0x225c68c88c70d96 0x19ec340833d1126 0x348c455820f111e 0xc2a436ca53111a)) (q (w 0x213a459cbf30ec6 0xc4c461836319de 0x83c447820d14f6 0x83669188ab09aa) (w 0x2fcc427c8a31281 0x223416b820d0ec6 0xa941a088970416 0x21b4414867b0d02))) (q (q (w 0x22ec69188ab116e 0xb5c427420b9a36 0x348c45588b7049e 0x1d8c5f98d1b1176) (w 0x230c5cc88ae841b 0x3d446386cb0daa 0xd0444988290cde 0x83c447867b0d02)) (q (w 0x834446820b114e 0x83468e8896841b 0x300c453420d8cf6 0x82e33d820d0416) (w 0x83619d808902d5 0x22fa0abc13f02ad 0x17c12a420b8416 0x20a601e840e841f)))) (q (q (q (w 0x213e3b28a911609 0x2eda436c4d513e9 0x177c330488d8222 0x177e1a980db02ee) (w 0x32fa447c47f1a01 0x1b3469248938da2 0x228e17d8abe912f 0x2482453c46f1a11)) (q (w 0x150c4fc48ab8d9a 0x1f360e687cc915f 0x2aa245bc01318d5 0x74416548bb8d0e) (w 0xb2e36f867a83a3 0x305209dc5d50275 0x75462748bf83ba 0x1da636d87689187))) (q (q (w 0x22a21c7c6db071d 0xb4c5a148a983b2 0x134c22784d0918f 0x134e36588ba89a3) (w 0x207a195c1e30655 0x256245dc8e10126 0x1132490c8e10102 0x31d24a0c5210a56)) (q (w 0x1acc35b8b530cae 0x27d608c83910aae 0x1bca4fcc01b1825 0x11dc35b46f38416) (w 0x29ee23a882894a7 0x2aa633386711355 0x30ca55fc13102a1 0x149c2734b438236))))) (q (q (q (q (w 0x82c38186f3089a 0x14dc5dd84e696a7 0x5925ccc9eb146a 0x1c22601c13f01fe) (w 0xcc408982271252 0xfb42b084fc9827 0x247a60ac45108b6 0x313e3318c338cd2)) (q (w 0x243a635c6bd0cc1 0x2642637c6670cd2 0x32fe48d8c758cea 0x9041334d0198de) (w 0x117403e8a590502 0x197c1808bb7182a 0xe0c1148325042a 0x349c1c0838506ea))) (q (q (w 0x117660983310226 0x304e40381db1099 0x304c0e481d31009 0x16fc2ed87489827) (w 0x12bc255896c8e93 0x34261b4869c982b 0x42043c403010d 0x13f268cc4c30972)) (q (w 0x118c2c84d1b8cb6 0x82c0b744638b2a 0x2fb61058bec82df 0x1c0a37bc20b0ded) (w 0x82c5c947038416 0x1c0610587009727 0x1d623abc20b0ead 0x82c28e47598416)))) (q (q (q (w 0x1bfe10586fe8a3b 0x2213ac20b04e9 0x82c53240098416 0x2f4e1058bd294cb) (w 0x23b2562c20b1589 0x1274532420b8416 0x33e61d88cf891db 0x347607e810912b1)) (q (w 0x8f638087430479 0x1d5a3a1c75b0f69 0x3d45ad475b8e02 0x348e64889128f6b) (w 0x19bc33586bb0c02 0x19bc331891b0762 0x1aec5ef88008d77 0x193235dc1d50762))) (q (q (w 0x1c4a400c29d0522 0x18e203ac07517da 0x5c3dc47138952 0x266e4cd801b0022) (w 0x2f7e2f884bd0c91 0x16d428784971a19 0xe145708a2308f6 0x34960fd83e09a1b)) (q (w 0x2782693cc8f1049 0x20ac4218d0d1126 0x6a40dd81aa9057 0x210e23a8a528377) (w 0x26ba529cd3b0b69 0x6aa686c6630cca 0x2f1a69dc2a1053e 0xcc40644bc78426)))))) (q (q (q (q (q (w 0x9dc13e83949a8f 0x91421185ba9a93 0x353615080aa9a97 0x3322659c3631965) (w 0x44427f4d4f8a5a 0x2c9c12c4d518806 0x354e66987ec964f 0x26de4db8669122d)) (q (w 0x16da6aac0530849 0x5aa6abc5b900b6 0x245a6acc16901a2 0x4a419649178ce6) (w 0x245c4d34d5b8476 0x269e2f28a64922f 0x1692459c8b304b1 0x1d826aec5a7196e))) (q (q (w 0x4040b3476180ae 0x34c1f74d5f827e 0x295433c4d618076 0x358e26a8c9a94ab) (w 0x35962a584d5192d 0x359e1ac83610eb1 0x29926b4c52d1721 0x1bdc09b4d6b86d2)) (q (w 0x35b60f183ce826f 0x58a6b7c07104b1 0x338a14ac509052a 0x1d643ea4ce380b6) (w 0x70428f81aa8fab 0x35ce3038a649ae3 0x245a6bac30907a1 0x176e2ee85db18b2)))) (q (q (q (w 0x176e2ed8be7137d 0xf422eec10d02c9 0x1d4c1e84917983e 0x26fe1d58c448ea7) (w 0x53a02ac055084d 0x1bfc3e44be78246 0x31165e983d0983f 0x1a403186f70eb9)) (q (w 0x1c421a42dd85ba 0x147411c8b928ebb 0x165429189088473 0x4bc3814d778b22) (w 0xd7c34d4d79824a 0x35ee16983ca8d37 0x78c65a4d7d86d2 0x2fde29a8bf69aff))) (q (q (w 0x1c426c0c52b0b2d 0x1fd433c4711822e 0x360e08881668feb 0x17726c2c28f0c75) (w 0x79466645dd83ee 0x361e28f8596999b 0x2c126c4c70f1965 0x3e45c94b05946a)) (q (w 0x176e2ed89b69b17 0x26c24dbc06b04b1 0x288c48f4d8d8c62 0x5d40df4d8f923a) (w 0x364e263843c9b23 0x20bc424882b1095 0x32e63438cb89057 0x365610d83610625))))) (q (q (q (q (w 0x289202ec0b300b9 0xb2428e4d978c22 0x149c32342c985a2 0xeb428e45278a6e) (w 0xcc419445378746 0x32ae01a8caa9b33 0x366e10d836d0625 0x239a5e7c59f179d)) (q (w 0x17e41194d8f9b1e 0x367e16b863a9b3b 0xa024f0c5db13c1 0x176c1de42818bb6) (w 0x2e162ed8b84877b 0xe321c9c5db0725 0x176c58e438d8bb6 0x9fe2ed827e963b))) (q (q (w 0x1e4a3a8c5db0ea1 0x176c1bc47938bb6 0x2c8e2ed8b2286f3 0xbba008c5db0021) (w 0x176c00b42ef8bb6 0x6e2ed801a802f 0xbc24eac5db13a9 0x176c3b442f18bb6)) (q (w 0xe3e2ed838e8ed3 0x2f220cfc5db033d 0x176c3d54bc98bb6 0x29662ed8a588f57) (w 0x3452003c5db000d 0x176c5f84d158bb6 0x34662ed8d1897e3 0x2f1a4fcc5db13f1)))) (q (q (w 0x176c5294bc78bb6 0x1f1600887c48bb7 0x16da529c3a70ead 0x6c3d24da18c22) (w 0x12cc55b4da38022 0x5c3d94da58976 0x27826d3c0110036 0x36a61f183e50702)) (q (w 0xba413f89e107bd 0x1f126d4cda905be 0x27823e2c01b002e 0x36ae1ef83e505d2) (w 0x36b611285ef0b4d 0x6400780150f49 0x1b441c78a6a9b5f 0x1c7c385184a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,127008023060648),(4,212945636025492529259076435972),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,1121523314164293729),(25,66800826099900788803485832),(42,1035941177416278159),(46,59847953106111429574983815),(58,178283314408939000453610389508),(66,6789194545579271790725),(67,7859249834636969386117),(86,126458200121478),(100,7416419879479216906373),(109,12081062043),(111,968373436022988947),(117,10330320812410021150725),(155,212945635140021792123253735428),(157,37480722203628425615786028),(171,1040449724912705683),(183,2150128559605231334346751075393563),(197,235299515310100),(205,1135012671898681500),(207,9408924972108614082722),(221,8117414156583860076684),(232,1441187618040832017),(247,7121271962204766388372),(261,14647012062339038109700),(262,7121204408760111628421),(263,10921089541962360733732),(272,229256563884124),(281,810742502202318980),(284,17613609726801645310645872814238875652),(286,252559716987521837668862312452),(287,10847144912193109417990),(292,1121523314164293758),(293,131404995559591),(294,126455515504774),(296,19647332235236435579551764),(303,39881383643390443131807643919503704200),(311,8892371076208741654664),(314,1806001728584532012),(319,869298644079460514),(320,102266259734690),(326,1878069770264682541),(330,4665486586532983400160371099746452),(338,16711688345),(342,128452426897000134244352014),(350,7047444454062500708488),(356,14610330271413866733609),(357,16980582625),(366,152458630924802334858062705820768063848457),(375,869296994543485073),(376,1085473625552068770),(377,72845455256526777146785932),(386,102266662445202),(395,102266997989525),(405,2292169806060213014473984528556040),(421,1878035133500973082),(423,9298023808193998979227),(424,1144046262788087982),(425,124258908332187),(444,1139516821281816738),(454,851279847053607069),(455,77078356138407532338520233),(457,1139514621251829917),(459,1135012671898681519),(460,123159664394295),(461,623994624664841926109983637652),(462,1153054011731583152),(466,563000536660877341),(471,11806479192864883712025),(475,120897230824728158263427102),(478,869299742987010207),(481,77078245219249011094184093),(484,11400380605617169367072),(499,4685968444012920029216),(501,228704928890960),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(508,1459208065542299652),(509,1459212463857246212),(519,954875284611965060),(530,963883583378350214),(531,1035941177416278150),(532,1035945575865442438),(535,16912449623),(537,68725181423645),(550,15053020595190753755202),(552,923326993851793540),(554,99136086640987943144570948),(555,932334193106534532),(557,986377388634980484),(558,8265100717857529208985),(559,119860593524899),(561,193520556679200),(569,4868332964281059952614886513688712),(574,127008760733831),(579,15237506044828867674126),(591,279796513545776008663348224020),(608,1153054011731747021),(616,1080987069898621072),(617,1148557009912176828),(624,981902380739747986),(631,10921215611965601529864),(641,3579060207452397240342),(642,19647258394216945212899348),(646,229254349152282),(650,828761849185075333),(654,1783483730447679532),(659,119688268305299409180672066),(667,14610298723676822274079),(687,1135030266232471708),(689,3088737),(705,16711590041),(706,1144037464480522398),(707,11806208974137992675345),(729,15503491181),(730,1148557009173881022),(748,76171182140342292813521032),(749,77078356138407532741238946),(750,7859182271293958594710),(751,628949710622483077491944824987),(755,1639371844329504812),(756,1639378441399271468),(767,1135039063399170220),(774,15053047628335000698926),(775,13503584176538181550126),(779,9445881516149314232496),(784,1144046262788341966),(785,1080995317645164718),(786,1144046262788145326),(787,1144045712428351662),(803,14610298737421724516418),(834,140754199945369),(841,869294244422164616),(845,1711436585125765173),(850,77682818980671849376399508),(861,572010483352567839),(863,19647332212727234408218646),(889,22972247214609227875139588),(890,139649251467304),(891,1769950938648330244),(892,1445708812874547232),(893,3579060201952221798408),(894,1265580220472336404),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,1531292598487195673),(899,118211795779732),(900,124259109470341),(901,1121501872412491928),(902,9371959420870940672028),(903,3547445),(904,120960574529669),(905,111225344864159682557190192),(907,10330415389651463372805),(908,3350797),(909,3547409),(911,1148541064710979614),(912,3252503),(913,1585320401255964704),(914,1265545583842869270),(916,117661167575174),(918,3514649),(919,3547417),(920,3318043),(921,9445872477612233072813),(922,27807507699133690547486740),(923,3514653),(924,3547421),(925,3383583),(926,3547423),(927,279803768023161506162335227924),(928,3252519),(929,12876304794493026664514),(930,3449113),(931,15503769766),(932,631419243840446821342454792354),(934,3547433),(935,1860020734991491098),(936,869298643609600157),(937,19647258394216945212882952),(938,14352044320389790793794),(939,1819512527466643500),(940,1842030525603495980),(941,262463237744553761983627837444),(942,99135754491495030840434713),(943,869294245496037512),(944,828754151395762311),(947,257520848017045989605989679112),(948,77077913200372033191690400),(949,37782067953580825005703188),(951,3547447),(952,14942340130748496445506),(953,3252549),(955,257511175503540295367743766536),(956,900800198816596040),(962,3547457),(963,33853944681730844303654916),(964,1585320400853147677),(965,3318109),(966,981901280825409620),(967,11363757328497979400212),(969,633898145016036472503902929055),(970,3481929),(971,828750302635278469),(973,981897982156210240),(974,6936804533563037032601),(975,1143994578694602878),(976,1080944183911415920),(977,981902380337037398),(978,80273342496822),(980,2398355985748044578848),(981,77378373727300121617735825),(982,9445818464106471563440),(984,17046683735),(985,1035908187637710950),(986,25692072022796618007052313),(987,684627416702812184),(988,1008886589873487968),(989,154485410668564),(993,1144046262788145329),(994,981897982156111924),(998,10551830374376292950030),(1000,846777897163235461),(1001,1134992872366907445),(1002,1652879341253935148),(1005,3481969),(1006,1085491219550249096),(1008,1117012568181407864),(1010,4464580475937112850464),(1011,1035937873579024425),(1015,3136239255646682480669),(1016,828761848581095571),(1017,117111948648584),(1018,4464580475937247166496),(1020,235303877705788),(1022,4685968426419525910560),(1023,9445881516151260635312),(1024,1085498366040055973),(1028,11806208975238779363357),(1029,15167168549),(1030,1153060609606951100),(1033,16980582641),(1034,900799097895395409),(1035,841874186793285181288087486549),(1040,1153054009718317232),(1044,954875284611965093),(1045,7121127828872801714200),(1046,1139534965237235890),(1050,990910129816969369),(1051,139642339319839),(1057,1153060606586691772),(1063,1391665616876118045),(1064,900806791725064255),(1068,633902378027486212865582768290),(1078,1139534415213011092),(1079,959382182505652377),(1083,1265547233580154912),(1086,29319845709414272392757277),(1094,623989487689469876100127727749),(1095,138554573168781),(1097,140204712665261),(1099,1148557009375518910),(1100,77380661164109754017374368),(1101,62871706577752443885592712),(1102,2398346974700163596320),(1103,106389641527147772022104089),(1104,118211593429015),(1105,9408924951217557463185),(1106,99136086640987943144554504),(1107,1153060607123661005),(1108,3579051200253008257049),(1109,1148557009375109277),(1111,1153060609002791125),(1113,31434285157986374970015752),(1115,1035946125218201747),(1116,27808430103891370167140360),(1117,9150490359409638965264),(1118,3579051193653321211912),(1119,563003284097843229),(1121,4685968444011913281567),(1123,4612194975767178092576),(1127,120960574963913),(1128,140754200043701),(1130,563009333223923780),(1131,10604240926),(1134,1022420481855627428),(1135,8855193826645483528232),(1137,12101951378660031799304),(1142,17614238560735380151456110419145769004),(1145,1445673074249875476),(1149,99136086640974748669124625),(1155,15839420612),(1156,123314603042287727034376258),(1163,3579082717203525926944),(1168,74960817064825511073480744),(1169,500954135271504611083693451522241779335200),(1172,1022418282630906004),(1176,11806208967541325561887),(1182,11806425149670160670752),(1184,123314344747336099095494722),(1185,17114800321),(1186,968373436358566035),(1188,869299739899117598),(1190,10330559504839942021139),(1191,1085485721992159433),(1192,77380144857966262831538351),(1193,11806353092076257116189),(1194,436899747094331412),(1196,1116972980930379896),(1199,9408956488510785290360),(1200,66497856775239681491239059),(1201,968391031027835033),(1205,16711491737),(1210,99135754491495030840434705),(1214,106115422920873),(1221,19647332181193240051105812),(1222,31435650392705809278074888),(1229,1008926177124515936),(1235,20771479616327491572077834781940203566),(1241,1080983771162443888),(1243,89464347790445215033270289),(1245,9372026932528314458153),(1247,2576123542324171682469133957726216),(1254,11806208974138932199455),(1255,1040445876621869191),(1256,1080990362527146038),(1257,5132068674705623946038599567777845),(1258,9408924975956904779938),(1259,2892057),(1260,154487894016032),(1261,4464580457792821968916),(1262,1153061709319880894),(1263,6383316631413488566420),(1264,1148524020670759074),(1265,136904298733752),(1266,17046364214),(1267,1387155418501259289),(1268,3383607),(1269,3416445),(1270,194072191664188),(1271,194072191795292),(1272,563009333559525408),(1273,7564052382712138514580),(1274,1153060607123431581),(1275,1153060609606951132),(1276,981897982156251301),(1277,544759509646406076895413289100),(1278,74959046136860937992806449),(1279,229252201357332),(1280,138003474981012),(1281,1153061709319864540),(1282,77380587377133459179020441),(1283,959382182840926341),(1284,959382182841196677),(1285,37783101322573159686963280),(1286,1387141674135953433),(1287,702614874425565238),(1288,833231906056503320),(1289,1148557009912430812),(1290,7121271962204766388360),(1291,1148557007965921468),(1292,990909030104211609),(1293,14362337334),(1294,4612122914324044054557),(1295,1157562001888608320),(1296,1153061709319733436),(1297,1148557007965921461),(1298,15973802182),(1299,990910129817165977),(1300,833250051756556328),(1301,17114833145),(1302,3121461),(1303,959382179284066437),(1304,1157494381789249600),(1305,9445881521099398504638),(1306,3416405),(1307,13023838211936606199833),(1308,833201119059836952),(1309,1040455773166575782),(1310,3514721),(1311,2892097),(1312,176478126473248),(1313,17047683159),(1314,229254349103124),(1315,154484940767252),(1316,120960709206217),(1317,3449173),(1318,1017921280006226052),(1319,1139528917520589001),(1320,1153061709319864508),(1321,122105418783589787358388268),(1322,4464580475937247068192),(1323,1134992872366907446),(1324,869296994543542434),(1325,990909029768831124),(1326,27808430045344575414018068),(1327,689132662241542196),(1328,1153060609002799292),(1329,9371635122109512581172),(1330,262470492037476332793191841836),(1331,846777897163399315),(1332,1589788262325714952),(1334,7933005284632488460420),(1335,77380661164109754017243289),(1336,120960709206164),(1337,1080973869852729385),(1338,1441256888481480736),(1339,5866771764703707332743),(1340,1139527817807241364),(1341,995412079304810661),(1342,112713432350856),(1343,3416373),(1344,9445872508949925167261),(1345,138004548583588),(1346,169880721203220),(1347,382843355278901268),(1348,950367285595668612),(1349,959379434061930643),(1350,136904298733749),(1351,29319845709414273399390228),(1352,3514709),(1353,140204713124024),(1354,9297843613625530097688),(1355,8892199939422498881672),(1356,3088725),(1357,9372067487466761732136),(1358,140754200043689),(1359,10921215660898096906281),(1360,8523224521153614774407),(1361,1585320401255530525),(1362,7674777890300112208007),(1363,1139527817807437981),(1364,16644882519),(1365,563000534983155732),(1366,563003283292266521),(1367,4612100396326377136153),(1368,4612100382582011887636),(1369,1711436584387575837),(1370,1117010918779379832),(1371,1144034165945630846),(1372,959379434061930644),(1373,563003283292323869),(1374,117112082866324),(1375,10330568524683177787400),(1376,176475643224084),(1377,12987016787981905797152),(1378,983009019136208714960300400665),(1379,10330505466592283009046),(1380,959382182504931349),(1381,869283249304879120),(1382,117112082432133),(1383,141304157659311),(1384,12987070831176964505632),(1385,124258841370820),(1386,1121498015665127448),(1387,208924121587772),(1388,9150553421901131186296),(1389,120960574963917),(1390,12885942336),(1391,117111478493331),(1392,1148557009039663292),(1393,1715924790516776992),(1394,37782916796576829731733536),(1395,11806488200064138477599),(1396,3121473),(1397,4612100385331395133472),(1398,10330361346455935025169),(1399,6789122481387425824901),(1400,631424382328659081766752018552),(1401,1121498020564074520),(1402,5152286701149998147341654684778638),(1403,7416419867933875028103),(1404,36558131129543863999906498686470004744),(1405,124259109773476),(1406,11806488217657465503775),(1407,1017933926403367090),(1408,1139542110049312935),(1409,208915598762076),(1410,1878054376632131613),(1411,711652310518341665),(1412,139102516822221),(1413,10201587736),(1414,114859759342597481028755488),(1415,17046896664),(1416,3449161),(1417,2892105),(1418,257520848017045989606123896840),(1419,31435650338658765257310216),(1420,1711436584052072507),(1421,194069977014292),(1422,1135039062660972740),(1423,968379481457164318),(1424,16711688361),(1425,1139514621721690274),(1426,3449129),(1427,13614165527149926449160),(1428,10330559509787811454981),(1429,208923115102268),(1430,18858582120),(1431,229256563753020),(1432,4612122918174146920480),(1433,990909030104375444),(1434,14021056844145768497237),(1435,1135025312054083614),(1436,1531348129126514773),(1437,139103389196484),(1438,139103389196452),(1439,1139534964633067667),(1440,95668787273862),(1441,7859209291242790887558),(1442,109413085282471),(1443,1878125300434313308),(1444,229254349103172),(1445,3023201),(1446,980480551227314684194674253890),(1447,3579082717203660242976),(1448,14362771508),(1449,462804790350056340991316879557594156417028),(1450,563009333223923732),(1451,9445602264932790042685),(1452,130857387614409),(1453,2398355985748044546068),(1454,1531274456545533977),(1455,12987016787981905764384),(1456,563003285909766176),(1457,9408924972110828986569),(1458,990910129817288852),(1459,140202161389598),(1460,118205956145182),(1461,1148555905367113890),(1462,4612172442925433061408),(1463,4612172442924828983328),(1464,7268863942938726662278),(1465,139104932757588),(1466,16107167856),(1467,279807093712985204193264795680),(1468,3514697),(1469,2695465),(1470,10330505466592283009044),(1471,14228119636),(1472,11806479192865621934111),(1473,10330424401798990340103),(1474,77378373727307818400473245),(1475,1531274456545304595),(1476,16980582593),(1477,139650056773684),(1478,17047126068),(1479,8338666980381257539604),(1480,4612100396326712680473),(1481,1787965337157812228),(1482,8338491321853378076692),(1483,563000535318700052),(1484,229256563695693),(1485,990910129816248341),(1486,3579082699059235029000),(1487,13023869734385554604100),(1488,1040449725718405270),(1489,13909313446075121041416),(1490,12080635956),(1491,208923115102300),(1492,208919893876828),(1493,10330361346455935041553),(1494,139652339056695),(1495,1148550411634393254),(1496,13422813256),(1497,1017933926738911410),(1498,8117535783463230546077),(1499,76170591758968490734878868),(1500,1261090910939324436),(1501,1711436584052170821),(1502,1441249191900200992),(1503,277331515939624790701357154348),(1504,1531305793096949828),(1505,1157562001888608368),(1506,1148557009375428796),(1507,1040433780048076967),(1508,65894390187793823386845316),(1509,99136086609449551411879961),(1510,66497856896837421320347788),(1511,140203907670182),(1512,1387155418031357977),(1513,14905446628855839596585),(1514,16913186940),(1515,31435650338658765123092488),(1516,2531609),(1517,29319845686869884097691656),(1518,29319587432472643843104788),(1519,9445872508952139899081),(1520,139104932602025),(1521,139104396042404),(1522,139103388934308),(1523,10330424396850718212115),(1524,186930197864468),(1525,864776896871931929),(1526,1751936540138848260),(1527,9335169515514481582200),(1528,76473265944715673285705885),(1529,3481897),(1530,257506036793998641153001570312),(1531,1585335794820947993),(1532,10367538587771379154952),(1533,176480005619772),(1534,4612100385331260817440),(1535,3394583733124747935764),(1536,154487558414356),(1537,7932928713543084351635),(1538,16711590057),(1539,5030428807029197617490431284813844),(1540,927837191354343567),(1541,9150670547930928717944),(1542,38388006873149807557795872),(1543,1153060609002537147),(1544,12101951378659562012680),(1545,711654512695975969),(1546,1080973868241920017),(1547,18740379517029239962648584),(1548,19647073881740212246355976),(1549,968383879503740958),(1550,17114800369),(1551,1643872141999194156),(1552,1148557009912430780),(1553,1585335794821406752),(1554,103366442524835),(1555,1130504673687797908),(1556,154487893917728),(1557,3579028655863706583048),(1558,1134960438653132854),(1559,1040449725516660871),(1560,1711436584387518493),(1561,17046683769),(1562,968391031363379333),(1563,1040455772025454726),(1564,1085478024403624071),(1565,1589821251701473300),(1566,113812943978632),(1567,114362699792517),(1568,255035295425001063863829135382),(1569,959382182505652371),(1570,1000352269719158943043914375200),(1571,1144052860663341242),(1572,66498484090639526938181777),(1573,9445881521099398168751),(1574,9445881522748665798861),(1575,2080889),(1576,1144046262788169902),(1577,15975389310328519335968),(1578,11437274089914821238809),(1579,1121527164602957950),(1580,1148554810150936802),(1581,1711436585125814325),(1582,1585329197751697481),(1583,1585320400047513617),(1584,563003283292291101),(1585,207264452050976),(1586,139104932602040),(1587,63778253305456582278062212),(1588,126457260597382),(1589,9482775003198496850098),(1590,279807698175895011507852148768),(1591,1753209),(1592,828750302635262087),(1593,132506319233197),(1594,136353804124215),(1595,626464158657640977000998150292),(1596,1121527164602957921),(1597,15839584420),(1598,140204444623032),(1599,55616491367525793297211525),(1600,15839584452),(1601,15503040581),(1602,15503507527),(1603,118211795796118),(1604,120960574890132),(1605,139104932995256),(1606,137454457340082),(1607,1148557007496159389),(1608,136905171460193),(1609,120960574963781),(1610,120960709206212),(1611,120960574963845),(1612,140204713058524),(1613,1139534415078768836),(1614,12986944727638283100185),(1615,7859141737249454194841),(1616,10330613566177009647636),(1617,544758000333963606812479692934),(1618,11806208971389683367967),(1619,12544222866020157857817),(1620,990909029500035205),(1621,98967322140813),(1622,1148544913740783817),(1623,846776247090618516),(1624,1148550411634532553),(1625,1387155418836803613),(1626,11806479192865823432736),(1627,887308094182588581),(1628,1148557007965921437),(1629,869298094323605652),(1630,9335178530960543547549),(1631,16644751480),(1632,8707881120222623891621),(1633,118211594543254),(1634,8117414155483744403489),(1635,117112082899092),(1636,1585320401322909727),(1637,1585320401322631193),(1638,11806353092076256960529),(1639,1013427027905642644),(1640,1062973769558425768),(1641,238047824478228),(1642,11806353092075787255839),(1643,9335174030110164943016),(1644,9187519004481194483847),(1645,127008022773895),(1646,1878069770600489028),(1647,16712081633),(1648,139104396001444),(1649,118211594215559),(1650,8744680027829260558468),(1651,1062973769558466741),(1652,10330505461644010897425),(1653,1387144422915022868),(1654,206716307120201),(1655,1139527817807241369),(1656,1139528917520195737),(1657,1085481323140251784),(1658,127007083274375),(1659,936861435925414024),(1660,11806488200064943775769),(1661,11806208974138932191257),(1662,120960574455955),(1663,720660063086247957),(1664,2031830),(1665,117111478452371),(1666,15503753380),(1667,117111948648646),(1668,1711436584052072493),(1669,7674750867053080682629),(1670,17047535737),(1671,111225344864159681416273961),(1672,111225344864159680946511889),(1673,1135039063399170237),(1674,1013429776953188487),(1675,1585320400047562769),(1676,1013429776952729733),(1677,1022438075987951764),(1678,9150292209824074612856),(1679,950360688592978068),(1680,118211795820692),(1681,1121527155944857654),(1682,77378373754336014173970577),(1683,77078356012306740623409176),(1684,61151627840759837748313717404443615249),(1685,1067469673342738564),(1686,140204444229813),(1687,1531292599292960788),(1688,12986944727637813362705),(1689,1148554810352263394),(1690,12987016787981436035104),(1691,1148557009979580604),(1692,1130524467044843668),(1693,8744747577974843482260),(1694,15839584325),(1695,237502900961340),(1696,136905372475561),(1697,136905372475576),(1698,16712081601),(1699,7416460411875863240837),(1700,864795044384989340),(1701,1040455773166313607),(1702,1067465272343003277),(1703,12987070831176964382751),(1704,990909029500002437),(1705,207261498900500),(1706,963883583378350217),(1707,130857387704455),(1708,828750302635253896),(1709,93695551328666361425813529),(1710,1062973768954380456),(1711,7933059319581075726472),(1712,7342691439533838475398),(1713,1139534415213011140),(1714,1139534415213011077),(1715,15089914069593136472110),(1716,4612122914324849532953),(1717,20771337592410081520240230993746149422),(1718,11806353092076257017881),(1719,89464347903039054343864345),(1720,6936682918229545033761),(1721,18777597050402363529304283675741339692),(1722,96716463884617087231197205),(1723,1010265462141191375150966652960),(1724,15089828501747556081668),(1725,11806425149670295044141),(1726,11806479219254303899693),(1727,96718677692073663508422681),(1728,12986944723789992796192),(1729,7859141721854412128389),(1730,111225344837124888237309997),(1731,1585388571379499040),(1732,1950105372258115613),(1733,119989023840511190087385094),(1734,111230030337156604477898832),(1735,8117436656437839708212),(1736,57430876234641815261855886),(1737,1085491218744918212),(1738,11363487112520941248532),(1739,140203907670214),(1740,7121289988698641997972),(1741,11363433064927097757716),(1742,9335119953376042066052),(1743,111225344855152482161532969),(1744,1148550411634622662),(1745,981897982155735094),(1746,9371959419221405409406),(1747,1035947774888738918),(1748,633902376256387107658707255456),(1749,633902376256405123706484179104),(1750,132506319167657),(1751,1335350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c535c0f51061 0x36ce050803e9b63 0x1d5a350c3650d41 0x20126dac35906c2) (w 0x201a6dbc1e703da 0x36e66db884d03ea 0x34126ddc08f02d5 0x2d40604dbd8452)) (q (w 0x20ae4158832816b 0x1ac432982b51645 0x1ac62f884bd17be 0x4400d80170039) (w 0x2f7e2388440803b 0x209408181150f6d 0x368e00b8da29b7f 0x9c26e0c52f10d5))) (q (q (w 0x370e114897d14b2 0x99e120807d04cd 0x371607280f30e05 0x371e43380ef108d) (w 0x16b46e4c88f007d 0x37365a586389b97 0x373e43580ef1095 0x28826e8c6711359)) (q (w 0x8945f24a218d96 0x375630a85b89ba7 0xf0e1408b6b0785 0x1f82698c1e51a61) (w 0xe443ce4dd78ae2 0x37662fc82808f3b 0x17fa6edc5011a01 0x37762d485a708ee)))) (q (q (q (w 0xca26efcd2b0b4d 0x1f7a6f0c10b071a 0x28d43824de38f0a 0x169c01d8d2a8e0b) (w 0x19d44894d2b8b52 0x14b45ff4de58ce2 0x269e2f189a69bcf 0x15062a085510035)) (q (w 0x18ca2a8cde3079d 0xf3a242c63b090a 0x2fe40a94de9859a 0x37ae36a867a97f3) (w 0x16b26f6c40f1639 0x15726f7c5ed07fe 0x2f1c6ea4df18a1e 0x19543458df38502))) (q (q (w 0x37de33a891a9beb 0x10a26fcc06302a1 0x37ee22184470912 0x37f611584050b59) (w 0x372611584051b92 0x1e7a6ffc65b1639 0x53a09ec141027a 0xabc1264e0197b2)) (q (w 0x381610c8bd09c07 0x24e4703c66b1259 0x382e33589969c13 0x3722706c60914c9) (w 0x307c2f34dc9811a 0x320e6418630983f 0x383e0f084af0b2d 0x1d4a708cb930a6d))))) (q (q (q (q (w 0x1d4e0ef806d05b6 0x2ffa709c66f1235 0x1d446d54bff8262 0x7dc3a883e49b57) (w 0x36ae0fb8daa87cb 0x36ac1df82df07c5 0xb6c1e74dab83ee 0xb841404e1583ca)) (q (w 0x290470a42eb85d6 0x16fa70bc4af03ca 0xe8452945bf884a 0x294e5428cb28743) (w 0x1652542c0f710d5 0x27825a5c6311696 0x125c36448939126 0x1f6c3894e198d0e))) (q (q (w 0x2eae0f08baa9c37 0x1d1a576c1e115d9 0x139a70ec411046a 0xa5c4f04e1f9a7a) (w 0x7dc5028a5107be 0x17cc4f04a058716 0x388e14c82329c43 0x16a2712c52f10cd)) (q (w 0x192a6cec5a51b3a 0x67c30888971c42 0x101411885a89c43 0x38a602b85ba9c4f) (w 0xffc4fc84b50ca5 0x169c2d2868905e2 0xbc660782f093f3 0x27e2469ca7311a5)))) (q (q (q (w 0x17ac4068c0f0caa 0xde430e85b493f3 0x18742dc4c0f9126 0x10141158d049c57) (w 0x38be2fb8a509c5b 0x6c00880170ef1 0x38c65ec83128ef3 0x38ce325861506f1)) (q (w 0x38ae1408bc71c55 0x2ada59dc3ff1675 0x218271ac6110c26 0x210c4144e3783ae) (w 0x203432a85a50b4e 0x682414c5eb0dba 0x188c4ee42a18542 0x38363058e0c8c47))) (q (q (w 0x21026ecc68b1bb1 0x1b2c3d84e398ce2 0x15643574e3b8cf6 0x16043bc4e3d8bee) (w 0x180c69147798af2 0x19b471d4d238c02 0x38fe03081529c77 0x39060f180711855)) (q (w 0x1ada39fc1e30e7d 0x37661c986b31bb2 0xe52311ce190c45 0x17846cf4395869a) (w 0x39162078d9c9c87 0xb346da4e478016 0x2dee5bd88a49c93 0x12026b9c6051ae5)))))) (q (q (q (q (q (w 0xffc2ac84bf014e 0x29041e84e4b8bee 0x393e10d830a9c9b 0x138228cc5190301) (w 0xf2a06ec0dd0a36 0x16fa270c3ab1582 0x2de05c80b70582 0xe3a05cc47f1a99)) (q (w 0xfa4379438f865e 0x146e1978dc287d3 0x36a21e1c38d0785 0xcec6d545bf865e) (w 0x353636d8e208de7 0x269a502c6d11409 0x175c6b949a78baa 0x2de15c80b69ae7))) (q (q (w 0x31da15cc39114cd 0xe4408c83290aae 0x2afe0388abe98ef 0x36a62e885cb1351) (w 0x20c26d5c2cd1ad9 0x15a46eb4dc38682 0x388671d8df69baf 0x111271dc6550d69)) (q (w 0x2fa42d24e5180fe 0x394e0eb814e97d3 0x2092307c7d50c1d 0x38523eac1dd03c6) (w 0x38560f284af0df2 0x22ac4fb86b11be1 0x58a358c6cd0d0e 0x186c62c48ab8106)))) (q (q (q (w 0x19cc4204e558b3e 0x396607b88549caf 0x3524311834d0789 0x396e70989c8878b) (w 0x1d6272ec6731355 0x234a72fc2d3059a 0x103a469ca7311be 0x192221bc43708da)) (q (w 0x20342638b230c32 0x17ac34386cd0d62 0x23342e789188d63 0x237e3338e20901b) (w 0x33062cf8cc118f5 0x5c00d801107e5 0x494700830e9c43 0x1aa401c8c88824b))) (q (q (w 0x2bec33d85a51b3a 0x10446084e018802 0x37366e685949823 0x398608284d914f1) (w 0x1654731c9d7029d 0x303c50b4e658256 0x1c42548c2a942f 0x1c2401c84fe9ccf)) (q (w 0x1c45344e69881a 0x2cb6596815494d3 0x2422735c0710ba6 0xd645e94e6d8e06) (w 0xf3472483ce9cdf 0x28408b81aa9c93 0x14fc2a7878c9ce3 0x153e2cf8afa8a7f))))) (q (q (q (q (w 0x1f8213ac275076d 0xa021dbc5430aa6 0x1cbc38b42b18562 0x150c2a9801c9ce7) (w 0x8ac384401d8aae 0xd9c3ab4e758b3e 0x4144b0435b86b6 0x2586082895886cf)) (q (w 0xd84189828307a1 0x39de4eb8b5e8507 0x13861b082d309c1 0x117c00b801b07d9) (w 0x1fd273cc40d080e 0x39e427f4e7b83c6 0x33b42548c629cfb 0x4be0978e3e98c7))) (q (q (w 0x1d726bacd7504b1 0x1d346ba475d8ba2 0x30a40a94d758f0a 0x2fb438e80fa9853) (w 0x2a8c5a640fb800a 0x393238ec4630b2a 0x1ee25a6c4a905ae 0x30a5f6c1010222)) (q (w 0x123400b4e4d8166 0x1d643064e7f88da 0x3a0633789108c1b 0xcfc49c4e839346) (w 0x241c55e4e859096 0x13da483c5eb0802 0x3862743c54309ae 0x10446cb4e899126)))) (q (q (q (w 0x207c036896e9d17 0xe244f085da9d1b 0x17cc149864e8bb7 0xfc408e84fc8be7) (w 0x117c00d8011002e 0x552747c5f71cf2 0xd8c0768e319c62 0x85c69988b49d23)) (q (w 0x346068811c916b 0x339a523ca47157d 0x322c5308cd70caa 0xfc2645c5eb13ee) (w 0x17144b34ce788be 0xde2699cda912da 0x12742264da985ce 0x7644204e938946))) (q (q (w 0x19cc4d74e9590c6 0x309661288909d2f 0x3a6616b85cf0fc9 0xf441e682d30741) (w 0x1d0e3a1853a85a7 0x35e274dc07702c1 0x19c0754d7980ce 0x3a76033871681d7)) (q (w 0xfd42f082190b59 0x25d431d82591d3f 0x2ada4bac2d900de 0x20c2750c4bf096e) (w 0xe9c6f44ea38cd2 0x36321adc2d306b6 0x19e26c6c5d50bae 0x36d416945638ac6))))))) (q (q (q (q (q (q (w 0x323c4264ea58ee2 0x3aa633588409d4f 0x1e7a755c4010881 0x17344854ead8166) (w 0x17044324eaf9232 0x4445444eb190c6 0x3ad608684f89d67 0x3ade22380530879)) (q (w 0x2022531ca631095 0x46c3db480986c6 0x12d425e80108f6f 0x3aee13284469d73) (w 0x26da75ec1c302a5 0x1aac66849b785b2 0x168e2d1832699a3 0x24d275fc2b504d5))) (q (q (w 0x2012760c6dd0dc6 0x156a402c1dd03ca 0x12a46c64ec38a26 0xd945b64d8d9362) (w 0x3b162968b5496db 0x13545664ec781ea 0x360e0458d82959b 0x14b42e184a91415)) (q (w 0x1b2c36989b91362 0x24ba4d8c5d70baa 0x2892497c8f918b6 0x39e427b4a0b8c26) (w 0x7341d88b6c944b 0x3b2661f83ec96db 0x2002765c0f5029d 0x9dc22784bd0c4e)))) (q (q (q (w 0x3b3633789a29003 0x22fa767c6d51715 0xb5c5fe4ed18752 0x303448186d311fa) (w 0x2b541b581dd0a6a 0xcfc47483411196 0x23d2606c3390296 0x240456a8c0d1d9e)) (q (w 0x214e19c814b10a6 0x121a11bc2370471 0x12c12b862b0c5a 0x269c5c98041008a) (w 0x18ac156404b8a3a 0x4dc020804504ae 0x8dc19686750096 0x1a7429481870e9e))) (q (q (w 0x27a43c0800518b6 0x1dfc59289eb0ef6 0x39c185821d0436 0xf2c3be8a7f061a) (w 0x178462d404585ae 0x114431859f0b4e 0x29fc1858ad70432 0xf2c339877d13d6)) (q (w 0x272a022c7d305ae 0x268436a804b8cde 0x214c0a58045026f 0x149c29480fa808b) (w 0x3ee0028b930c8e 0x2c40d7874f0ead 0x218436a886a8163 0x2c40c381b6835f))))) (q (q (q (q (w 0x316c34e85e301f6 0x1409a81330e02 0xc344f5877b0e76 0x29fc185821d0436) (w 0x71c16b83cb0efa 0x8dc0b6834a8163 0x6bc05880e7065a 0x2b5c10d821d0cde)) (q (w 0x11409b830b061a 0x1df44f48a7f13d6 0x1416b83cb0ef6 0x11642987d30296) (w 0x1b54373866f1389 0x26743698ecc8163 0x1bd2022c0450162 0xd0402288d90daa))) (q (q (w 0x21fc2bf8398808b 0x2c602283a91bd6 0x2652073c5691cf1 0x3ee44586750ade) (w 0x13da09bc3ab0752 0x39a0b6c4ff1d66 0x5b60b680e78ae2 0xeac05881371345)) (q (w 0x36243fd4045808a 0x2c642a85390d3a 0x152409bc5711b45 0x2c4486816d0a7a) (w 0x1e92058c91d0fa6 0x167c088810119b2 0x2434489851f14e2 0x1fbc3358aeb121e)))) (q (q (q (w 0x21cc0e388370cda 0x247c48c82d70162 0x247448886d50dce 0xd0402288cd10aa) (w 0x11642987d30672 0x1652058c4670bcd 0x15f4213416d83ca 0x2d142db41878a12)) (q (w 0x378c31b41af8b72 0xab6334890c8473 0x113409081270e05 0xe6633289888697) (w 0x24e444589cd123d 0x149e3dd8154890f 0x552294c66b1391 0x15a603880f51802))) (q (q (w 0x26cc1f68bc91b25 0x178e00b801b0022 0x358a315c2ad1301 0x5c00d845f07da) (w 0x130e2618d190f1a 0x246a37ac66f0f49 0x198c709473b9cba 0x1d3c62789c88e9f)) (q (w 0x1e94337879e8ef7 0x55401384e88f1b 0x28d43e3872f01e6 0x107c2db47bb8f7a) (w 0xdc4506461b8c36 0x54c011814e8fdf 0x2c3458c851c8047 0x2366332892c90a7)))))) (q (q (q (q (q (w 0x1adc35a86870de1 0x16a4018826a934f 0xe241de49cd8456 0x365c02d8bce8713) (w 0xdbe1b78e4e93d3 0x243a506c11914e1 0x12b44ba4ad791be 0x1d643e785e892eb)) (q (w 0x30361b186ba968b 0x1aea66cc7510355 0xd941e54d1986ca 0x378e33589789b13) (w 0x1762727cd730c61 0xd9418645d98062 0x84c10b85ba9d67 0x1f12456c8ad0832))) (q (q (w 0x3b22766c57b0aea 0x10640ab843d19c6 0x3c00a86f49d93 0x377237ac8c90032) (w 0x85c10882790d2a 0x9e451588c484f3 0x643d28673116a 0x230437a8015001e)) (q (w 0x1bd633487a484f3 0x5600a800f0032 0x318a45ac1d50fe9 0x1a1c69b48c583aa) (w 0x362e0748d8a9a6f 0x2bea13cc01504f1 0x30c210bc2170422 0xe146124ddd945a)))) (q (q (q (w 0x19944ac4c259122 0x3b4e51e85949d9f 0x2d922a8c5510e25 0x536070814d11c6) (w 0x2922471cc3b0b19 0xcc46124c3b8a3e 0x2cac2d548919122 0x309633287b29657)) (q (w 0x1d1c2dc8deb06a1 0x8541988c9e9dab 0x77c1e842158422 0x15345064c9f85b6) (w 0x3b5e37a8958941b 0x3b6616983690741 0x2c7276bca2b1dad 0xfb4314845107e6))) (q (q (w 0x276a76bced704f2 0x3b5c3c64edb81ea 0x39407987008f1b 0x16dc15d86249daf) (w 0x73c7654edd8b76 0x3b86296858c9dbf 0x2c72771c5d11381 0x1102569c43d15a6)) (q (w 0xa742388233005e 0x2eaa220cb1d0b4a 0x44427d4bab8252 0x26cc008878c9dcb) (w 0x12ec68a801b1367 0x345603d8e4c8977 0x10042238a9f0b59 0x27ac592869f0bc2))))) (q (q (q (q (w 0x171449e877d0efe 0x239437389c505ae 0x75c20a89af0cf6 0x21ac6d28ab706d6) (w 0x147c2a6853d0a92 0x2ba449e4a9f9096 0x7942c34ee78d3e 0x3ba62c189028b0f)) (q (w 0x240a03cc0791541 0x1a044e44aa18452 0x14c42cb4eeb8636 0x30a2777c4a31ddb) (w 0x107c5054ef180e2 0x1bbc73c89af1de7 0x305c35285110476 0x1684038867b0cc2))) (q (q (w 0x135469084fb12e6 0x20dc33a899514e2 0x3ba442589850252 0xc7418a858b11ca) (w 0x240c48f83331272 0x14442be8e788d4b 0x135427d85a10cc2 0x247c33a899514e2)) (q (w 0x1a944458315063a 0x2a8434089851206 0xccc34045a19392 0x212c2d081e31272) (w 0x16864e489031dd2 0x6940bb85711cf1 0x222c2a6811909fe 0x7040eb81cd10d6)))) (q (q (q (w 0x5dc546893882ef 0x15c626a8bac82ef 0x10042cd8a9f0879 0xb2c33d89cb1912) (w 0x2a3449c8681063a 0x153407384fe8b37 0x20dc1b5888b10d6 0x2fcc3c083cf127a)) (q (w 0x271416b85d104b2 0xb2c33d89cb0dce 0x25cc0388681063a 0x5dc54689390b36) (w 0x239477585a11346 0x240c774884b1542 0x39e4c289c90432 0xb5c2e883651165))) (q (q (w 0x1b7c49c89c51396 0x86433d86eb0dce 0x3a420bbc8e500e2 0x2a24467425983ae) (w 0x166e64480390802 0x14f46d28a9f1a0d 0x25cc2cd854b1396 0x5de183884b02ee)) (q (w 0x19ea2d0ce97123d 0x5de0bb89390dd6 0x1a9607683711561 0x105c5f9820f0885) (w 0x1714187879f0ec6 0x38401c81050476 0x196c2cf8abd135e 0x86448f8401163a)))))))) (q (q (q (q (q (q (q (w 0x271455b869511ca 0x15142aa867b0dd2 0x212c10c86a510d6 0x287c33d420f8a3e) (w 0x1c2a107c939041e 0x83e183820f078e 0x15542848491156d 0x54c435811f0a8a)) (q (w 0x1a9626a81e304b2 0x155c4e58365165d 0x96628f825910d6 0x1a940a981311329) (w 0x9660f182590e4e 0x8dc1fa8b7b04a9 0x38407180f109f6 0x2cbc146830f06be))) (q (q (w 0xfac2e8807114fe 0x2f6a352c4d50952 0x155c43580ed03b2 0x25744de86a51396) (w 0x271425480710a3e 0x24e433a89951a8a 0x25cc038891f04b2 0x212c4728219041e)) (q (w 0x83e4e481771346 0xfd44528cd30f31 0x135453884f701c2 0x9662e880710432) (w 0x2fe414c829b1989 0x13fc43583f5196e 0x4c452380e101da 0xc1c10c8259132a)))) (q (q (q (w 0x17442548071041e 0x23944e481771346 0x2a220bbc91f1096 0x1ba41a142598802) (w 0x271434083070cf6 0x83c2cd897302ee 0x3020bbc9c9060e 0x2d7a107c0cb091e)) (q (w 0x2f640a9448f93da 0x16922cdc1310616 0x96455e46a58bda 0x22ce53f830a84b3) (w 0x3ab250fc1e70355 0x7b40b180c10202 0x39e42bb8d54948f 0x167c23e8497186e))) (q (q (w 0x2aec5e14a9f8802 0x1894086862910d6 0x1df2550c49702c6 0x21ac1b185871166) (w 0x291c4118aa103ce 0x324449c88e5153e 0x1ea61b287a89167 0x2f0c16b85d10aa1)) (q (w 0x291e0ea88370f52 0x291c445813d1165 0x3204300840112e6 0x19ec33989af1922) (w 0x9dc148829d0536 0x239418382190466 0x4f648f82a51272 0x1be625586f90b0d))))) (q (q (q (q (w 0x44401e857109f5 0x268a09ec91f027a 0x36222b8c13d0596 0x1df466f89c505ae) (w 0xc2c4458a7f106e 0x272c4ca83650ade 0x268c48f85710cea 0x5dc1528939027a)) (q (w 0x4f64e4821911ca 0x247a0bbc8370f51 0x25ac09e45718ce6 0x5243cf47a99392) (w 0xe427d4147828e 0x2eb201ec4d5007a 0x15f455b48b3828e 0x13545388cc70a1e))) (q (q (w 0x111c64088b6948f 0x1554237847b023a 0x15dc55b8e7909ee 0x1a0452382650afa) (w 0x22cc33a899509aa 0x8ac48f87a9060e 0x27244c280e7027a 0x53c450842c9167)) (q (w 0x1f1c3df872f1622 0x25cc2e184a90b2a 0xfd453880e11492 0x26ba450c4d509ee) (w 0x1e7c67188a119b6 0x265426a803d1cc2 0x1b7c5e189a30f62 0x212c0e685570d2a)))) (q (q (q (w 0x28c454e48a18cf6 0x272434a88a11272 0x228644587a9027a 0x2c8449c81cd02ed) (w 0x272410c88a11396 0x222c3d4884b027a 0x228619e89e282ef 0x1df444581c3090d)) (q (w 0xf1c1b1831314fe 0x24e2243c0ed0432 0x21ac42584871642 0x4f43d488b302ee) (w 0x30cc4c289c901ce 0x143c2488e7881cf 0x16da09ec4d50a12 0x1240a94177892e))) (q (q (w 0x38a461b448780c6 0x15542a280108f53 0x1e3e076878e9167 0x35ba523c4d91885) (w 0xd3c0d54a9f8ba6 0x15dc73c434f8346 0xcbc17b82689543 0x100e2018ee49577)) (q (w 0x13e25bdc10d10d5 0x33bc4e54bd98a8a 0x30ce1b2836310d6 0xfa2621c3851a25) (w 0x2e1c030807108d2 0x3ac0aa819109d2 0x3bc39687371522 0xfa62cf8c5681d7)))))) (q (q (q (q (q (w 0x11a601c80d507dd 0x24c25c3c6731359 0x12743b88a6517a6 0x2c342cb87230946) (w 0x27ac3c187c71632 0x14b4393872d0e5e 0x1a6468485e69263 0x1f2c29684a30952)) (q (w 0x14dc1e747cb93d6 0x1f1c3c28b0d18af 0x2c645e987cb0b2e 0x3a4a3e5c52d13d6) (w 0x1f2c3de85970e46 0x2b1c09387010e06 0x24c4562894d1652 0x14223e5c52d03c6))) (q (q (w 0x11642b04931827e 0x122c2674459889e 0x2f242098010899f 0x32262038cce9793) (w 0x23de47b867311cd 0x22f2480ca2b1201 0x24045c64cb780e2 0x333e005811c9203)) (q (w 0x212573c1cd15cd 0x11dc2ec408585ea 0x176611585a70b52 0xd4a1ecc3d904e1) (w 0x22641f24cd381ba 0x250c47f43e583ee 0x250e5348b5e9133 0x2e2a534cc1d11f9)))) (q (q (q (w 0x15f455048999132 0x336e2f08d5c9543 0xb462e882d10c75 0x177a44cc89911cd) (w 0x12f441045df81ba 0x33be33488e69043 0xbc2684cac50c8d 0x1982178c2e706f2)) (q (w 0x19821bcc0d50a2e 0x13ec288813d01b2 0x167c26a837909f2 0x4f62f68c8081b3) (w 0x398c2cb43799cf2 0x1a40318b928a2f 0x36962b185969aab 0x38a66cb89e90849))) (q (q (w 0x398e55e84011bfd 0x23fa748c41911ed 0x1b8c17848ff99de 0x10045e4843c85e3) (w 0x1b447444cef949e 0x167c15d85ba9d13 0x188631086250832 0x319a749c07f087d)) (q (w 0x113c2c24c678116 0x349617d8d248b0b 0x2cca756c0771c99 0x3aaa772c4d9020a) (w 0x28ba755c081082e 0x14c2844a2f8222 0x104458b4ee989aa 0x4445664b178a12))))) (q (q (q (q (w 0x3bd6377867a9dd7 0x333a77bc5630b21 0x1dcc1fd4ccf8026 0x33a60f08ce887f7) (w 0xb9417787511799 0x2f3600689fa85cb 0x135428f8adb1d99 0x35aa56dcba51206)) (q (w 0x2e046b683d1075a 0x1b346264ba583c6 0x35ae24e8594989b 0x374a582cb050f79) (w 0x11e42074ecd8b3e 0x10e46824ef9806e 0x167c13082650b76 0x28560a18a148873))) (q (q (w 0xac61a682930561 0x36421a6c4bf1a29 0xbbe0f482ef0772 0x38421dcc5d30cf1) (w 0xb3c68ac121024e 0x1e1439783d102a6 0x7341dc87f50fda 0x49c5c94d918ba6)) (q (w 0xe8c37f4e118242 0x137c57f4efb875a 0x16a438483ec89bf 0x1e863c687a095ff) (w 0xee257fcaff0462 0x2e8e03885d31746 0x16aa416c4db1059 0x1e8277ec2310816)))) (q (q (q (w 0x2cba081c103022a 0x39e42d241158a5a 0x2384771896e9dff 0x10cc43348d391a6) (w 0x2642771c981138e 0x15146674f0191be 0x3c0e26b84fb09ee 0x39e477f8ce51a09)) (q (w 0x11e46404ce58b3e 0x2f7c6404f0588fe 0x167c23e841d07fe 0x1ede08387b69e0f) (w 0x3c261f783ed0885 0xff4785c4bd088d 0x320453d8be29e1b 0x90c1c64a7b8bd6))) (q (q (w 0x34ac657839b0b72 0x32be19a859f0452 0x1e320a0c1411d35 0xca411883230602) (w 0x5600a89e09d37 0x16442ca852311d9 0x15243f048ed88c6 0x152c29f4f0f8a7a)) (q (w 0x84610884688a7f 0x24c2234c1130f6d 0x1b8c4fc47b789ba 0x12e625c84c29263) (w 0x5da261c5d51689 0x175c3064177883e 0x27e62cf8ed48c1b 0x3b2222fc45f0bc5))))))) (q (q (q (q (q (q (w 0x7ec17242138426 0x178e0e78e6485cb 0xa52092c0e30249 0x3bc3b542959986) (w 0x1be60f286f88ed7 0x214a0cdc3c50335 0x1c46c843c59606 0x30c15980ba90a7)) (q (w 0x171c48942b38196 0x17044d645c79216 0xd942728b2e8b83 0xd3c14c81aa9607) (w 0x34ec1a742999956 0x17044e14b45911e 0x25f45e38aba8b83 0x2aee2cf8c730452))) (q (q (w 0x4f2497c5d5125d 0xfbc6cb4d3b87fe 0x2adc00d80170022 0x16e415781ae9b23) (w 0x8a46ef42af8c9a 0x9c26efc59f1b7a 0x32bc2d380310c82 0x167c6de82291bbe)) (q (w 0x2342320c3351576 0x314421e4abb8dd2 0x32be63c84150c3e 0x5540a9812d1b89) (w 0x36062518d809bbf 0x18c3818dc517cd 0x12025f3cddf00d2 0x16a2054c0a90bea)))) (q (q (q (w 0x5143dc4e65880a 0x167c51d47b9827e 0x2c742108a0a9d93 0x11ec26b83f1002e) (w 0x167c27f84fb148e 0xd36053834c8843 0x259a505c0a5034d 0x41467e4ed58cd6)) (q (w 0x8a421b82ae99fb 0x31ec2cf85b70462 0x130c31842af9902 0x18c66aa851c886f) (w 0x8ac2068d1b0b51 0x3c4e334891c9e23 0x12a6ddc2031b75 0x29da025c91d1bd6))) (q (q (w 0x33fc2754f1588fa 0x3c5e33589ac99ff 0x15346544f199396 0x135c29e88ce9e37) (w 0x25f452c82689e3b 0x5278fc32f0452 0x1b6c3ff88590bde 0x16457a47ff85ee)) (q (w 0x124c05b82bf084a 0x2c6f6405986a2 0x167c76e8c37089e 0xafe10c8a86816f) (w 0x10961ff8bdf0b49 0x44c517802f1a3d 0x28be33289ac90b3 0x271a0a0c1ed0281))))) (q (q (q (q (w 0x2bda543cf130b06 0x155c5da4af5828a 0x2e760388b9c95ef 0x2f7e0a78d7902a9) (w 0x34826bcc9091dd9 0x28f42c64ded81c2 0x78c5684eed8fd6 0x315e5628c5695a3)) (q (w 0x23c62968adb11e1 0x341256dc40909fd 0x8d410c87471822 0x2c4459282571ade) (w 0x1b545c6425780e2 0x395447b4b258cf6 0x19ec37785750f8a 0x2c9448086950c52))) (q (q (w 0x16b23e2c6771132 0x29f421e826508e2 0x1a043e28e9107fe 0x23f460e8b8a8f8b) (w 0x3b646f447c58f8a 0x18c6aa8701078a 0x27ac650815301ca 0x1f1c3de87850e5e)) (q (w 0x23c448043c596be 0x239a478cb2511ea 0x3343ad47c58f8a 0x328401184870556) (w 0x2e043e681b51afa 0x21c41d4812918aa 0x240c60e857f11fa 0x1dbc397873d0cde)))) (q (q (q (w 0x78c2c887c70f0a 0x23e43408341105e 0x2264474890111d6 0x1f1447788f10cee) (w 0x8e4738b2511ea 0x1e141e782d714d1 0x232c4788cc90f8e 0x2c9447a81d50046)) (q (w 0x19dc44c88e90752 0x239c5c5857f10e2 0x3360a5870a8047 0x196c544802f15f5) (w 0x8e0118b50836b 0x1c2e2cb8c530f8d 0x30da3adc3ab12a5 0x36c33047298e52))) (q (q (w 0x95c3ec40dd81ba 0x32443008d0f0f8b 0x1f362e882d70952 0x147416683a71ad9) (w 0x231c3dd83c50416 0x27ac58c87c70f0a 0xf160f18b5f0f7a 0x3272179c0a505e5)) (q (w 0x2c72417c4a90a6a 0x3bfa438c5a508f6 0x49c6e245fb8bf6 0x191c6aa815502a6) (w 0x36046b5894d089a 0x42445548998e46 0x22660e788989157 0x1bca168c5e505a1)))))) (q (q (q (q (q (w 0x8d476445e58db6 0x936028824c9197 0x167c3488dad1be5 0x239e0968df88d23) (w 0x152011c02311fd 0xcc43b44055892a 0x167c0d744958046 0x9fc01148e98c22)) (q (w 0x23ae44b898884ff 0xc32477c97d0045 0xf2607b83630792 0x2eea1c2c3850045) (w 0x10044b848f188ca 0x15942b5801691eb 0x23e62cf8c7291ef 0x2d247ec52f1305))) (q (q (w 0x257a05ac75105ca 0x51461742e58af6 0x2406296887c91ff 0x2712481c6731351) (w 0x257e33d86d716ea 0x281a4bec66b1351 0x35144af4a07822e 0x29a607a8c0092bf)) (q (w 0x2cb23c7cddd0f1d 0xd7c1864b2580d6 0x257c33489c096a3 0x119e233878692bf) (w 0x55c20c8e930f41 0x296e2a48a5a8f0f 0x3246018af50f41 0x2bd663887a08193)))) (q (q (q (w 0x1c1a5c5c4170879 0x2dac1aa470796e2 0x2eda5b5c281002a 0x64c1aa4b8d8aea) (w 0x2eee51a8d2e8327 0x1fac51e8c3b0b21 0x28d407a8d2e9823 0x257c48c4c3b8fc6)) (q (w 0xe66333839892bf 0x354a629c4151b25 0x2a1c4244c7181ea 0x14b429a885c9923) (w 0x3276333898690bb 0x1892664c6d713c9 0x238a6a9c6e90dae 0x335c255891d0a5a))) (q (q (w 0x1b043128cdf1222 0x5740af80cb101e 0x11d42368d530686 0x16941fa840f089e) (w 0x9dc148829d035e 0x34ac01c8cab0466 0x167c07080071216 0x32a0afc90d0cf6)) (q (w 0x327c40781f30b32 0x21cc13087fb0f0a 0x1bbc5b689f918b6 0x9dc6e1867b123e) (w 0x17846d6888f1232 0xd9411285a7052e 0x8c2cf8dd3123a 0x1a0419e8905066e))))) (q (q (q (q (w 0x13e428f8ae483e7 0x323448583170952 0x35a44868afb09ae 0x1af44888da303c6) (w 0x7cc6f58e5518b2 0x24642f0847706ca 0x36b468285a7123a 0x167c13d82251ba6)) (q (w 0xcdc0118dc30cf6 0x7ce340833d120a 0x34142d384070bfd 0x1b0462c45998b3e) (w 0x2db633d859f11c7 0x13e418b8acf1919 0xd4413e853d09ae 0x96c3a3859f0b72))) (q (q (w 0x1a0419e867b0dde 0x28b4189431796da 0x32242f080e118b6 0xd9418b8da31dfe) (w 0x8c33d891d0dde 0x2db419e8905066e 0x16e43a384930432 0xc5e2cf868104b6)) (q (w 0x368c77f847b1d1d 0x352c3c680d91cc2 0x124c18b88df121e 0x167c12d87470b72) (w 0x246434083370682 0x35433043179cea 0x352c26a8a710f1a 0x1a8c35488df121e)))) (q (q (q (w 0x39d418b85a70b32 0x24640f9867b0b3e 0x106461e862081ab 0xc5e340840f0872) (w 0x36c41684971b45 0x12a445488550352 0xec71680371216 0x1aa44888c79062e)) (q (w 0x17fc36f8ad70d56 0x34142d383f508ee 0x7cc6e1867b0b3e 0x3544868b6d1232) (w 0x1d9206dc681066e 0x12a4011830f1da6 0x244451d81e31216 0x370c33d86df15ae))) (q (q (w 0x36c448c833d120a 0xcdc06a890d0682 0x1a0406d825b0432 0x15bc487430f8b3e) (w 0x1df467c88730cda 0x1bbc1b2831314fe 0x36c10c830f123a 0x247c06a890d1b62)) (q (w 0x370c1a0867b16da 0xcf448283370046 0x108c50d40d58d02 0x1d1c33083030f4a) (w 0x39d412d869109ae 0x184c48685a71dfe 0x244463c8d690c7a 0x1b9c6f9891f123a))))))))) (q (q (q (q (q (q (q (q (w 0x7cc06a86d30dba 0xcf46e18023120a 0x19ec44a859f066e 0x8cc2cc40d58d02) (w 0x52c664834281b7 0x7ce06a867b0d02 0x3b9c23d81c1069d 0x35742f0888f0bfe)) (q (w 0xa8212dc02306ca 0xa7e4ef85a7053e 0x96c14f81c1122d 0x10cc555885501c2) (w 0xd9448680dd0a5a 0x246416b891d0046 0x368a06ec8cd120a 0x4c394425b8bf6))) (q (q (w 0x2c746358401060a 0x9ec12d845309ae 0x11ec734425b8b3e 0x96c6ae80db0bfe) (w 0x1bbc72a86bd01ba 0x167c63c80d50cf6 0x24440f98831067e 0x279206dc681121e)) (q (w 0x19ec06d80dd8da6 0xa642d340db921e 0x7e42a6810d168a 0x2d0472880b683e7) (w 0x6bc4fc835118a2 0x19ec36a86e70b3e 0x16242ef81a684b7 0x17fc227845308f6)))) (q (q (q (w 0x9dc1cb8d5d111e 0x1140fc81f304b6 0x1bac36a8343120a 0x167c06d858b0dce) (w 0x36e06a86810cf6 0x243c33d86d513c9 0x24f4075878284b7 0xa6652b885501d7)) (q (w 0x6a414081790f19 0x223c116847b1e0e 0xfd46408d05163a 0x14b469784e701c2) (w 0x5e61c6859f1c4e 0x4bc6bb8dc517bd 0x1ebc51a872f0f7a 0x1874485829902f2))) (q (q (w 0x31e40f1852d0f9a 0x243412d89110dde 0x245444a80050b3e 0x247406a88cd0cf6) (w 0x24141838ad5121e 0x246434080db0666 0xc742108c8082f3 0x167c2a784011c4e)) (q (w 0x135c09b422d8d02 0x4642a68c8909f2 0x2b9c1d7887310aa 0x95c36a877f123e) (w 0x2b5433d87cd1222 0xccc48282d7060e 0x35446685d10d02 0x24640bc822d1216))))) (q (q (q (q (w 0x37406d891d112a 0x30ba06dc67b121e 0x339206ec4230f52 0x3646d18e79148e) (w 0x135406e81770f4a 0x1c2206ec59f01aa 0xf62cf80dd007a 0x9dc4888b4113f1)) (q (w 0x233448c85ff0f9a 0x167c2d38d0508ee 0xc1c56a8333120a 0x36c003890b0d02) (w 0x31e448840dd81aa 0x4de2cf86e70c7a 0x6bc312830518d5 0x17fc06e827704f6))) (q (q (w 0x11dc6d184db026e 0x3433d8d050b4e 0x167c0058c37083e 0x1f5a06ec0db01aa) (w 0xd942968713165e 0x27e4482891105ae 0xf4486891d1aa6 0x24642e88023083e)) (q (w 0x8c41178d5d026e 0x242c466867b01ba 0x92c30080db000e 0x3542cf800b186e) (w 0x1bc593863282f3 0xb04062880f05b2 0x8643008179056a 0x17442f08035005e)))) (q (q (q (w 0x1c48588cd1232 0x4dc2ff847101b6 0x3541178d5d0cf6 0x5e606e82310b3e) (w 0xb5c5b78cc50089 0x1bac4828343072e 0x5e463c81af1222 0x4dc48c85ff08f6)) (q (w 0xd40118d5d0bc2 0x374118822f0072 0x2334340867b0b3e 0x316a06ec91d01aa) (w 0x1dda09bcd8915d2 0x4da0bcc071039a 0x5e456a830719b6 0x174416b8873106e))) (q (q (w 0x1bac48c89050ade 0x244413b82350dce 0x31e40d785b918b2 0x2334340867b0b3e) (w 0x36c003890b123a 0x15045a2413781aa 0x9dc0228d5d03f2 0x108c1a8858b0f4a)) (q (w 0x167c05b86ef083e 0x4dc06e80070cf6 0xd0c06d803d02be 0x5e634083c701aa) (w 0x6be09b86c10cf5 0x95c439877f15cd 0x5e41838ad50ade 0xf1c0d7891f0dde)))))) (q (q (q (q (q (w 0x174431486810cf6 0x36c003890b119a 0x1f14389417981aa 0x1bac19f89111062) (w 0x1a0433d8179120a 0x23342e881370c02 0x35406d80071216 0x2e3c13b823282f3)) (q (w 0x2dc6d8852d06a2 0x1b5c199833f1222 0x5e416b89050dd6 0x19ec340859f0c52) (w 0x354003891d119a 0x37406d803d121a 0xc6c0dd4179826e 0xd0c4398855063a))) (q (q (w 0x140a587cb196e 0x6be48288cd122a 0x330443981bb10a9 0xc1c68c843302be) (w 0x103c23a81af15aa 0x16942d383f51df2 0x18f4482891f1222 0x246437486d30dce)) (q (w 0x243406e813702f2 0x36c003890b007a 0x1a0433d859f123a 0x156450f40db81aa) (w 0x125c6d188551e0a 0x15dc659815f19a2 0x2b54418870f060e 0x174438987cd0fbe)))) (q (q (q (w 0x138c56b80071216 0x230c439859f18f2 0x348c06a88cd05ae 0x1b7c48886dd1232) (w 0x19ec37089050d02 0x37606d8a2b123e 0x215461b810d1e29 0x37340e081dd00b2)) (q (w 0x380448585d10952 0x31e456a8831060e 0xb5c46188730b3e 0x246469180d5119a) (w 0x1b8448286810dba 0x244406e890d007a 0x28ac48f867b0dbe 0x3a1c6d1403d81b6))) (q (q (w 0x167c2008b3b195e 0x1b7c4888a2b0dba 0x374486867b01b6 0x242c3e6803c80b3) (w 0x2464482891100b2 0x36c36e86e10dbe 0xf633d80d5119a 0x27da02cc3051059)) (q (w 0x3567668df514f6 0x322a06dcb1b16bd 0xfd415f40dd94f6 0x35a448241378b4e) (w 0x5e611c83d082bf 0x22920d7c17513e5 0x180425485d11906 0x279a0fcc59f18f2))))) (q (q (q (q (w 0x137c00d422d86b2 0x12a416b8178845f 0x10642028ad28473 0x2c0c5a4424b8b3e) (w 0xa662ff8d5c84b7 0xd4214fc40b0021 0x12c4d042a184ee 0xc3e4798d6c857f)) (q (w 0xc5e73883670f19 0x2ee218dc6d71539 0x33f43c6431d8e5e 0x524617433f9952) (w 0xda61b4875886cf 0x35dc1e8869b1cbd 0x1c3c51e877d0ff6 0xd940f1876514fe))) (q (q (w 0x102e2ab8a70872f 0x1c458b811f1de1 0x142226fc4a90843 0x290457e4025804a) (w 0x162601b8cd88a83 0x26542efc6750079 0x11143218c508bf7 0x8641fa8d048c27)) (q (w 0x4f471a83e88c87 0x3b0c0d0469187ea 0x1af62078a4c8d47 0x28d40aa8d7109d1) (w 0x10c43cc87910e5e 0x1af40058c370822 0x34ac1fa8ef908ee 0x8644358d050b4e)))) (q (q (q (w 0x279c5e887ef06ae 0x25cc27180f500e2 0x1af62cf824f060e 0x18f405b82a10bfd) (w 0x86468285a708ee 0x1a0474283650616 0x1a5412784e30cf6 0x682150c3e90b3e)) (q (w 0x14b41a988b90382 0x17bc4d184db0502 0x11dc66f86151c6a 0x34ac4e283f51df2) (w 0x21ac2e88d050b4e 0x1fbc35e83570432 0x3d403889e717a2 0x17ec27188c90542))) (q (q (w 0x6861f4859f12e6 0xfa433d863d1c3d 0x2a4466f89a30a5a 0x18d2150c1a10eca) (w 0x3144dd8823095a 0x11c46828233005e 0x357478285e108ee 0x9dc15a82c10532)) (q (w 0x271405b83510ba2 0x6843b187db0542 0x1a542cf83e90c02 0x93c183897309c6) (w 0x2adc00680588343 0x187c6ae85f71c8a 0x1662cf827704fa 0x189461b844f1c8d))))))) (q (q (q (q (q (q (w 0x37213ec59f06a2 0xfa402c827d0dba 0x6844e585fb09c6 0x239202cc307049e) (w 0x222a06ec05912d6 0x29fc3be8cfb0ade 0x12c1b2830d0343 0x37442580f50596)) (q (w 0xf42fd88a11272 0x1bba06ec05911ca 0x18a433d8681067a 0x37402c88e504fb) (w 0xa863a988228533 0x212c07a81371901 0x164472859f12d6 0xe9c0918630826f))) (q (q (w 0x1cbc1e78ca102aa 0x1f7c1ac83610f0a 0x12a4002863702f2 0x178409b417983c6) (w 0x26f41f4860102f2 0x212c07a803d12e6 0x24e406e89a312d6 0x164472829917c2)) (q (w 0x4de0f18ed281bb 0x2cf412489cd081d 0x120c10c8edd1a0a 0x1e0c3b28ea517a2) (w 0x142958521026e 0x18a402c88e509c6 0x12a406e82cd058a 0x167c6b489cb03c6)))) (q (q (q (w 0x4de01e89bd12e6 0xfd43878e051a09 0x4dc44f8a8f0f8e 0x78c07a89730952) (w 0x5e64b5884a826f 0x4de02c88e5026e 0x9c46ac80390f19 0x23c1018dbb00f2)) (q (w 0x6844f340398682 0x12c1b280391096 0x208c09b89a30596 0x239401e85fb05b6) (w 0xe606e82c500b2 0x24e45f088a104f9 0xe602c88e50072 0x35a44e58bc301a9))) (q (q (w 0x350449c84e31192 0x1644728039138a 0x12e02c88e502f2 0x12c02cccdf1345) (w 0x31a01cc039138a 0x208c0fe8c811df2 0xb04435849b0bc2 0xebc31c86331a22)) (q (w 0x1f0c3bf87d906a2 0x95c05b856b0c02 0xb5c27189cb07d2 0x271460288e50ba2) (w 0x8c546893919be 0xb2c4b985fb0072 0x12c2c1884a8097 0x8a025c0390046))))) (q (q (q (q (w 0x35601c80798b06 0x3764d187cd1389 0x22e444580e1035d 0x1a4429687cb027a) (w 0xbfc5d989cb1b22 0x18541c682811052 0x78c06e8c731de6 0x138c4de88c9000a)) (q (w 0xfa42cf897300e2 0x8c2fd80d51096 0x4de02589a30072 0x2dc21181031d35) (w 0x23441c189c50dc2 0x4dc49c83331576 0x8c2fd84e3049e 0x301401140b78072))) (q (q (w 0x2de05b88e50072 0xfa431e81f91389 0x1a445d98280826f 0x24e418a80dd0c2a) (w 0x1f6c09b88d10cfa 0x1cac682829d0f2a 0x22f40aa83f51a7a 0xfa460288e500e2)) (q (w 0x8c2fd88c90b3e 0x7646e789730072 0x12c4d180b710d6 0x184a01cc0d51096) (w 0x1c76484390486 0x10641f4867b0d02 0xc9a003c5fb0072 0x153a01cc301020e)))) (q (q (q (w 0x12e003898501ce 0x2de02580dd12e5 0x18a433d8bf71785 0x55439787c7016e) (w 0x298c4358beb00e2 0x1c4c283070232 0x3844d1804b12e6 0x93c06640b79272)) (q (w 0x18f411c89c4819b 0x19ec2d386010bc2 0x21ac0ee859f07d2 0x3344258c33021a) (w 0x261407380b70046 0x268c0258973000e 0x9413540b79272 0x47c09882c5132a))) (q (q (w 0x5540a783d100be 0x1d9453f872d0efa 0xf40738365061a 0x212c0f18c050046) (w 0x36aa012c00712d6 0x1c041698db50742 0x1c3c0a782830246 0x1a403187850e5e)) (q (w 0x12a42ca8c2b0f8e 0x212c0f180251786 0x30144b5867b0046 0x38427980b711ca) (w 0x26144de803d000a 0x24e40258973000e 0x29c42fd40b79346 0x1c4c280b7019b)))))) (q (q (q (q (q (w 0x22ac03b83f0816f 0x29c45d640d582c6 0x37601e8007130a 0x8d43ca8c850861) (w 0xf455f849f0e56 0x1c44e282d70ba2 0x75c472804b12e6 0x15ac2b28e78827b)) (q (w 0x21ac09e899502f3 0x374070811914c6 0x24e41fa8307180a 0x1c4c280b719be) (w 0xd0c0f9804481bb 0x167c340867b0596 0x337c2c58939049e 0x3740038985016e))) (q (q (w 0x1df467d80fa808b 0x272c1b2830d14fe 0x23944b582cb1096 0x8c05b80e1008a) (w 0x33401e893901ba 0x9a2022c007130a 0x354a05bc24305be 0xfa42cc817704ee)) (q (w 0x26146a280e70b3e 0x265433d86e1000e 0x1c32022c0450bbe 0x272c49c86ef06d6) (w 0x212c0ef8ee6819b 0xce44118939019a 0x11f418280c50666 0x26144728c370026)))) (q (q (q (w 0x272c4e2851f000e 0x33406282a081bb 0x2c84130884b1272 0x126464680dd12d6) (w 0xd443128c470e8e 0x9dc13d829718a2 0x1784354888f0bfe 0x167c1f486810b4e)) (q (w 0x13c4025897301ce 0x11423a8007130a 0x1a7a062c67b138a 0xc3438787fb0b66) (w 0x4dc2d340cd86ca 0x1cac3ca87db0b3e 0x212c03881e302aa 0x239406680230672))) (q (q (w 0x268c5e18939004a 0x337c33d8d450d02 0x25cc07380c50c52 0x114278851f0096) (w 0x169a012c007130a 0x39c2cf83e90c7a 0x212a025c67b000e 0x3b438640c59536)) (q (w 0x2c8442580230dde 0x323406e896b180a 0xd443128c470932 0x9dc13d829718a2) (w 0x1784354888f0bfe 0x167c1f486810b4e 0x1c4c284f101ce 0x12c012804508ea))))) (q (q (q (q (w 0x2f4c6b640258cf6 0x39c0128d04808b 0x22cc56d4007800e 0x39fc22240258022) (w 0x1a025c4430b7a 0x2aaa003c03d0cde 0xf6296836504b6 0x16e2066c3611c19)) (q (w 0x3765e382811d7e 0x8a07dc1450f41 0x1f4457a41378e0e 0x1a4c08583831806) (w 0x135c5ec413d83ee 0x6860f68eac82ef 0x3bd20d7c47d139d 0xc6435a41df8afe))) (q (q (w 0x1a242a184d7191a 0x7ce0ea854083db 0x2f720fcc55913f5 0x11f422141fd83ba) (w 0x446734203883a 0x13c02b804a8473 0x197c27985a28097 0x6c00b89b280af)) (q (w 0x95e29683c48493 0x19ec2cf88e3000d 0x96e60a881c800f 0x8e212bc00504ad) (w 0x15641244239802e 0xd645ad42618a8e 0x150c2a9824884fb 0x9e42bd8a170533)))) (q (q (q (w 0x12e429f859c8543 0x922102c2050ad6 0xc0c11743058aea 0x54c0718d54845f) (w 0xc560e78a5c8607 0xc6657689d71c1d 0x3b5211ec4870479 0x8a1a8c973000e)) (q (w 0x19ac48f4337866e 0x25f21f4c913078b 0x10c64e2840f800e 0x3aa221cc66b1271) (w 0x1c703447d800e 0x12660038e96890f 0x244a256c54d19f9 0x13c633584b98cde))) (q (q (w 0x1c6f144f3800e 0x15061d58b5a8a7f 0x12f41ff8ebb1bdd 0x236c33988cc8a9b) (w 0xe0c0114583800e 0xcce19980228707 0x16661ab81c11661 0x167614c8e791929)) (q (w 0x39f20f7c14303dd 0x16ce2aa85a3821a 0x226a2efc10d1571 0x13e22fdc1fb05f6) (w 0x23822ffc10d0aaa 0x160e46685830cd2 0xf8e1f18da907bd 0x2972309ca0d0045)))))))) (q (q (q (q (q (q (q (w 0x46401146158a5a 0x17ac73c8c808233 0x18644a886c88c3f 0x18ce6aa87168c4b) (w 0x18d62aa840709fd 0x42c0114637821a 0x18e62548b9e8217 0x6fa180c3010045)) (q (w 0x8a0cbc1970562 0x3b414143318662 0x129421a463d83ae 0x84380443591e2) (w 0x5540c8812d0246 0x1cbc39c82d3029e 0x9d2010c1d70f0a 0x394c16683490362))) (q (q (w 0x231c01083af079a 0x1ce40c7872f0f0a 0x642010c36b03ae 0x4b629c8d3f0e72) (w 0x8a0d8c2230045 0xc8401142238672 0xc86192802285a7 0x8a191c3230045)) (q (w 0xe04011432586ea 0x44e08980228673 0x8a193c3270045 0xc1c08e43298652) (w 0x3fe07f8022823b 0x8a083c1070045 0x46c011410f821e 0xcbe19780228237)))) (q (q (q (w 0x8a19ac3350045 0xbfc0114227844e 0xdd61bd802285ff 0x8a1bdc37d0045) (w 0x8c401142298452 0xd1e18383468463 0xd121a1c3070685 0xc1c1194345860e)) (q (w 0xc7e18f80228467 0x8a1bec3910045 0x1a4c01143819432 0x12963af80228723) (w 0x8a1c6c38d0045 0x21bc01146918fa2 0x1aa64b180228d27 0x8a35ec7330045))) (q (q (w 0x205c01146d39646 0x145628a80228dab 0x8a36fc8dd0045 0x2a9c01146e19252) (w 0x1ba64a280228dcf 0x8a375c7f10045 0x2ed4011439b8736 0x1c3650480228e0f)) (q (w 0x8a389ca230045 0x1da401147179602 0x1cce65d80228e53 0x8a3a9cb710045) (w 0x328c01140df81be 0x1a1634280228eb3 0x8a3afc3071511 0x289c0114763986a))))) (q (q (q (q (w 0x117622e80228ecb 0x8a3b4c9f50045 0x34b401147779686 0x1e466a380228f1b) (w 0x8a3cac3071a91 0x36fc011451b8a36 0x1ea66de80228f33 0x8a1e1c3c30045)) (q (w 0xe3c01145bf8b7e 0x1f0e6f08022871f 0x8a3cec79d0045 0x31dc01147c594ce) (w 0x1f361838d9c8f97 0x8a15cc2b90045 0xc1c0cd47d19c4e 0x1ac635880228337))) (q (q (w 0x29321cac3070729 0x85401147d7860e 0x34618380d0842b 0xd3a3efcd990045) (w 0xc1c220434f860e 0x1fbe62180228883 0x8a3f8c3071c45 0x291c0114817951a)) (q (w 0x20a6183892e903b 0x8a416cefd0045 0x1904011486f95fe 0x226e1838f028c83) (w 0x8a234c4690045 0xc1c66741038206 0x22a674d80229143 0x8a157c2af0045)))) (q (q (q (w 0x2a1c01148b99e3e 0x232661380229187 0x6d2466caf70045 0x347c01141b5860e) (w 0x216642c802291a3 0x8a46dcc910045 0xe401140c98192 0x96618382588073)) (q (w 0x8a183c8f90045 0x7b4011413d827a 0x8e02b802283db 0x25e2013c02709d9) (w 0x399202bc981000e 0x23bc52c48dd8b3e 0x155412448e387b6 0x19cc48748e58a8a))) (q (q (w 0x16b2478c0071312 0x23ce2f6865308da 0x3d45e8852d1729 0x271c2b68f0091f3) (w 0x21c4ac49179bd6 0x1a54731408780f6 0x198248bca5b122e 0x24f2330c68f05fe)) (q (w 0x12cc25d49299582 0xbfc1ba83268967 0x12ee289817e86eb 0x167c21e841d10dd) (w 0x196c55e4513903a 0x111c029877710de 0x25ba3bbc81d087a 0xd741b4486f96fa)))))) (q (q (q (q (q (w 0x1064685878686bb 0x28c460786b686d3 0xf1c35c88c1138e 0x2644690896e8f0f) (w 0x25160278c86925f 0x256420d8951887e 0x271c55681070ec6 0x26444b78a4f08de)) (q (w 0x19bc4e444f589ea 0x264427a82e512c7 0x24be433892f09eb 0x25ae29a8ae31861) (w 0x25ca4b0cca912c1 0x414228497d9492 0x18a412449899952 0x15ac124445f88be))) (q (q (w 0x253c52485490a7a 0x292429e854908be 0x2e441680aa88bf 0x1b840fb82010672) (w 0x22c20287df007e 0xfe19882310f22 0x25e2055c2010929 0x237c21740b98ce6)) (q (w 0x14f63348904885f 0x247a3c8cadd1271 0x7242c8482d8cc6 0x26ce33589aa91bf) (w 0x1142352c3ff0d49 0x179a4e6c10901fa 0xb9c1ee446b88d6 0x3ae422342e78db6)))) (q (q (q (w 0xf8c1c487928bcf 0x23c44c843898dc6 0x1b8e10c8ab087c7 0x24023c9c3651661) (w 0x180c687490183b6 0x2774158864a939f 0x27961fa8db293bf 0x27ce1be810b0645)) (q (w 0xf8a3a4c2ff0e91 0xc0419149f598de 0x9cc235869a93f3 0x1fca139c7e313d6) (w 0x11ae56f821718ce 0x1a6e42a83711239 0x27fa3f9c46f0ac1 0x122411c4a0986e2))) (q (q (w 0x10042d2844308e2 0x85c63384d70cb6 0x246a235c46b15be 0x12dc5524a0d8ce6) (w 0x286e339892c9433 0x11bc244850f0491 0x1fc221846b119e 0x11ac2018adf0f42)) (q (w 0x1e8403f84470802 0x11ac201840115be 0x10f403f83ee943f 0x2543eb4a23888e) (w 0x85c1f783f30886 0x100c200869315be 0x143c00b469388d6 0x100c51184b508de))))) (q (q (q (q (w 0x11ac467821715be 0x100e3498401143e 0x158471085eb1dfd 0x264c556883c88d7) (w 0x143c235469390be 0x10f423784c7096a 0x84464647d78802 0x84626b8511157a)) (q (w 0x10a42a78d3b0ac2 0x1994431451188b2 0x2ab43328840907b 0x3a1c23549938806) (w 0x253e4a78401149e 0x106441e8993145e 0x32041cc483d8b16 0x199c41e86930bd6))) (q (q (w 0x1a4e3eb84030802 0x1f5a41ec54b1939 0x1446349883d0a22 0x10043d18c530731) (w 0x14442a486671e3a 0xb40da8abc8733 0x265a0dac401011a 0x117c20c85118cca)) (q (w 0xe663eb86930732 0x15846f782190f1d 0x1a4e22f894f0a1e 0x1a04400854d0465) (w 0x267a2a6cdef183a 0x211c4e388670d26 0x37bc223802f0a9a 0x253c28785610fe6)))) (q (q (q (w 0x100c200845f0832 0x10a2223c3990fae 0x1f5a2a6c44f1a76 0x11aa349c447015a) (w 0x1a4c20a8f0f0422 0x111c1cc87d70a9a 0x8442a780ac8423 0x1922056c4470fae)) (q (w 0x337c22c85eb0dba 0x37ec214843b0926 0x1f5c22380ad000e 0x1f742b040ad8802) (w 0x96432d80810d4a 0x228444d8abd120e 0x100c20080ad0016 0x1364734811c815b))) (q (q (w 0x2b427b84ff0cb6 0x5a056c4030802 0xfc4352808119e6 0x33f432d84d70ebe) (w 0x100410b84f70e22 0x12d47554211815a 0x136411c875f07e2 0x2e2a12cc401042e)) (q (w 0x25621ccc017096a 0x97434185bd184a 0x18fc322809704ca 0x10f457d85a50992) (w 0x4141f783f30886 0x100c10b8259157a 0x8442aa85450732 0x179a04bc401015a))))))) (q (q (q (q (q (q (w 0x8442a28097036a 0x115a04bc401015a 0x196c11c83990fa2 0x46455c8abd02ee) (w 0x100404b881d042e 0x13dc263846a815b 0x114422b83f1087a 0x25c40e821707de)) (q (w 0x3ada056c0ad0802 0x1c320dac399097a 0x2b2108c7d10cb6 0x25c1088401036a) (w 0x100428784f6812f 0x244a04bc09709ae 0x19cc41840ad8cca 0x135c11c41b59082))) (q (q (w 0x1a944cd421189b2 0x375211cc6550d1a 0x199c4874259848e 0x99636d8c4a84bb) (w 0x8d411d8bcf1355 0x12b475b89588733 0x3c7425984011e36 0x26ca1f8c097133e)) (q (w 0x100410b811d0a26 0x272478e84b30806 0x136473480970ae6 0x100427b84ff0cb6) (w 0x219c0e18887133e 0x1056201884707e2 0x221c20a85491bad 0x267c1f888670386)))) (q (q (q (w 0x340a1f8c403108e 0x1ec50c4415820a 0x1244043843e80f7 0xd341084087896e) (w 0x21c47284f7067e 0x25c4e08401082a 0x221c0f0881f0382 0xfc40ec8867039e)) (q (w 0x178a043c403108e 0x341a19fc991095e 0x41408b8959082e 0x155c6ff434d8916) (w 0xd3427f8abd07e3 0xd3604b8401089e 0x6ac04087f10705 0x1694017847f12b2))) (q (q (w 0x2ccc68d821115f6 0xd344728ee50802 0x110457d4211812e 0x14c04b84011676) (w 0x3b9408b89590102 0x46404b834d11ca 0x1f3458e44178422 0x20408c8401082e)) (q (w 0x3b94108811712b2 0x84604b834d11ca 0x2394108865b119d 0x24a2108c097069a) (w 0x24842ab89c706ca 0x2af450384f701c2 0x2704200865b082a 0xd3649a8087012e))))) (q (q (q (q (w 0x10042aa85571639 0x34021a6c34d012e 0xfc21a6c34d1492 0x46427f8abd1572) (w 0xd3604b8401069a 0x34844c8812b1851 0x17c0438403108e 0x25c4e084af110e)) (q (w 0x7fc4cf81fb103e 0xfc61a6821103d6 0x3840cc8a49067d 0x267c443881f07e2) (w 0x8440ff81eb03f6 0x211c04b89c1069a 0x2ab44e341998806 0x246c21584f483ff))) (q (q (w 0x6644338403108e 0x376c4c88d211492 0xb408e87768423 0x6642018401042e) (w 0x267c04b8f1d0966 0x245c521411d8422 0x117c4c88097023a 0x149a08ec211133e)) (q (w 0x211c076805f010e 0x326c4e383710806 0x20740cc886709b2 0x8444cf8401023a) (w 0x292408c892e823b 0x10ac6fb89911a42 0x666201891b108e 0x34843b181070f41)))) (q (q (q (w 0x167c4384211812e 0x117c680433f9356 0x6660cc834d933e 0x66420181ff108d) (w 0x167c55441ff869a 0x264404b8401163a 0x219c47285550af6 0xcfa0ffc09703fe)) (q (w 0x10040ff89c90cd6 0x27c44e341ff812e 0x1ac2cd891a867f 0xd5c0f580b5103e) (w 0x24d41cb830a816b 0x255c0dd8357016a 0x238442389c7136a 0x140c0308e6c816b))) (q (q (w 0x221a095c12b0df6 0x2384092812b016a 0x1e8400f81171e22 0x14d429188671dca) (w 0x1784208841d067e 0x169410c842508fe 0x85c2cf854f163a 0x21c4da89570802)) (q (w 0x271c04b89c1023a 0x7fc52489910332 0x2aa42018847069a 0x7e0ff8a491322) (w 0x29241db84130885 0x3c0400f811d0802 0x12ac0b64087803e 0xf441448c5a816b)))))) (q (q (w 0x1554624411d86ca 0x4ae2bd8e78824b 0x155c1c581fb1ce1 0x6ee2bd859c82db) (w 0x7fe0f184a907cd 0x2fa2144c4a91dc1 0x8469f433f81ea 0xd3651a8b5c8043)) (q (w 0x157c77c84750d45 0xede5e08326872f 0x2a041f8c6250725 0x1ca20ac4bd0be2) (w 0x3a437b8715016a 0x12a4452842d0086 0x87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,2040039),(4,212945636025492529259076435972),(8,119860593524869),(10,1148524020670759033),(11,119860593524871),(13,119860593524883),(14,1139532216055480348),(15,1135043459835043960),(16,171523084407761881204751296776409821945876),(17,8744716073670656098356),(18,8043739796118229385349),(19,1531270603892400133),(25,66800826099900788803485832),(28,959370085729984564),(30,15385147560759206092853),(31,7416460396481894981684),(33,2157999170601153399524532414024205777177342546653271465988),(34,8194885793540530675556662273974297),(37,8523377657286786998407),(42,126457260597391),(43,116556286443604),(44,1144051210724032608),(46,59847953106111429574983815),(58,178283314408939000453610389508),(60,16711360564),(61,932355636938809479),(66,7121271967703062683781),(67,136353737678968),(75,16174981321),(84,72845898136035275568423069),(85,77077913200359936684597300),(86,15436030006),(88,1639371844329447468),(91,8523265057948710543524),(92,126458064961591),(98,9372067487464949088280),(100,72543482182154136499462196),(102,172882219992887137873398128228162129575989),(104,5756068781163868618805),(106,4279989567306056674019465418129553),(108,1040451924875976851),(109,34155733486841473699938324),(110,571996609321617421027366944904),(111,968358592548855860),(115,139649050722388),(117,2292140091871939281655592816713753),(125,8855405513423243591812),(127,84122639949876),(129,1080950232232017972),(131,117107988783156),(133,86321931657268),(135,84122639835188),(137,117108257234996),(138,1878069770600489020),(140,117108525670452),(141,117107988668468),(142,114859759342582636816474144),(146,64382863906313925882445969),(149,1148537766177054917),(150,37782068079683264107937804),(151,10330568516987066195975),(155,64987621964039613358063668),(157,37480722203628425615786028),(158,72543482146125339279171636),(160,6789117975588439728263),(163,9371914350785645805694),(166,54502810489672950186440450513119158293),(171,1040449724912705683),(175,58033051464416524497231897),(182,9335011874131072393349),(183,2150128559605231334346751075393563),(187,120410818715796),(188,123709488275653),(195,69521167673658756234920070),(197,235299515310100),(201,619027450555939875047811031189),(203,3833813694831472103398075897389198),(204,1117009819066105908),(205,5192928280498898716417394667126837),(207,9408924972108614082722),(208,7674561691126296838279),(215,1040455772696813703),(216,95119098552372),(218,15436283928),(221,9408979020253622886613),(232,1441187618040832017),(239,76171514195257415664402591),(246,76473265994280010949894196),(247,7932969247588931018900),(249,4685909887870908629023),(252,5131989433544352968066905574359180),(254,29319587432472646057697300),(255,314470926191611288615056293913),(257,1040455772227010695),(258,633901772974222062142169948244),(261,14647012062339038109700),(262,7121204408760111628421),(263,7637744768020833730696),(264,968391031362994228),(265,69823399128566814393819289),(266,959372834441994292),(267,14295834787),(272,229256563884124),(273,136901614051380),(275,92919806599220),(276,11342749748),(278,11363577191111498047513),(279,1017926779175133331),(280,11074052148),(281,774711505958502453),(283,2150098843603716459575852614696964),(284,77078282351448281407103072),(286,381133200089176659812239535760146604113924),(287,10847144912193109417990),(292,131956026753228),(293,9298240004068205994117),(294,126455515504777),(296,19647332235236435579551764),(299,2535581006945450569919611258986521),(300,1085494518957334663),(301,8855337954478413062225),(302,14362288182),(303,39881383643390443131807643919503704200),(304,1139542661952815261),(306,9408965510002818662575),(307,55617081744409742328144007),(311,8892371076208741654664),(313,113954688291375992583708725),(314,311992928758686608703401328670),(316,163),(318,2398355985198288732180),(319,869298643609600052),(320,102266259734690),(321,96725429056282854917668884),(324,12987070839973862875209),(326,1878069770264682541),(330,569517405582612531626422485140),(332,1139542661952872654),(335,119860593467525),(336,77078356133924825512714433),(338,16711688345),(342,14228070484),(343,8892402629997194018868),(344,105016045478050),(345,515045321926098099812703469702),(348,1139511871331786804),(350,7047444454062500708488),(351,138555176222816),(356,14610330271413866733609),(357,16980582625),(360,111225787599515054718165033),(361,846777896962129972),(366,152458630924802334858062705820768063848457),(370,1148554258851397752),(371,77077913200375332196516015),(373,837766848812695697),(375,477898356109135971996419629198),(376,1139543209829343394),(377,72845455256526777952116878),(383,12550823988),(384,12013690932),(385,8052809881137044388154088483897365),(386,1148549860804903116),(387,132506654711860),(391,240180014953544966570481205268),(394,29319845709400527020957716),(395,4462657532085520261415322724122737),(396,34155733486817281222803473),(397,140204444229801),(398,1950141653927010324),(399,103914923008052),(400,828760198978109492),(401,846777896961998900),(402,106115557187636),(403,846774597487591476),(404,846777896022474804),(405,2292169806060213014473984528556040),(407,106115288604724),(408,106115288473652),(409,136902151184436),(410,101716168220724),(411,136901614182452),(412,106115557072948),(415,12544848943885073162265),(417,864792844556238901),(418,1116998273120665653),(419,1116994423688986677),(421,2150158270771006118226982751887364),(422,1878051627853062169),(423,5111711971772292256281481385705525),(424,139654688473160),(425,124258908332187),(429,1000352269977598010409147957277),(430,15089999660526313381934),(435,1040449725516734599),(436,72544072541028086879649945),(439,1387177408263987241),(442,842263300809064500),(444,8892371094902989766861),(445,139100906020916),(446,139100905775156),(448,990909030103982132),(449,106115556941876),(450,139101174472756),(452,76473450290564717329252511),(454,851275997957562420),(455,9408979020801700601908),(456,869281050014056500),(457,1139514621251829917),(458,7084410015748688412725),(459,5111721884058794651221616871342228),(460,77078171670926654410399783),(461,623994624664841919512041390132),(462,1153054011731583152),(464,14905446628856175190060),(466,563000536660877341),(471,11806479192864883712025),(475,841856052795360005665344487476),(476,206716306792489),(478,869299742987010207),(481,77075441242078467832651828),(482,17046495286),(484,25692072022792769380810781),(492,77680605182207627537686664),(497,14362280022),(498,633902376256387104909458383001),(499,4685968444012920029216),(500,17047535670),(501,228704928890960),(502,887298196832829572),(503,896305396087570564),(504,42540468506039465743401873302382461085),(505,124804368744580),(508,1459208065542299652),(509,1787975236655292420),(513,14295834777),(517,1139528917520195732),(519,136905304825968),(522,5192928284428645720613068586893469),(528,4361238031037259339522879969820697),(531,1035941177416278150),(535,1015895),(536,139654688800880),(537,68725181423645),(538,940933566386292390880713711624),(539,61147003104704681136526135748672733228),(540,139650862473280),(550,15053020595190753755202),(552,923326993851793540),(554,99136086640987943144570948),(555,932334193106534532),(557,986377388634980484),(558,8265100717856723771444),(559,123709488275657),(561,193520556679200),(563,4132561604457372418052),(564,959348643239198744),(569,4868332964281059952614886513688712),(574,136899399245848),(578,13577312604388730724400),(579,136902083600448),(583,37783101264017566357487648),(586,77077913200359937154424884),(588,139654687866935),(591,279796513545776008663348224020),(594,869289847180820532),(604,15436079206),(605,995397782834741403),(608,1153054011731747021),(609,4575283464424686731308),(615,1080987069898653840),(616,1080987069898621072),(617,1148557009912176828),(623,4361238033757600764634021211930649),(624,38387564029689350561570836),(631,10921215611965601529864),(632,1884287),(633,2039935),(642,19647258394216945212899348),(646,229254349152282),(648,126458870571104),(650,828760197904244788),(651,29319845686869884097708052),(652,102265185853586),(653,869287647687802932),(654,1783483730447679532),(660,139654620708967),(667,14610298723676822274079),(670,12885893184),(671,136903425777748),(672,38385793119740276307656724),(680,2292184663456931848695686485114912),(687,1135030266232471708),(689,23690420328),(692,27808430126420914249924633),(696,17046683751),(705,1376296),(706,139653010792606),(707,11806353092076122742801),(708,4462617919515936926111325242949765),(716,6973594408128204210256),(720,17047535742),(721,8117549294262783549593),(729,8043739796121450684569),(730,1148557009173881022),(735,77380661164101506740518964),(736,9298240003512342618217),(739,1035937873579024438),(748,9298240001317346287749),(749,9408979020801700765858),(750,7859182271293958594710),(751,959379434061930649),(754,77077913200363785579372697),(756,1639378441399271468),(761,77380587593335930254500013),(765,72845455400660107969831048),(767,959382183109435545),(774,33854018585804027250196524),(775,311994441502579288907440308268),(777,1013428127953821748),(778,309514329408664931586663456788),(779,9445881516149314232496),(781,1148544913740849359),(783,9335137995815453892814),(784,9372026984761090752713),(785,77380661434356521609183406),(786,77380661420846272885686447),(787,1144045712428351662),(789,16644735060),(792,2150116177182228783602249391816713),(793,8052809881137044388154088483864581),(794,117111746961556),(795,117111746961561),(796,106691873013579375486484548),(798,96725429056282854917644313),(800,5111763977042444903172141470654516),(801,15502712869),(803,14610298737421724516418),(816,1148542163887808564),(834,140754199715892),(840,846777894210412596),(845,1134992872098414645),(848,14020088505352482988085),(852,968391031027605556),(856,77078356138417978839679028),(861,572010483352567839),(862,9445872477611964604468),(863,19647332212727234408218646),(873,1139514621251829812),(874,841874185760249485567367749684),(879,1022420481855488052),(880,1022418281489924148),(881,6087988544859135189012),(883,1139527817807241268),(884,968361341596360756),(885,828755250102034484),(889,77380661164101506740494489),(890,80273342496889),(892,29319845655362830996938769),(894,1265580220472336404),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,1878069769794723865),(899,8117535783463230349364),(900,124259109470341),(901,279803768724182830155590606880),(903,3547445),(905,1148557007965921332),(907,1139542110049198132),(908,3350797),(909,3547409),(910,980554900497293898014364270621),(911,1148541064710979614),(912,3252503),(913,1585320401255964704),(914,1265545583842869270),(916,77077913200372031916605492),(918,3514649),(919,3547417),(920,3318043),(921,869298093518127156),(922,27807507699133690547486740),(923,3514653),(924,3547421),(925,16644882552),(926,3547423),(927,279803768023161519357078741012),(928,3252519),(929,2515281262251981731506388558430236),(930,3449113),(931,15503769766),(932,5172586445540940328912192267370548),(934,3547433),(935,2031743),(936,869298643609600157),(937,7268863942936511954996),(938,14352044320389790793794),(939,1819512527466643500),(940,544758000333963606810868891700),(941,96718751479049958212427805),(942,99136086532888357612363801),(944,828754151395762311),(945,968391031362986036),(946,990910129816936500),(947,257520848017045989605989679112),(948,1153060607123234868),(949,4612068841989846802454),(951,3547447),(952,14942340130748496445506),(953,3252549),(955,72543408426712387317678132),(956,1148530068588585032),(957,2081016),(962,3547457),(963,631424382144263702471448166520),(964,1585320400853147677),(965,3318109),(966,140204444229684),(968,17047224384),(969,37782510945682611908288544),(970,864795044049289269),(971,828750302635278469),(972,5608481308422950846488),(973,981897982156210240),(974,9334881253798960111668),(975,1143994578694602878),(976,131951194325124),(978,80273342496822),(980,127006747729972),(981,77378373727300121617735825),(982,9445818464106471563440),(984,17046683735),(985,1035908187637710950),(986,25692072022796618007052313),(987,118210788794515),(988,8265109703064537825376),(989,13023815693936053395461),(993,55617007907890002828402740),(994,846777895552704564),(997,1139527816062410804),(1000,124258303909940),(1001,1134992872366907445),(1002,702645111263600673),(1005,3481969),(1007,7121289979352054923316),(1008,1117012568181407864),(1010,4464580475937112850464),(1011,1035937873579024425),(1015,8855504620655411175476),(1017,9298167940976811319452),(1018,4464580475937247166496),(1020,235303877705788),(1022,4685968426419525910560),(1023,77077913371513766028787833),(1024,76775681912113108325081253),(1026,702640713217089569),(1028,11806208975238309601309),(1029,15167168549),(1030,1080956277666684982),(1033,16980582641),(1034,900799097895395409),(1035,136904298733620),(1038,117111142899764),(1040,1153054009516957872),(1044,1711473419906539573),(1045,5608377720134768689176),(1046,17046642742),(1047,106390084321065883868045337),(1050,990910129816969369),(1051,139642339319839),(1057,1153060606586691772),(1063,1391665616876118045),(1064,900806791725064255),(1065,20106723552424035064771149813984206852),(1068,7859141721853539688500),(1070,954848891298914397),(1078,1139534415213011092),(1079,693321382779867144933582512148),(1083,1265547233580154912),(1086,29319845709414272392757277),(1094,623989487689469876100127727749),(1095,138554573168781),(1096,1139516819536814132),(1097,1148557006153965730),(1099,1148557009375518910),(1100,7140101458947501073167453675315225),(1102,2398346974700163596320),(1103,106389641527147772022104089),(1104,702645114753835061),(1105,9408924951217557463185),(1106,99136086640987943144554504),(1107,1153060607123661005),(1108,6936804515419081547828),(1109,5903665252851260727429),(1110,127007083225174),(1111,1153060609002791125),(1113,995412629462950021),(1114,36573843402994766265679903),(1115,1035946125218201747),(1116,869287647956451380),(1117,9150490359409638965264),(1118,3579051193653321211912),(1119,563003284097843229),(1121,138548733771828),(1122,4464621025926817783839),(1123,4612194975767178092576),(1124,1130504672546816052),(1125,127008023060519),(1126,9335020892328060756020),(1128,950360687451996212),(1129,1117024662406365289),(1130,563009333223923780),(1131,10604240926),(1132,126456723087424),(1133,138546787024920),(1134,127007083233413),(1135,1585320401322631197),(1137,477902286077393007962693566516),(1138,1080985420899664029),(1139,10330505474288394600455),(1140,1148550411634196648),(1141,77078356138419077612617814),(1142,58488567378209362339718681320772436000),(1143,106115422822452),(1144,16711860310),(1145,1153054009516753060),(1146,1135024217307185224),(1147,123709488201863),(1148,93095626601651048609652761),(1149,99136086640974748669124625),(1150,9298113844446847803421),(1151,1040449725516685447),(1152,37782510914157413711192081),(1153,131956831289399),(1156,123314603042287727034376258),(1169,500954135271504611083693451522241779335200),(1172,34154552751087973879250964),(1176,9335137979321101549730),(1182,11806425149670160670752),(1184,123314344747336099095494722),(1185,279803768724151291762180300820),(1186,968391031161692295),(1188,869299739899117598),(1190,10330559504839942021139),(1192,64987622054120955110260871),(1193,11806353092076257116189),(1194,436899747094331412),(1196,1116972980930379896),(1199,16107708528),(1200,614084758264845706201608011896),(1201,139654620708919),(1205,4612122911575264985117),(1210,911223011752229737491532685329),(1214,9371936899574268936264),(1220,544758000149532182776164556934),(1221,19647332181193240051105812),(1222,31435650392705809278074888),(1229,1008926177124515936),(1235,626472622134718654160500687036),(1240,636378258400646384406881804361),(1241,136354877923448),(1243,89464680084040120937947153),(1245,9372026932528314458153),(1247,2576123542324171682469133957726216),(1254,7563894739682481840262),(1255,911162256478245238451875618857),(1256,1080990362527146038),(1257,5132068674705623946038599567777845),(1258,9408924975956904779938),(1259,2892057),(1260,154487894016032),(1261,4464580457792821968916),(1262,1153061709319880894),(1263,633902378470253133023191474338),(1264,1148524020670759074),(1265,136904298733752),(1266,49571751548451409533902917),(1267,1387155418501259289),(1268,140203907670151),(1269,3416445),(1270,194072191664188),(1271,194072191795292),(1273,9334881261495541506100),(1274,1753174),(1275,1153060609606951132),(1276,846777894948724788),(1277,544759509646406076895413289100),(1278,74959046136860937992806449),(1279,229252201357332),(1280,138003474981012),(1281,1153061709319864540),(1282,77078355922229800945819801),(1284,1878069767647240212),(1285,66497856833787026402918545),(1286,16643981415),(1287,702614874425565238),(1288,833231906056503320),(1289,1148557009912430812),(1290,7932969247588931018888),(1291,9408979015305954599074),(1293,126456722620471),(1294,4612122914324044054557),(1296,1148557009912299708),(1298,990911779084845262),(1300,833250051756556328),(1301,17114833145),(1304,1157494381789249600),(1305,9445881521099398504638),(1306,3416405),(1307,13023838211936606199833),(1308,833201119059836952),(1310,3514721),(1311,2892097),(1312,176478126473248),(1314,229254349103124),(1316,120960709206217),(1317,3449173),(1319,1139528917520589001),(1320,1153061709319864508),(1321,3394583751268568899604),(1322,4464580475937247068192),(1324,869296994543542434),(1327,689132662241542196),(1328,1153060609002799292),(1330,262470492037476332793191841836),(1332,1265562078530674713),(1333,684593876228808725),(1334,7933005284632488460420),(1335,77380661164109754017243289),(1336,120960709206164),(1337,1080973869852729385),(1338,1441256888481480736),(1339,5866771764703707332743),(1340,1139527817807241364),(1341,9335137995815655211208),(1342,112713432350856),(1343,3416373),(1344,9445872508949925167261),(1345,138004548583588),(1346,9371648620261259255829),(1349,959379434061930643),(1353,140204713124024),(1354,9297843613625530097688),(1355,8892199939422498881672),(1356,3088725),(1359,89464975092337560468619289),(1360,118211795787935),(1361,1585320401255530525),(1365,563000534983155732),(1366,563003283292266521),(1367,4612100396326377136153),(1369,1711436584387575837),(1370,1117010918779379832),(1372,959379434061930644),(1377,12987016787981905797152),(1378,983009019136208714960300400665),(1379,10330505466592283009046),(1380,959382182504931349),(1381,869283249304879120),(1382,118211795386501),(1384,106390084249001693230407705),(1387,16980295734),(1388,9150553421901131186296),(1390,12885942336),(1392,1148557009039663292),(1394,37782916796576829731733536),(1397,4612100385331395133472),(1399,6789122481387425824901),(1400,631424382328659081766752018552),(1401,1121498020564074520),(1404,36558131129543863999906498686470004744),(1410,1589824000480419869),(1411,711652310518341665),(1412,139102516822221),(1413,10201587736),(1414,114859759342597481028755488),(1415,17046896664),(1416,3449161),(1417,2892105),(1418,257520848017045989606123896840),(1419,4361238044940164596073191516143624),(1420,1711436584052072507),(1421,194069977014292),(1423,968379481457164318),(1426,36573843150775042707718161),(1428,10330559509787811454981),(1429,14020543417298191360060),(1430,4464580457792821952520),(1431,229256563753020),(1432,4612122918174146920480),(1434,14021056844145768497237),(1435,1135025312054083614),(1436,1531348129126514773),(1437,139103389196489),(1438,139103389196452),(1439,1139534964633067667),(1440,95668787273862),(1443,1878125300434313308),(1445,34156213174255431157678112),(1446,34155733401262084791279648),(1447,3579082717203660242976),(1448,1387177408666705940),(1449,462804790350056340991316879557594156417028),(1450,563009333223923732),(1451,9445602264932790042685),(1452,130857387614409),(1453,2398355985748044546068),(1455,12987016787981905764384),(1456,563003285909766176),(1457,9408924972110828986569),(1458,990910129817288852),(1459,140202161389598),(1460,118205956145182),(1461,5172492350612421461391375986802809),(1465,139104932757588),(1466,16107167856),(1467,279807093712985204193264795680),(1468,3514697),(1469,9371905340287721914396),(1471,14228119636),(1472,11806479192865621934111),(1473,10330424401798990340103),(1474,77378373727307818400473245),(1475,138553901154359),(1476,16980582593),(1478,631425590627289397890406121620),(1480,4612100396326712680473),(1481,1787965337157812228),(1483,563000535318700052),(1484,229256563695693),(1485,990910129816248341),(1486,29319845655349634978226196),(1488,1040449725718405270),(1489,4464440867097980248089),(1490,3568289390562598732611920067987327424508715033),(1491,208923115102300),(1492,208919893876828),(1493,84628386289094863456772113),(1495,1148550411634393254),(1496,13422813256),(1497,1017933926738911410),(1499,76170591758968490734878868),(1501,1878069770600488980),(1502,1441249191900200992),(1503,277331515939624790701357154348),(1505,1157562001888608368),(1506,1148557009375428796),(1507,1040433780048076967),(1508,8043748802220925706402),(1509,99136086609449551411879961),(1510,544759509646406076895413239941),(1511,140203907670182),(1512,1387155418031357977),(1513,14905446628855839596585),(1514,16913186940),(1515,31435650338658765123092488),(1517,29319845686869884097691656),(1521,139104396042404),(1522,139103388934308),(1523,1012719580079089380500709834777),(1525,864776896871931929),(1526,8265100695865148883040),(1527,9335169515514481582200),(1528,76473265944715673285705885),(1529,3481897),(1530,257506036793998641153001570312),(1531,1585335794820947993),(1532,257515709381282286892631638024),(1533,176480005619772),(1534,4612100385331260817440),(1535,27808503967441503524167700),(1536,154487558414356),(1539,5030428807029197617490431284813844),(1540,927837191354343567),(1541,9150670547930928717944),(1542,4685909879623765975069),(1543,9408979015304142626978),(1544,13909813422608364609568),(1545,711654512695975969),(1547,18740379517029239962648584),(1548,19647073881740212246355976),(1549,968383879503740958),(1550,17114800369),(1551,33853944816841031409844268),(1552,1148557009912430780),(1553,1585335794821406752),(1557,3579028655863706583048),(1558,1134960438653132854),(1559,1040449725516660871),(1560,1711436584387518493),(1564,1085478024403624071),(1565,13909408034862441865241),(1567,114362699792517),(1568,255035295425001063863829135382),(1570,1000352269719158943043914375200),(1574,1148557009375371469),(1575,2080889),(1578,11437274089914821238809),(1579,3568500365629846266118971612470086499058311193),(1582,1585329197751697481),(1583,1585320400047513617),(1584,563003283292291101),(1585,544997683828957216),(1586,139104932602040),(1588,126457260597382),(1590,279807698175895011507852148768),(1591,1753209),(1592,1697903792319922201),(1594,136353804124215),(1597,15839584420),(1598,140204444623032),(1599,55616491367525793297211525),(1600,15839584452),(1603,118211795796118),(1606,137454457340082),(1607,1148557007496159389),(1609,120960574963781),(1610,120960709206212),(1611,120960574963845),(1612,140204713058524),(1614,123159664599136),(1616,10330613566177009647636),(1618,11806208971389683367967),(1619,12544222866020157857817),(1620,990909029500035205),(1622,1148544913740783817),(1624,1148550411634532553),(1625,1387155418836803613),(1626,11806479192865823432736),(1628,1148557007965921437),(1630,9335178530960543547549),(1631,16644751480),(1633,118211594543254),(1635,117112082899092),(1637,1585320401322631193),(1638,11806353092076256960529),(1641,1017931177758515355),(1642,11806353092075787255839),(1646,1878069770600489028),(1647,16712081633),(1648,139104396001444),(1649,118211594215559),(1652,10330613570575056158737),(1653,1387144422915022868),(1654,206716307120201),(1655,76472601839432464497975458),(1656,1139528917520195737),(1658,127007083274375),(1659,936861435925414024),(1663,102764598314480282393870421),(1664,2031830),(1666,15503753380),(1668,381133865048022566926482073413704879431705),(1670,17047535737),(1671,111225344864159681416273961),(1673,1135039063399170237),(1674,2150098845719631791801134525636612),(1675,1585320400047562769),(1676,4686035998006323879967),(1678,9150292209824074612856),(1680,118211795820692),(1681,9187050567989889605686),(1682,77380144655278989489971345),(1683,77078356012306740623409176),(1684,61151627840759837748313717404443615249),(1685,1017930077441392789),(1687,1531292599292960788),(1688,12986944727637813633041),(1689,1080990367828746281),(1690,12987016787981436035104),(1691,140204713058492),(1692,1130524467044843668),(1693,132506654974153),(1697,136905372475576),(1698,16712081601),(1702,9408979020804250935458),(1703,12987070831176964382751),(1704,990909029500002437),(1706,14647043593583743614985),(1707,130857387704455),(1709,93695551328666361425813529),(1711,7933059319581075726472),(1712,7342691439533838475398),(1713,1139534415213011140),(1714,1139534415213011077),(1715,15089914069593136472110),(1716,4612122914324849532953),(1717,1585320400450560032),(1718,11806353092076257017881),(1719,89464347903039054343864345),(1721,279808000370424893023302664236),(1722,8782540869556344792471200375939080),(1724,67797767502730360792979213779187810336),(1725,11806425149670295044141),(1727,96718677692073663508422681),(1728,12986944723789791436832),(1729,7859218300090709098629),(1730,111225344837124888237309997),(1731,1585388571379499040),(1733,14647097636781151133702),(1734,13577884560991651110985),(1735,8117436656437839708212),(1738,11363487112520941248532),(1739,140203907670214),(1741,11363433064927097757716),(1743,111225344855152482161532969),(1744,1148550411634622662),(1745,119860593524790),(1746,4464580493531446640672),(1747,1035947774888738918),(1751,1335350),(1755,725166961448943632),(1756,725163654659670032),(1760,9371648620262064889941),(1763,9150287705672744869909),(1764,9298239987572444135557),(1765,76171181955672715442585733),(1768,138553901154391),(1769,139103388934313),(1770,1085494518957334694),(1772,9445872497402972487837),(1773,2031703),(1775,1012719580079057849254460727304),(1778,1884247),(1779,37782510914131023553019924),(1781,17114800353),(1782,118211795820565),(1783,132504910110884),(1784,1008927826794610844),(1790,129755862343813),(1793,126455716831366),(1795,126456723136576),(1796,139653413339200),(1797,126458870620256),(1799,12987016787981905371153),(1800,14647012049144898576388),(1801,16644038776),(1802,4169401060404111065105),(1803,508960088569397265),(1804,1153061709319626942),(1805,128452537793668148296753200),(1806,15502729255),(1810,9150287688079015387221),(1812,9408924972110023606472),(1813,77077544414110445611589794),(1814,127007083274373),(1815,1153061709319610556),(1816,18135842811238431282331656),(1817,5192923329041194566371423450169506),(1819,8264843959344669401113),(1820,126454038454296),(1821,1139540463332327612),(1822,1153060609606656157),(1823,10330361346455935041543),(1824,29319402933505060692500500),(1825,111229919670200760267186217),(1828,1000352269977598010409617891360),(1829,1139523419156750481),(1830,62870046294216368882516103),(1831,500914421643819640010504582637496452988972),(1833,10330469431197724491796),(1835,126454038192152),(1836,702608274738290709),(1837,17047683192),(1838,136354877866039),(1839,15089945617330784911409),(1840,139102516387987),(1843,34155733401248888772567060),(1845,4464440851152645595156),(1847,122105418783588687511167017),(1848,66498779238544706290983045),(1849,15975119076206586167301),(1850,127007888580741),(1851,10367579129515149434912),(1852,119861063303365),(1853,36573843402994766265679897),(1856,15033426016),(1857,17047486560),(1859,139102919499972),(1860,1148557007093506210),(1861,140203907670087),(1862,9150485859658302169097),(1866,8486204919017993150497),(1867,139653412798519),(1868,4464621008333759127584),(1870,10330415394599735599109),(1871,7315431461),(1872,9371927889075674161278),(1873,10201538584),(1875,77078356012306741026078748),(1876,126454038781976),(1879,1080973869852729398),(1880,8855473069064907989020),(1881,1387177409069359124),(1882,990909030104015001),(1886,10330316308810393894920),(1888,1157564208629350464),(1890,563009333559468052),(1891,4612172460519162552345),(1892,127008023060646),(1893,10330559516384881221654),(1894,139103724478633),(1895,1116972980930379879),(1896,4612122903329061986333),(1899,14942245541958624911366),(1901,36573843348944971653914646),(1903,84628386424209449347653654),(1905,9298276022415904407605),(1908,968391027940466823),(1909,118211795427461),(1910,207264452149328),(1911,12987070831176427577376),(1912,29319402933491865948987414),(1913,132506655056079),(1914,9372081033455855206592),(1915,544992736026787872),(1917,14352044306644888551455),(1919,1062973771504853198),(1924,7416320781044350500996),(1925,1085480223628624008),(1926,1085484621943611528),(1929,16912449657),(1931,138553901179004),(1932,139654890045564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e407781d717fd 0x19a44e44073885e 0x3be19d8582816b 0x75e3f080071b4d) (w 0x258a20bc67513e9 0x15fc4b144258ada 0x10b62fb82488853 0x10ee19782270651)) (q (w 0x1a1c31187950d65 0x30405981808883 0xd9449e4181834e 0x111e41988451092) (w 0x8cc148827b0301 0x6ac0d380d308a6 0x3a8c42340d3814e 0x1bb213dc0070303))) (q (q (w 0x7ac2bf83e10ade 0x116633488468523 0x12944778bc71171 0x11fe5028df088d7) (w 0x2a5a248cc2d1219 0x3c4c4e344938676 0x8ac2cf8ce1000e 0x12b63348ee2894b)) (q (w 0x39d400787d10c81 0x12ce115859f19c2 0x338473a80070959 0x12b6259822b0b3e) (w 0x124c00386691269 0x207a25bc22b0112 0x292c69884e713ca 0x1a7401e87f70f7a)))) (q (q (q (w 0x19d41f18b6312de 0x19a402b866f1392 0x12b408484b706ca 0x167c73a85af000e) (w 0x12cc252822b0112 0x139c4f2880e895b 0x1fdc4858a4b1a62 0x1ef4070869d16c6)) (q (w 0x2e5c42a8d01189e 0x24341b28433007a 0x1c256891b120a 0x2242498e750b3e) (w 0x129625984a50456 0x1c4e3852d00ad 0x23f443444ad8b5e 0x16246e544b390ba))) (q (q (w 0xcec0fb8493016e 0x424044822b001e 0x12b43348490896f 0xbfc06e44ad9cea) (w 0xc42cf8dd3001e 0x37225ec22b1a0a 0x3c25e832706f6 0x167c7168d2b1ba6)) (q (w 0x8ac68280311cea 0x131e507890c897b 0x19a426bce2500ad 0x1c06e837f098e) (w 0x374c73a800f0b5e 0x12b468280310b3e 0x1c26b437f8456 0x39d426bc6690b5e))))) (q (q (q (q (w 0x6ac1eb83d889b3 0x167c7168d2b09b2 0x341401b80311cea 0x147c34586b30456) (w 0x9220d5c4ad06fe 0x6a40be8cd30c36 0x6ac37884d702fb 0x2cf4670858b000e)) (q (w 0xdc73a8e2d1a56 0x374c06e868b0d66 0x3414018859f001e 0x12b41bf851f0456) (w 0x246c0be8c4e8357 0x1c06e81ab098e 0x33846e9851f001e 0x167c7168d2b167a))) (q (q (w 0x341401b80311cea 0xde1bf84ad0456 0xa7a06ec0071a01 0x5f62cf861b0aea) (w 0x5f4003866f0169 0x2d61158d0501ba 0x2b5c48d817d189d 0x8ac0038d05016a)) (q (w 0x33b454c84e8816b 0x37f42d6890b07ea 0x8ac07a8b550bc2 0x372c1e9839681bb) (w 0x12dc0fb82711b92 0x28e404481090de6 0x10cc42a80dd04f6 0x162c115800f049e)))) (q (q (q (w 0x39d4486882d006e 0x241431480b5123a 0x3724676890a81bb 0x2e5c01e80e10fc6) (w 0x243401b862901ba 0x37605a891d1cea 0x12943ff815f04f5 0x247448680dd1232)) (q (w 0xdc73a800f105a 0x376003891b016a 0x1ef46e4828912dd 0x2c771803d1a3a) (w 0x35a442384a51382 0x39d42d78057138e 0x42600380b5006e 0x1d446e483971b95))) (q (q (w 0x219c68e84b703ee 0x21440f84af1202 0x129419d89c1016e 0x8ac005800f0112) (w 0x2d44e380370b16 0x24d473a85af00ae 0x23e2042c0070212 0x2d44e3859f0e1e)) (q (w 0x15c042827b000e 0x34ba05bce750b5e 0x2d44e380b70f5e 0x21413d80f5000e) (w 0x19a473a85af00ae 0x1c315408581ba 0x235448e40b59cea 0xfd425e80370cd2)))))) (q (q (q (q (q (w 0x1ea41158c7b0bc2 0xe6a05ac0b5010a 0x1d4c2ec826f071a 0x1f4469584bd0016) (w 0x11ac73a859f0456 0x3c04287a90062 0x9ec0f18590816f 0x24d411087bd1452)) (q (w 0x93c00380b5138e 0x31ec2f084bd006e 0x1ea4018846b0456 0xde05b800f010a) (w 0x53c034820b0e39 0x2163968a3d02aa 0x1caa05ac2290b05 0x127c0aa85b11c36))) (q (q (w 0xb5c2e280710e7e 0x12ec06f40b783c6 0x1d4c1f68383064a 0x7bc3548765042a) (w 0x59a06ec1130662 0x44c19881451dd2 0x57e36b86848213 0x24420bec2710b05)) (q (w 0x57c4cf81ab8cd2 0x14520f7ce811346 0x8c43ef42158cb2 0x205c3bd4221821e) (w 0x7be4fa81ef0ada 0x27e2137c3830651 0x11ec570427181fe 0x1b2213dc3850e26)))) (q (q (q (w 0x1974191429f9192 0xcc442c80dc8677 0xe3632f832286ff 0x4f21cbca3d18b9) (w 0xcc413c81f7092a 0x42c1c187de827b 0x3fc18083208737 0xf662e9890a87af)) (q (w 0x225404c80ab1059 0x12ac0ed8b308133 0x1aa4407885d10aa 0xc4041839b06ae) (w 0x76e198802f0d22 0x22a41ab83970ff1 0x26424880ff1232 0x242c0ed80dd0f4a))) (q (q (w 0x2b204cc6950662 0x26402880530e8e 0x1e940ab80ac8133 0x19a404c807f0116) (w 0x297a04cc1ef13ea 0x3760b380e112aa 0x5143d2810f007d 0x14d40e480dd027e)) (q (w 0x28541c8885510e6 0x7bc04c86690662 0x22b4784403f93ea 0x76e33480ac81bb) (w 0x2da21cbc1130559 0x19a433188550392 0x27d41cb8b1b0b22 0x42c089885d01c2))))) (q (q (q (q (w 0x143c5db439783de 0x24343b284d50722 0xe4633486950b16 0x246212dc81504b5) (w 0x5aa1f6c90b0952 0x1bc05e446b8662 0x2154407818905b2 0x1f1c58d871b1232)) (q (w 0x7dc10085971662 0x14b41f6846b0382 0x3a2c58a40bd9216 0x70440784ab00de) (w 0x244c05e84950156 0x14b46d786651216 0x160c33483d90722 0xfc1cb8669105a))) (q (q (w 0xfe0f789f50132 0xcc40898109026d 0x1c4c13d847e8133 0x224404c8c4f017b) (w 0xcc401f88c3070a 0xfe0f7858b13ea 0x9e422e83310179 0x58406b80fa817b)) (q (w 0x98c17f868f06aa 0x6c44f083db14b2 0xe0c0fb839b0876 0x35e13c83310216) (w 0x4fc0a2820d0f41 0x15fc6098b6081f7 0x22437587a08213 0xcc407d816100fa)))) (q (q (q (w 0x58613c88e281f7 0x9fc18f83d304cd 0x3fc3d086c302c2 0xcc42df80fb021e) (w 0x13ac48640fb84f2 0x1ef451a81618cd2 0x146a0c4c25b0b2e 0x1664399420d84f2)) (q (w 0x70412d818901c2 0x83604a820c8313 0x217407d82010312 0x117405e88c301ae) (w 0x8a424940bd8b16 0x7bc01f89f5017a 0xeec3478a3281af 0x15d4661817f084e))) (q (q (w 0x137406f85e50f6e 0x1f437a8019027e 0xcc417b8a6f01ae 0x7bc05e820d0db6) (w 0x42200cc9f5007e 0x2ac2f2835710ba 0x64007810f0876 0x27d405e838f1186)) (q (w 0x7bc2c5803f08ba 0x1a0472d400f989e 0x256200cc00f0662 0xb0a01fc13f028a) (w 0x1b040b48761009a 0x1cea05ec3d307aa 0x85436440d782be 0x2784198816b07aa))))))) (q (q (q (q (q (q (w 0x9fc06b861d0672 0x3ee087815f1182 0x134457285e10901 0x157c4b784950956) (w 0xc40158159103e 0x3ec041837f0116 0x14d446083570b16 0x72417283851186)) (q (w 0xe0c433857f110e 0xa7a015c00b02be 0x1e5c0b383d5005e 0x2784198810f0056) (w 0x9fc06b861d0672 0x1b22015c15f1182 0x114461780bd0cae 0x5fc06f802b007e))) (q (q (w 0xcc42bf857505ca 0xce44f083250706 0x230413f80d70c3a 0x27d400c81ef02be) (w 0xcc4138402b801e 0xc651a86d4805f 0x1ef2041c2891381 0x1c4c46140bd8062)) (q (w 0xb9206bc51f0a5a 0x37e0af88c304f6 0x25bc03f8a6d14f9 0xac19882711182) (w 0x640af800f05ca 0x2c5a07dc9f50016 0xc8c02f88d30cbe 0x1ef401881670e66)))) (q (q (q (w 0x3ec21584a90106 0x37c4e08331028a 0x219c2bf88870392 0xac04c8981027a) (w 0x27d400c815f03de 0x8842284031801e 0x57c46082e50062 0x9c44fa800f0032)) (q (w 0x2562018c3310056 0xbe110815f005e 0x25bc5368c0b0889 0x15d400580131182) (w 0x12ac05e858e80bf 0x70406f815b00be 0x35c01780ab103e 0x7bc01580991302))) (q (q (w 0x57c4608031092a 0xc600789f50032 0x59c029838d0a11 0xbc0a2803100a7) (w 0x27d400780190056 0x514029400f8662 0x1f1c3c28cd48033 0x221c255802b8b1e)) (q (w 0x207c2bf896f03ca 0x246c03b807f13fa 0xc61b58b4e805f 0x1e140fa8ccd103d) (w 0x353c01887c710ce 0x34dc46140318382 0x221c1d4803080a7 0xbc0b180530afe))))) (q (q (q (q (w 0x28a40a2800f126a 0xbe1f180191236 0x207c0488a6d19ed 0x126c25484af12de) (w 0x33543c18a3d0b26 0x15fc172888703aa 0x246c005801304f2 0x3c49a89c105ae)) (q (w 0xbc1f180191452 0x135466382e48027 0x1ad42fb82e4805f 0x147c29688c30d0e) (w 0x26042b6899f0026 0x3352009c3e3005e 0x270416b84a91482 0x376c007402f83aa))) (q (q (w 0x14e33489188063 0x379202fc66b00ad 0x3e018800f000e 0x21fc43081c51031) (w 0x1c70540319826 0x20e335891280ff 0x21ca04cc9eb1565 0x1f42c140ab8ce6)) (q (w 0x2f618d858280fb 0x22da06bc66b10d5 0x3c5a06fc007027e 0x100c4b840fb800e) (w 0x4f6201890a8213 0x5661b885350d3d 0x23fc15280ad1235 0x160a0adcd5f0f4a)))) (q (q (q (w 0xa9472e415f84da 0x56c33488ff02b6 0x154c2a1801682cf 0x14040ab80dc82d7) (w 0x67c244865081bb 0x1b6c6cb86111c52 0x3bcc1ce899a82ff 0x67c36d86110aea)) (q (w 0x1ffc47441899162 0x1c4cf88b1077e 0x5fc6568238838b 0x1b2432a81891162) (w 0x62636d8611038a 0x71636d89e107c1 0x7be2e185cd1355 0x2c1c43f81cd107d))) (q (q (w 0x7740ea884c841b 0x1f5471b883e842b 0x8a6335888a8443 0x212a11cc47d1095) (w 0x19ac431425b9d52 0x8a6114888084c7 0x32b4715822f0f49 0x167c7668cf51676)) (q (w 0xdc44a89d1101a 0xde4e8880d1d5e 0x244401b851f1ded 0x1ad448d86cf0d9a) (w 0xd5c3438c2114a2 0x15d42bd8248806f 0x974136c5f704cf 0x1652138c8370752)))))) (q (q (q (q (q (w 0xa7e0ea8d671212 0x24440ea8271006d 0x20dc1d4825d0ada 0x9c66f2890e806f) (w 0x15fc43981cf1b49 0x199c48784a9189e 0x78c63142c38b9a 0xb6648d8d8f120a)) (q (w 0x28d45e8864309d9 0x19e43f687e30e1e 0x199448982d901ea 0x14b448d85cd0cc6) (w 0x243448d82c30a3e 0x273403b82bc8587 0x6f40d381a30726 0x1ad215ec0a703ea))) (q (q (w 0x42c0cb80d31506 0x2cc060800b112a 0x7d4726846d08e2 0xbac53b8077014e) (w 0x2cc06081bf02ea 0x29c0a181f500ee 0x15dc2be8da3057a 0x7d445540c1912a)) (q (w 0x5cc3d240d38286 0x3044e681a301a6 0x368c05381f5112a 0x30656b85770afa) (w 0x368a069c45303f1 0x13f20bac5590a8e 0x7607080ed003a 0x244a0cbc51f1789)))) (q (q (q (w 0x9e449841bf800e 0xaf60fa8c7e83f3 0xde2012c1170049 0x13142fd42d9889e) (w 0xb9e1df82e685d7 0x10ba132c3bf04c9 0x3c418431b9846 0xc9604b86b0863f)) (q (w 0x307a198c5d70c1d 0x73465243398baa 0x85e10b8cee86ab 0xc5a1bcc5d5177d) (w 0x1594102431783d2 0xdfe1b289fe840b 0x3521c6c76b085d 0x1b344ef40d583ea))) (q (q (w 0xc3e0f1830e871f 0x160a013c0f3004d 0xba42c140f38682 0xbb6176858285d3) (w 0x160a0d8c1b10b05 0xbd42c142df85be 0xbde17b858285eb 0x160a19ec33d0b05)) (q (w 0xbe42c1432f865e 0xb8e171858285f3 0x160a170c2e10b05 0x24c2c1408f811e) (w 0x25604a85828127 0x160a044c0890b05 0x89c2c140818102 0x9061208582844f))))) (q (q (q (q (w 0x160a121c2430b05 0x8942c14245848a 0x8ae1158582844b 0x160a046c08d0b05) (w 0xcdc2c14335866a 0x9a61348582866f 0x2d02135c26b0b05 0x93c1194341849e)) (q (w 0xbf612782fc8467 0xd1a04dc24f0135 0x93c1a14347849e 0x93e12783448687) (w 0x16a21a2c5230b21 0x198c0eb4391816a 0x307476743938cd6 0xe4c3cf8d970f66))) (q (q (w 0x116c22883ef0f42 0xa74119439388ae 0x1a021cbc5a50b52 0x254221439b81e6) (w 0xefe07783e48777 0xc4e5978ac90625 0x27ac18982191655 0xade15b83408627)) (q (w 0x16da1c9c2790725 0x1e84308827907de 0x1f921e9c79f07e6 0xdac01043d583c6) (w 0xe9c43b8dde8043 0xf9642789e687b3 0xfb64da80071349 0x1c42082a51259)))) (q (q (q (w 0xbb4171828087df 0x269c2548e4287e7 0x109e1e3899f1382 0x164a21dcec114c1) (w 0x25422244518942 0x115e2fb89a688a7 0x1354204811709f9 0x113e2278bef1302)) (q (w 0x116e2f684070b59 0x1176065804d018d 0x120414d80350465 0x46413740358b56) (w 0xb6016809a84df 0x59a14dc0b504dd 0xd846bd416780fa 0x2cf41128bf088d7))) (q (q (w 0x30fc1c9446d8bee 0x167c310848d035e 0x1ae40d7c41916b2 0x22cc654447b82ae) (w 0x11fe086817688fb 0x261c23f857b1335 0x13546638977107e 0x25dc41f8987021a)) (q (w 0x15ec47284f888ff 0x124e1d48b5a8913 0x1c4cb86731221 0x1a0224fc99f092b) (w 0xa845c644a58686 0x23fc5f6892b0312 0x11bc35b42a189aa 0x71c0b7818e895b)))))))) (q (q (q (q (q (q (q (w 0x12be162826a82df 0x107620e82450b79 0x321a206c40d0d51 0x8ac38444b798d2) (w 0x1fcc21f44bb8b3e 0x134620d8944897b 0x1a0226bcc9701a1 0x55c0d744d9867a)) (q (w 0x1354077816689eb 0x2004119400b8016 0x8ce1ff8f0a82cf 0x43e08782270651) (w 0x3102113c6ad0701 0x45c1c9438185ae 0x61a27ec40b1cc2 0x61e00384d51dd2))) (q (q (w 0x57a281c04f1dd1 0x12b2287c17d1c06 0x266c2f88649071e 0x15ec45886110aea) (w 0x38bc2ba899a895b 0x32744588c0f0af6 0x14460c485108a27 0x1abc369846f0c49)) (q (w 0x145634385f11c5e 0x327433284ad132d 0x320446c44ad9342 0x17ac2ba879b08ea) (w 0x34dc2ed857b1932 0x1076308841c88eb 0x14414081b102f9 0xe7c69240518482)))) (q (q (q (w 0x39e42aa8b648a37 0x29840fc8a7a8a4f 0x7e617885eb1c66 0x280a178c2431ba9) (w 0x3a2414c8575085a 0x5c00d8392885b 0xbf432740118022 0x194a00dc6270be6)) (q (w 0x16b2176c5ef05da 0x39e42f682fd816a 0x151e2ba80108a73 0x193a028c05104d1) (w 0x8942d3454d8bea 0x2241c9454f8bf2 0x5f22b0c07d0ab3 0x20c214bc297053a))) (q (q (w 0x244448589190586 0x73c76d429d8cee 0xb0e493883310ea 0x11322b7cd8d12d1) (w 0x139402145739cbe 0xa161428d848087 0x203c43981750181 0x15e400840c190aa)) (q (w 0x20a44dc45818b02 0x16260f188308b07 0xb8c028855902f9 0xf5c08587c306ea) (w 0x13a22acc0b5066a 0x13a66388ec51d3e 0x163e4d086cd0959 0x422ccc6731219))))) (q (q (q (q (w 0xf7a2cdc5750be2 0xe2c0fb82e9002a 0x167636880ef077e 0xf6c17482df0785) (w 0x393a1e0c3c103d6 0xf0e29185310d2e 0x422d2c1f715dd 0x1b342bd8575082a)) (q (w 0x12842ca44158d0e 0xa7c2b983d08b57 0x1dc472483ad0746 0x1fb43c28d350b56) (w 0x1fac51e8723000a 0x191c0138e108b63 0x1c8c2d58d35165a 0x28f41618875039e))) (q (q (w 0x1f8c51a80050fd6 0xb0e41980f50cf2 0x384403a81d10a39 0x14013894d024e) (w 0x1d607a8283045a 0xeda0e8c1d50b61 0x16b42d383f50cba 0xede13c8324845b)) (q (w 0x143a2dbc13f0725 0x13a202dc15f00b6 0x1f8c51a891d0922 0x3a240ba8cb889d3) (w 0x5d6535883109d2 0x16f644481cf1091 0x3a242ba8e3d0021 0x16fe13c86d10d0e)))) (q (q (q (w 0x3a242ba8e2f0021 0xd2a2e6c2790da2 0x73c76585ab0e46 0x1fac51e87ed0e5e) (w 0xbd4049817c8bab 0xe0c19783c08127 0x396434d86e28783 0x124404a83bf02fa)) (q (w 0xf1c41889111472 0x4a476f43bf84f2 0x13242bc82068baf 0xe7432887ad0022) (w 0x185c394827f0c32 0x81e1c1800f0db6 0x24743438d290181 0xf451e87db1966))) (q (q (w 0x1fa40e8861b0e1e 0x167c3f687e30fd6 0x24444188eaf19da 0x242c48a89051232) (w 0xa72060c1db0cd2 0x3404060814b0cd2 0x19a448540c18cee 0x31bc2b680c083a3)) (q (w 0x9fe2b081688183 0x2541dd840501b9 0x37676482450832 0x2cfc1e9822b11b9) (w 0x153c008828109b6 0x90c122859f1676 0x35a40d5422b9d92 0x374751822b1e26)))))) (q (q (q (q (q (w 0xeee35c859f195a 0x15d42bd8a7d0491 0x14f2202c419012a 0x76c06082790776) (w 0x15b463740c198de 0x3262060c0c10777 0x202c27344c994f6 0x1fdc3878a4b0616)) (q (w 0x2444248869d0ff6 0x167c789866906ca 0x14f40ed80c10992 0x31bc0ed80c11962) (w 0x72463640c18776 0x131c4398601058a 0x303c2da83dd10aa 0x1b442ce857f1126))) (q (q (w 0xa7448e84a901de 0x9e448c890b1d5e 0x144a185c0c103b6 0x76c18589a10da2) (w 0x3bb433c430b8182 0x24644858eaf0952 0x19a4488830b0a5a 0x15d4130855c8617)) (q (w 0x9e46078a171c5e 0x2474130c6d10af6 0xf7633481db0182 0xbd44a4829110e5) (w 0x383c2cb880f039e 0x5843168a350f7a 0x2aac1ab81750cf2 0x29ac41888551d8a)))) (q (q (q (w 0x257c13c86b90cee 0x101406084330d2a 0xf74334852d03b6 0x19a412e81ab0616) (w 0x15d42bd801082c3 0x3b1c1df817e82eb 0x35341ce817517aa 0x1b6c32585e104f2)) (q (w 0x5840c482f70c22 0xeec33480c103b6 0x58635583288183 0xa040bfc61d1aad) (w 0xcec17f81b107a6 0x27cc15c879d021e 0xcd435c837d0216 0x167c05a8b388313))) (q (q (w 0x7742cb87bd146a 0x12a40c48855098e 0x230c48289111216 0x30448c81db04f2) (w 0x32b41154189853a 0x9e4115c6b90b3e 0x24740ed81890523 0x11dc68983288313)) (q (w 0x2d42d385a91a56 0xfd446a429d8b3e 0x2d42d385a90bc2 0xae648884910b3e) (w 0x3040ed81890d2a 0x1b3428a85468313 0xbfc19042f58af6 0x2d41788d2b0502))))) (q (q (q (q (w 0xc2e13c859f060e 0x62417a82b91239 0x62606081db04f2 0x62215cc2ff05a5) (w 0xf4a0c4cc6f0cd2 0xbc46568281045e 0xc1c05a8d3b11ba 0x8be20e86b90b3e)) (q (w 0x34ac23b87ef0651 0x167c05a85a70b52 0x76c0608189065e 0x32b423b83048643) (w 0x167c05a85a70b52 0xe740ba43058642 0xbdc190c6db0c22 0x3040c48305077f))) (q (q (w 0x31bc2b68c6f03b6 0x39bc3fa40c1855a 0x16c433c418994aa 0x315a156c1d50b9e) (w 0x10da182c1ad041a 0x2ca42ea43d39ae6 0x143f6872f039e 0x15fc2df884c87bb)) (q (w 0x247461d8830883b 0x212469a83dc886f 0x6b43f58a3d0b7a 0x136e07484ea87bb) (w 0x1ae448282ad16d1 0x98448889150182 0xffc1b444e783b6 0x1634008890b0936)))) (q (q (q (w 0x12442bd85750512 0x76c48884e7123a 0x173c33c87eb147a 0xb0a273c6690182) (w 0x6b415683dd04c2 0x3042e7867903b6 0xab65b3891509ce 0x19e44188a6b09d1)) (q (w 0x30415686950b9e 0x365418242ad89ce 0xab448842c385ae 0x622029c0530cd2) (w 0x2e4c38082830a6e 0x49c03387850e1e 0x276c59687ed0242 0x14a033c1cf0cf2))) (q (q (w 0x167c59d40538ada 0x14e0298c6e824f 0x75474c8037079d 0x173c33c87ed0f0a) (w 0x1ae44888b6905ae 0x14c46186690182 0xde029800f0a7a 0x6262c8851f08ad)) (q (w 0x26dc54f84850961 0xa14145828f0f4e 0x20fc43f8305158a 0x1d3439782d7128e) (w 0x83449e87e90fb6 0x173c33c87ed0f0a 0x16ac3918d08850b 0xa3e0e7828b9a6a))))))) (q (q (q (q (q (q (w 0x1fac1ab8a3d0311 0x19dc10686791d32 0x318c49241898b9e 0x20ac43a81cf024e) (w 0x15fc133827b0312 0xdc02980c10d72 0x1184142418983b6 0x3044cc857f04ce)) (q (w 0x24aa01bc189006e 0x76c0c4803704c2 0x173c77b40379e26 0x2c7c0e788328313) (w 0xab60728b52850b 0x2da20c4c52d0311 0x3c48283dd83aa 0x62635c81890cd2))) (q (q (w 0x2da222bc5cf0ac5 0x115c2c88831039e 0x14c01b81890a5a 0x6ac33486b90182) (w 0x14e04d82b2806f 0x34aa01bc56d006d 0x40c45441898dbe 0x115e17f8bb28207)) (q (w 0x2462242c66910a9 0x40a01bc669006e 0xdc48741038706 0x2e4a01bc6690cce) (w 0x14dc0718d7500c2 0x3a743c28d6d00ce 0x19e43f6872f03c6 0x191a258c3d506c2)))) (q (q (q (w 0x38c5c987031af2 0x3a740a989db00c2 0xd142d587ed0e5e 0x173c33c87eb147a) (w 0x13a62988ac289cf 0x16ac1a2834b09cd 0x13a43f6872f1d3a 0x173c33c87eb147a)) (q (w 0xdc48644e7839e 0x144e22485e8806f 0xd0201bc669006d 0x3b242cf82030c3a) (w 0xd521a0c3ff16b2 0x35ac3b8451585ae 0x13b229ec7231b02 0x362c001854787f2))) (q (q (w 0x1402484630272 0x1f8c51a87730e42 0xfe2024c7eb147a 0x3a426d84ed0a56) (w 0xe3f18a350006 0x12438080470365 0x28f429e87ed0e7a 0x10bc48a80050fd6)) (q (w 0x11c000823e808f 0x63a089150eae 0x11e4d08897132d 0x87418484630a8d) (w 0x1fb43a6800104a6 0xc0b887e3146a 0x14dc3b980050a7a 0x19e43f58a3d0e46))))) (q (q (q (q (w 0x3040ea87e506c6 0xe8c1d687570e62 0x23ac5ea4001922a 0x1f9c44b89708007) (w 0x12606085d3006e 0x40248cb103b5 0xdc33280470006 0xdca000c42f073e)) (q (w 0x75451e87e50f12 0xdc33c84ad0fd6 0x6ce1db80488273 0xdc46d86cd0272) (w 0xe7c77d87750002 0x1f92000c3a3122a 0x227209cc58f03aa 0x4e42e4804703aa))) (q (q (w 0x30401b83610436 0x16441ab8196808f 0x1fac0ea8a3d0fca 0xdc3668679095a) (w 0x402388db0366 0x12c2000c39f006e 0x30401b858f000a 0xc65880ac808f)) (q (w 0xdc02385c90092 0x11e060842f122a 0xf441ab8d371239 0xdc33c87ed0f0a) (w 0x32c44d64139839a 0x17240248003064a 0x9e400080470272 0x10bc1cf80370182)))) (q (q (q (w 0x10bc5b3890e8003 0x9e423a40018002 0x27d4001c91d006e 0x242a000c001085e) (w 0x2ff2023c0ad1962 0x174c023404986ca 0x1fac51e8d4e808f 0x32c448941398cf2)) (q (w 0x11c09c41979216 0x45b380c1006e 0xf8209cc91104ba 0x76c0d9c19f1752) (w 0x1f8c21b89eb03ee 0x1a541cf82790cf2 0x1b6c21988550a5a 0x3040238037120a))) (q (q (w 0x4543f1421d806e 0x8fe0e78c22822b 0x8fc18fc31f1209 0x11c33c87eb147a) (w 0x2d9c01b80c1043a 0x663780010272 0x4023c5111255 0x1a7a000c0370272)) (q (w 0x14b44f58cdd0162 0x1a7c01484668163 0x14b44f58bbb19ba 0xeec33480008053) (w 0xf3c1ee89108003 0x1ae433c87ed0f0a 0x241410ec0010273 0x7040d980ac847f)))))) (q (q (q (q (q (w 0x1fac4f58a3d0b22 0x1b6c13c86790fc6 0x8fc288852d006e 0x19a401b821d0006) (w 0xd5c69b8036815b 0x19e43f687850796 0xe001891d0002 0x241400a89d50a99)) (q (w 0xdc13c858d0936 0x15ec00886c70d86 0x11c29685630aea 0x401b80030272) (w 0x27a415b4001815a 0x19a40004003979e 0x61dd866713ea 0x174c2e48197006d))) (q (q (w 0x9740608001002b 0x5600a80c08003 0x2023c5ed02e9 0x7dc5ab40018cd2) (w 0x241436d8437022a 0x4162803710aa 0xd7c34e40ad8d2a 0x2c6419c8698822b)) (q (w 0x4e629689eb1732 0x1c0476b81231941 0x132448e4175800a 0x9740ed80371962) (w 0x4e43f141978cd2 0x4e616382cf0cf2 0x10cc33c80030159 0x30400081970272)))) (q (q (q (w 0x601b81db0c52 0x4001c047055d 0xdc4fa81db0c22 0x60d586690cce) (w 0x2001c6110005 0xeec334825d002a 0x561d188ec8003 0x633480011219)) (q (w 0x1b642b384c10021 0x3bbc1a540478c22 0x1fb43978ac71ad6 0x1fac51e81cf068a) (w 0x73c3f680711ce6 0x1ab400c8136815b 0xb7200cc7650226 0x293c133406d80da))) (q (q (w 0x29244728eb08183 0x4209bc5c1155a 0x17dc77f41398a86 0x102469c41978492) (w 0x47608e88ec8367 0x8761e38669063d 0x2d7c29a829b10a9 0x1d2211fc1cf065e)) (q (w 0x4640d883230676 0x9e4197826f0706 0x178405a8c7a8363 0x215429a824993de) (w 0x914211823f0362 0x9242cb41b18002 0x14d43ac8854847f 0x73c0d8823f0a3e))))) (q (q (q (q (w 0x244448e88730952 0xcbc00084d51216 0x29b45458bc88363 0x9e42bd847d0aea) (w 0x27ac51e811c847f 0x1fac1d183ad0f0a 0x19e445a87ed0fc6 0x21cc1b281d5023b)) (q (w 0x1448a890b120a 0x384471f8b92848b 0x14dc07880e30e5e 0x39ec03387ed059e) (w 0x19e0f1867907aa 0x1f941e783ad06b9 0x35ac226877117a6 0x1e142e983451702))) (q (q (w 0x1fac51e8eef0fda 0x16ac5d242498772 0x9be1a282d709d2 0x349a14dc1291d79) (w 0x318c48c42af8392 0x241462681d5056f 0x1ae4488891d16d2 0x15d4008856d0002)) (q (w 0x2c2400042c78af6 0xb1e33482c685bb 0x9e462686d10859 0x41638f130647) (w 0xb1e2bd85750022 0x211215bc1cf056d 0x20fc4138833118a 0xce673c8b64864b)))) (q (q (q (w 0x3abc122433b81c2 0xb1c1a2c6691222 0xd2e2b6857f0856 0x244412282d90b8d) (w 0x41a582458cd2 0x15d4008857f0ada 0xd2e163842b0af6 0x1774012813f0de9)) (q (w 0x15d42bd8c6110aa 0xd76000856d1222 0x2154047802502b5 0xd740e981c9101e) (w 0x2da44188a390016 0x426a86b91222 0xb1c2ba857b0ada 0x16da0adc34b078e))) (q (q (w 0x56a1aec5dd004a 0xadc5b4415b8cd2 0x19a42b686b91222 0x76a0adc15b056f) (w 0x56e1a5815b077e 0x215a08ec3650239 0x331a08ec11d18c2 0xc921a5c4d50226)) (q (w 0xd2c2bf856d056e 0x15ec2ba801102b6 0x15d400885390002 0xade000815b0af6) (w 0x87615b815b0439 0x15b448c81b103b5 0xb1c34a842b0afe 0x19a410e82b702b6))))))))) (q (q (q (q (q (q (q (q (w 0x15ec2ba80110a72 0x33aa0adc15b0002 0x33c427c886501c2 0x16444e189330a3e) (w 0x1fb438784d518c6 0x174c33c87eb147a 0x215a0d8c00102b6 0x7540e4893719e2)) (q (w 0x2cdc6788214843b 0x1ae40d8821d163e 0x24ca0d8c57f0002 0x1463188850492) (w 0x19e43f487db0ade 0x215a10ec5d30856 0x9260ea81c90c6e 0x92458f86370429))) (q (q (w 0x435c81b1043a 0x15ec2ba80110afe 0x11dc65e41b182b6 0x2194343801d06ae) (w 0x270c442893310a6 0x39ac6318e9d01da 0x1fb439780050002 0x19e43f487db0ade)) (q (w 0xa1200ec5d30856 0x87400e424983c6 0x1ae40d883250492 0x15fc2b6800109aa) (w 0x56c2bd85750022 0x270c2a98338803b 0x39ac631821d01c2 0x741a583250492)))) (q (q (q (w 0x15fc2b680010d72 0x56c2bd85750022 0x318c19189c2803b 0x15ec2ba80110002) (w 0x23942d141b1803a 0xc8c59b81c910d2 0x15ec2ba80110d72 0x21241578826843b)) (q (w 0x15fc00081b1043a 0x168c43241b1803a 0x164463088450a3e 0x15ec2ba800118c6) (w 0x174c33c87eb147a 0x3ad210ec1b102b6 0x42bd84d511ca 0x163428f8a24850b))) (q (q (w 0x2212157c8650952 0xade0e4853518ba 0x426a8285055d 0x87415b85750af6) (w 0x19e43f58a3d0362 0x6c62bf815b0ba6 0x12a416883c30619 0x6c4751421d96a2)) (q (w 0x270c64788648363 0x47358c6301da 0x73c75385bc850b 0x52c000828503b2) (w 0x69c1a98518850b 0x22042cf831306ae 0xce40a68105043a 0x16341fa84a909aa))))) (q (q (q (q (w 0x229405388e51596 0x201c42684a918c6 0xa140568aad110a 0x15bc0d8807118be) (w 0x1c3c5bc8a3d0fb6 0x1fb43f187eb0fd2 0x15fc0008679000a 0x10ac2bd85750022)) (q (w 0x2b600e815b0ba6 0x53608c83830249 0x2b40d8c34b1d45 0x42bd85750022) (w 0x270c2de8c62843b 0x38428f8338850b 0x4157ce6b0b22 0x1fac51e85750af6))) (q (q (w 0x56c2e9821d0cf2 0x21344728706856f 0xa145fb82b7039e 0x19e473c87eb147a) (w 0x2b41a5827b043a 0x442bf8001003a 0x56c2e9857b0aea 0x446268f12803b)) (q (w 0x2b6000857b0aea 0x168c08e421d803a 0x1fac51e85910a3e 0x19e43f189eb0b06) (w 0x74626815b0ba6 0x42bd85750022 0xd945e987e4823b 0x21d408e883284f7)))) (q (q (q (w 0x1dc43e4827304f6 0x11842bf85830eaa 0x4400e8c4d0c52 0x14000857b0aea) (w 0x165424e87e313d6 0x1fac51e85910a46 0x8740ad85d30cf2 0x135475a8484823b)) (q (w 0x164428f8c610002 0x174c33c87eb147a 0x6cc132427382b6 0x117405d809b005a) (w 0x7ec05380bb818e 0x209440182fb05d6 0x12ac28f811d04e6 0x16542c88c610936))) (q (q (w 0x15d4008857f0002 0x28f400e842b0af6 0x56c2e986790fd6 0x3024179411d843a) (w 0x4341a789fb04ee 0x215c26280a70aaa 0x345c0e481d51022 0x8520d9c1c10022)) (q (w 0x440d98b1f0b66 0x6cc10688328367 0x19cc16c88628367 0x9ce00081c910aa) (w 0x1634286849d06f1 0x28240ac818506de 0x17fc139884d0a6a 0x11842bf800109aa)))))) (q (q (q (q (q (w 0x18a42bd85750022 0x1f8c4f587ed0e1e 0x174c33c87eb147a 0x2ea0acc01d02b6) (w 0xbec17580a70aaa 0x7244018825098a 0x6cc0ac88271a2e 0x28f410e811d0382)) (q (w 0x15b435c86790fd6 0x56c2e9842b0afe 0x15d4008801d189a 0x6c400280010af6) (w 0x42bd85750022 0x14c0168bcc8177 0xbac053855508ba 0x201c42684c505f6))) (q (q (w 0x7040ec81cf0492 0x317c157814b0022 0x2ec33c87eb147a 0x15ec00086b9003a) (w 0x174c215857f0aea 0x33c4430401d82b6 0xb61b283631342 0x163c1bf80e1198d)) (q (w 0x24ac016893d133a 0x1fb43c287e309aa 0x15d4008834b0cf2 0x56c2e980010af6) (w 0x1422016c56d003a 0xa8403b803300aa 0x2fb43f982010f72 0x13dc40c8111021a)))) (q (q (q (w 0x267473c8975198e 0x13541e383230a22 0x2de43f6874d0856 0x19e43f487db0fd6) (w 0x42bd85750022 0x15b400e815b0ba6 0x71c23f88608067 0x20fc019892b005a)) (q (w 0x21fc00084e30a02 0xb62bf856d003a 0x384076852710c1 0x15d400880011cd6) (w 0x740ad802d0af6 0x4a448840338ada 0x21fc070815100a7 0xce42b680710afe))) (q (q (w 0xcc0e188610aaa 0x15ec2ba80110002 0x1fb4397857f10fe 0x56c2e9802d0cf2) (w 0x54a019c56d003a 0x1c42bf887f00a6 0xb433c87ed0e5e 0x15b400e815b0ba6)) (q (w 0x21840a6881880a7 0x7340e181cb1256 0xb401980530382 0x15b4000801d10fe) (w 0x15ec2ba80110afe 0x21245278838803b 0x135416e8970805b 0x15ec2ba80110002))))) (q (q (q (q (w 0x16cc0084033803a 0x3a8c000857b0aea 0x1cdc228816e80a7 0x27fc0c583ad0f7a) (w 0x2ee29a8365117e 0x401684050065 0x742bd85750022 0xcc2bf83448067)) (q (w 0x3a8a019c56d03b6 0xce0ed8033080a 0x25c4088c0951e19 0x914000411d805a) (w 0x15d4008857f0ada 0x15d400881110af6 0x20e2088c0010af6 0x474088814d812e))) (q (q (w 0x440008033189a 0xce00e857b0aea 0x360c6a885070979 0xb419181088223) (w 0x15ec2ba80110002 0x740e8411d803a 0x357c088839282b3 0xd740ac83fd012a)) (q (w 0x15b4000800b01de 0x1a542bd85750022 0x2e019811d1d46 0x13542018b0912e1) (w 0x742bd85750022 0x318442d40338002 0x15ec2ba80110c6e 0x1f9a077c001003a)))) (q (q (q (w 0x3bc019411185b2 0x1df2019c0010806 0x14c22388250132 0x20cc1b28839149e) (w 0x740058033005a 0x42bd85750022 0x400e814c8017 0x422005c0330016)) (q (w 0x440058323003a 0x2e000857b0aea 0x4005840301dd 0x72443a400b9d46) (w 0x216a016c21510ae 0x1ae460d81c90bfe 0x15d4008801d09aa 0xe4a019c0010af6))) (q (q (w 0xacc0b180a30202 0x12fc21f841b0a0e 0xff42ef8c130122 0x442bf80010066) (w 0xce0e0857b0aea 0x321c21f804f0725 0x8fc5458025009f 0xff44018825097e)) (q (w 0x209c41c81d30392 0x15fc000800b0066 0x742bd85750022 0x29b43f989508017) (w 0x207427b811908d2 0x1d8c52783fd198e 0x1354005834b1072 0x15d4008856d0002))))))) (q (q (q (q (q (q (w 0x2e13c801d0af6 0x276c08f8ba103b5 0x164428f84ff01c2 0x2c33c87eb147a) (w 0x15ec2ba801107fa 0x262406840258002 0x12c046846f09f2 0x10645d08443087a)) (q (w 0xce13c83fd09aa 0x940198097026d 0x440008159149e 0x2c0a5857b0aea) (w 0x25c4626896c804b 0x19c258836505ae 0x12e4b4893b0002 0x12c029c11114e5))) (q (q (w 0x4435c8c1b124a 0x2c00e857b0aea 0x304433c404b8002 0x4012804b00cf) (w 0x167c12583968123 0xff4527800b026e 0x42bd85750022 0x12c0488099812e)) (q (w 0x25c2025c001004a 0x444af84e70646 0x94025857b0aea 0x25a449d86b91836) (w 0x246000800b003a 0x6740ca826516d5 0xd424086550cba 0x39e42f683390152)))) (q (q (q (w 0x15ec2ba80110002 0x2b4556885b04f2 0x165428f849b0122 0x19e43f58a3d0b22) (w 0x94025800b003a 0x15d4008800100a6 0x19c01ac0250af6 0x9401a80990002)) (q (w 0x12fc4a840258002 0x155411f8ab91312 0x306c426880707fa 0x1ae40ec81e1039e) (w 0x15ec2ba80110afe 0x29b4027403584f2 0x13dc40e81190fe6 0x1d8c52783fd198e))) (q (q (w 0x2c01a802502b2 0x442b6800109aa 0x9e400e857b0aea 0x3434005c56d0356) (w 0x6dc0678170803b 0x2612012c0af0372 0x19bc48a40359b82 0x13e005891e8097)) (q (w 0x273a029ce3b19c1 0x28f444c40678952 0x2463bf87830e8a 0x2663438e3d04cd) (w 0x246c48f80a38d96 0x7fa054c52d123a 0x1d476540ad8c12 0x1e14397870f146a))))) (q (q (q (q (w 0x165461587c70f7a 0x55203ac1e301ea 0x384451a8745004e 0x3924187877d0efe) (w 0x9f43b886470ae6 0xc42057c0f503c6 0x1df47088a7f043e 0x29946b383d10a0a)) (q (w 0x128448486470ae6 0x15ca077c1e301ea 0x3341f387fd0942 0x3a5a066c27d16b6) (w 0x78c5ad83571442 0xa0c1d04109800e 0x1e14397870f02ea 0x30ac3e3806300d2))) (q (q (w 0x4460f180f50b2a 0x47607a81090952 0x4744de857f1105 0x42607a81090752) (w 0x1e1439781751c91 0x30ac3e3806300d2 0x78c07a84a90b2a 0x2a408489b5023b)) (q (w 0x4244da81110a3e 0x42605484a90a3e 0x3cc088c14302d1 0x208c42581e7011e) (w 0x3cc33f41379116 0x536365857f104e 0x26ba09bce17026e 0xd5c1ac8a2107a6)))) (q (q (q (w 0xf3c23583cd059a 0x1f1c3e087850fb6 0x7542ca80070d2a 0x14ac290851f026e) (w 0x37c13f41378952 0x5660f3814301e6 0xea40a6888b1096 0x10a09bc42b026e)) (q (w 0x1dfc3c18b11147a 0x15fc443404381f2 0x4dc0b1c9c902b7 0x5be08480050152) (w 0x1cc412f873d0049 0x1d5c241808f0f8e 0xb342b9881f053e 0x60c2c582c505b6))) (q (q (w 0x961b081d5136a 0x28f431d85ab0275 0x33543c087830fb6 0x9f45ad8361004a) (w 0x5c60ea84a90856 0xf34012c3590049 0x7540b88043079e 0x14ac290869502de)) (q (w 0x10ac0548137108e 0x56a021c109000a 0x2724021816f8752 0x140548109026e) (w 0x15cc30185508087 0x42600289151226 0x15cc532860b0aa1 0x246c0038108826f)))))) (q (q (q (q (q (w 0x2b413e813709c2 0x246a056c1e3000a 0x2b41d5866b037e 0x79c08840ad81ea) (w 0x21cc0ea83e68213 0x37c30185610212 0x1c418891301e6 0x12a4215866f1236)) (q (w 0x37e290852b015a 0x246c418815910e5 0x2b406f83ab0762 0x14ac29080430096) (w 0x1c48140438856 0x37e48c89c1015b 0x28ac48f40438086 0x1262088c91b0213))) (q (q (w 0x2ef406541379456 0x7a425f80a70f0a 0x165445d881f0f8e 0x120c25087e11c2e) (w 0x82c51a802682b3 0x392418783d90efa 0x1dc4323857314ca 0x9f429585211282)) (q (w 0x78c3da836101ea 0x5662bb8158804f 0x12840ac8075110d 0x25bc4da81e3004e) (w 0x1409b89c902de 0x31434040278222 0x101472e40759456 0x1d44e4896f108e)))) (q (q (q (w 0x9e0218111004e 0x332021c0070105 0x78c07a852b0a42 0x10c02580758756) (w 0x1d448d4043800a 0x10e0028043136a 0x19bc025c39b1061 0x37c01380431c26)) (q (w 0x15ec2cd8a12804f 0x1e1438782828087 0x3163378e9680eb 0x1c02180cd87d2) (w 0x19bc64c89c881bf 0x9c06f891b026f 0x147c09b40278a3e 0x17dc2c040df9236))) (q (q (w 0xd5c01289a7110e 0x1f1c3c283cd079e 0x255c2c583c70b2a 0x964e0896f0952) (w 0x147c012811d108d 0x27244da852b0a42 0x246c06f89c112de 0x15fc443891b0752)) (q (w 0x1bc2012ce131392 0x167c6ec846d05ca 0x23c239411d84f2 0xad4160881f108e) (w 0x7040f281e3083e 0x90c01285bb0b72 0x25bc0f7859f023a 0x9c2c583c70a3e))))) (q (q (q (q (w 0x3282012c0df1382 0x8ac4d540278e4a 0x246c13c80250ce6 0x19cc48c40259cb6) (w 0x33209bc9a9023b 0x9601280071456 0x258c0accc4d05c9 0x5c6012898102df)) (q (w 0x207c74684ab15f1 0xaa4306418592de 0x5c60b8891a832b 0x246a0cec1590a51) (w 0xb643f0416f82de 0x16ac51f8e488357 0x78c4da815b0752 0x260467888471382))) (q (q (w 0x1d0c29d891b0f16 0x255c4da81830d2a 0xb920d8c02502e2 0x27240d881b388c2) (w 0xcc42f08b4a8363 0x11ac1ac89d3059a 0x272434383cd079e 0x6de2ca87c70f0a)) (q (w 0x221c0dfc3a91235 0x1cec2d781b70afe 0x12a4678884703c6 0x26044e480c112de) (w 0x186c0cb41b79382 0x142c0db81ef0b3e 0x3044b781b10896 0x270401289811392)))) (q (q (q (w 0x5c648d866f02e2 0x9b450941979026 0x147c02f89850363 0x6de0128171032e) (w 0x1a544e28bc30131 0x11520e1cb750133 0x14243df84111622 0x161425481490b2a)) (q (w 0x162c23b8a1312e6 0x99c2d041c787ea 0x135464a8007038e 0x7540a6884a838f) (w 0x3a5c088414d83c6 0x1c0a681c70182 0x12a431c85948223 0x1f1c18e8c86829b))) (q (q (w 0x12a40a685950822 0x2c2c1fa8bb1029b 0x33c458581e319e2 0x3840e181111492) (w 0x33c464a8a7109fa 0x147c0b88197036e 0x26bc2e1897c8223 0x2ec42e184b8836f)) (q (w 0x28ac0e181b71492 0x1c0cb811116e6 0x9628f802502e2 0x7743ad80850f05) (w 0x4462f5864c810b 0x39e20b8c0851235 0x2b642bb81979986 0x221c26a8c9709ee)))))))) (q (q (q (q (q (q (w 0x219c0ac89c9181a 0x202468a814e8387 0x1a43c2872f00ea 0x165461588870f8e) (w 0x7744ab89b50afe 0xd8c24941c781da 0x15d40cb41cb81da 0x135427b8c97007e)) (q (w 0x65c0e38846832f 0x2724060896f0952 0x70e0e189c110ce 0x26ca0b8c17112dd) (w 0x1354080839311fe 0x255c4da8170838f 0x71c423808706c6 0x70c64b84f901c2))) (q (q (w 0x5c64c084d510ce 0xe4a0e1c08712dd 0x40626a810111fe 0x147c433852f02e1) (w 0x17f41ca4171804a 0x288436582670882 0x98a0e3c0071426 0x71c01a80070a5e)) (q (w 0x17c28f83c71026 0x147c40981c7006a 0x7360b88025078e 0x12da021c043038d) (w 0xe6c06888a11492 0x73426a8a71192e 0x147c0128171000e 0x34675a8846804b)))) (q (q (q (w 0xc0c128417189aa 0x4843198e10838f 0x28f46b58647038e 0x35fc3bf87830e8a) (w 0x1f82090c1e306ca 0x15ec2ba89611572 0x6fc09041c795e2 0x30aa0dfc957136a)) (q (w 0x6fc0b841cd8676 0x396a0dfc98112de 0x6fc44381d38afe 0x148c4c08867003e) (w 0x271c29685350a62 0x4aa0dfc0250a3e 0x5344b941db8aea 0x1c0ed89c5036e))) (q (q (w 0x29c40708c9507ea 0x6de538810d1062 0x220443c85c30299 0x124c0f3c827110a) (w 0x162c1068365000e 0x6dc68c81e683df 0x1c2c5820d03de 0x4340708c9507ea)) (q (w 0x6de64a8aa114e2 0xb4426849310a9 0x32540db8aa1078e 0xb61b28a7101c2) (w 0x19ec1fe82670ddd 0x6dc29a802c836f 0xf1c2c5851f192a 0x79e0f1814c805b))))) (q (q (q (q (w 0x170c0f3839b1091 0xb44b889ad1386 0x29c41fa80e1036e 0x1c2c5851f192a) (w 0x19cc248402d878e 0x14b40f7c05703cf 0x7fe01281bf005a 0x2a2100c007170d)) (q (w 0x26b425986730cd6 0xb40ff8983000e 0xf42016c025037e 0x1df42818ce3095e) (w 0x4140f18a7f0726 0x21ac073884b1d66 0x1a0460e80e101e6 0xd9426a8a71192e))) (q (q (w 0x147c29a81e70153 0x147c05480570a5a 0x14b40df802d004a 0x2a8443940a98a6a) (w 0x2c2c07081e30a82 0x3254538868101e6 0x2a402f8d1906ca 0x17e29681bf0a3e)) (q (w 0x2a63148bc30cf5 0x6fc016805f01f6 0xd945a64025804a 0x3a7468a402d83c6) (w 0x1f1c24e872f1de2 0xeb40f1801514ca 0x227200ac1210746 0xd9400a82cf0436)))) (q (q (q (w 0x560f18957136a 0x397402fcef30355 0x5444385791236 0x25bc72d802d1382) (w 0x219c00f84d501a2 0x31f200ac6951302 0xf1c252402d8686 0x14c429180150296)) (q (w 0x147c012852d0a6a 0x218c086884081a3 0x3ee60e826681e7 0x2132082cb7b1095) (w 0x34645508827021a 0x29c420380fb020a 0x5406881ef192a 0x14b429a85310a46))) (q (q (w 0x56012851f0d2a 0x1654068cd750f8d 0xb5c25480711cce 0x3044e0896f0ba2) (w 0x7ca060c1e302b2 0x14ec24e878b17a6 0x17440ca41218e86 0x128c5eb83e703e6)) (q (w 0x6561d8844908ca 0x26ac02f802f1235 0x654090850b12de 0x26d435d836106b2) (w 0x272427181e312ae 0x1c400a89c70182 0x2702017c02512de 0x78c5a6812180be)))))) (q (q (q (q (w 0x4820cac57712de 0x358464341218ba2 0x4940d384f706ce 0x4840c281e9014e) (w 0x113c56c819506ae 0xbc4438577156a 0x135427181e312de 0x544e389ab10ce)) (q (w 0x21c13c851f004a 0xb5c25481f2805f 0x271c06085288243 0xbe0178025002a) (w 0x2f8c3c1893d1381 0x38c40aa82190e5a 0xd8c0f1896f00e2 0x135c5d040c181da))) (q (q (w 0x13540a580c114e2 0x6744e040c18306 0x26ac043896f016e 0x147c01780ed0182) (w 0xbe00a89c7004a 0x3062cf85eb067d 0x174449e8357084d 0x1f6c3c180c11382)) (q (w 0x1c9c395872d146a 0x78c2c5896f10de 0x1b0437840c181ea 0x2d6476482bb1bb2) (w 0x14bc433858b078e 0xbc4c089ab0182 0x147c0128015138e 0x9e420a412584f2)))) (q (w 0x4944d580c11cb6 0xbc4c0852f10ce 0x147c0128015138e 0x181409d402f941a) (w 0x1f6c6cd863b1a1e 0x24f43be878114fe 0x7741b182d70952 0xc18b96))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,9408924972110090764340),(2,67),(3,2040039),(4,212945636025492529259076435972),(5,17114521721),(7,12953264180),(8,14631420108),(9,5172628524015820398903995317010484),(10,64984375030790033368424501),(11,119860593524871),(12,77682818931132251730288692),(13,23386858736340463184978859726896522857180858286121),(14,15436800121),(15,1135043459835043960),(16,20937876514619370264251867280196182036),(17,8744716073670656098356),(18,64984190459764303940984872),(19,240180014953576495066407682068),(20,1032479775828377674836450181164),(21,240188175866986725810546933791),(22,77078208564454390757761065),(23,614083243676008380653906599961),(24,1008893188419747873),(25,4685776425288286334341824205201448),(26,9371900838335818244189),(27,140203840405625),(28,959370085729984564),(30,15385147560759206092853),(31,9150553418602596302968),(33,631425893781104024329617899573),(34,8194885793540530675556662273974297),(35,1148550411634614478),(36,4612100385330791055392),(37,136892821864472),(39,118205956694070),(40,460569311695856328558663598120),(41,9335137998564366975140),(42,126457260597391),(43,116556286443604),(44,1144051210724032608),(45,8486398591398317195304),(46,59847953106111429574983815),(47,74962293187201911955824760),(51,7464241205069784993407111455580201),(54,18610672720312785016853357644136726537),(57,3210116310531607601177),(58,15975173130948329078804),(60,16711360564),(61,932355636938809479),(62,84121834545192),(63,136904231084128),(64,110510113611816),(65,15436079158),(66,172881056634355380324332343279085395582996),(67,136353737678968),(68,84121834528808),(70,110510113595432),(71,84122371432488),(72,794789545334485120562950823961),(73,7416460413525399052328),(74,110511187370024),(75,16174981321),(76,76473745650156121262899312),(77,7379382251952721133609),(81,9408979025202901606557),(84,136905371926652),(85,10604044318),(86,136905304703031),(87,10323037385189537887314687580033055724582859956249),(88,1032552009625782555438439956524),(90,11073388584),(91,279805582297348167637781389332),(92,126458064961591),(93,11419241678047238034227142746820902136955636260884),(94,140204444229672),(96,11327897821630668482766646553456081862117938143252),(98,17047535671),(100,72543482182154136499462196),(102,2080998),(104,7159948101264211158555420273057800),(105,626459623230327427493937692812),(106,522459663867091640850098307217),(107,139648446554140),(108,1040451924875976851),(109,34155733486841473699938324),(110,1040449724912705576),(111,1139547061340799069),(115,139649050722388),(117,2292140091871939281655592816713753),(119,84566322259472694372942767884441747489040233012650009),(121,8486461622547485261848),(125,140204444410060),(127,84122639949876),(128,8523364153081954738308),(129,72542670448838854461759540),(130,9371905338087154352152),(131,117107988783156),(132,139104932053046),(133,86321931657268),(135,6936804518167793008680),(136,1139543212849496240),(137,117108257234996),(138,1711436584052023349),(140,117108525670452),(141,117107988668468),(142,16107044967),(144,38387564173814435047350303),(147,139103724740809),(149,1148537766177054917),(150,37782068079683264107937804),(151,10330568516987066195975),(155,16108011632),(156,1139532216055480524),(158,117108256604214),(160,6789117975588439728263),(163,9371914350785645805694),(166,35727322819771076418893188453296709652),(171,1040449724912705683),(172,77078356169959120089817208),(173,1148554258850709534),(175,828753601908244520),(176,77682819030195499271618612),(177,1117010913544568862),(179,5152328795947258539200745335857193),(181,1139532216055480455),(182,9335011874131072393349),(183,9335169526510202298488),(184,74961518351890469444583448),(186,8215069165220513699564082417418244),(187,120410818715796),(188,123709488275653),(190,828759099466383400),(191,1148544913740521607),(192,16644243480),(195,75263565330339043696885897),(196,64080447983982726102556724),(197,235299515310100),(201,619027450555939875047811031189),(203,77078171576403299642056824),(204,1117009819066105908),(205,5192928280498898716417394667126837),(207,9408924972108614082722),(208,7674561691126296838279),(215,9372026980363044200594),(216,9408979025202901647575),(217,1148554258850709581),(218,15436283928),(219,5111783786803599352825410812944576),(221,9408979020253622886613),(225,136353737015368),(226,631422264937465707556729274528),(227,5172628540036559674287770385490040),(229,19647073949294206656946201),(230,36558191981757382362110563383469350920),(232,13422764104),(233,136353871552632),(235,981897982155620454),(237,140202162692293),(239,76171514195257415664402591),(243,1135023661242916957),(246,76473265994280010949894196),(252,77380587593332082232271010),(254,29319587432472646057697300),(256,138555176222775),(257,1040455772227010695),(258,77380587521265690825859156),(259,5172611196785755241528114826985524),(263,7637744768020833730696),(264,968391031362994228),(265,69823399128566814393819289),(267,9335034404227595763913),(272,1008892088639037473),(273,136901614051380),(274,11611185192),(275,77682818922123403543650356),(276,139653413060638),(278,102767402377213166832230452),(279,77077913371518163604635688),(280,11074052148),(281,132504910110856),(283,2150098843603716459575852614696964),(284,139654688079896),(286,381133200089176659812239535760146604113924),(288,96218475716648),(289,127005338427432),(292,64986847038627041710972953),(294,126455515504777),(295,1116998273119723561),(299,2535581006945450569919611258986521),(300,1085494518957334663),(301,139653413011480),(302,14362288182),(304,631425893449112175548093333697),(307,140203840430284),(308,828759099600830504),(309,792724804889280552),(310,1148557009308459223),(311,3925366737142528083040649903252762928315883545),(312,15436791862),(314,311992928758686608703401328670),(316,163),(320,102266259734690),(324,12987070839973862875209),(325,479164097896708586432537708442763116404761),(326,1878069770264682541),(327,58491711169031809867253138237641973785),(328,9408979015305619120168),(330,569517405582612531626422485140),(331,1067454278367510568),(332,1139542661952872654),(333,10330424396301230874632),(334,623994323872359171437967605800),(338,16711688345),(342,3791296842547661545400867877335815178665639940),(344,105016045478050),(348,846779546632224820),(350,6789108968389319204997),(351,138555176222816),(353,1961824790849314816428766324909047820846989461469761052692),(356,14610330271413866733609),(357,16980582625),(361,846777896962129972),(367,106114751782952),(368,97318524297256),(369,132503030849576),(370,1148554258851397752),(371,9408924951217557668015),(372,106114751766568),(373,8892253987565024190600),(374,1153054009718054952),(375,477898356109135971996419629198),(376,1085494518957334568),(378,9408979020803176939572),(379,132504104607784),(380,132503030603816),(382,129755525840936),(383,12550823988),(384,12013690932),(386,29233155155864110894540176063082547909818365239321),(387,132506654711860),(389,72846303982416546102673448),(394,29319845709400527020957716),(395,544757999522153730336105742449),(396,34155733486817281222803473),(397,1585320400987529248),(399,35187996393496),(400,9408924972110090608816),(403,846774597487591476),(404,846777896022474804),(405,2292169806060213014473984528556040),(407,106115287646248),(408,38085258954455229361668140),(409,136902151184436),(410,101715093651496),(411,136901613223976),(412,8117549295362765340820),(414,136902151184424),(416,9408879927317052858409),(417,864792843481686057),(419,1116994422614433833),(421,968391031631585332),(422,1878051627853062169),(424,139654688473160),(426,11806208971389683359769),(429,1000352269977598010409147957277),(436,72544072541028086879649945),(442,842263300809064500),(445,139100906020916),(446,139100905775156),(447,1878069768452743188),(448,279805581116707001826910928918),(449,106115556941876),(450,139101174472756),(452,76473450290564717329252511),(454,3210116292387920879638),(455,77078356138432274839871650),(456,124257967702056),(457,9798992004),(460,77078171670926654410399783),(461,16711360552),(462,1153054011731583152),(464,14905446628856175190060),(466,563000536660877341),(471,11806479192864883712025),(476,206716306792489),(478,869299742987010207),(479,9408924972110090608680),(480,77076142173315623119388712),(482,17046495286),(484,25692072022792769380810781),(491,828752501658509364),(497,14362280022),(498,3579051189256885346329),(501,228704928890960),(502,8053940326),(503,136896043286552),(504,42540468506039465743401873302382461085),(505,1085469776657268776),(509,1787975236655292420),(513,14295834777),(517,1139528917520195732),(518,968391028141760564),(519,136905304825968),(523,1753143),(526,9408979006508048302108),(528,4361238031037259339522879969820697),(530,1117016417075396663),(531,4103681523495894850068501014635214284526198825),(532,1117010915759161399),(534,633902378470248616777636913314),(535,1015895),(536,139654688800880),(537,68725181423645),(538,940933566386292390880713711624),(540,139650862473280),(541,9335137989766125912128),(553,936859236700463144),(554,99136086640987943144570948),(555,1017933926738911284),(556,136349642842136),(557,132505447014564),(559,123709488275657),(573,8855477605105497481343),(579,136902083600448),(580,77077876405979022439456916),(583,37783101264017566357487648),(584,1135023660840230966),(585,19647258425753687946420244),(586,16711942240),(591,15033368672),(601,1135023664799686749),(603,8486470664937689759878),(604,15436079206),(605,127007888285736),(609,4575283464424686731308),(611,954848889419833398),(612,9408979020804251091144),(615,1080987069898653840),(616,968391031363018887),(617,1148557009912176828),(620,16711688232),(623,4361238033757600764634021211930649),(631,10921215611965601529864),(632,1884287),(633,2039935),(634,9372026980363044200601),(638,1139528917520195718),(647,8486331026406911295528),(649,1639378441399296044),(650,96718234826095207435722777),(651,29319845686869884097708052),(652,102265185853586),(653,77380144655277887897870399),(654,1783483730447679532),(659,65894390228328969214861460),(660,139654620708967),(670,1002837821204430749560088313888),(671,136903425777748),(679,139103388934184),(684,8892060312989568761896),(687,1135030266232471708),(688,84122438541352),(692,27808430126420914249924633),(696,17046683751),(705,1711506409751666741),(707,11806353092076122742801),(708,684600474036781089),(716,14227923028),(720,17047535742),(722,7121271961105254645893),(742,1148557007630377148),(747,84628386424210550335725593),(777,1013428127953821748),(778,309514329408664931586663456788),(783,9335137995815453892814),(792,2150116177182228783602249391816713),(794,117111746961556),(798,96725429056282854917644313),(816,1148542163887808564),(834,140754199715892),(840,846777894210412596),(848,14020088505352482988085),(862,9445872477611964604468),(863,19647332212727234408218646),(873,1139514621251829812),(879,1022420481855488052),(880,1022418281489924148),(883,1139527817807241268),(884,968361341596360756),(892,29319845655362830996938769),(894,1265580220472336404),(895,1751958533056086060),(896,1823994134176776196),(898,1878069769794723865),(899,8117535783463230349364),(900,124259109470341),(901,279803768724182830155590606880),(903,3547445),(905,1148557007965921332),(907,1139542110049198132),(908,3350797),(911,1148541064710979614),(913,1585320401255964704),(918,3514649),(919,3547417),(922,27807507699133690547486740),(923,3514653),(924,3547421),(925,16644882552),(926,3547423),(934,3547433),(935,2031743),(936,869298643609600157),(942,99136086532888357612363801),(944,828754151395762311),(946,990910129816936500),(947,257520848017045989605989679112),(948,1153060607123234868),(951,3547447),(955,72543408426712387317678132),(956,1148530068588585032),(957,2081016),(962,3547457),(963,631424382144263702471448166520),(966,140204444229684),(968,17047224384),(969,37782510945682611908288544),(970,864795044049289269),(972,5608481308422950846488),(981,77378373727300121617735825),(984,17046683735),(987,118210788794515),(989,13023815693936053395461),(994,846777895552704564),(997,1139527816062410804),(1000,124258303909940),(1001,1134992872366907445),(1005,3481969),(1008,1117012568181407864),(1026,702640713217089569),(1033,16980582641),(1040,1153054009516957872),(1047,106390084321065883868045337),(1050,990910129816969369),(1057,1153060606586691772),(1064,900806791725064255),(1070,954848891298914397),(1078,1139534415213011092),(1079,693321382779867144933582512148),(1086,29319845709414272392757277),(1094,623989487689469876100127727749),(1095,138554573168781),(1097,1148557006153965730),(1099,1148557009375518910),(1103,106389641527147772022104089),(1105,9408924951217557463185),(1106,99136086640987943144554504),(1107,1153060607123661005),(1111,1153060609002791125),(1117,9150490359409638965264),(1118,3579051193653321211912),(1119,563003284097843229),(1121,138548733771828),(1123,4612194975767178092576),(1125,127008023060519),(1126,9335020892328060756020),(1128,950360687451996212),(1131,10604240926),(1133,138546787024920),(1135,1585320401322631197),(1138,1080985420899664029),(1139,10330505474288394600455),(1142,58488567378209362339718681320772436000),(1144,16711860310),(1145,1153054009516753060),(1146,1135024217307185224),(1147,123709488201863),(1149,99136086640974748669124625),(1151,1040449725516685447),(1156,123314603042287727034376258),(1169,500954135271504611083693451522241779335200),(1172,34154552751087973879250964),(1182,11806425149670160670752),(1185,279803768724151291762180300820),(1193,11806353092076257116189),(1194,436899747094331412),(1196,1116972980930379896),(1201,139654620708919),(1205,4612122911575264985117),(1214,9371936899574268936264),(1221,19647332181193240051105812),(1222,31435650392705809278074888),(1235,626472622134718654160500687036),(1240,636378258400646384406881804361),(1245,9372026932528314458153),(1247,2576123542324171682469133957726216),(1259,2892057),(1260,154487894016032),(1262,1153061709319880894),(1264,1148524020670759074),(1265,136904298733752),(1269,3416445),(1270,194072191664188),(1274,1753174),(1275,1153060609606951132),(1279,229252201357332),(1280,138003474981012),(1284,1878069767647240212),(1285,66497856833787026402918545),(1286,16643981415),(1288,833231906056503320),(1289,1148557009912430812),(1293,126456722620471),(1294,4612122914324044054557),(1298,990911779084845262),(1301,17114833145),(1304,1157494381789249600),(1306,3416405),(1307,13023838211936606199833),(1310,3514721),(1314,229254349103124),(1316,120960709206217),(1319,1139528917520589001),(1321,3394583751268568899604),(1332,1265562078530674713),(1336,120960709206164),(1337,1080973869852729385),(1338,1441256888481480736),(1340,1139527817807241364),(1342,112713432350856),(1344,9445872508949925167261),(1346,9371648620261259255829),(1353,140204713124024),(1354,9297843613625530097688),(1360,118211795787935),(1361,1585320401255530525),(1365,563000534983155732),(1367,4612100396326377136153),(1370,1117010918779379832),(1377,12987016787981905797152),(1379,10330505466592283009046),(1382,118211795386501),(1384,106390084249001693230407705),(1388,9150553421901131186296),(1390,12885942336),(1397,4612100385331395133472),(1401,1121498020564074520),(1410,1589824000480419869),(1411,711652310518341665),(1414,114859759342597481028755488),(1415,17046896664),(1416,3449161),(1417,2892105),(1420,1711436584052072507),(1426,36573843150775042707718161),(1428,10330559509787811454981),(1431,229256563753020),(1432,4612122918174146920480),(1434,14021056844145768497237),(1443,1878125300434313308),(1446,34155733401262084791279648),(1447,3579082717203660242976),(1455,12987016787981905764384),(1456,563003285909766176),(1458,990910129817288852),(1466,16107167856),(1467,279807093712985204193264795680),(1468,3514697),(1471,14228119636),(1472,11806479192865621934111),(1473,10330424401798990340103),(1474,77378373727307818400473245),(1475,138553901154359),(1476,16980582593),(1478,631425590627289397890406121620),(1480,4612100396326712680473),(1481,1787965337157812228),(1483,563000535318700052),(1485,990910129816248341),(1486,29319845655349634978226196),(1489,4464440867097980248089),(1491,208923115102300),(1493,84628386289094863456772113),(1495,1148550411634393254),(1496,13422813256),(1499,76170591758968490734878868),(1501,1878069770600488980),(1509,99136086609449551411879961),(1517,29319845686869884097691656),(1521,139104396042404),(1522,139103388934308),(1523,1012719580079089380500709834777),(1525,864776896871931929),(1529,3481897),(1530,257506036793998641153001570312),(1532,257515709381282286892631638024),(1533,176480005619772),(1536,154487558414356),(1539,5030428807029197617490431284813844),(1541,9150670547930928717944),(1542,4685909879623765975069),(1543,9408979015304142626978),(1547,18740379517029239962648584),(1548,19647073881740212246355976),(1550,17114800369),(1560,1711436584387518493),(1564,1085478024403624071),(1570,1000352269719158943043914375200),(1575,2080889),(1578,11437274089914821238809),(1583,1585320400047513617),(1585,544997683828957216),(1586,139104932602040),(1590,279807698175895011507852148768),(1591,1753209),(1594,136353804124215),(1597,15839584420),(1600,15839584452),(1603,118211795796118),(1606,137454457340082),(1607,1148557007496159389),(1609,120960574963781),(1610,120960709206212),(1611,120960574963845),(1612,140204713058524),(1619,12544222866020157857817),(1624,1148550411634532553),(1626,11806479192865823432736),(1628,1148557007965921437),(1630,9335178530960543547549),(1631,16644751480),(1633,118211594543254),(1635,117112082899092),(1637,1585320401322631193),(1642,11806353092075787255839),(1647,16712081633),(1648,139104396001444),(1652,10330613570575056158737),(1654,206716307120201),(1656,1139528917520195737),(1663,102764598314480282393870421),(1664,2031830),(1670,17047535737),(1674,2150098845719631791801134525636612),(1676,4686035998006323879967),(1678,9150292209824074612856),(1680,118211795820692),(1681,9187050567989889605686),(1685,1017930077441392789),(1688,12986944727637813633041),(1689,1080990367828746281),(1690,12987016787981436035104),(1691,140204713058492),(1697,136905372475576),(1698,16712081601),(1706,14647043593583743614985),(1709,93695551328666361425813529),(1713,1139534415213011140),(1714,1139534415213011077),(1716,4612122914324849532953),(1719,89464347903039054343864345),(1722,8782540869556344792471200375939080),(1731,1585388571379499040),(1733,14647097636781151133702),(1743,111225344855152482161532969),(1744,1148550411634622662),(1755,725166961448943632),(1756,725163654659670032),(1763,9150287705672744869909),(1768,138553901154391),(1772,9445872497402972487837),(1773,2031703),(1778,1884247),(1779,37782510914131023553019924),(1781,17114800353),(1782,118211795820565),(1783,132504910110884),(1795,126456723136576),(1796,139653413339200),(1797,126458870620256),(1799,12987016787981905371153),(1801,16644038776),(1802,4169401060404111065105),(1804,1153061709319626942),(1806,15502729255),(1820,126454038454296),(1822,1153060609606656157),(1824,29319402933505060692500500),(1828,1000352269977598010409617891360),(1829,1139523419156750481),(1833,10330469431197724491796),(1835,126454038192152),(1837,17047683192),(1838,136354877866039),(1843,34155733401248888772567060),(1848,66498779238544706290983045),(1851,10367579129515149434912),(1852,119861063303365),(1857,17047486560),(1859,139102919499972),(1862,9150485859658302169097),(1866,8486204919017993150497),(1872,9371927889075674161278),(1873,10201538584),(1876,126454038781976),(1879,1080973869852729398),(1881,1387177409069359124),(1888,1157564208629350464),(1893,10330559516384881221654),(1896,4612122903329061986333),(1909,118211795427461),(1912,29319402933491865948987414),(1913,132506655056079),(1914,9372081033455855206592),(1919,1062973771504853198),(1929,16912449657),(1932,139654890045564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c060816f1381 0x33c4433808712de 0x14cc29289ab138e 0x325c43380e10202) (w 0x260426a8cf109f2 0x544e380250a3e 0xe4a092c02f108e 0x93c0b98141057a)) (q (w 0x50c0fa80a70346 0x1f6c213413b956a 0x2d342ca83570f82 0x270425485d10b16) (w 0x271c28f81d50283 0x37642bf86f082e7 0x108c03b805d048e 0x79440f813b1a3a))) (q (q (w 0x5cc44381430282 0x162c1e3851f12de 0x211c00a89c7004a 0x4942978867005e) (w 0xb940d7405d84f2 0x1744d58157024e 0xbc4238015138e 0x37c4e3402f9356)) (q (w 0xbe506802f002a 0x26bc6068aa11101 0x21040798cf10086 0x325453880e11c82) (w 0x1762548007078e 0x28c03bc4b9135d 0x37e02b852f10c6 0x9428f896700ba)))) (q (q (q (w 0x1c4d48015135a 0x292406f405d805e 0x544d6851f00ba 0x26b4409802f000e) (w 0x1760178007002a 0x2dfc06fc0a31309 0xd2079c0e114e2 0x260c079804316fe)) (q (w 0xf1c28f80e114e2 0x25c2079c02f002a 0x43442480b71492 0x4964e1898314e2) (w 0x28c08280b712f9 0x60c06f8a710132 0x26628f81250cd6 0x14cc29280c111e9))) (q (q (w 0x270c4c18869192a 0x37e04c851f12b6 0x3254060840112e5 0x25744e285330a4a) (w 0x19ac28f886b006a 0x3cc04c80df0086 0x5401283c70a3e 0x79a012c05d005e)) (q (w 0x28c2b8403589c6 0x3ba01ac66b006a 0x128405783ad0746 0x12cc02180d68133) (w 0x94271852f006a 0x17401783c70a3e 0x9433580a8804b 0x5600a802f00ba))))) (q (q (q (q (w 0x1252012cc1d1345 0x15b42d0402f802a 0xbc01ac00709e6 0x10e0bc8c94805f) (w 0x23da02ec56d1391 0xbc70940a3880e 0x542b6899e8153 0x5601780a91392)) (q (w 0xf22017c56d1cb5 0x351456e40a9858a 0x14b449b40af802a 0x350a060c9271256) (w 0x2e2424340d7867a 0x73c73340df802a 0x3ce339890481df 0x2202082c67310a9))) (q (q (w 0x2ec407780ab8156 0x49600381b481df 0x49e00380151c0d 0x292455080ef16e9) (w 0x38464a80070a3e 0x1c754851f14e2 0x13640038e0b015e 0x14b44bc40af824e)) (q (w 0x1c33580ef935a 0x4ee51e828a824f 0x1fa0a0ca951075 0x1fe06f80af024e) (w 0x5434a8a310cf5 0x37e0ed8c94815f 0x30628f89390182 0x27144b981cf0299)))) (q (q (q (w 0x2a8469980fb1116 0xfd40038a49080e 0x351453880e1192a 0x79c07741278a3e) (w 0x30426c8007024e 0x50406f884a8183 0x5428f80af0182 0x384c03fc49500fe)) (q (w 0x28c40ac842c815f 0x5449a80af1392 0x30613c869500fe 0x219c0578cb91391) (w 0x147c06089810a5e 0x1fc00a8935133e 0xe1c0fd8a0a8183 0xddc28c81a281bf))) (q (q (w 0x340fd8e710142 0x101c172400d822e 0x1cbc0a780e116ca 0x73c4c085950f8e) (w 0x270425488870252 0x7c4b740ef933e 0x246c28f80ef003f 0x2bc4e4857f108e)) (q (w 0x3044e3852d1302 0x1332077c07f133e 0xa8c22d848d014a 0x17bc11282ed0c96) (w 0x712052c2f7070e 0x19743a882810326 0xce477f86190d8a 0x15d42bd85ed073a)))))) (q (q (q (q (q (w 0x71c05289e105ca 0x219c13c82f70db6 0x271c29689810a6a 0x3bc28f899f0182) (w 0x5449a80af1392 0x4a477840a580fe 0x15fc443891b039e 0x260400f89c10952)) (q (w 0x73200fc9c70a5a 0x26040e3896f00e2 0x221c0e7851f0a5a 0x3be29a88670afe) (w 0x29c063804d0135 0x7ec17d800d05d6 0x3bc24d84ab103e 0x15fc17285750af6))) (q (q (w 0x71c4b78015126a 0x219c42380a5003e 0x260405789c90a6a 0x267c06089c70a5a) (w 0xbc006c07f0a3e 0x3bcc0238e5a803f 0x13600380cc808f 0x360068035003d)) (q (w 0x14bc4338cb91cb5 0x2724518842c803f 0x260448d80358cde 0x9e44e38015126a) (w 0x24d400f89c680ff 0x267c03f851f002a 0x1fe01f8cc2803f 0x260464b84f71cf2)))) (q (q (q (w 0x195c34488670a5e 0x147c21d89f70716 0x271c00f8ec1126a 0x7e4cf8015001a) (w 0x14d44c0883510cd 0x147c4cf801f0a5a 0x10e200fc02f001a 0x26e0a583ef054a)) (q (w 0xa940a580f307dd 0x54006801f014b 0xf1c01a8980801b 0x301a00ac2790d2a) (w 0x19bc4e4801f8afe 0x7640068015006b 0x267c423891b01da 0x123c4b7401590ce))) (q (q (w 0x76400689811492 0x271c50e89c106e2 0x219c4cf81d9002a 0x2d7c0e140a7908e) (w 0x3b40ec89ff0f7a 0x542af89c706e2 0x211c0068867014e 0x258a00ac9c1133e)) (q (w 0x221a053c91b191e 0x19bc4e4857f062a 0x260407a899f001a 0x246c4238015014e) (w 0x29e0e7815a802b 0xed419682ab0371 0x54c08a8d550a3a 0x1cbc39e89eb051a))))) (q (q (q (q (w 0x1f1c3de80e30ede 0x4a42548b5f0a2e 0x15d401982e4815f 0x15fc44380af12de) (w 0x27044ab89b5001a 0x3d400f4033908e 0x211c00680331302 0x272472e80a71392)) (q (w 0x544e388470cde 0x22f200ac91b133e 0x396a00fc3f700d2 0xefc4d54033877e) (w 0x5433789c90ce6 0x151400840159236 0x12ac5ed40af8aaa 0x3064b7881f1d1a))) (q (q (w 0x15ec2ba85550021 0xe8472440c7838e 0x239c09180690e02 0x78c28b807502aa) (w 0x1f1c39787850952 0xb3411e40cd913e 0x3be1aa8c550ce6 0x3bc08bc429110d)) (q (w 0x1dbc39780f101c6 0x78c44f87c70f0a 0x24d44e0896f019a 0x344da8957133e) (w 0x49e1b2848e81df 0x21c4c080f50069 0x211c0f1800d01de 0xd64cf8015126a)))) (q (q (q (w 0xa9c1a480cf0c61 0x63c1e8851702aa 0xd8c07689530c7a 0x78c4aa40ef83c6) (w 0x1c8c04c414181ea 0x2660f18d350b2e 0x58a01ac0351235 0x255c4da81cb010a)) (q (w 0x3b449a836303c6 0x2762042c84710ce 0x33c39a414d83c6 0x344ec41578012) (w 0x34280815682e7 0x34544a9415792ae 0x16443e3878500ea 0x554020806902ae))) (q (q (w 0x26d400681731ca6 0x3b41b181e312ae 0x342c84041926a 0x214020406983c6) (w 0x267c423801510ce 0x27b4034404192de 0x27240ac89c706ca 0x267c49a800d0cde)) (q (w 0x2a0426283f080d3 0x1a1c2ba87e10be2 0x19bc4e486cd0af6 0x3d46b480c1138e) (w 0x78c00680691302 0x246c13c899f126a 0x211c00a80350082 0x25c52989808083))))))) (q (q (q (q (q (q (w 0x1a60768935001a 0x1a443380c71cb5 0x260407a895480d3 0x78c006806900eb) (w 0x211c01a8041126a 0x25ba00ac015133e 0x3b404380359286 0x211c006886703b2)) (q (w 0x1064e08015133e 0x1c401a8b9b0ecd 0x1a64b785d10952 0xf6c1de81bd01bd) (w 0x2cc1778279068e 0x207c0b6831715b2 0x7040e781e1110e 0x341c5855700d2))) (q (q (w 0x9e400a899f108e 0x10d41fd82c880d3 0x1d344f58b111ade 0x1ef43df835f0612) (w 0x1d9c59880f10f8e 0x1c44da803516be 0x2164b785d10952 0x207c059c3470f55)) (q (w 0x2140e781e1110e 0x3403489c70dda 0x10427189c1002a 0x1a613c8847133e) (w 0x15d4172857b0a4d 0x29c006803501c2 0x544cf884700d2 0x10604380411382)))) (q (q (q (w 0x632034c34d1301 0x33c3d7809f0e72 0x242400484eb0e32 0x34d4551859700c2) (w 0x1ef45948ecb02aa 0xf941b680690e4e 0x19bc0ec80f50632 0x344da89571302)) (q (w 0x2c1446f40098a02 0x264c0800d0012 0x29145828727051d 0x1ef4145406181ea) (w 0x18444340698e4e 0x3400489c90afe 0x267c4e08957136a 0x392c55a40099302))) (q (q (w 0x1d2042c81f00c3 0x24d4020899f001a 0x12a41f54075908e 0x2144b7809f948a) (w 0xc6403a81cf110e 0x2704006898101ea 0x1040048867133e 0x1d64238015126a)) (q (w 0x2552042c2790165 0x1bb40428887039e 0x3d418c881f00ea 0x267c4e0800d1302) (w 0x24d4020800910ce 0x1a2004c847002a 0x15fc44381cf069a 0x24d402089810012))))) (q (q (q (q (w 0x211c4ab89b5001a 0x264e08015133e 0x1c444f85d101a1 0xb5c0f1896f006a) (w 0x27040048087006b 0x34423899f002a 0x1d61b180ea8083 0xc6440f80610069)) (q (w 0x78c03a886701ea 0x271c00a800d1382 0x211c02089811ad2 0xb0a01ac99f0012) (w 0x1f1c3c2872f0e1e 0x3d401a88870132 0x270400480411302 0x211c4ab89b5001a))) (q (q (w 0xe22004c015133e 0x221c49a81f1068e 0x1f1c4e38ccb029a 0x554393872f1412) (w 0x344b780c100e2 0x267c0ec8009002a 0x21c13c884701da 0x73c5ce403590ce)) (q (w 0x344b781d3110e 0x21c00a899f108e 0x155c1c5843a8083 0x8dc1da8c1680c3) (w 0xa343e3811511da 0x2b1c393872f13d6 0x1c407180f10252 0x271c48d8075839e)))) (q (q (q (w 0x25bc0e9888700c2 0x24d44ab89b5001a 0x2d82030c99f010e 0x5bc4e3808586ca) (w 0x311204cc1e3001a 0x26403040a79702 0x267c42380350082 0x42004c009002a)) (q (w 0x175c48d40158aee 0x340e9888714d2 0x211c0048981133e 0xd641082e48013) (w 0xa02004c02f0011 0x9e41de404184f2 0x26613c8b8480c3 0x67a059c2790da5))) (q (q (w 0x9e460740c184f2 0x33e13c8892818f 0x35206fc2790561 0x9e43bb40d584f2) (w 0x3ae13c838e81c7 0x10b2078c2790ab1 0x9e41e0414d84f2 0x5b613c820682af)) (q (w 0x1420b7c27907e5 0x9e40fc405184f2 0x5e613c822e82e7 0x26020c1c27905e9) (w 0x152c02141858866 0x15dc14c8a24831b 0xe4a0c9c4d51986 0x21f44c040d981b2)))))) (q (q (q (q (q (w 0x15fc44381c9029a 0x1a5470989c91462 0x12a449a8867001a 0x6564cf89c112de) (w 0x12dc2ba888d007d 0x4045c6419d89aa 0x40626a819d0976 0x15dc18680e1176d)) (q (w 0x30c43fd870f06e2 0x13544cf89c710ce 0x67e0e4896a833b 0x271c0cf819d110d) (w 0x219c4cf896f0952 0x6544e38867030a 0x11ec39d41959382 0x1e1a0cec009032a))) (q (q (w 0x210c1b4847108de 0x15ec06385750fc2 0x1cec0ce89c91462 0x240ca89350d2a) (w 0x100c1d28980818f 0x6760048867001a 0x1f820cfc4f50011 0x67c2bd85750682)) (q (w 0x31c0ce89c6833f 0x15ec14c40c7832a 0x6560048981032e 0x65426a88ff0201) (w 0x19bc4e4887d1302 0x219c0ee8009001a 0x27044b784a9018e 0x1c2c48d873b133e)))) (q (q (q (w 0x2704006896f0952 0x31c433836303ba 0x124c0b14101933e 0x21c4c080f70cde) (w 0x40448d836303ba 0xbc433899f018e 0x31e2718172810f 0x21c4c088af00bd)) (q (w 0x24d40438ec1018e 0x17c77580d8818f 0x2406cc4d511fe 0x31c4e38185010e) (w 0xe72063c8670e76 0x2604172839f0152 0x1b340ac8611112e 0x77439d808712c6))) (q (q (w 0x2a60638867133e 0x27242bf8ed1110d 0x219c4cf89c70cde 0x2a648d80c70152) (w 0x21c05480470e75 0x37bc0458166808f 0x302c10940878466 0x36845d785750cb6)) (q (w 0x18603083de8117 0x5a40b280fd0ac1 0xfc2b085a48153 0x11c0fb80a9027e) (w 0x137406a40a98012 0x35d452240c7852a 0x79469887c70f7a 0x1be2e5806f05aa))))) (q (q (q (q (w 0x3565cb80e1018d 0x754597877d014d 0x284405440a786ca 0x2a649a80090296) (w 0x3de25a841308a5 0x3f609a81331725 0x1f1c3c28cd51235 0x4060ea800d0b2e)) (q (w 0x26042bd88e502e1 0x4ce02380090296 0x28d404781f519fd 0x165c16d87bd103e) (w 0x221c0ea81330202 0x240068e5b0afe 0x25bc4e084a9008e 0x132a047c99f0152))) (q (q (w 0x271c065820f01a6 0x28466a8cb5058a 0x1f1c40f878503ea 0x7541d485971c2a) (w 0x221c2b0891b1a3a 0x50c09f8145007e 0x270425480a9011e 0x25bc0238009001a)) (q (w 0xcc49a403f933e 0x37c1ce40338e76 0x225c36682e51502 0xea4575408f8c22) (w 0x271c443836503aa 0x3472d808f0afe 0x246c4cf8033008e 0x1cea019c73b007e)))) (q (q (q (w 0x28f4144403f84c2 0x1d2a050c76d011f 0xc24129808f811e 0xcb407e869d0592) (w 0x3e407482370142 0x27ac1468115148a 0x1ef414440a18ba2 0x255c00680a10153)) (q (w 0x26044cf896f136a 0x952050c9c70066 0x19434e8309011e 0x3e40748d8b046e) (w 0x27ac146851d09d6 0xed405485d1146a 0x255c00680a10766 0x25bc4cf8033136a))) (q (q (w 0x2722032c9c71302 0x43426a866f0912 0x11e00480471236 0x384c032803f1391) (w 0x270402381d3110e 0x130a01fc9351236 0xeb41b283610366 0x1e141e7893d0746)) (q (w 0x165c5bb89c90f8e 0x74c44381d50242 0x267c2e884a9001a 0x144a023c9c105ae) (w 0xd8437f83310f92 0x24f41d183ad06ca 0x2ddc3e38785079e 0x12a4090859718da)))))))) (q (q (q (q (q (q (q (w 0x1960ea82d70ba2 0xcc4b78047007d 0x2406c873a807f 0x3041904047807e) (w 0x246c39d866f1392 0x14f2047c03f126a 0x271c053803d0f7a 0x255c70989c90992)) (q (w 0x26040ea896f136a 0x267c39d800d008e 0x74c443803f0066 0x22017c02f011e) (w 0xce39d802f01ba 0xcc39d819f005d 0x396c20c808a8067 0x2439d802f0066))) (q (q (w 0x7ac17480608013 0x78c06d402f8132 0x13cc004403381ea 0xfe0f18126807b) (w 0x24003803d0b41 0x249c066890c807b 0x11e4bd893f067a 0x1860e7857f10f5)) (q (w 0x249a045c0ad1231 0x12a407a80bd0f26 0x2660928008811f 0x1072050c59912f1) (w 0x30040aa81cf03b2 0x1c03880a101ea 0x2dc16b80d0814f 0x25fc0308927113e)))) (q (q (q (w 0x15a2030c07112f2 0x34cc35c80610492 0x29d44ee4061800e 0x31b43e386010f0a) (w 0x19cc48540a98b2e 0x30600380ad92ce 0x244a065c4d90011 0x135453c80e1019a)) (q (w 0x252c3c280ef10c6 0x1c3c39c84a90e5e 0x26944d4889f0f8e 0xcc4bc8ef5000e) (w 0x162c003892d1352 0xa6464984548067 0x2c446438cc30822 0x2d7c28b87bf023e))) (q (q (w 0x64a068c4d50952 0x2fac43a84fd0292 0x11c06881cf03c6 0x3460048681001a) (w 0x34e082840b0b31 0x34a068c5c301a1 0xcc06880e101da 0x346065800d0012)) (q (w 0x3d406d81e30f21 0x34600680cb01a2 0x344069c66b1389 0x3400480cb0066) (w 0x32c2c580091dea 0x28ac0044033961e 0xfc4d640cb8066 0x1c079803f925a))))) (q (q (q (q (w 0x3341bf891c81a3 0x33644f87bd000a 0x334070812b09f5 0x227c3de89eb0b06) (w 0x34605e84d501a2 0x249c02381e3011d 0x33407940479306 0x34402380f51362)) (q (w 0x1a0405e867b007e 0x1c0198575001a 0x2404580cb0012 0xfe2bf8b068067) (w 0x1632019c0330131 0x11e254872f0f8e 0x23e00381930451 0x13ec2058aa11099))) (q (q (w 0x23c08f815101c2 0x10840e781d9008e 0x34cc26a84a900e2 0x27c4bc408f800e) (w 0x19cc04f890c8133 0x261204cc0070132 0x3d404c409f8a7e 0x23e0478099813e)) (q (w 0x6ec030c0a700c1 0x6ea047c08f0aea 0x29e218809f8aea 0x29c20780611389) (w 0x2c4c2c64061811e 0x12a464384111796 0x13ec1fa898c811f 0x23c08f815101c2)))) (q (q (q (w 0x13542548071008e 0x23e0e780aa808f 0x11e0038d33008d 0x12a4038808f17b5) (w 0x243403a887a811f 0x23c07a898312f6 0x1c04c857f000a 0x494045804700c2)) (q (w 0xce004800d0066 0x22023c33d18c9 0x312019c0330182 0x37ac24f4061800e) (w 0xce0048033009a 0x4203acb9112ed 0x10e2b580430a92 0x26a2047c0610011))) (q (q (w 0xe6c004409981a6 0x77443e40a78066 0x15740cd84d28157 0x286a060c6cb000e) (w 0x38f407d40cb800e 0x15fc0d881bb0182 0x15d415286870d96 0x38466380fa8183)) (q (w 0xd940ea8493019b 0x1c4cb89ad1102 0x346339857f09aa 0x206c6dc8143018d) (w 0x1be4431888101c2 0xd940558065172e 0x265c4d689790952 0x3443398065934a)))))) (q (q (q (q (q (w 0x30605280070182 0x21cc25481d50151 0x2a6365857f1222 0x7541b280cd1251) (w 0x15fc4398911123a 0x35442a40cd89aa 0x50c6db891d101e 0x21cc0ea870a81a3)) (q (w 0x2ac068891d06ca 0x19448684a900de 0xb5c06080a9019a 0x244400380a51a66) (w 0xf409b856d0182 0x240198007001a 0x2400380ad014e 0x1c0238e088067))) (q (q (w 0x19ec26c86ee808f 0x278a023c04700cb 0x11e0238791067a 0x3a1c14c848b042d) (w 0x2432053c4011492 0x12c48880a70282 0x1940198009001a 0x12e0048047011e)) (q (w 0x19bc4258aaf1309 0x2e4415f406586ca 0x20c448682cb0b16 0x117c16582bf00ca) (w 0x34023804b0b16 0x13da023c0330012 0x32a025c8e5036e 0x1960048047017a)))) (q (q (q (w 0x802047c1cf0c29 0x18bc2c940a79456 0x1ef43fd83d10d42 0x3acc4ff870f0efa) (w 0x38447287d3014e 0x15ec5158d211492 0x37ac02540a783c6 0x13542bd80bd1456)) (q (w 0x21246f68b968097 0x1c7a053ca2b014e 0x2184110883f0396 0x29e6f5804b014e) (w 0x1c5c38d690171 0x2682054c0a71456 0x28ac6f580a900ea 0x1940038e57014e))) (q (q (w 0x240198047001a 0x1d605e890480cb 0x2ea053ca2b1239 0xb341a482751586) (w 0x1ef439b83d1031e 0x22fc504818b0efa 0x12c002885501da 0x231c1b289150d72)) (q (w 0x35a405080a703c6 0x37ac48880a7000e 0x3403280751062 0x4dc0048033008e) (w 0xd0a019c009000e 0xf4340867b0dae 0x3352019c0090066 0x220416b836517f6))))) (q (q (q (q (w 0x11e4d48913135a 0x21cc48e81d50091 0x15fc02382d70ce6 0x29433d804d0d96) (w 0x11c08e80070736 0x37ac365857f093e 0xe6c003867b009a 0x340048033014a)) (q (w 0x1c06b8e088067 0x5f2023c0090066 0x11a024c269049a 0x11e0198009183a) (w 0xb40048d450065 0xcc0048047007a 0x19cc042891c805b 0x3a0c0f1800700ee))) (q (q (w 0x1c12d8cdf1026 0xb40198009001a 0xb60048033183a 0x3c642d08d1911ad) (w 0x1e54061801a807b 0x57427b86b708f2 0x1a040b585f1114e 0x43415280070dba)) (q (w 0x2740d0401b998e 0x203c0ee8191098a 0x1cdc2c380c510aa 0x1f4c4ff818b0efa) (w 0x331c070810d0036 0x61c6618055002e 0x1c26a8c87096e 0x15dc0a1839b0136)))) (q (q (q (w 0x208c6dc80c6802f 0x1bc21980e1150a 0x272c4c283651556 0x204c27889af12e6) (w 0x6b404d839b000e 0xf200bc0170286 0x5c04d80071026 0x6e66f8910802f)) (q (w 0x5c02c80170cde 0x21c0084017983a 0x3464439857d0aee 0x26c030891f123a) (w 0x5c40980070736 0x5c3378058802f 0xb460e80170036 0x2600680090066))) (q (q (w 0x275c62f400d997e 0x3794478401799d2 0x2600680070012 0x3649c82a51095) (w 0x4200dc13d1061 0x23c2016ce8700f6 0x1c6e840338ce2 0x2340408392807b)) (q (w 0x12e3348008808f 0x247a026c6630011 0x31ba025c04d0096 0x2602580090016) (w 0x138c3728205101d 0x12c1fa88fa8097 0x1044643404b9ac6 0xfd40a88ba3023e))))))) (q (q (q (q (q (q (w 0x1c44368d6301c2 0x13e027890e809b 0xfd412a8e1d1745 0x17ac5f18c810432) (w 0x1fb43a680710ba6 0x2c4d140558772 0x23dc1c94059930e 0x1be779861e80cb)) (q (w 0x271203ac5530271 0x217a03bc98f0016 0x313a03dc86b0016 0x159402140858002) (w 0x107c3db83928087 0x1d9403a801d11fe 0x2426a840d1186 0x1a141118018803b))) (q (q (w 0x1d400e807f0012 0x230c26a8765081a 0xdf465e40198012 0x64637401d8012) (w 0x2344113832880ff 0x88c3428a9301ce 0x44c271866d1a02 0x6403f800907c6)) (q (w 0x115a00cc0091186 0x39e4020807f8012 0xc1c77982f10722 0x110a043c0090b3e) (w 0x1004108841b0102 0x64751408d8012 0xe43538c8c8137 0x10201cc0090602)))) (q (q (q (w 0x21c686409d85be 0x16242ca40a18016 0x1fac51e89190952 0x41c2038064814b) (w 0x24444368d651ac6 0x2448c8ced014a 0x2960ec8c6280cb 0xcbc48887cb10aa)) (q (w 0x2de403289050096 0x24647578ced0fd6 0x23433480a11216 0x2404d8f130032) (w 0x2f8a025c6771a02 0x242f5806f03da 0x8442cf820280cb 0x172453989a90802))) (q (q (w 0x2c92037c0090b9e 0xb42be88190062 0x844070811900ea 0x34845278a490802) (w 0x203a018c00908be 0xb401889190632 0x84403780e10a3e 0x34845278a490802)) (q (w 0x6c0e88009012e 0x6e789804b0cd2 0x2c78980551a19 0x2e025801b0136) (w 0xfd446680a500f5 0x2c3318077114a 0x2de40388f130cce 0x174c04d86790fd6))))) (q (q (q (q (w 0x2e004804b0036 0x2c331804d00b1 0x26c33c87ed0e5e 0x3c4c333801b0ba6) (w 0x386403a400b8096 0x31ba00dc713019e 0xcdc340400b8016 0x1344221402d8012)) (q (w 0x2420082110836 0x307426f89c28063 0x24dc33781e31396 0xafc00c884909aa) (w 0x26b401889710b96 0x2c4e3802d000e 0x271c19986808097 0x2472026c0090016))) (q (q (w 0x258a025c04d0096 0x46c566404d8306 0x2c0168e1280ab 0x2c016873a80df) (w 0x1040bf895880ef 0x12ec3308be50072 0x272403b859f18f6 0x12c26a800b00de)) (q (w 0xe6004802d016a 0x358c08380a312b1 0x1be4cf886d1aca 0x8e403bc813013d) (w 0x12c0058019108e 0x26ac0c1852880f7 0x24005804b00ca 0x1744038832a80cb)))) (q (q (q (w 0x25bc48d808d8952 0x1944e080090332 0x1ec01c800b126a 0x24025800b00de) (w 0x1dc018835080cb 0x1bc26f809880df 0x1dc26a86e717d6 0x1c01888131a66)) (q (w 0x26fc488406f8012 0x265c4ce807105ae 0x25944d1892b0442 0x1dc699806f031a) (w 0x1c01886e71026 0x135400c807b00ca 0xe600480390096 0x19600481831cb5))) (q (q (w 0x2722037c00b1c25 0x1940378a31029a 0xe41e3804b0016 0x2c1998c648017) (w 0x2e004804b0072 0x8c27f40399a02 0x4641be8a79003a 0x46450080090aae)) (q (w 0x23c200ec0090aae 0x8e01c800b007a 0x1d2019c00b0065 0x34dc64c80eb092e) (w 0x6471c403d8bd6 0xe400588f1000e 0x2c33688f08097 0x1ac5fa40658072)))))) (q (q (q (q (q (w 0xf601e87b080df 0x26ec41185c500dd 0x21ac75089c503b2 0x38c00e8e871456) (w 0x284a00ec0090802 0x38643bc80750bee 0x1b2c1c0839f10a2 0x1bc00d892480df)) (q (w 0x1b2c3b4885b03b2 0x8ec00e897312da 0x24016803d0262 0xb2c51589a28037) (w 0x6c51589ae803b 0x6e0038109003a 0x19f200ec0330071 0x4c47788009066e))) (q (q (w 0x12a43b489131d2a 0x26bc4cb89a90d96 0x19401e801b003a 0x23c401182cb0096) (w 0x640058039000e 0x1b7c2d3400b8012 0xf8c1a582e48033 0x8c4384401b8012)) (q (w 0x19d400d401d8012 0x116433786691392 0x8e00480548037 0x270433480871cb9) (w 0x19a472e40338cd2 0xe4423b82668073 0x2405a859f18f6 0x18a433789c90072)))) (q (q (q (w 0x19a44c886690066 0x9641c940338cea 0x69403f817b0082 0x4641c180af0672) (w 0x3bcc2cf801d060e 0x30640ad401d8012 0xcc4b780710476 0x184c4cf81e30332)) (q (w 0x19a433789c90036 0x5dc02f40398012 0x46433480391356 0x4a400b40398012) (w 0x7ac0fd8887103e 0x24d433989ab003a 0x184c4cf896f0072 0x19a40cc801b10ce))) (q (q (w 0x361c38340178012 0x2fe439783f50f8e 0x2409481cf02a6 0x12a433789c902b6) (w 0x267c00b89c10ba2 0x25bc03888670c26 0x6c01986690332 0x15d402f40178012)) (q (w 0x1cbc14d815a803b 0x744e08b5f0f8e 0x19cc4d5866f1392 0x1c400581d90a6a) (w 0x6c019819912de 0x243348991002e 0x5c212899e802f 0x5e33a86691322))))) (q (q (q (q (w 0x199c00b8663009d 0x20e200bc0171236 0x6e004801700f2 0x760048af30d01) (w 0x1a1200dc0310035 0xce004884b0dde 0xe6004834b04cd 0x2408c863504cd)) (q (w 0xdac29a870a807b 0x1e4419404b904a 0x20ca02ac0091a8a 0x17e004878d0072) (w 0x15402f866f0019 0x360048017063e 0x212a00ec01d002d 0x1560048c1d00f2))) (q (q (w 0xfc254803d0095 0xcc01c883f108a 0x6c016800b0d2a 0x7402a800d078e) (w 0x19dc1f18043002e 0x13cc00b400b802e 0x51c6618014801b 0x8ec22d8c191116)) (q (w 0x26bc07381e300e2 0x30740128973123e 0x135400384e319be 0x5c011802d0062) (w 0x4a41c04015801a 0x78c2bf885110f2 0x6e4b9896512da 0x271460c857f1109)))) (q (q (q (w 0x1c411d81e3011a 0x6e33b801b093e 0x26a44cb81e309bd 0x137a00ecd3312ce) (w 0x242c48889190b12 0x13540a5801d0036 0x5402180071a66 0x5c018802d001a)) (q (w 0x2e00b800b11e2 0x36496878d135d 0x2c003866f0ce6 0xf1200ac009002e) (w 0x5448989050f1a 0x240058017000e 0x2e00b80071bca 0x5600483350301))) (q (q (w 0x20ec3cc849b03f9 0xe4c38b80ff0222 0xec171805104d2 0xfd4059837b01c2) (w 0x338417e86df0dc2 0x2405a800b0bd6 0x1d842bb8208802f 0x57c28780111872)) (q (w 0x37404a8def00b6 0x2407880b501ee 0xb4c1ab8b608023 0xbe40b7880505fe) (w 0x2d442e807d02fa 0x6e004800b01e2 0x761c980890a1d 0xf5c008830b0036))))))))) (q (q (q (q (q (q (q (w 0x162c1e380b50016 0x5c46d81810012 0x4600489f5002a 0x10200bc0bf099d) (w 0x1af412080b30572 0x2403e817d02be 0x57c12180b28037 0xe4c00e8089021e)) (q (w 0x6e00483d70036 0x16c2228a7d002d 0x37404a80c902fa 0x397200bc009016a) (w 0x240058037053a 0x34ac0b0801a803b 0x7439d859f18f6 0x5c3bd80371236))) (q (q (w 0x5405a858b0016 0x60400489f50022 0x246c0018e5c8023 0x24005877b0002) (w 0x5600580848007 0x264200bccb11cb9 0x75a001c00318de 0x26ac2bd83410aea)) (q (w 0x246c33789c90ce6 0x6e00a89910022 0xaa00ec57f1321 0x14b400e888703aa) (w 0x12a4005898111b6 0x8e00489c112de 0xb5c4c88cd502b5 0x14bc1be8866804b)))) (q (q (q (w 0xae00485971246 0xe4c28f82310459 0xdf43748013134e 0x75443388870216) (w 0x367c2f0802b03ba 0x1e0c51a87db147a 0x1a1c012877d0f02 0x12a470989c90046)) (q (w 0xb5c00d896f0ba2 0x246c42389911382 0x4400180151302 0x242c5800b078e) (w 0x211c00789348007 0xe0048003002a 0x5f414982970031 0xa007c009016a))) (q (q (w 0x1a441c940039bb6 0x4600483830f8a 0xbfc0be800f0139 0xe0c08182d30102) (w 0x3e004832f016a 0x271c2f5837d00a5 0x2c4c0851f0a5a 0x8b2009c009016a)) (q (w 0x2451a89eb174e 0x270400985908033 0xd5c00c401b83c6 0x260405a80290033) (w 0x2c2011c0090016 0x8c5f387cf0032 0x1e1439789eb161a 0x78c00d87c70f7a))))) (q (q (q (q (w 0x26044e08013016a 0x34aa009c0090016 0x1b7c0be80110102 0xe0c17b832f0652) (w 0x4600480b50016 0x10bc4e3804d1321 0x4449a80130033 0x62008c0091382)) (q (w 0x2400589810a5a 0x2c341d080448027 0x27ac5c181751632 0x1ef43dd87850e5e) (w 0x26042c881e30f8e 0x4c0f189b50016 0x246c4e080050022 0x270400c8003002a))) (q (q (w 0x4e00480151236 0x147c296843b138d 0x221a00cc00b1302 0x7840e7881f1146) (w 0x19bc4e485910037 0x270449a83830032 0x146c40f40198012 0x221c4d58bab1ab6)) (q (w 0x1b6c1c1857f1962 0x4a456340238012 0x15fc011888712de 0x1d3c4e4801b1a02) (w 0x643e3876f0e5e 0xc002891b0022 0x270400989350706 0x13ba008c009002a)))) (q (q (q (w 0xb943958def17e6 0xbec40f806b1756 0x2642009c399058a 0x2c4c08073002e) (w 0x271c0c18990802f 0x1b200cc009085e 0xe9c143812310de 0x254c1d7814f02aa)) (q (w 0x2eec096877d0e4e 0x5c4b7801906d6 0x2c4c0866f1392 0xb9a00bc1d91382) (w 0xbdc197804902da 0x6e00480b502f2 0x56c36d80130069 0x2644098838c8027))) (q (q (w 0x76400d80130047 0x52c6e38017126a 0xc48d801110ce 0x27043a789c9000a) (w 0x4e00580151302 0x26ac33882e51321 0xbdc19788f30616 0x2400586db016a)) (q (w 0x6c37e886e8037 0x1d3c4e480190026 0x5c49a81d91382 0x52c00589811b8e) (w 0xc48d801110ce 0x271a008c015000a 0x17841ab83850d3e 0xfd41c885ad0dbe)))))) (q (q (q (q (q (w 0x1ef451a89eb194e 0x24c297881f1c1e 0x2604007832f10ce 0x2405a86290016) (w 0x8d445d826a801f 0x262c01382c505b6 0x4e0f181290752 0x271c4c882911cb9)) (q (w 0x2c4c0852d085e 0x7200bc66f1392 0x4c46f34019885e 0x221c00c857f1322) (w 0x2d400589810026 0x19bc4e4893503c6 0x9aa00dc009001e 0xe4c02082e10482))) (q (q (w 0x1f442a78047103e 0xea432e83011c2a 0x641be8887064e 0x2405a8375138e) (w 0x14642ad81a8803b 0x169c1ff888f0aea 0xc9c32e83010b52 0x2405a83750016)) (q (w 0x941ab8b4e804b 0x221c33a83a91322 0x1a544e486290b16 0x9e2bf8d00804b) (w 0x6c070801d004a 0x272449a81e3002e 0x246c008800f0cde 0x6200bc0150006)))) (q (q (q (w 0x14bc00988870042 0x272400b88671b8e 0x2d400789350cde 0x2604001814b000a) (w 0x5448d89b50016 0x26aa007c0090022 0xea433986bf1196 0xb5c0f189910252)) (q (w 0x173449a815b0027 0x10bc4e3899106fa 0xc00780111236 0x2400a874f1392) (w 0x4e33a8012802f 0x4ea00dc1cf00d1 0x2cd200ec1cf0e5a 0x6c4f58a350a5a))) (q (q (w 0x167c0058981136a 0x246c00286731356 0x5c001800f0022 0x9c4e44017802a) (w 0x5400b88870e9e 0xe142e68990802f 0x272449a842f138e 0x26043378013011e)) (q (w 0x246c08b80090016 0x2c4c080171b8e 0x44001814b001e 0x219c0ec8023002a) (w 0x2c4c08003002e 0x269a007c0151236 0x162c314851f04da 0x246c33789c9138e))))) (q (q (q (q (w 0x5421789910022 0x3154339823c8027 0x1eec072876f0e5e 0x4c44f85170f8e) (w 0x4a40488cd5059a 0x2c4c08005110e 0x25bc254891b136a 0x24d40f18011001e)) (q (w 0x544e3837d0006 0x644b140138012 0x4e00a891b0026 0x1f1c380878506b5) (w 0x145c44f80630246 0x371c297801f17b6 0x24d40f1801310ce 0x2604001814b000a))) (q (q (w 0x12a448d89b50016 0x4400a800f12de 0xe142e689628027 0x271c48d8013002f) (w 0x2400a842f1322 0x246c04689348027 0x4c008800f12de 0x5a009c0150006)) (q (w 0x271c21789910012 0x4e00a891b0026 0x221c0ab86ed005d 0xe0c19480e1011e) (w 0xcbc34a86290b16 0x1c143de40178012 0x2d400b8867105e 0x26d44b78257126a)))) (q (q (q (w 0x5e004800b1302 0x4a40e78e77158d 0x25bc2968017022e 0x4c63a800b1302) (w 0x5448d8011001e 0x2403c80038006 0x3e0018007036a 0x182008c1890651)) (q (w 0x30741e24013983a 0xc00980071226 0x4c04580028027 0x2c33980568027) (w 0x2c00840178cee 0x38437040118012 0x165c3de8b471776 0xcdc00840198952))) (q (q (w 0x1452008c009016a 0x220200dc01d0f06 0x26bc365801b03be 0x5c33983ed0cde) (w 0x162c33d8681066e 0xf1c3148677000e 0xc00284170012 0xa00bc00f0026)) (q (w 0x28ac1e2401b805a 0x1c00b8913123a 0x162c77a401f8006 0xc1e380130c52) (w 0x9d2010c01f0d2a 0x27ac1e783051632 0x1ef430387850e5e 0x162c5688c6d0f8e))))))) (q (q (q (q (w 0x231c2e282d70296 0xc12011c1e30a5a 0x743c1826f13ae 0x231c16b814b0b16) (w 0x13aa00ec1e30a5a 0x1cbc51a812f055a 0xc6c3e387bd0f76 0x18a42c581df121e)) (q (w 0x1a5421581e3078e 0x8c25384a10a5a 0x1c48980210d72 0x7c00e88730006) (w 0x2c48689150036 0x5c0028013001e 0x2d7c1fa8a368037 0x1aac42a84c70b5a))) (q (q (w 0x3c0f1801306fa 0x4400b890b121a 0x2c00d80b50cfa 0x460048003066e) (w 0x4448e84910031 0x78c00180b5066e 0x3c005890d0026 0x2400b801b1216)) (q (w 0x1394588875c8023 0x348c0338c6d0fb2 0x12a4005890d03c6 0x4405b82d70b86) (w 0x3c00180071226 0x5c00d890b0026 0x64011801e8033 0x6c48584a90022)))) (q (q (q (w 0x5c48689151226 0xc00380050016 0x32002c00f0026 0x19bc3398009000e) (w 0x20c006c0050006 0x247a007c003000e 0x34482800f0f1a 0xe0048003000a)) (q (w 0x265c0038085133d 0x1633980030016 0x26337801500b9 0xc0048059133d) (w 0x44ca40098cde 0x19bc00580091322 0x37ac03080018cea 0x246a000c001000a))) (q (w 0x37ac48d4005810a 0x2444335891f009e 0xe28080030002 0xc48980070009) (w 0x9c2001c0010016 0xc12e891b000e 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h108 h111 h114 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,Z820,(R u114 Z1752 114),Z2806⟩,⟨⟨Z177,Z3974,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),Z1957,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z489,Z4048,Z489,Z489⟩,(R u121 Z1271 121),Z2170,Z3325⟩,⟨⟨(R Z670 u69 69),Z4121,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1537,(R u111 Z2428 111),Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z906 u50 50),Z1810,Z2853⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,(R u85 Z1112 85),Z2019,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,(R Z1336 u122 122),Z2330,Z3425⟩,⟨⟨Z718,Z4139,Z718,Z718⟩,Z1554,(R u114 Z2577 114),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3933,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,(R Z1867 u116 116),Z2889⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R u85 Z1171 85),Z2051,(R u111 Z3245 111)⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,Z1440,Z2359,Z3501⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1589,Z2652,Z3761⟩⟩,⟨⟨⟨Z149,Z3952,Z149,Z149⟩,Z1023,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1214,Z2112,Z3303⟩,⟨⟨Z612,Z4103,Z612,Z612⟩,Z1511,Z2379,Z3566⟩,⟨Z795,Z1656,Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z827,Z1756,Z2814⟩,⟨⟨Z181,Z3979,Z181,Z181⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z496,(R Z4052 u91 91),Z496,Z496⟩,Z1305,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨⟨Z688,Z4126,Z688,Z688⟩,Z1541,(R u111 Z2434 111),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z924 114),Z1817,Z2859⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,(R u21 Z1133 21),Z2028,Z3198⟩,⟨⟨Z518,Z4069,Z518,Z518⟩,(R Z1340 u122 122),Z2339,Z3434⟩,⟨⟨Z722,Z4150,Z722,Z722⟩,Z1559,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u91 91),(R u37 Z1873 37),(R Z2906 u116 116)⟩,⟨⟨Z404,Z4016,Z404,Z404⟩,Z1189,Z2056,(R Z3259 u123 123)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,(R u21 Z1461 21),Z2366,Z3512⟩,⟨⟨Z781,Z4166,Z781,Z781⟩,(R Z1627 u28 28),Z2656,Z3810⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R Z1037 u116 116),(R u37 Z1912 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z469,Z4035,Z469,Z469⟩,Z1219,(R (R Z2139 u41 41) u44 44),Z3308⟩,⟨⟨(R Z616 u108 108),Z4108,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1515,(R u111 Z2412 111),Z3572⟩,⟨Z805,(R u37 (R u1 Z1666 1) 37),(R Z2778 u50 50),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),Z1765,Z2837⟩,⟨⟨Z185,Z3984,Z185,Z185⟩,(R u85 Z1103 85),(R u111 (R u101 Z1995 101) 111),(R u121 Z3150 121)⟩,⟨⟨Z500,(R Z4056 u91 91),Z500,Z500⟩,(R (R Z1313 u25 25) u58 58),(R u101 Z2310 101),Z3341⟩,⟨⟨Z697,Z4130,Z697,Z697⟩,Z1545,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3924 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z929 114),(R Z1842 u44 44),(R Z2880 u64 64)⟩,⟨⟨Z320,Z4000,Z320,Z320⟩,(R u85 Z1157 85),Z2033,(R Z3206 u122 122)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1432,Z2343,Z3447⟩,⟨⟨Z736,Z4154,Z736,Z736⟩,Z1563,Z2613,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R u101 Z1890 101),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1195,Z2062,Z3294⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4092,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2370,Z3519⟩,⟨Z785,(R (R Z1632 u28 28) u64 64),Z2666,Z3820⟩⟩,⟨⟨⟨Z161,Z3964,Z161,Z161⟩,(R Z1041 u116 116),(R u101 Z1934 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z473,Z4039,Z473,Z473⟩,Z1223,Z2148,Z3315⟩,⟨⟨(R Z643 u5 5),Z4112,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1519,(R u111 Z2417 111),Z3589⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1799,Z2841⟩,⟨⟨Z190,Z3988,Z190,Z190⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z504,(R Z4061 u91 91),Z504,Z504⟩,Z1319,(R u111 (R u101 Z2317 101) 111),Z3380⟩,⟨⟨Z710,Z4135,Z710,Z710⟩,Z1549,(R u111 Z2469 111),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3928,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,Z1848,(R Z2884 u64 64)⟩,⟨⟨Z346,Z4008,Z346,Z346⟩,(R u85 Z1167 85),Z2046,Z3211⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,Z1436,Z2348,Z3458⟩,⟨⟨(R Z749 u47 47),Z4158,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1582,(R (R Z2642 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1201,(R u121 Z2100 121),Z3298⟩,⟨⟨Z596,Z4098,Z596,Z596⟩,Z1501,Z2375,Z3525⟩,⟨Z790,Z1652,(R u101 (R u85 Z2736 85) 101),Z3828⟩⟩,⟨⟨⟨Z173,Z3969,Z173,Z173⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,Z1227,(R (R Z2166 u108 108) u122 122),Z3320⟩,⟨⟨Z650,Z4117,Z650,Z650⟩,Z1530,(R u111 Z2424 111),Z3613⟩,⟨Z816,(R Z1735 u50 50),(R u114 Z2797 114),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z821,Z1753,Z2811⟩,⟨⟨Z178,Z3975,Z178,Z178⟩,(R u21 Z1077 21),Z1958,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,(R u121 Z1280 121),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3327⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1538,(R u111 Z2429 111),Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1811,Z2855⟩,⟨⟨Z286,Z3993,Z286,Z286⟩,Z1128,Z2022,Z3186⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,(R Z1337 u122 122),Z2332,Z3427⟩,⟨⟨Z719,Z4140,Z719,Z719⟩,Z1556,(R u114 Z2586 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3935,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R (R Z1868 u108 108) u116 116),Z2893⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1180,Z2052,(R u111 Z3247 111)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R Z1441 u91 91),Z2361,Z3505⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,Z1595,Z2653,Z3762⟩⟩,⟨⟨⟨Z150,Z3954,Z150,Z150⟩,Z1027,(R u37 Z1907 37),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,Z1215,Z2117,Z3305⟩,⟨⟨(R Z613 u108 108),Z4104,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1512,Z2381,Z3568⟩,⟨Z796,Z1657,Z2767,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z830,(R u114 Z1757 114),Z2815⟩,⟨⟨Z182,Z3980,Z182,Z182⟩,(R u21 Z1081 21),(R u111 (R u101 Z1986 101) 111),(R u121 Z3138 121)⟩,⟨⟨Z497,(R Z4053 u91 91),Z497,Z497⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2276,Z3335⟩,⟨⟨Z692,Z4127,Z692,Z692⟩,Z1542,Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z925 114),Z1818,Z2860⟩,⟨⟨(R Z297 u69 69),Z3997,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1141 21),Z2029,Z3199⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,Z1358,Z2340,Z3436⟩,⟨⟨Z723,Z4151,Z723,Z723⟩,Z1560,(R (R u114 Z2592 114) u122 122),Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,(R u37 Z1879 37),(R Z2907 u116 116)⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1190,Z2058,Z3291⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,(R (R Z1470 u25 25) u61 61),Z2367,Z3514⟩,⟨⟨Z782,Z4167,Z782,Z782⟩,(R (R Z1628 u28 28) u64 64),Z2657,Z3813⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R Z1038 u116 116),(R u37 Z1913 37),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,Z1220,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3309⟩,⟨⟨(R Z617 u108 108),Z4109,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1516,(R u111 Z2413 111),Z3574⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R u114 Z2790 114),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),Z1796,Z2838⟩,⟨⟨Z186,(R Z3985 u91 91),Z186,Z186⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z3155⟩,⟨⟨Z501,(R Z4058 u91 91),Z501,Z501⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3351⟩,⟨⟨Z698,Z4131,Z698,Z698⟩,Z1546,(R (R Z2459 u47 47) u64 64),Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3925,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,(R Z1843 u44 44),(R Z2881 u64 64)⟩,⟨⟨Z331,Z4003,Z331,Z331⟩,(R u85 Z1158 85),Z2042,(R Z3207 u122 122)⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,Z1433,Z2344,Z3452⟩,⟨⟨(R Z746 u47 47),Z4155,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1565,Z2636,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),(R u101 Z1891 101),(R Z2911 u116 116)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2063,Z3295⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4095,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2372,Z3521⟩,⟨Z786,Z1647,Z2667,Z3823⟩⟩,⟨⟨⟨Z162,(R Z3965 u91 91),Z162,Z162⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,Z1224,Z2152,Z3317⟩,⟨⟨Z645,Z4113,Z645,Z645⟩,Z1525,(R u111 Z2418 111),Z3591⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),Z2794,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,Z1800,Z2849⟩,⟨⟨Z191,Z3989,Z191,Z191⟩,(R u85 Z1108 85),Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z505,(R Z4062 u91 91),Z505,Z505⟩,Z1325,(R u101 Z2320 101),Z3399⟩,⟨⟨Z712,Z4136,Z712,Z712⟩,Z1550,Z2475,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3929,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1851,(R Z2885 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),Z2048,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z538,Z4079,Z538,Z538⟩,Z1437,Z2354,Z3460⟩,⟨⟨(R u111 Z754 111),Z4159,(R u111 Z754 111),(R u111 Z754 111)⟩,Z1583,(R (R Z2644 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1017,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u121 Z2102 121),Z3299⟩,⟨⟨Z602,Z4099,Z602,Z602⟩,Z1503,Z2376,Z3540⟩,⟨Z792,Z1653,(R u101 (R u85 Z2742 85) 101),Z3829⟩⟩,⟨⟨⟨Z174,Z3970,Z174,Z174⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1228,(R (R Z2167 u108 108) u122 122),Z3321⟩,⟨⟨Z651,Z4118,Z651,Z651⟩,Z1532,(R u111 Z2425 111),Z3614⟩,⟨Z817,(R Z1737 u50 50),(R u114 Z2798 114),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,Z823,(R u114 Z1754 114),Z2812⟩,⟨⟨Z179,Z3977,Z179,Z179⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z492,(R Z4050 u91 91),Z492,Z492⟩,(R Z1282 u91 91),(R u111 Z2207 111),Z3328⟩,⟨⟨Z672,Z4123,Z672,Z672⟩,Z1539,(R u111 Z2432 111),Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z922 114),Z1813,Z2856⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,Z1129,Z2023,Z3187⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,(R Z1338 u122 122),Z2333,Z3432⟩,⟨⟨Z720,Z4148,Z720,Z720⟩,Z1557,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3936,(R u1 Z99 1),(R u1 Z99 1)⟩,Z972,(R (R Z1869 u108 108) u116 116),Z2899⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1182,Z2053,(R u111 Z3251 111)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,(R Z1442 u91 91),Z2362,Z3509⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,(R Z1600 u91 91),Z2654,Z3763⟩⟩,⟨⟨⟨Z151,Z3957,Z151,Z151⟩,Z1029,(R u37 Z1910 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z463,Z4033,Z463,Z463⟩,Z1216,Z2135,Z3306⟩,⟨⟨(R Z614 u108 108),Z4105,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1513,(R u111 Z2409 111),Z3569⟩,⟨Z797,Z1658,Z2768,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z836 1) 21),(R u114 Z1758 114),Z2829⟩,⟨⟨Z183,Z3981,Z183,Z183⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨Z498,(R Z4054 u91 91),Z498,Z498⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3337⟩,⟨⟨Z693,Z4128,Z693,Z693⟩,Z1543,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z927 114),(R Z1839 u44 44),Z2871⟩,⟨⟨(R Z298 u69 69),Z3998,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1154,Z2030,Z3200⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,(R (R Z1362 u25 25) u28 28),Z2341,Z3437⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,Z1561,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3940,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R Z2908 u116 116)⟩,⟨⟨(R u1 Z411 1),(R Z4018 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2059,Z3292⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,(R u85 Z1475 85),Z2368,Z3515⟩,⟨Z783,(R (R Z1629 u28 28) u64 64),Z2664,Z3816⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R Z1039 u116 116),(R u101 Z1932 101),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,Z1221,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3311⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,Z1517,(R u111 Z2414 111),Z3578⟩,⟨Z808,(R u101 (R u65 Z1692 65) 101),(R u114 Z2791 114),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),Z1797,Z2839⟩,⟨⟨Z187,(R Z3986 u91 91),Z187,Z187⟩,(R u85 Z1105 85),(R u101 Z1997 101),Z3158⟩,⟨⟨Z502,(R Z4059 u91 91),Z502,Z502⟩,Z1316,(R u111 (R u101 Z2313 101) 111),Z3352⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,Z1547,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3926,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,(R Z1844 u44 44),Z2882⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R u85 Z1159 85),Z2043,(R Z3209 u122 122)⟩,⟨⟨Z529,Z4076,Z529,Z529⟩,Z1434,Z2345,Z3454⟩,⟨⟨(R Z747 u47 47),Z4156,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1570,Z2639,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3945 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1013 u28 28),(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z440 65),Z4023,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R u121 Z2093 121),Z3296⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4096,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1496,Z2373,Z3522⟩,⟨Z787,Z1648,(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z475,Z4041,Z475,Z475⟩,Z1225,Z2161,Z3318⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,Z1527,(R u111 Z2420 111),Z3598⟩,⟨Z814,Z1712,Z2795,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,Z1801,Z2850⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,(R u85 Z1109 85),Z2016,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,(R Z4063 u91 91),Z506,Z506⟩,Z1328,(R u101 Z2322 101),Z3412⟩,⟨⟨Z714,Z4137,Z714,Z714⟩,Z1552,(R Z2487 u108 108),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,(R (R Z1865 u108 108) u116 116),Z2887⟩,⟨⟨Z379,Z4010,Z379,Z379⟩,(R u85 Z1169 85),Z2049,Z3239⟩,⟨⟨Z539,Z4080,Z539,Z539⟩,Z1438,Z2356,Z3467⟩,⟨⟨(R u111 Z766 111),Z4160,(R u111 Z766 111),(R u111 Z766 111)⟩,Z1587,(R (R Z2645 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨Z139,Z3950,Z139,Z139⟩,Z1018,(R u101 Z1901 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4029,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,(R u121 Z2106 121),Z3301⟩,⟨⟨Z603,Z4101,Z603,Z603⟩,Z1504,Z2377,Z3546⟩,⟨Z793,Z1654,(R u101 (R u85 Z2745 85) 101),Z3830⟩⟩,⟨⟨⟨Z175,Z3971,Z175,Z175⟩,(R u85 Z1066 85),(R u101 Z1940 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,Z1229,(R Z2168 u122 122),Z3322⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,Z1533,(R u111 Z2426 111),Z3615⟩,⟨Z818,Z1749,Z2799,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3897,(R u1 Z16 1),(R u1 Z16 1)⟩,Z825,(R u114 Z1755 114),Z2813⟩,⟨⟨Z180,Z3978,Z180,Z180⟩,(R u21 Z1079 21),(R Z1983 u47 47),(R u121 Z3132 121)⟩,⟨⟨Z495,(R Z4051 u91 91),Z495,Z495⟩,Z1288,(R u111 Z2214 111),Z3331⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,Z1540,(R u111 Z2433 111),Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,Z1814,Z2858⟩,⟨⟨Z288,Z3995,Z288,Z288⟩,(R u21 Z1131 21),Z2025,Z3193⟩,⟨⟨Z517,Z4068,Z517,Z517⟩,(R Z1339 u122 122),Z2335,Z3433⟩,⟨⟨Z721,Z4149,Z721,Z721⟩,Z1558,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z981,(R (R Z1870 u108 108) u116 116),Z2900⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1187,Z2054,(R u111 Z3257 111)⟩,⟨⟨Z551,Z4085,Z551,Z551⟩,(R Z1444 u91 91),Z2365,Z3510⟩,⟨⟨Z780,Z4165,Z780,Z780⟩,Z1606,Z2655,Z3764⟩⟩,⟨⟨⟨Z155,Z3958,Z155,Z155⟩,Z1036,(R u37 Z1911 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z465,(R Z4034 u91 91),Z465,Z465⟩,Z1217,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3307⟩,⟨⟨(R Z615 u108 108),Z4107,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1514,(R u111 Z2411 111),Z3570⟩,⟨Z804,Z1659,(R Z2776 u50 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3902 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z842 1) 21),Z1760,Z2832⟩,⟨⟨Z184,Z3983,Z184,Z184⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨⟨Z499,(R Z4055 u91 91),Z499,Z499⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u111 (R u101 Z2304 101) 111),Z3339⟩,⟨⟨Z694,Z4129,Z694,Z694⟩,Z1544,(R (R Z2457 u44 44) u47 47),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z928 114),(R Z1840 u44 44),Z2875⟩,⟨⟨Z300,Z3999,Z300,Z300⟩,(R u85 Z1156 85),Z2031,(R Z3205 u122 122)⟩,⟨⟨Z521,Z4073,Z521,Z521⟩,Z1431,Z2342,Z3439⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,Z1562,Z2594,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R u101 Z1889 101),Z2909⟩,⟨⟨(R u1 Z417 1),Z4019,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1193,Z2061,Z3293⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4091,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1481 85),Z2369,Z3517⟩,⟨Z784,(R (R Z1631 u28 28) u64 64),Z2665,Z3817⟩⟩,⟨⟨⟨Z160,Z3962,Z160,Z160⟩,(R Z1040 u116 116),(R u101 Z1933 101),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,Z1222,(R (R Z2143 u44 44) u58 58),Z3314⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,Z1518,(R u111 Z2415 111),Z3579⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),(R u114 Z2792 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),Z1798,Z2840⟩,⟨⟨Z188,Z3987,Z188,Z188⟩,(R u85 Z1106 85),(R u111 (R u101 Z1998 101) 111),Z3178⟩,⟨⟨Z503,(R Z4060 u91 91),Z503,Z503⟩,Z1317,(R u111 (R u101 Z2316 101) 111),Z3372⟩,⟨⟨Z703,Z4134,Z703,Z703⟩,Z1548,(R (R Z2461 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3927,(R u65 Z68 65),(R u65 Z68 65)⟩,Z941,Z1845,(R Z2883 u64 64)⟩,⟨⟨Z343,Z4006,Z343,Z343⟩,(R u85 Z1166 85),Z2044,(R Z3210 u122 122)⟩,⟨⟨Z534,Z4077,Z534,Z534⟩,Z1435,Z2346,Z3456⟩,⟨⟨(R Z748 u47 47),Z4157,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1579,(R (R Z2641 u116 116) u123 123),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,(R u121 Z2096 121),Z3297⟩,⟨⟨Z594,Z4097,Z594,Z594⟩,Z1500,Z2374,Z3524⟩,⟨Z789,Z1651,(R u37 (R u21 Z2716 21) 37),Z3827⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z3052⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1226,(R (R Z2164 u108 108) u122 122),Z3319⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1529,(R u111 Z2421 111),Z3610⟩,⟨Z815,Z1727,(R u114 Z2796 114),Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3915,Z35,Z35⟩,Z900,Z1808,Z2851⟩,⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),Z2017,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z512,(R Z4064 u91 91),Z512,Z512⟩,Z1331,Z2329,Z3424⟩,⟨⟨Z715,Z4138,Z715,Z715⟩,Z1553,(R u121 (R u114 Z2516 114) 121),Z3666⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,Z962,(R Z1866 u108 108),Z2888⟩,⟨⟨Z399,Z4011,Z399,Z399⟩,(R u85 Z1170 85),Z2050,(R u111 Z3240 111)⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,Z1439,Z2358,Z3488⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1588,(R Z2646 u123 123),Z3760⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z1020,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,Z1213,(R u121 Z2109 121),Z3302⟩,⟨⟨Z605,Z4102,Z605,Z605⟩,Z1507,Z2378,Z3564⟩,⟨Z794,Z1655,(R u101 (R u85 Z2746 85) 101),Z3832⟩⟩,⟨⟨⟨Z176,Z3972,Z176,Z176⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,(R u121 Z1268 121),(R (R Z2169 u108 108) u122 122),Z3323⟩,⟨⟨(R Z668 u69 69),Z4120,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1536,(R u111 Z2427 111),Z3616⟩,⟨Z819,(R u114 Z1750 114),Z2803,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
