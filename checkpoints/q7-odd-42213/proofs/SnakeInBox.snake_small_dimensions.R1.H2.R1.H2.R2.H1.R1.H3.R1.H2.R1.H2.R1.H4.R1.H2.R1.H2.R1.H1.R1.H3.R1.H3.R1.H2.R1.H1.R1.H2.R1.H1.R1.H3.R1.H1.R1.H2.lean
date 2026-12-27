import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2592375 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 7449862223) (lf 893035)) (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 102762974708232082422267924) (lf 9445818463007429755056)) (node (node (lf 5838725143) (lf 15033860192) (lf 5838725143) (lf 5838725143)) (lf 140200551866527) (lf 123709890978005) (lf 141304358985967)) (node (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 127007486173319) (lf 53332555735073) (lf 3490121))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 62127843434569) (lf 16175177901)) (node (node (lf 927837191354310790) (lf 1376291) (lf 927837191354310790) (lf 927837191354310790)) (lf 516119) (lf 135804653068439) (lf 2056371)) (node (node (lf 720660063086346376) (lf 16107700336) (lf 720660063086346376) (lf 720660063086346376)) (lf 1153027620231151792) (lf 9298167940976811344076) (lf 141304358772929)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 99135754527527676485861384) (lf 9445746397716005126304) (lf 3473751))) (node (node (node (lf 10134560903) (lf 1573016) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 68723570860061) (lf 5973385289) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 16107044931) (lf 981871590655615122) (lf 981871590655615122)) (lf 46734143692805) (lf 69825364451415) (lf 3326211)) (node (lf 1466531) (lf 1794253) (lf 1892455) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 11275567132) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 5839167571) (lf 13577312605488510992464)) (node (node (lf 117110136283283) (lf 13423149128) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 1810525) (lf 139105067180221)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687899719) (lf 123710025097375) (lf 3178801)) (node (lf 96218610196615) (lf 15906513101) (lf 7584161895) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 14966989007) (lf 1941739)) (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 120960574963860) (lf 1007715)) (node (node (lf 87421443301511) (lf 16107602032) (lf 87421443301511) (lf 87421443301511)) (lf 1144019321196232862) (lf 121510733455517) (lf 140204310257855)) (node (node (lf 88521357631641) (lf 15772467302) (lf 88521357631641) (lf 88521357631641)) (lf 8486430125394151096454) (lf 12986944728738600452128) (lf 3293515))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 12684992677) (lf 53331750395921) (lf 16980484269)) (node (node (lf 114910844559497) (lf 1572899) (lf 114910844559497) (lf 114910844559497)) (lf 1396149972701069334) (lf 1108007568553951382) (lf 1126035161941164210)) (node (node (lf 87971199090824) (lf 13423370312) (lf 87971199090824) (lf 87971199090824)) (lf 1153027620096835744) (lf 9298154428528259072156) (lf 141303419248833)) (node (lf 123705863905425) (lf 114912455614601) (lf 13060772241828601151522) (lf 3490139))) (node (node (node (lf 11208351879) (lf 14228324436) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 132505178579089) (lf 140203907735727)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 106115557187741) (lf 8255168603) (lf 16980599003)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 13758963909) (lf 52232641437727) (lf 3449251)) (node (lf 11611218085) (lf 1925327) (lf 13208364209916567371846) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 13087506460) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 5839151123) (lf 132507192107217)) (node (node (lf 99516071190661) (lf 15436415078) (lf 99516071190661) (lf 99516071190661)) (lf 9298023808194401632412) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 56630687883271) (lf 140202699612319) (lf 3178813)) (node (lf 783718705347707014) (lf 13758931085) (lf 16175145191) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 16040714439) (lf 1941613)) (node (node (lf 96216999387271) (lf 117658348077086) (lf 96216999387271) (lf 96216999387271)) (lf 103915996881045) (lf 1761367) (lf 679987)) (node (node (lf 118208171532423) (lf 1597632) (lf 118208171532423) (lf 118208171532423)) (lf 106115691323553) (lf 123709890928797) (lf 9445881521099197104318)) (node (node (lf 106113677910169) (lf 16107044971) (lf 106113677910169) (lf 106113677910169)) (lf 57729259987013) (lf 123710025212065) (lf 3375445))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 62128917192721) (lf 62129856897103)) (node (node (lf 7674638247921714299016) (lf 1597603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107355) (lf 53332287348821) (lf 17114783975)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 680003) (lf 69825498701915) (lf 1157564758318907584)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 15906709669) (lf 3408225))) (node (node (node (lf 13356032135) (lf 1245291) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 132506252353681) (lf 140203773255855)) (node (node (lf 46731190509587) (lf 16912449571) (lf 46731190509587) (lf 46731190509587)) (lf 139100906021021) (lf 16846135515) (lf 16846119099)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 13490495621) (lf 105785658223678075989245982) (lf 3178773)) (node (lf 99517413499013) (lf 1679437) (lf 131407277777095) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 14698602707) (lf 132507057660081)) (node (node (lf 117108525670533) (lf 16912810108) (lf 117108525670533) (lf 117108525670533)) (lf 69823216705567) (lf 68725987057749) (lf 1139548160517701820)) (node (node (lf 122606218076303) (lf 126458199326806) (lf 122606218076303) (lf 122606218076303)) (lf 118211393167559) (lf 140202699514015) (lf 3227973)) (node (lf 97318121808009) (lf 8707854109071898083468) (lf 132506789404841) (lf 3506553)))) (node (node (node (node (lf 1409359877) (lf 11275468816) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 16040714383) (lf 13429734148749316948012)) (node (node (lf 96217938911367) (lf 15771877406) (lf 96217938911367) (lf 96217938911367)) (lf 846776247694688404) (lf 12617996333166656897046) (lf 2023635)) (node (node (lf 84122774184073) (lf 15033958496) (lf 84122774184073) (lf 84122774184073)) (lf 141300197728433) (lf 139103053717709) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 17046683755) (lf 123708011454623) (lf 123708011454623)) (lf 99135754527527676485877828) (lf 141302345375905) (lf 3490133))) (node (node (node (lf 4764803079) (lf 1245219) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 6510288983) (lf 206715971502168)) (node (node (lf 102815008776339) (lf 15436636262) (lf 102815008776339) (lf 102815008776339)) (lf 1728707) (lf 53332690001951) (lf 3195139)) (node (lf 417827) (lf 647245) (lf 129757943185572) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 17046896766) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1450033) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 86321931657363) (lf 1474728) (lf 86321931657363) (lf 86321931657363)) (lf 106115557073053) (lf 14967070875) (lf 14020088513050675347516)) (node (node (lf 121506572230797) (lf 131954818023496) (lf 121506572230797) (lf 121506572230797)) (lf 7822338331541218279556) (lf 123710025162959) (lf 3195179)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 9076843046387410583718) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 131951865233436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030800529) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 7822122132367603810436) (lf 1597620) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 140200686117051) (lf 68725987057693) (lf 1720444884832075870)) (node (node (lf 8191210140627843104910) (lf 138552827412566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 118210990497927) (lf 9371950412022486253726) (lf 3375433)) (node (lf 1044928033423917192) (lf 7449747535) (lf 15638012073) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 7449731087) (lf 909419)) (node (node (lf 112710479126669) (lf 11275583518) (lf 112710479126669) (lf 112710479126669)) (lf 483379) (lf 102762974726248130400518164) (lf 1007733)) (node (node (lf 5838659591) (lf 15436513382) (lf 5838659591) (lf 5838659591)) (lf 140200551768223) (lf 139103322218715) (lf 141304358985951)) (node (node (lf 53328528793629) (lf 131956428636256) (lf 53328528793629) (lf 53328528793629)) (lf 127008023044231) (lf 12986944728738600517712) (lf 3162443))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 1187857) (lf 1376419) (lf 1187857) (lf 1187857)) (lf 319511) (lf 135804116066455) (lf 1859795)) (node (node (lf 87971199107220) (lf 16913006716) (lf 87971199107220) (lf 87971199107220)) (lf 1153027620231151776) (lf 8265136760400524181660) (lf 141304224686305)) (node (lf 123705863938193) (lf 114912455614661) (lf 1153045214564843680) (lf 3490135))) (node (node (node (lf 11208302727) (lf 1245251) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 114912724066449) (lf 132507192058063)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 68723570745373) (lf 6510288969) (lf 8523833435)) (node (node (lf 981886983952629915) (lf 16107724912) (lf 981886983952629915) (lf 981886983952629915)) (lf 11953832472922519257092) (lf 52232909938719) (lf 3350935)) (node (lf 1859747) (lf 1925325) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 110511187370119) (lf 12080873500) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 86321931657349) (lf 14228455508) (lf 86321931657349) (lf 86321931657349)) (lf 139100905971869) (lf 53332555817045) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 47833655336967) (lf 140202833862815) (lf 3211569)) (node (lf 127005338443943) (lf 14027432077) (lf 62129454243913) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 16040730831) (lf 1958123)) (node (node (lf 918828892453732493) (lf 13087522846) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550824083) (lf 117112082825364) (lf 1007699)) (node (node (lf 118208171548823) (lf 16912908412) (lf 118208171548823) (lf 118208171548823)) (lf 106115691421873) (lf 139103053766813) (lf 9445881521099734106334)) (node (node (lf 106113677910173) (lf 131956831289446) (lf 106113677910173) (lf 106113677910173)) (lf 8486466157489704943750) (lf 12986944728738332016672) (lf 3342667))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 62128917192777) (lf 9298240007368015970476)) (node (node (lf 114910844690577) (lf 1573027) (lf 114910844690577) (lf 114910844690577)) (lf 4228358203) (lf 1108003719927611542) (lf 1024117)) (node (node (lf 50029859676187) (lf 14227767363) (lf 50029859676187) (lf 50029859676187)) (lf 1597507) (lf 9298167940976408625308) (lf 1157564759124345056)) (node (lf 123708011454617) (lf 128106595147913) (lf 1892579) (lf 3211615))) (node (node (node (lf 13355835527) (lf 14362542166) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 132506252353737) (lf 132507191861423)) (node (node (lf 14161207443) (lf 1925283) (lf 14161207443) (lf 14161207443)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 16980598971)) (node (node (lf 33537319477275) (lf 17047249022) (lf 33537319477275) (lf 33537319477275)) (lf 112713432342661) (lf 69825364418591) (lf 3547567)) (node (lf 99517145063557) (lf 1794243) (lf 13208364209916567371814) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 14430150867) (lf 132507192107185)) (node (node (lf 117108257235077) (lf 1376363) (lf 117108257235077) (lf 117108257235077)) (lf 9298010295745849426076) (lf 51133398294557) (lf 1153060609606910172)) (node (node (lf 34636831121435) (lf 138552693194836) (lf 34636831121435) (lf 34636831121435)) (lf 98530627489893313900199942) (lf 140202699579599) (lf 3326269)) (node (lf 1035923583015338118) (lf 15906611405) (lf 15638257865) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 13893165199) (lf 68727060930637)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 103366241173668) (lf 52232641470535) (lf 13651140117477859147826)) (node (node (lf 711652314142883974) (lf 13423345736) (lf 711652314142883974) (lf 711652314142883974)) (lf 141300197744817) (lf 139103322218701) (lf 9445881518900173848766)) (node (node (lf 123705863954585) (lf 16108052592) (lf 123705863954585) (lf 123705863954585)) (lf 57729796874311) (lf 141302345490593) (lf 3391829))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 123709085573321) (lf 62129856897071)) (node (node (lf 7674638256168252850316) (lf 13422362659) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845873339) (lf 48934106603593) (lf 17114783959)) (node (node (lf 120407194837147) (lf 15033172035) (lf 120407194837147) (lf 120407194837147)) (lf 811075) (lf 53332690034719) (lf 1157563658807279808)) (node (lf 8265006124671624773776) (lf 1044945627757707400) (lf 15637979301) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 1925272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 8855446076609906966728) (lf 9372026984762366017742)) (node (node (lf 46731190509573) (lf 16912769148) (lf 46731190509573) (lf 46731190509573)) (lf 106115557138605) (lf 14832853147) (lf 9372081034554964132026)) (node (node (lf 103914654638235) (lf 126457259802696) (lf 103914654638235) (lf 103914654638235)) (lf 14295867589) (lf 123710025195735) (lf 3227925)) (node (lf 12148121765) (lf 6241787981) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 14430134419) (lf 141303419314353)) (node (node (lf 117110136348821) (lf 17047027838) (lf 117110136348821) (lf 117110136348821)) (lf 8523341871) (lf 53332555767837) (lf 1153060608667254972)) (node (node (lf 7010483411371519295630) (lf 14362173526) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 127007486189767) (lf 9371954918371161194702) (lf 3211591)) (node (lf 128104984289417) (lf 1695823) (lf 128108608430249) (lf 3539321)))) (node (node (node (node (lf 4630585349) (lf 12080775184) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 8781650092566125265038) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 131951999451166) (lf 113810124955783) (lf 113810124955783)) (lf 103366241058964) (lf 12617969311018801217558) (lf 2023603)) (node (node (lf 88520954929289) (lf 15436611686) (lf 88520954929289) (lf 88520954929289)) (lf 141300197728417) (lf 121510330736797) (lf 141304359002305)) (node (node (lf 88521223381137) (lf 17047576702) (lf 88521223381137) (lf 88521223381137)) (lf 99135164195684672269221896) (lf 1153045214564942032) (lf 3359063))) (node (node (node (lf 4764917767) (lf 1335448) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 123709085573265) (lf 69826438291503)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 16845856923) (lf 5973401673) (lf 2056315)) (node (node (lf 120407194820755) (lf 1925187) (lf 120407194820755) (lf 120407194820755)) (lf 1859779) (lf 69825498701903) (lf 3227907)) (node (lf 811043) (lf 12175328519692063703106) (lf 127558517031076) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 8855446076609906933904) (lf 62129856946281)) (node (node (lf 99516071190675) (lf 1573032) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472877) (lf 14698569883) (lf 14020088513050675216444)) (node (node (lf 121508719763613) (lf 138551887888456) (lf 121508719763613) (lf 121508719763613)) (lf 1630279) (lf 140202833862871) (lf 3244331)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 9076870068535266164902) (lf 3457393))) (node (node (node (lf 7379454313395251101828) (lf 138548935098396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 102762974726248130400632900) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 13423247432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691307167) (lf 68725718556749) (lf 1720444884832075838)) (node (node (lf 8191210140627843072142) (lf 139652339056726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127007083520135) (lf 1843297) (lf 3408201)) (node (lf 1044931881915957384) (lf 6375989319) (lf 132506789159081) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 100949364644900102929432590) (lf 876643)) (node (node (lf 112711552868493) (lf 12080889886) (lf 112711552868493) (lf 112711552868493)) (lf 417811) (lf 121510330671253) (lf 958563)) (node (node (lf 87421443301523) (lf 1474667) (lf 87421443301523) (lf 87421443301523)) (lf 864796144299262110) (lf 123709890977949) (lf 141304358953199)) (node (node (lf 53328528793617) (lf 138553498501216) (lf 53328528793617) (lf 53328528793617)) (lf 8486466157489772093634) (lf 106389051217826615441096736) (lf 3195211))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 26940249612297) (lf 1474595) (lf 26940249612297) (lf 26940249612297)) (lf 4228276247) (lf 1108007568553951430) (lf 1859763)) (node (node (lf 84122707067016) (lf 17047224446) (lf 84122707067016) (lf 84122707067016)) (lf 9445602264933595480224) (lf 9298167940976811344028) (lf 141304224686273)) (node (lf 123708011454621) (lf 128106595147973) (lf 1153045214430625952) (lf 3391835))) (node (node (node (lf 13355786375) (lf 1597592) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 14161191059) (lf 15436374118) (lf 14161191059) (lf 14161191059)) (lf 1423171021246398492) (lf 1794139) (lf 8523833403)) (node (node (lf 981886983818403986) (lf 16912449603) (lf 981886983818403986) (lf 981886983818403986)) (lf 11953868503918561476612) (lf 69825364451359) (lf 3375365)) (node (lf 99517413531813) (lf 1695939) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 110512261111943) (lf 12886179868) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 99516339658901) (lf 14362673238) (lf 99516339658901) (lf 99516339658901)) (lf 139100905906333) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 8117414157133615939724) (lf 14227955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 56630687948871) (lf 140202699612375) (lf 3359031)) (node (lf 127004935774343) (lf 14832738501) (lf 7047274569) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 14027448463) (lf 1925347)) (node (node (lf 918828892453707908) (lf 109961766567966) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915996995749) (lf 990909030104334484) (lf 1007667)) (node (node (lf 118207768879239) (lf 17047126142) (lf 118207768879239) (lf 118207768879239)) (lf 106115691421857) (lf 123709890928845) (lf 9445881521099734106302)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 12986944727638820388896) (lf 3457357))) (node (node (node (lf 13221601413) (lf 15771762704) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 53331750363153) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 1597475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254906427) (lf 1108007568553853078) (lf 958549)) (node (node (lf 10404224882845128286226) (lf 14228676692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 565315) (lf 1826911) (lf 1157564759124345024)) (node (lf 123708011454609) (lf 1044949476249747652) (lf 15235326117) (lf 3318163))) (node (node (node (lf 11208417415) (lf 15033630816) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 123709085524113) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399665309) (lf 14967087323) (lf 17114816731)) (node (node (lf 33537051025429) (lf 116561655005256) (lf 33537051025429) (lf 33537051025429)) (lf 14295834821) (lf 69825364353055) (lf 3383707)) (node (lf 12148088997) (lf 1925339) (lf 13208337187768711561254) (lf 3342701))) (node (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 14698586323) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 1925288) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 68725718605853) (lf 1153060609606910140)) (node (node (lf 88521357615255) (lf 139652204838996) (lf 88521357615255) (lf 88521357615255)) (lf 98531217785703672605851654) (lf 122609976598687) (lf 3350935)) (node (lf 97318121824421) (lf 14832738445) (lf 15638257833) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 9663963152) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 16040845519) (lf 68727060930605)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 103366241173652) (lf 52232641372183) (lf 2056439)) (node (node (lf 963857191810515078) (lf 14228652116) (lf 963857191810515078) (lf 963857191810515078)) (lf 141300197744801) (lf 123709890863261) (lf 9408965512754617893054)) (node (node (lf 106113677910161) (lf 16912449643) (lf 106113677910161) (lf 106113677910161)) (lf 57729259986953) (lf 141302345474257) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 10470227996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 7674638256168252850312) (lf 13423108168) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325083) (lf 5973401685) (lf 16577781975)) (node (node (lf 120407060603027) (lf 15033983072) (lf 120407060603027) (lf 120407060603027)) (lf 1614019) (lf 53332690001999) (lf 3162371)) (node (lf 1335331) (lf 1044949476249747592) (lf 15906414757) (lf 3473761))) (node (node (node (lf 1122313) (lf 16107372656) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 8265082710607389065360) (lf 8855513644349823500462)) (node (node (lf 1243008891726479364) (lf 17046683683) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106115557138589) (lf 14967070931) (lf 2072701)) (node (node (lf 103914386186389) (lf 13422649416) (lf 103914386186389) (lf 103914386186389)) (lf 13758931077) (lf 140202833862875) (lf 3293467)) (node (lf 11611185285) (lf 7315529805) (lf 9076870068535266394278) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 10469859356) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 14698569875) (lf 132506789224625)) (node (node (lf 117110136283269) (lf 1573044) (lf 117110136283269) (lf 117110136283269)) (lf 8523341855) (lf 68725987057741) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 15772336214) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 113812943986823) (lf 8265145767599913156766) (lf 3227975)) (node (lf 792726454291169416) (lf 5436465223) (lf 16175145161) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 12886081552) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 1712209) (lf 16980517101)) (node (node (lf 113811198828687) (lf 138549069316126) (lf 113811198828687) (lf 113811198828687)) (lf 516147) (lf 12617996333166656798742) (lf 2056419)) (node (node (lf 88520954912905) (lf 1572971) (lf 88520954912905) (lf 88520954912905)) (lf 141300197630113) (lf 139103053717661) (lf 141304358904033)) (node (node (lf 106113677893785) (lf 138554572243056) (lf 106113677893785) (lf 106113677893785)) (lf 99135754527523827993837576) (lf 1013431976714698912) (lf 3408215))) (node (node (node (lf 4765048839) (lf 1376408) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 132505178595473) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 9224227824150620029082) (lf 53332287332425) (lf 8523849851)) (node (node (lf 120409073901723) (lf 1597547) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 53332689936415) (lf 3252619)) (node (lf 1351843) (lf 1695949) (lf 129757540286628) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672337) (lf 8855446076609772716176) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 1376323) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472861) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 121506572181645) (lf 139651399532616) (lf 121506572181645) (lf 121506572181645)) (lf 47834058006599) (lf 123710025162911) (lf 3309867)) (node (lf 6912598055) (lf 14027432133) (lf 9076870067985174806694) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 139648446742556) (lf 42333143965709) (lf 42333143965709)) (lf 8855234388183685070992) (lf 102762089264516544363790356) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 14228553812) (lf 1237015) (lf 1237015)) (lf 140200686117039) (lf 51132995575837) (lf 1720444884831944766)) (node (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 127008023109831) (lf 53332690051105) (lf 3424585)) (node (lf 1044931881915941000) (lf 7449731143) (lf 1080992019110232232) (lf 3416479))))) (node (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 14027448519) (lf 1007723)) (node (node (lf 774704907479523460) (lf 12886196254) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550840499) (lf 120960574963908) (lf 958547)) (node (node (lf 118207768879251) (lf 1925300) (lf 118207768879251) (lf 118207768879251)) (lf 1144019871287689390) (lf 139103053766869) (lf 141304358756543)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (lf 7896134315035445444742) (lf 12986944728738600517664) (lf 3244363))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 62128917192781) (lf 16980484301)) (node (node (lf 114908697059465) (lf 1474723) (lf 114908697059465) (lf 114908697059465)) (lf 4228177943) (lf 999917328870719638) (lf 1728691)) (node (node (lf 87971199107208) (lf 13422362691) (lf 87971199107208) (lf 87971199107208)) (lf 1153027620231053472) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 106113677861009) (lf 128107132035271) (lf 1859683) (lf 3440987))) (node (node (node (lf 10134610055) (lf 13423018056) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 123709085556881) (lf 140203907735759)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 106115557187765) (lf 6376104027) (lf 17114833147)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747322053) (lf 69825364418639) (lf 3416479)) (node (lf 95119098552453) (lf 1794255) (lf 61029808365639) (lf 3457383))) (node (node (node (lf 84122371432581) (lf 10469531676) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 6107619411) (lf 13577312604388730732592)) (node (node (lf 117108525703317) (lf 15033761888) (lf 117108525703317) (lf 117108525703317)) (lf 7084401006900703232156) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 8117414157133615890572) (lf 15772319828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 47834057990151) (lf 122610245099679) (lf 3522871)) (node (lf 127005338427527) (lf 15906480325) (lf 7584161865) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 10201726992) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 14966972615) (lf 2056427)) (node (node (lf 87420906365063) (lf 116558836432926) (lf 87420906365063) (lf 87420906365063)) (lf 103915996995733) (lf 120960574849172) (lf 811091)) (node (node (lf 118208171532435) (lf 1572931) (lf 118208171532435) (lf 118208171532435)) (lf 141300197744829) (lf 139103322218709) (lf 9445881521099733975230)) (node (node (lf 88521357598865) (lf 139653412798566) (lf 88521357598865) (lf 88521357598865)) (lf 44535120453701) (lf 123710025212113) (lf 3359055))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 7674566190327676371080) (lf 1335363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819341499) (lf 9076798001593970114710) (lf 8389566549)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 581699) (lf 53332690034775) (lf 1157564759124213952)) (node (lf 7084274890716363292816) (lf 936859236700815496) (lf 15906709701) (lf 3375457))) (node (node (node (lf 13355901063) (lf 15436284006) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 14832853203) (lf 17114816699)) (node (node (lf 33537319477269) (lf 117661166649416) (lf 33537319477269) (lf 33537319477269)) (lf 117111478853765) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 11342749829) (lf 1053962173398220994) (lf 13208364209916567142438) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 14295916691) (lf 141303419347153)) (node (node (lf 99516339626117) (lf 16107503728) (lf 99516339626117) (lf 99516339626117)) (lf 8523341883) (lf 53332555767885) (lf 1153060609606779068)) (node (node (lf 105014166282391) (lf 123159664394326) (lf 105014166282391) (lf 105014166282391)) (lf 98531217821735768159698950) (lf 140202699579551) (lf 3178821)) (node (lf 128104984289447) (lf 15906480269) (lf 132506789404873) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 14966972559) (lf 68726792233005)) (node (node (lf 113811198713999) (lf 10604077086) (lf 113811198713999) (lf 113811198713999)) (lf 99517749035156) (lf 12617996333166656897094) (lf 2023651)) (node (node (lf 88520954929301) (lf 14362869846) (lf 88520954929301) (lf 88520954929301)) (lf 106115557105825) (lf 139103322218653) (lf 141304359002353)) (node (node (lf 123705863954577) (lf 16913358972) (lf 123705863954577) (lf 123705863954577)) (lf 57729796874309) (lf 123709890896033) (lf 3473749))) (node (node (node (lf 1105927) (lf 10604445726) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 114912858284177) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 53332287348809) (lf 860249)) (node (node (lf 120409073885339) (lf 15435874371) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 69825498701911) (lf 3187075)) (node (lf 319523) (lf 1044949476249731208) (lf 129757943185604) (lf 3490145))) (node (node (node (lf 40133315338245) (lf 16912679036) (lf 40133315338245) (lf 40133315338245)) (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 9372026984762365821102)) (node (node (lf 1243039678521843730) (lf 17046986878) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 139101174472885) (lf 16846151899) (lf 14020088513050675347548)) (node (node (lf 103914386186381) (lf 15772221512) (lf 103914386186381) (lf 103914386186381)) (lf 14295801989) (lf 123710025195679) (lf 3162411)) (node (lf 12148056197) (lf 6241755205) (lf 8781695141208057757862) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 15771861020) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 8043744303020015894674) (lf 9445818464107210014928)) (node (node (lf 6641530511650192507012) (lf 1474627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115691405471) (lf 53332555702301) (lf 69826438225983)) (node (node (lf 8191210140627843104918) (lf 131955757547606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023060679) (lf 9371954918371161129118) (lf 3342663)) (node (lf 1044931881915957412) (lf 6376005711) (lf 16175145129) (lf 3219847)))) (node (node (node (node (lf 78582687194285503361908741) (lf 9664225296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315234829) (lf 53331750412361) (lf 16175177933)) (node (node (lf 927837190414786694) (lf 139648580960286) (lf 927837190414786694) (lf 927837190414786694)) (lf 516135) (lf 122609976533143) (lf 2056403)) (node (node (lf 720660063086346376) (lf 1925312) (lf 720660063086346376) (lf 720660063086346376)) (lf 869299194305052832) (lf 139103053652125) (lf 141304358904001)) (node (node (lf 123705863938201) (lf 139654083887216) (lf 123705863938201) (lf 123705863938201)) (lf 99135754527527676485877768) (lf 1153045214564941984) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1474712) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 6510288981) (lf 8389615707)) (node (node (lf 837756402579759250) (lf 1925315) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 69825498701855) (lf 3293443)) (node (lf 1368227) (lf 1679555) (lf 129757942939812) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (lf 1369121227842879504) (lf 1728595) (lf 62129722695761)) (node (node (lf 99516339626131) (lf 1597608) (lf 99516339626131) (lf 99516339626131)) (lf 103915996946589) (lf 9224371956933029675162) (lf 14020088509751603462204)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56630151028807) (lf 140202833862863) (lf 3326251)) (node (lf 6912532487) (lf 14832771277) (lf 1908841) (lf 3359091))) (node (node (node (lf 86321394720901) (lf 10603487262) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497320592) (lf 102762974726248130400632852) (lf 9445818464106941382832)) (node (node (lf 5838659603) (lf 14362771542) (lf 5838659603) (lf 5838659603)) (lf 140200686117023) (lf 68725718556701) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 118211393151111) (lf 53332689952801) (lf 3457353)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 1925227) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268e26184bf1299 0x26961b084b7092d 0x269e1b28535092d 0x26a64af84b912c1) (w 0x26a425f84b512dd 0x3bc0e5829a9353 0x26b635e86fc9357 0x118424c49af85ea)) (q (w 0x1b5c345847a9363 0xbe417e82129367 0x26de34586fc936b 0xa524dcc7210b49) (w 0x15ac25249bb85aa 0x20143cd49bd8d66 0x1d964028764937f 0x1fea4e0c53f135d))) (q (q (w 0x27163d889c38ffa 0x27262c389c78dae 0x272e34d86a50ba9 0x1c2a4e6c62f0df5) (w 0x1baa4e7c6990d3e 0x274e36489d18c3a 0x5460a880c1027d 0x27562b08557079d)) (q (w 0x1baa4ebc6910931 0x1acc25449d98d8e 0x200a4eec10b13b7 0x1bf43fc89df900a) (w 0x1af42a589e18db6 0x414084801493c7 0x279e080849a93cb 0x12b24f4c4610966)))) (q (q (q (w 0xdc4253c4a70d32 0xd3c24544ad8ab2 0x1f5a4f6c0f513d7 0x1f5e33086d71386) (w 0x24244f7c61d1215 0x25a430e896a93e3 0x27d634a86ea93e7 0x27de17b82fb0425)) (q (w 0x1f9a4fcc191024d 0x1bba4fdc803100a 0x12224fec6c70e36 0x20143c849ff81da) (w 0x1fdc3c24a018f36 0x6ac0c888929407 0x1bba503c127140b 0xb5c4fe4a098d8e))) (q (q (w 0x283640287ae9417 0x28462c58a0f9006 0x12d424b8a010901 0x1a4a509c4610d5a) (w 0x167a3efc74d0fbe 0x15bc4ed4a158e42 0x221447e890d08d6 0x17843324a1791fe)) (q (w 0x281e50389189433 0x286e0d58193110d 0x14a503c127140e 0x1f743d04a1d86f2) (w 0x1ff43c94a1f8f8e 0xeca511c7b11443 0x17e44894a25869a 0x17e42db4a2791b6))))) (q (q (q (q (w 0x2836506879a9453 0xddc2ec4a2b892e 0x1ede3dc87b6945b 0x1e52517c3770955) (w 0x15742544a318fda 0x28d634586f89467 0xd1c2434a37892e 0x28ee15086fc9473)) (q (w 0x129a51ec6c70dd9 0x29062ad8a3f86f2 0x216a504c7191411 0x6240b94a43833a) (w 0x218c076886c948b 0x292634d8294948f 0x25b2525c26b0425 0x293645c8967136a))) (q (q (w 0xca2527c347091d 0x6240ba4a5184ee 0x295622585a494a7 0x295e47180ed11b1) (w 0x29664a680ed11f5 0x1bca3eac8050fa9 0x3b40924a5b8c3a 0x297e16b86f294bb)) (q (w 0x298648680ed12d9 0x25a2531c1cd0525 0x1e22532c90901da 0x7fc1dd875d0f5a) (w 0x182c324821294cf 0x29ae144829494d3 0x100c51b4a6d81c2 0x9dc19043ff87fe)))) (q (q (q (w 0x28de1bc80148807 0x1bba537c1c50535 0x1a1c2414a7185ae 0x30407d447d88fa) (w 0x64417f83268907 0x7fc3a1875e94e7 0x29d623584888ebf 0x47a53bc05103f1)) (q (w 0xbfc0bd4a7981b2 0x29f64da832094f7 0x1bba53fc2d7038a 0x1b2c1094a8185c6) (w 0x27762b789dc9507 0x291c07280e711f9 0x2a1628e8488948f 0x2a1e1d983dd0769))) (q (q (w 0x1e62544c2210425 0x13c442b47998f72 0x24040d588f49517 0x28de19b8a36951b) (w 0x2a3e4b081ab1229 0x2a464b781ab122d 0x734549c27703f9 0x67c0ce8918952b)) (q (w 0x164e2c986ee952f 0x2a660cf81891125 0x2a6e0de81bf03f1 0x1fa254ec7ed0fd5) (w 0x154c51f4a9f9442 0x2a8e11382129543 0x1f0a552c55d094d 0x1b0c37e47c3900a)))))) (q (q (q (q (q (w 0x2aa636484de954f 0x19e2555c6a70525 0x1d740ff4aad8c3a 0x1f563ea88028ebb) (w 0x2abe31786ff1432 0x17cc558c1e503f5 0x13341f283ce9567 0x2ad62d185a5081e)) (q (w 0x7f255bca9f0d71 0xc9a55cc26b038a 0x158c53d4abb84ee 0x26dc24c4a7b8332) (w 0x1d343cd8803157b 0x1d3625c858b0f5e 0x84c026826103f5 0x2a6c0648287022a))) (q (q (w 0x394094479b9572 0x222c00a4803833a 0x434083888b9102 0x27944484abf8216) (w 0x2afe55f88bd1262 0x24b445c89e5111d 0x1d3629b874c93cb 0x2b062fd827703f5)) (q (w 0x2b0e0ce82dd0651 0x293a562c7ed0ffd 0xd342454a4f8a36 0x2b2605a8826958f) (w 0x1b6a565c1870b11 0xd5c2454acd89c2 0x135c38186d2959f 0x19ea369c20d0416)))) (q (q (q (w 0x38c09447038c3e 0x2b4e1a685ba95a3 0x1f3a56ac6d10d51 0x1f3e31e83bb1406) (w 0x1e7a56bc33d0731 0x2b66404879f8fda 0x1fb43be4adb892e 0x1b1c385477d8f66)) (q (w 0x1d6c3f2873a95bb 0xcf42db4adf8002 0x1cdc3b7834495c3 0x18aa571c3bb0f06) (w 0x2b962db85bb0456 0x18ac113822b03f9 0x2ba6170821295cf 0xa6c35386e70919))) (q (q (w 0xb3c5744aeb852e 0x271e4e3858295d3 0x2bb63a387fb0db5 0x1634577c9c50db5) (w 0x2bce29b849695e3 0x137a57ac6110b6d 0x84a57bc1330a16 0x189c2db4af9850e)) (q (w 0x2bf631385b895f7 0x2bfe14586cb0d51 0x84a580c1d30525 0x16e2168c2d105ca) (w 0x283c37e42e5839a 0x1d063a187409607 0x7a23a1c2890199 0x2c1e0288b05837e))))) (q (q (q (q (w 0x14fc40587b70b05 0x2b8423d4b099382 0x1e8e3dc87a295c3 0x2c2e39b876f0685) (w 0x29aa586c3bb0f06 0x1aec37e4b0f81be 0x1af436b4b1185da 0x2c5636486a89627)) (q (w 0x163258bc6bd0db5 0x1ffc36b49c5938a 0x1d2623f87950e92 0x11fa3cac461092d) (w 0x2bbc2c34b1988c2 0x19fc113867695df 0x2c7636782129637 0x27da58fc7b90f01))) (q (q (w 0x62c194832705b2 0x2c8e218858a9643 0x1b5c23e8a310ffd 0x16e42dd8611067a) (w 0x1cec0004b258d5e 0x90c190473b8e7a 0x11c456a473d8496 0x2ca61ec86d6964f)) (q (w 0x1e0c39b87c90c31 0x1d2c3b34b2b8776 0x1d9e0f182128e97 0x2cb618f82ed0df5) (w 0x1b5a56fcadf03fd 0x1df42c64b2f8c22 0x2cce21583989663 0xeea3adc75b03fd)))) (q (q (q (w 0xb1c10947878f0e 0xb7c1668212966b 0x2ce648f8865166f 0x1fec23d868b0db5) (w 0x1f6a3a3c7470f26 0x1f6e3da87938fba 0xa523fdc47315fd 0x1f743bf4b3b8452)) (q (w 0x10ac21888228eff 0x2cfe31486f0967b 0x11ea5a0c6290b71 0x1cd40004b4389de) (w 0x4bc0bb47378e6e 0x2d1e279847e968b 0x1cd60008b0b0e69 0x161a585c2bf063d))) (q (q (w 0x183c58e4b4989e6 0x7b60f6831e963b 0x1c325a5c195063d 0x11845794b4d8d8e) (w 0x2d461ab85ba969f 0x162a4f1c2f513c5 0x121a5a9c49d141a 0x14dc4794b55869a)) (q (w 0xc0438a4b5791ca 0x2d4041845296b3 0x2d2041c19b015a 0x33c0914b5b80e2) (w 0x2d7e067847e96bb 0x1aa25b0c4e10dad 0x47a5b1c2bb0572 0x280c3d54b6580aa))))))) (q (q (q (q (q (q (w 0x2d622a8c5510776 0x93404f4a038d9e 0x2d9e03b812896b3 0xa5a59ac2d31669) (w 0x9e45ad4b6983ae 0x16ec1f385b896b7 0x2db6235848a96d7 0x2dbe33f83e10cf1)) (q (w 0x23fa5b8c24d0141 0x1a3c2e44b73894a 0x2cd25bbc49b16eb 0x2de6193832304ce) (w 0x1bb419186291369 0x26d25bdc6c705ae 0x2df6191832904e2 0x1bb435082210525))) (q (q (w 0x2740bc4b7f844e 0x2e0604a80b4813b 0x11fa5c1c62f0df1 0x1f543324b8589fe) (w 0x1fb440447d58df2 0x2e263278212970f 0x12925c5c5590949 0x12aa5c6c4710aa6)) (q (w 0x88414d4b8f88e6 0x280423f4b918652 0x265c59a4b939362 0xb641094b9585ae) (w 0x158c3874b978592 0x2e6e294859a9733 0x299a5cec4110cad 0x173231cc6390c76)))) (q (q (q (w 0x1fb43ec463b8d1e 0x2e860218126973f 0x3a40948025052d 0x2e962a589ae9747) (w 0x1b6a5d3c269064d 0x10fc2d24ba989fe 0x2e1c3e24bab8a26 0x1f5635e87d4970f)) (q (w 0x23e448389d51109 0xca413989f693ab 0x1f743e34bad8646 0x2ebe21c85a28f8f) (w 0x168a5d8c55d0b45 0x2b425d9c4390ab2 0x152c44e4bb580da 0x48a5dbc9791342))) (q (q (w 0xa6a5dcc1270046 0x90c1934bbb81ca 0xb4c59a89f7177b 0xca413889f6977f) (w 0x25412b4bc18646 0x2cd45df89f704ce 0xca25dfcbc105a6 0xbf44da8b3504e2)) (q (w 0xa525e1c1ad16f2 0x33c3778bc58d42 0x2f1e23d848109c2 0x1ae436d8ac50fd5) (w 0x2f2635586bd158b 0x1f9a5e5c63b0935 0x1ae424e8bcd937e 0x19fa5e7c4bb06c2))))) (q (q (q (q (w 0x13fc5e44bd18bea 0x2f425eac4b517a7 0x27ec35c4bd18896 0x1ae45e6849897af) (w 0x2f6e25a846117b3 0x26c25eec1310579 0x2f5c4d64bdf95b2 0x8c012829a97c3)) (q (w 0x1ae454f847e97c7 0x2e860268ba0953f 0x2f9635586ad12d5 0x7a25f3c6110b79) (w 0x1bb20f4c24b009a 0x2fae15b8be98c3a 0x2fb64b4862f12c5 0x2a225f7c0cf0535))) (q (q (w 0x2f7c5d24a89848a 0x17625efc1010a96 0xb4c5c84bf1808a 0xa6c1438a889723) (w 0x1ae25f9c329052a 0x1e063c087b90fe2 0x2fd625a8ab71709 0x122a5fbcbcd0d71)) (q (w 0x1ab45ed4bf981da 0x2f6e2a58bda97f7 0x1ac42ee869d0e19 0x2ffe352829297fb) (w 0x16e2600c6b10bb1 0xcf41d04c0397fe 0x301e3528296980b 0x2fe2604c6b50bb9)))) (q (q (q (w 0xf842d24c0b88d6 0x1d063a08000981b 0x16ac607c6b10ba9 0x304e2598bde9823) (w 0x129a60ac553094d 0x1ad42ec4c178ab6 0x173a60cc5ab0bd2 0x75c14d4c1b86c2)) (q (w 0x307e04a817a983b 0x1a02610c08f0169 0x82c1744c238bea 0x1ab42308bf4984b) (w 0x309e1bd83b497eb 0x1faa59dcb3b052d 0x156c4ed47eb973e 0x140018114973f))) (q (q (w 0x30ae31687149853 0x1bc2616c3611235 0x1262617c6110d76 0x2f5441a4ad995b2) (w 0x1c32618c2bf05aa 0x27dc1934c33963a 0xc07c4c358332 0x1fb43e24c378016)) (q (w 0x1fb6217880e8f8b 0x1aac25a84611709 0x30ee28784889873 0x30f616d82cb0425) (w 0xbaa5f0c6ab17c1 0x174a61fc2010416 0x11845c94c418b56 0x310e013848a9727)))))) (q (q (q (q (q (w 0x311634c80eb0252 0x2c72623c361092d 0x3126389870f0c92 0xca2625c6131619) (w 0x16f2626c2d304e6 0x31463758c4f8d3a 0x2c7410983010e1d 0x1a8430486ec98a7)) (q (w 0xb5c191829517e6 0x1c4434a871297e7 0x2dfc54186ee8e23 0x315614481148e27) (w 0x2d625b8c04916e1 0x6fc0f44b598092 0x194e305865283d3 0x19521c5c3370715))) (q (q (w 0xcdc1c246558c16 0xe2619b8388870b 0x11da1c3c337070d 0xcd41ac44778672) (w 0x7ae0df81ea86b3 0x18aa32bc60b0cad 0x6f40ec462b8c12 0x2a260de8a8883b3)) (q (w 0x26ea5cec60b1739 0x180430d49bb81ca 0x186630086188c37 0xd0a1a2c32d0689) (w 0xcbc1b54343865a 0xdbe197836e86d7 0x18fa1b6c32f06d9 0x180c31e463f8c06)))) (q (q (q (w 0x16a630285a88c7b 0x2ce2302c0651565 0x12c45a74ab39156 0x2d3e3578b849673) (w 0x2ad25bfc2e116fd 0x18245734ab5866a 0x2e163908bc295cf 0x2f6a5e0c1951781)) (q (w 0x151c1ff4bc38d5a 0x1d26357874887ff 0x18e25edc6011895 0x6545df46398c06) (w 0x29fe0de8a7e977f 0x239fc73f0001 0x1d1400f40018e72 0x1ce63ab81fe803f))) (q (q (w 0xeea0ffc75903fd 0x1e141dd47458f06 0x1d663c483ba8eaf 0xf6a1ddc78b0775) (w 0x1e3c20243db8f1a 0x1e0e3d284ca880b 0x132a3c2c7a90995 0x1ef42d444cb8f4e)) (q (w 0x1e2e3e085a88f13 0x1a4a2d4c7bf0b51 0x1f8c349478d8fc2 0x101640284048d27) (w 0x1e323c1c7fd0f05 0x1f741ed478d8ffa 0x1e163dc878487b7 0x1d1239cc7f50e71))))) (q (q (q (q (w 0x1fdc00047458fea 0x7fe3fb81fe8003 0x1d4a3abc7f70ead 0x1f943b847538fca) (w 0x1dd63f287748ee3 0x1d523c4c7e50f11 0x1eb439f47558f5a 0x1d663d687588e7f)) (q (w 0x523b5c76d0ed5 0xf1400a476d927e 0xce619c8014878b 0x5219ac3350029) (w 0x24f400a478f915a 0xcae19580148f4b 0x5219bc3370029 0xefc00a433b8676))) (q (q (w 0xf2e1e58014877f 0x523d3c8df0029 0x24b400a47a99252 0x1ee648880148f5b) (w 0x523dec9470029 0x250c00a47bf9296 0x1f7649880148f83 0x523f0c9390029)) (q (w 0x24d400a47e3908a 0x1fd647c80148fcb 0x523fbc8210029 0x4c1e7401590d2) (w 0x1ff645883ce8027 0xf3a004c009079d 0x232c3fe400f801e 0x1db6465876c879f)))) (q (q (q (w 0x1e923c7c1b50f1d 0x22bc19547a59192 0xcee0e1833a8657 0x16a23c5c1bb0f15) (w 0x6ec3c445a98376 0x1e9e45187a68f13 0x1eb23d4c8b50f51 0x22ac3dc47ad9172)) (q (w 0x1ef646987bc8f73 0x1f023dfc8d70f7d 0x22f43ee47c1919e 0x1f8646287e08fbb) (w 0x1f923f1c83b0fc5 0x229c3fa47e59182 0x1fde40b87f68feb 0x2f3a00ac85f0029))) (q (q (w 0xcb45ed47fd8bca 0x205e38d8b7a900b 0xba2410c351076d 0xa5c2dc82870c42) (w 0x17dc0e68c070536 0x15542af800e908b 0x22b611786ee90d3 0x1b3c59d82e90529)) (q (w 0xa2414b48b18d42 0x1e9a47cc1cd11bf 0xed2488c0dd01d6 0x2532494c44b0bf6) (w 0x240a496c4b50976 0x19e2498c8fb06c2 0xc1249ac5f10c82 0x1b1c56e870f04a6)))))))) (q (q (q (q (q (q (q (w 0x242431789029273 0x24fe25a89b0927b 0x166a4a1c4b517bd 0xcd24a3c55f0872) (w 0x1fac333494b88de 0x1fae2f3842f0d72 0x175431081e31639 0x1ac432089350e1a)) (q (w 0xc9a5bdc5f70b56 0x9440564bcf85fa 0xbc1494bdb848a 0x315e21583a09897) (w 0x2a0a598cb310741 0x2a0e37986ef044e 0x84a62cc6c70e1d 0x2a9a138c27104ce))) (q (q (w 0x109c1dd4aa78a62 0x1a843784c5b8846 0x317e34f84aa98bb 0x2f72630c5330b0d) (w 0x14b43854bdd850e 0x1aec3774c638c5a 0x31962c186fd09c2 0x319e30086030cc5)) (q (w 0x1b242b3847115ed 0x1d643e5861a95ef 0x31a6271847a8f97 0x138c635c5310b0d) (w 0x31be3598c5898db 0x11fa630c4e318c1 0x1ebc51089df136e 0x31ba638c5870f62)))) (q (q (q (w 0x31ce38d856f05fe 0x1bfa273c4e718d5 0x1222635c2f50a7e 0x26f263ac51d01e6) (w 0x146451c4c7786e2 0x3c00987b89473 0x30bc37c4c798012 0x3c3df4c2f8cc2)) (q (w 0x316263dc99b0012 0x17c6104c7d8e36 0x31fe30886609843 0x1632040c0810159) (w 0xbc437e4c81884e 0x32160888a3e9907 0x180430386d91329 0x1da63b482c4990f))) (q (q (w 0x129a644c6070dad 0x1b0436d4c8b8ada 0x1acc38a4c8d8582 0x32462668526991f) (w 0x8ee11c823b0df5 0x324e198832d08f5 0x129264ac71b1479 0x2b7264bc6b506ee)) (q (w 0x93c5744c998e2e 0x322264dc1bf0c16 0x15bc4924c898c02 0xb5443d4c9d910e) (w 0x190433f4c9f85ae 0x2504392890e9943 0x18944fb4ca3928a 0xa6435086ee994b))))) (q (q (q (q (w 0x181c30186f8994f 0x247450589989953 0x1c6c4904cab932a 0x1c944cf4cad8e2e) (w 0x2682657ccad124a 0x32bc4ce89230e3e 0x32c63208710995f 0x17bc659c3770ba5)) (q (w 0x11ac2464cb58c82 0x162c1fc86f8996f 0x107c1cf4cb98a76 0x32f601983349977) (w 0x1c3c38a86410e65 0x33062358a2e997f 0x2e52661cb1f0fe1 0x12325cac2d711a6))) (q (q (w 0x32f2662c46b01e6 0x247c63c4cbd837a 0x331e36286fa98f3 0x332624583e50a4d) (w 0x1fba665c64715b9 0x189451e47c78f8e 0x4c19b4ccd85c2 0x31241398324999f)) (q (w 0x334638f82ff0316 0x18f2669c21d1655 0x3294340463d8fa6 0x1c5c66647d3864a) (w 0x2400787dc994b 0xe8266ac9750026 0x2b1a3bec58b0efa 0x1b2c3784cd781c2)))) (q (q (q (w 0x336e5c386fe99b3 0x337638f89b51891 0x9cc13489b51865 0x273c2524c338e3e) (w 0x113c0ca87d299bf 0x325a3e9c72504f6 0xbcc3ae4c9788d6 0x338e1ad84a699c3)) (q (w 0x2682672c6cb0dd9 0x1bb2673c89d0a7e 0x33a61098ae90c4a 0x2bba675c473095d) (w 0x3c65e4ced8d7a 0x33c61818c4899df 0x33ce29d85310eb1 0x33d629d85310f0d))) (q (q (w 0x31ea634c46318d1 0x1df263dc99b0026 0x104438a477d867a 0x33e6203845299ef) (w 0x2efc5bc82531669 0x84a5dfc1951782 0x266a139c27304d2 0xa4a5e0c60f0e16)) (q (w 0x2f0267dc1c1037a 0x10b44124bc18c16 0x333666689b499fb 0x1c4267fc6a1052d) (w 0xb4c59a89b50c9e 0x340e16a885e9a03 0xa6a1b7c77306dd 0x2efc4124d0585aa)))))) (q (q (q (q (q (w 0x341e45c8967111e 0x333e1b88379199d 0x264c009800f0f81 0x342e62d858c9a13) (w 0x1622686c0e1066d 0x27b22c4c6670fb6 0xd2c1db47db88d6 0x70458a83ce8697)) (q (w 0x2c12687c33b066e 0x34462ec85d3049e 0x17e02f844f0769 0xed2689ca2308f9) (w 0x9c1d64d158812 0x3842454d17876a 0x161c511847e9a33 0x312e62582949447))) (q (q (w 0x2b7468dc2530ca9 0x1041d74d1d98de 0x348623983389a3f 0x283e2c38a0f0df1) (w 0x2762691c6bd0df1 0x1c32692c6230a32 0x195a693c6490606 0xf41b54d298816)) (q (w 0xdae1ad8398807b 0xcbc1968399124d 0x34b629e858a9a57 0x1292697c6110dbd) (w 0x1acc65a4d318aca 0x34ce3568b92996b 0x1a2438a862d0b95 0x270c3e186db0d76)))) (q (q (q (w 0x34d635c87e90fce 0x1ae2562c68b1589 0x34e63d98d37953a 0x10441c44d3b8b0e) (w 0xe1a2e8c5d11a7b 0x34fe027840f093e 0x1e9a6a0c0c7028d 0x64c08281091746)) (q (w 0x351621585829a87 0x149629583c10a49 0x2382295c5391105 0x1a6435c85e5158e) (w 0x1acc4794d4781da 0x352629c853f11ca 0x161c6a5c7b70fe1 0x2326a3cd471a9b))) (q (q (w 0x353e05980b50042 0xa525a4c4bf1691 0x10cc2d14d5181ca 0x18bc35e87d69aa7) (w 0x5d4128809e8faf 0x11c0504d5582ee 0x2326abc41704a2 0x89401483ed02ba)) (q (w 0x355c0aec0af016a 0x168c2d28129024e 0x2a7a112c44d00e6 0x1e9a54fc4b508c2) (w 0x48c09380db00c6 0x9f45f582129aaf 0xb5c194824516fe 0x23645f5c8a311da))))) (q (q (q (q (w 0x89646d8727044a 0x1b46acc0e90251 0x300a6abcd571ab7 0x2fd411382210bbe) (w 0x1c844da82d30652 0x12d45c9854b11e6 0x1e9c27f810d11ca 0x295c07280db10c2)) (q (w 0x1aac45188ed019e 0x23646ad8d5701fa 0x1c845c889b49727 0x2e444a188f29723) (w 0x41c66b88e511c6 0x4a403187a70196 0x356c6ab88db1726 0x23b411288f111b2))) (q (q (w 0x2fca112c8831146 0x30444744b938e4e 0x14b45fd85df0bc2 0x9cc121871111de) (w 0xc9c59a82c70492 0x250c47987210646 0x335c4718b9311e2 0x41c46d88e511b2)) (q (w 0x1b403187a70196 0x23b4091812901fa 0x32e11288831146 0xc8c19382491669) (w 0x23cc29687210e22 0x239425a89431a66 0x1e9c27f810d11b6 0x39406d80fd10c2)))) (q (q (q (w 0x236452b8d5b1aae 0x89444188a311da 0x2362065c0cb019e 0x236c393832305ae) (w 0x32e11280cb11e2 0x355c08281090f4d 0x32e06588d91ab6 0x236a112c5910b25)) (q (w 0x32e06585938356 0x48a608c5e50d71 0x143c2474d3394ae 0x24c21d815c9abb) (w 0x1e9c5f5800f00b6 0xb5c06d80e90646 0x1c9c45188ed1726 0x2e4e46c85130a06))) (q (q (w 0xc8c19482450e25 0x23b45c988d905ae 0x164c46d87271146 0x2e4e26086b88e27) (w 0x2fae2c98a570251 0x288461c810d11c9 0x3a43f488610f4e 0x236c46c86b91006)) (q (w 0x130438988f10d5e 0x2fc06780cb11c2 0x23626afc593024e 0x35865fa886101ca) (w 0x1c845c88d010645 0xb545ea88609ac7 0x357c0944d65857e 0x23bc2f3859317d6))))))) (q (q (q (q (q (q (w 0x30d25f5c0cb11c2 0x31346b3cb3504d2 0x164c45188ed11b2 0x220a6b4c8db0e52) (w 0x23c46b48d6b9286 0x2eb46b54d6d8e26 0x23c445188ed1ada 0x236c39485930e26)) (q (w 0x35b62c981289ad7 0x30cc2ea81e9064d 0x228c47686b10c82 0xc433485be9adf) (w 0x34fc19b85a3005e 0x16ac2ec85d5009e 0x250c52b4d71817e 0x220c6b886b511ca))) (q (q (w 0xc9c19481e91ad2 0x1c4c47880cb1146 0x1ca42d58d6f11e6 0x295a6b4c59311b6) (w 0x23cc35a88e51ad6 0x179447485ab1ade 0x1ca42ef80cb11c2 0x2c126b5c59311b6)) (q (w 0x35ac6b88d6f809a 0x164c4518d6904d2 0x177c2f288e90e52 0x35a606588e111b6) (w 0x220c6268d671759 0x228c4768bdf11b2 0x18844da4d678e52 0x49a6b5c679064e)))) (q (q (q (w 0x2fac2c98d6d1ad2 0x1ac43208c3297d7 0x35a659a88d89867 0x164c13982f90646) (w 0x228c46d82690e52 0x2fac6af4d6d91da 0x4a452b85930252 0x359c4724beb8b26)) (q (w 0x1c4c6b088f09abf 0x35862c98123019e 0x2f8a566c2bf1599 0x4143d388d91aca) (w 0x1c4c4788d610082 0x220a6b0cbeb11b6 0x32c4708d611826 0xe22609c71311e2))) (q (q (w 0x12a42558559008a 0x28ce0858a329ac3 0xbc4477861514cd 0xe7c441826907fa) (w 0x218420e855d172e 0x13a427f85a50b3e 0x2f2436c84e109f6 0x23b41918327057e)) (q (w 0x228c47588dd1142 0x1fc458f87e91386 0x1be45f0824105da 0x1ae43f389df0d7a) (w 0xce2178c6af0982 0x48c5dc80c5007e 0x157401fca3302f6 0x1ad417a88830216))))) (q (q (q (q (w 0x1ca4477862f11d2 0x2f8437c82ed05e2 0x277c35e80551146 0x1abc26086b90fce) (w 0x220c085803e818b 0xfe17688a305ea 0x220c2e7810b19c5 0x1ad447482f5053e)) (q (w 0x2fac2c986f7007e 0x15143a242f18a5a 0x2eb430c88830f92 0xe8415f821d067e) (w 0x138420e8bc90dae 0x23bc394859f0b46 0x228c47588dd11da 0x2c7c3f489c30d7a))) (q (q (w 0x1abc26086b90fe2 0x2da446c4ce38a5a 0x46408386a70672 0xd6c25384a50082) (w 0x2fac02a88a3073e 0x359606588e10982 0x107432e8b610b39 0x18bc47486b51aca)) (q (w 0xbc437d840119c6 0x277c58f80c50a5a 0x1f9c3f889c30f86 0x239426086b90fd2) (w 0x164c06588e11826 0x1abc5f5805511b6 0x31638988f10d7a 0x7a42df8671064d)))) (q (q (q (w 0x1ec19e8bb9004a 0x17541ad80450736 0x10742d580550ba6 0x201c15f8aec85e3) (w 0x18b433686fb0652 0x18442df4aed8d7a 0x270c01280270dae 0xbc4022877b00f6)) (q (w 0x13842288aed0ba6 0x23842cf85a3007e 0x1ad42d587290d7a 0x3c004807a807f) (w 0x2fc2178c451088a 0x187c2df477b8086 0x2bb601280270012 0x4c5b0c61f0d01))) (q (q (w 0x2bb403d87a704f6 0xfc2a982f10ef6 0x1ca447686b51766 0x23bc4748d5f0b56) (w 0x177c26085e70bca 0x164c06588e1018a 0x23c43578beb11b6 0x19046b5403f8e26)) (q (w 0x179447788e91ada 0x228c47685df0bce 0x1c842c980cb11c2 0xbf46b440c591b6) (w 0x228c47683270652 0x34c1b18ade85e3 0x32341cf861501a2 0x10bc3f58bf509fe)))))) (q (q (q (q (q (w 0xb5440c823510c2 0x22844768b85166a 0x270c45188eb11ba 0x1ae43f88b1f0fd2) (w 0x96446c86af0966 0x16fa56fc72105e2 0x884113842f180a 0xc8c5be89b51032)) (q (w 0x1ae43f88b1f15be 0x23b41788d6d11de 0x2fac02a85931146 0x1c8438988f10d5e) (w 0xfc47980c511b6 0x2bb606588e10966 0xe845c2c33d17cd 0x2c7c110842f0fd6))) (q (q (w 0x16ac3f889b51032 0x96435c832316fa 0x23b41788adf0bfa 0x12cc39086af1146) (w 0xbc46b688ef11c2 0x1c4c47880cb15da 0x1c845f580550b26 0xfc47980c511b6)) (q (w 0x101c2058cde95bf 0xbc46b680a908ae 0x156c2d1859f07be 0x1c8456f88e50d66) (w 0x164c065803f11e6 0xe2201fcbeb11b6 0x46420388d91ac6 0x2e7c25285a30082)))) (q (q (q (w 0x23b423586b30ab6 0x2fac2c980cb1146 0x236c390803f11c6 0x26d411085bc8153) (w 0x184447487110b56 0x199c19e83610c5a 0x10741d0839f0cca 0x1c8445188ed0b46)) (q (w 0x10c2ee422184b2 0x123c47489110b56 0xcf41ad83610c5a 0x163c1d0839f0cca) (w 0x1e9a2c7c055083a 0x143443480130012 0x15542af858f1372 0x96402a88ed0442))) (q (q (w 0xe7419e8bf88443 0x1ac4474836111b2 0x2c7c3c982210d32 0x12ec35c87f10fde) (w 0x35b447780a911ca 0x238439080c505e2 0x15446d85930196 0x1aac01f88e317d6)) (q (w 0x220a054c71311e2 0x2e9446c8d331a86 0x2a4479803f0b26 0x31634d871311e2) (w 0x27fc14a89c31599 0x31446c8a57100e 0xfc47186990d36 0x2a447986bd0d56))))) (q (q (q (q (w 0x316472871311e2 0x344469f8baf070d 0x23bc47487290b56 0x23842ef85e70bca) (w 0x1e9c0138bf88443 0x220c6a181050d4e 0x1ae43f389df174a 0x236469980410442)) (q (w 0x238c5f588db0b26 0x1c4c47886ab007e 0x239425d80a911e6 0x2a606280cb11c2) (w 0x10408380270f4d 0x2a446c8d331816 0xfc4718beb0b26 0x1a3c15185cc807f))) (q (q (w 0x26fc3e18497093a 0x31650684988153 0x352c2c540cb8b0e 0x10b447042218d72) (w 0xc843358c9485e3 0x163e5a68649187a 0x2d322c9c52b11c9 0x179c35c47138e36)) (q (w 0x179c21582209223 0x283603381288443 0x26fc4ef8a3b0931 0x295e03183389477) (w 0x2f8c3d382891375 0x200c16a81230082 0x2392566c0e5033a 0x2b7e29685390952)))) (q (q (q (w 0x2bb646c8acd11b5 0x352456f847311c9 0x19c3d34baf8a72 0x48c09481050212) (w 0x4240934beb831e 0x32a5f8c05b031e 0xd7c2e44c058202 0x18bc37f435f8c62)) (q (w 0x3a406d87a69827 0x325266fcbf117d6 0x9f2671c2d70c3a 0x69c19087110492) (w 0x18a430e8817136a 0xb5c64a88a311da 0xfac29184cd0e36 0x344616b8c951416))) (q (q (w 0x34ce62689b50645 0x20626a1cd391691 0x60c0c3888319be 0x3526086812699bf) (w 0x220c4728539127d 0x3f408281071abf 0x3596080893e9ac7 0x15940a182c70529)) (q (w 0x1acc23980cd0952 0x220c5d78d6511ca 0xa246b181230322 0xafc6974d678f4e) (w 0x75c352829b0b72 0x1ae42ef8d2f96d2 0x1ab425f886109e6 0x239c68888f111c6))))))))) (q (q (q (q (q (q (q (q (w 0xfc57688d911b6 0x1ecc54e87b11386 0x4240868d5e9ad3 0x16ac3bd4d5f81fa) (w 0x177c2f288e90d62 0x49435c806311c2 0x12fc6b48d671abe 0x2a743d789bf0d5a)) (q (w 0x238c57688db0f66 0x359e01f88e711b2 0x35a647085e511d1 0x1ae425583790706) (w 0x239422f8d5f0d66 0x36c61c8b4f0f4e 0x2a746b380cf01d2 0x1ebc3d98a21137e))) (q (q (w 0x1ab425f88610f62 0x239c68888f111c6 0xfc46c8aed11b6 0x239451f88e09acf) (w 0x220c40c8539085a 0x14b409389f9034e 0xbc61788818947f 0x28fe51f805b00c6)) (q (w 0x6444414d5f9abe 0x2ebe06d8baf0246 0x4940d3806d05e1 0x2ebc3d380e91772) (w 0xd442fa83b69ad7 0x10c421688ef11c2 0x10740d3811b1032 0x357c6b58d630f4e)))) (q (q (q (w 0x2d2425f84f30b1a 0x2bb44308cdf1ace 0x239c47188db11b2 0x19c1784d6d807e) (w 0x3a46b681291ab6 0x357c6b58d630f4e 0x13cc6b3858d1692 0x12fc576886119be)) (q (w 0x239c46c88db11c6 0x3a469742f1807e 0x41408385929a5f 0x42408685929abf) (w 0x177c6978d5f0f4e 0x1ab425f84f30d72 0x359c5a48d1111e2 0x2bb44308cdf11c6))) (q (q (w 0xfc47388d911b6 0x26fc3f3879d1386 0x28fc6b542f185e2 0x359c5a4858d05e2) (w 0x218466f88db09e6 0x239c25f88d915da 0x2ee2178c8e3007e 0x2ebc44187a70322)) (q (w 0x2c5c47845938a7e 0x49251fc2bf05ae 0x29aa58bc0e917c6 0x2c5c3d38a6b81b6) (w 0x2d243d889c3147e 0x1ab466f84f30b26 0x359460c88e48b27 0x2a7435c85e511d2))))) (q (q (q (q (w 0x1ebc3d988ef137e 0x10b429f858d0442 0x64440c88e11106 0x16c0318043008a) (w 0x1ab425f81250246 0x2ebe35a88e8962f 0x11447084ab0bca 0x220c0c889f91aae)) (q (w 0x117c23088e505ea 0x288454e847f0d72 0x2d2463887b10f66 0x2c5c06786ad097e) (w 0x2c5e2798cdf0b26 0x129c441804513f1 0x2c5c296853f16ae 0x32a2c9c8f30b26))) (q (q (w 0x2c5e4728b5708c2 0x76c2e289cb11d1 0x1a342ef82a91896 0x31ac37e86b90c5a) (w 0x270c4ef8a9d147e 0x1ec43d787b30e96 0x14fc17a8b490f76 0x41c08587a71106)) (q (w 0x164c07e8b17021a 0x12fc35682f111e6 0x337c46d88e309e6 0x239c46c8aed10c2) (w 0xb5c46d42f1807e 0x2fe22e2c8d90b27 0x1a8435386ed0b6a 0x3b42e282950536)))) (q (q (q (w 0x28ea2e2c8d905e2 0x1a0c34388e516ae 0x2a7409286b9021a 0x2cc43d787b300aa) (w 0x23bc21585e70b1a 0x236c38d872511e6 0x337c1a688e10986 0xcf465e84e110c2)) (q (w 0xa245fc89ff18ea 0x239c14a829b0d4e 0x236417880ed007e 0x164e46c85930b8a) (w 0x220c0bf81090245 0x2a43da85390b1a 0xd841cc87790efe 0x3b401f88e7096e))) (q (q (w 0x27fc2708bf9067a 0x1e9a054c8d905e2 0x48c5d181290082 0x1a9c23782950636) (w 0x16b435445c581da 0x1ff447445ad852e 0x239444185d90a72 0x434084804f009a)) (q (w 0x10b4054477981fa 0x239447488190bca 0x494254877b00b6 0x16cc1a688e10ef2) (w 0x2fe4076803f11ce 0x23c435582f111b2 0x10409440a98b26 0xa6c18d87798246)))))) (q (q (q (q (q (w 0x1a9414487a70152 0x134426680ed0b5a 0x2b345fc83e50a4e 0x17144ff803f0b26) (w 0x1ed646c82f111b6 0xcc094831b0535 0x17145fc87b5004e 0x236417880ed11b6)) (q (w 0x2bbc34580ca8b8b 0x41c6af88e50f6b 0x337c07e80410f4e 0xc6c43081230252) (w 0x130c46d82bf159a 0xcc56388e10d56 0x27fc14a829709c2 0x171434c869b17f2))) (q (q (w 0xbc4076803f11ce 0x17162c988f111b2 0x2bbc2f28baf16ad 0x1aac47986bd1792) (w 0x29cc2954a3f8986 0x239447482491a8e 0x1acc35889b50e22 0x149c66f84cd147e)) (q (w 0x236c5668b3510c2 0x2b1c47086ab0986 0x2cec27083e5057e 0x1a6c5fc89ff052a) (w 0x239c45188ed0d32 0x236417880ed007e 0x28fe2e2859311e2 0xd844d28c630b91)))) (q (q (q (w 0x12940868d3c95db 0x220c2968adf0e16 0x2b344304adf93ba 0x2cc60c18b1791b6) (w 0x27744418adf1a76 0x1a2457688e508d6 0x26fc3e186db0d76 0x1ae43f487e71386)) (q (w 0x1aac47485e5158a 0x16e256fc4c3071a 0x1b7c2d68611051a 0x1ec435d89c30b56) (w 0x34ec2c38aef0bbe 0x16b615f84c30d56 0x2bb62968d0111b5 0x27744418b310b5a))) (q (q (w 0x228c476846b1816 0x28fc15f8adf01da 0xbc42c988f10b8a 0x16b601f88e711b2) (w 0x171445188ed15d9 0x34fc5fe4aed91b2 0x29cc32781230486 0x2cd4680819105fe)) (q (w 0x3b445188ed11b6 0x2ebe46c82f10b8a 0x19042d5835b0ba5 0x1a2c47789bf092e) (w 0x2bbc11085df0f5e 0x220c5988d3b0b0e 0x16b44728aed175e 0x164c47886ab15be))))) (q (q (q (q (w 0x171451f84c3071a 0xfc47388d905e2 0x2cc457745ad857e 0x48a56fc6bd0a7e) (w 0x16345ab817f0216 0x2fac40c842d0b06 0x20043db8adf1106 0x16b447986bd0db6)) (q (w 0x23c435580ed057e 0x236417884c30b26 0x2a22d6c03f11ce 0x164c01f83e51922) (w 0x1a9c5fc8cbd0d4a 0x236c56682890536 0xbc451f80ed052a 0xa5435389ff11b2))) (q (q (w 0x2a646c82f101da 0xfc47384f9162d 0x206646c859311e2 0x16b640c85ad0151) (w 0x1344186870f11e5 0x236c25c8adf099a 0x56c47288830a4e 0x494094810d0212)) (q (w 0x335c1f287a700c6 0x3b45fc89ff13da 0x28fc355803f11ce 0x23c446c82f10b8a) (w 0x16b447088190b26 0x32a2e2c0a9057e 0x3f4084817f0a56 0x14ae03181250252)))) (q (q (q (w 0x2d5c576838b075d 0x149c06583bd07be 0x4940bf815b01fa 0x14ac3d380251746) (w 0x239425c834d091e 0x11b4237846b052e 0x2a42e286a708be 0x164c40c85ad11c2)) (q (w 0x239c46c82f101da 0x271436f40a9807e 0x16b634b85ba8a57 0x171635c86830df9) (w 0x14e435c8d4b0b05 0x18ee31d89a49033 0x16e2441c2bf1791 0x23ba4d2c62103a6))) (q (q (w 0xbfc19149c58bce 0x16d42464a3f8322 0x1a8435386f1159b 0x1ebc2c14adf852a) (w 0x2c5e0678b6495db 0x16e2598c35b1671 0x90c0564b578b56 0x12aa5b2cb05012a)) (q (w 0xd342474ba388d6 0x163e666858e975f 0x12725f5c41d0cf9 0x2a441e4bfd86c2) (w 0xb7428e89fc98c7 0x2c0e581858698eb 0x18d41ae83ff0809 0x17221ffc9df137e))))))) (q (q (q (q (q (q (w 0x11ac2434405943e 0x2c061698b009923 0x335e0ca8271063d 0x2dda66fca0b11e1) (w 0x168a5bbc9bf0f86 0xad45444d018896 0x1aa2544c3290646 0xc42444d118b56)) (q (w 0x1ac5684d3d890e 0x13c43578c9295a3 0xa541448cbc9a8f 0x3041954d578536) (w 0x1abc27f8c929abf 0x359e32487109ac7 0x35ae388825502f5 0x2c8a6afc0eb1abd))) (q (q (w 0x75c1954d6d830a 0x35c614a829b0512 0x36c6b9c0e90655 0x251447b82d71ae2) (w 0xcac06088f89ae3 0x200435c85df1a5e 0x28843cc80a90fd2 0x35d63558d4709e2)) (q (w 0x35de29c81830195 0x27fc4954d798202 0x134c6b88d751af7 0x35ea6b8c8f709b6) (w 0x136c47b8d71097e 0x31c0914d7189a6 0x23dc6ad832b0182 0x12226bac4c1124e)))) (q (q (q (w 0x6ac6ba892b1abe 0x237454a89409abf 0xe6c2ef85e700aa 0xe6e196832f0732) (w 0x6ac26984d90b3d 0xa7432d86fa9aeb 0x1fa440086b90dae 0x358c27f8a210f32)) (q (w 0x1f7c14089bb10ce 0x1aac199833113be 0x26ac1954d7b8d7a 0x219c054813505aa) (w 0x24ac6bd87911ac6 0x25244a0894513fe 0x35d439087290e4e 0x35c44998d5f11ee))) (q (q (w 0x166a09ac4d309b6 0x4d44214d5f8896 0xcbc2f38b32826b 0xcbc4f34b33865a) (w 0x4d448749e78662 0x19341b985d2826b 0x73414d43738d62 0x1ac4320870a9ac7)) (q (w 0x35d623589dc9ae3 0x35ee0cf81930281 0x35f62ac84330b39 0xe726bfc6b51965) (w 0x1b1c4e84cc39986 0x360e2af87109b03 0x12d44f38a011925 0x241954a018d5a))))) (q (q (q (q (w 0xd441d74d858026 0x362650088889b0f 0x1c446e4d8b925e 0x10b440f81a7023e) (w 0xb540a24d8d8736 0x6440a04d8f8562 0x1ad42554d91833a 0x365616e86f29b27)) (q (w 0x1bba6cbc8670c3a 0x366638d86c705ba 0x48a6cdc27714e5 0x31c6c84d9d8322) (w 0x4926cfc1250252 0x1dc6cf4da180ee 0x28be35a8a2e9b3f 0xa6a6b9c0c11ae5))) (q (q (w 0x23e46c74a899512 0xcaa6b9cd731ac6 0xa5414d82890396 0x2a46b988f69b1f) (w 0x1c42054c90f026a 0x1bc209ac6470ae2 0xb6c3764d738a3a 0x210a6d1c6290d8e)) (q (w 0x189c37840a98152 0x12a420784aa9b4b 0x36a60d581229b4f 0xc8c19482451545) (w 0x126a551c93b115e 0x1bca6d5c331065e 0x1c408f4dad8c4e 0xf942454daf831e)))) (q (q (q (w 0x33242444db18912 0x36ce1be89bc9993 0x12a26dac50d091d 0x129a6dbc4a5009e) (w 0x36ee0888db986fe 0x145c2898141001e 0x18742dc4dbd8016 0x370602684aa9b7f)) (q (w 0x1a6c6e1c1cd052d 0x35ec084817a9b8b 0x346c3874dc78016 0xd342db4d1b8e16) (w 0x243c38d89449b93 0x2c7c3f886b90d56 0x243a6e5cb330bce 0x12e46e589410e3e))) (q (q (w 0x1840fd4dcb924e 0x26b414e878c9b9b 0x2ccc65186ab0d7a 0x1e843d1877f1016) (w 0x252429b8af30f3a 0xcc419789271b96 0x24aa14ec4b90666 0xae41494dcb9426)) (q (w 0x2ae412183190426 0x7342fc81f903fa 0x210c03188dd11ee 0xa7449d88af121e) (w 0x14fc444429d8152 0x373e2b6800e8573 0x12ba6e8c46b1471 0x13740a24dd386fe)))))) (q (q (q (q (q (w 0x39c54244dd8d96 0x1e026eac46b150b 0x49a3c0cb330bce 0x18c25384d91b22) (w 0x1e046ebc92706f2 0x3766086800b0d5a 0x129c26c8dcf0281 0x373e00583791ba2)) (q (w 0x164c47b806114b9 0x1b546518dd91256 0x36422c9c90f021a 0x3b44ff812309a6) (w 0x27dc18f4ddb88d6 0xafc0c88ab91bbb 0x1ae436d88890bbe 0x200403082771382))) (q (q (w 0x1e6446e89df0fd2 0x351c27887911442 0x1af447b8ddb1256 0x164c4a2872b0d56) (w 0x2c49d88af121e 0x2524497810d0af6 0x1cbc28e8dce8b27 0x4340058ddb13fe)) (q (w 0x249c49588f708d6 0x24ec2c984c3097e 0x4922c9c92f0af6 0x11426c814101ce) (w 0x11ac6ba84ab13b6 0x1cbe359810d0016 0x243c38f8dd91281 0x164c397892b097e)))) (q (q (q (w 0x2a414e892f1086 0x2c6ed88f6853b 0x18454a4593821a 0x1ae42ef88dd11ee) (w 0x13cc6cb89448e5f 0x28846498d4709c2 0x37644a0872f0fd2 0x164e2c9892b0d5a)) (q (w 0x2c2c984c31bad 0xa74054890f021a 0x2a5603089f88b27 0x11e408482f1121e) (w 0xb745e388f69927 0x2884487894510ce 0x28043ce84f109e6 0xcc4649888913ce))) (q (q (w 0x24bc35684b9065a 0x136c26984889403 0x644076811e89b7 0x237448788f700c2) (w 0x161a5e3c92b0212 0x136c6cf4c9382fe 0x207c0d380b489b7 0x11c20e842d04ee)) (q (w 0x2ccc6c6839b1282 0x18407684db124e 0x1dfc4878c6311ee 0x2f1c44489e70f42) (w 0x24bc25c8a011256 0xa7614e80a90b26 0x25141cdc2d71ac5 0xa7442144db8d56))))) (q (q (q (q (w 0x1c9c53888f6853b 0xa74499850f121e 0x1376054800b09ba 0x164e0d587270b3d) (w 0x3c15a809b1b8d 0x164c2698513028a 0x14b44df89e71112 0xcbc2408a130f22)) (q (w 0x2c19683311276 0x1e8635684b51086 0x33c47b82d71511 0x24ec39381ab0f42) (w 0x1374495890f1086 0x137614e89330152 0xdec2d581e51801 0x2a8c15a83228f43))) (q (q (w 0x243c39382dd0de6 0x24cc26e819f0a2e 0x50226ec843053a 0x36da0a0c4d90aba) (w 0x1bca4f3c6950d3e 0xaec6d24a01981a 0x51c00785170562 0x13642ae85590282)) (q (w 0x243a0a0c00b1276 0x35ec6de859f0e4e 0x243a15dc00b1276 0x50415d84d30b26) (w 0x2a426e892f1086 0x32120a0c29d1266 0x3b46e542bb8aba 0x18446e44dd819e)))) (q (q (q (w 0x12ec6a4892e9427 0x24ba599ca130356 0x2f1e07e810d1b56 0x24ac600c0ed11ed) (w 0x33c3ce8a210902 0x2ccc0938129178e 0x1aac19683311426 0x30040944a138356)) (q (w 0x284c49380630356 0x18c40188f69667 0x362a600ca13124e 0x13fc093810d0212) (w 0x2ccc4958c0110ce 0x6ac509892700c6 0x2cce1a483ae9427 0x284c4214c01887e))) (q (q (w 0x24cc0a08945121e 0x358a054c0a9053a 0xb540b1414185aa 0x9dc340429d834a) (w 0x210c0d5890e9427 0x351e0768bae981b 0x36c14484730199 0x2a840074d7b820e)) (q (w 0x156c2cd4aa1895a 0x363623784889b17 0x23726c2c00f1b09 0x92c1934d978bee) (w 0x2cd41328d9f83ee 0x1ca446e81cd14a2 0x365c606893b115e 0x339630e8ce49b4b)))))))) (q (q (q (q (q (q (q (w 0x36126d2cda5121d 0x91433e4d859276 0x36e60868db89b7b 0x4341bc8c011541) (w 0x17e446e4aa180c6 0x49c02681f89803 0x300401f8c0d039a 0x8c4315403f80c6)) (q (w 0x371c60385bc9b8f 0x373e60083b69b97 0x140c26f4dd78866 0xd42dd8dcb0d3a) (w 0x154c19580e903ae 0x36140548d7b08e2 0x30046d2803f1bae 0x37660e688dc9b97))) (q (q (w 0x372c1c585ab0b76 0xfc6eb8c010766 0x372c21f8dce9b97 0xa246ec82969b97) (w 0x372c1a8832b01b6 0x11bc563403f807e 0xfc03b88dc9b97 0x373e2d585ba807f)) (q (w 0x2aa201fc03f1085 0x6a40944dd78aa6 0xe742178055103e 0x1ae43f88b1f1a56) (w 0x1ab42f3832d065e 0x2504493892b0982 0x34ae421803f1b4a 0x1a7c487872714e1)))) (q (q (q (w 0x1ae26ecc50f1876 0x330e196832f1986 0x35ec60580270655 0x10466184bb125e) (w 0x6ac091812900aa 0x37644a286ab121e 0x179c05488431a56 0x36944a0803f124e)) (q (w 0x210c076892a9987 0x3b44214d2b8982 0x15460681269bb3 0x1dfc1958bc7073a) (w 0x1e5c07480db137e 0x1ab424088430f22 0x33c6958dd91256 0xfc49385e71986))) (q (q (w 0xcc41978da51282 0x2fa44a0403f865a 0x1b3426f477f8bce 0x102c38847978aaa) (w 0xd341d64c0d8812 0x34ae03b83b49987 0xf84243869f0dd5 0xddc2ed4da587ba)) (q (w 0xfc47b4dd98d6a 0x376e0d585a2807f 0x36da6efc22f0c55 0x11cc5174de188e2) (w 0x379650886fe9bc7 0x2fa26f3c6c717d1 0x19fa6f4c6c705c6 0x17d46614deb886a))))) (q (q (q (q (w 0x19e2661c371086a 0x2fdc5e34ded8c96 0x7840fd81250bbe 0x714030821304c2) (w 0x136c14d8d8f050e 0x23dc07682d7052a 0x24ec45788dd121e 0x11ac56344db9086)) (q (w 0xeba6c7c92f178f 0x43425380630812 0x3ac06e8485078a 0x18c1e2448586e2) (w 0x102434d83b5019a 0x37be1b884a70956 0x37c608681070655 0x249c49784851b1d))) (q (q (w 0x361426d84c30972 0x24cc45785070a32 0x2b3a242c843007e 0x18c19544db81d6) (w 0x37ce23787429b1f 0x37d6030806b0655 0x3f44218a5d11ed 0x29746f98df494bb)) (q (w 0x3b446e80a901fa 0x161a52ec84311ee 0x1ebc0c18df38a72 0x41443389bf1112) (w 0x1d0c4dd84b91b56 0x35ec2378289125e 0x3b401f89330152 0xa340fe48899086)))) (q (q (q (w 0x26d40c88261063e 0x177c55c879b0426 0x1f9c35e86b91292 0x36ac3ce89bf0f1a) (w 0x24ec45784910972 0xfc49983330662 0xa1c14086ab1086 0xa361c484a48503)) (q (w 0x36c429383c7099a 0x7d459a81e30d4e 0x32f46ab87db062e 0x4346f881291006) (w 0x1a6c140892f1816 0xfc49d88af1b86 0x37d40768485128a 0x243c47b8a5d1112))) (q (q (w 0x49442188dd09c2 0x3b452e88891bea 0x210c46e890f11ee 0x303433e428189c2) (w 0x24bc0c88d88890b 0x2ae44da8c6f0646 0x249c2918077099a 0x1c6c64a877f07d6)) (q (w 0x177c421893b115e 0x243c16b88dd0d72 0x11ec51087e911ee 0x1ab4196833109c2) (w 0x24cc140892b097e 0xae42c3477f807e 0x1ec4421817f0322 0x138423d8a21121e)))))) (q (q (q (q (q (w 0x12fc356832d0662 0xfc49982811256 0x3a46f881268573 0x37d448788af17e6) (w 0xcbc579892f1af6 0x2a447b8791137e 0xcc4270847b11ba 0x24ac25f86ad065a)) (q (w 0x210c01f89330502 0xae63bf89490572 0x178449b81cd16ad 0x1b542ef8ca30dc6) (w 0xb5c53188dc8eff 0x2a8a3cdc8f7121e 0xa1c15c86ed033a 0xb5c3bf879b0d42))) (q (q (w 0x243c46e86b91086 0x11ec51087e911ee 0x1ab4196833109c2 0x24cc140892b097e) (w 0x3946b142b9807e 0xae4292877f85aa 0xa0446e890f11ee 0x58a140c843007e)) (q (w 0x7e215cc19d01ca 0x73449b879b83ca 0x1fa439789410bc2 0xcac25f847b1442) (w 0x36c074892b1bea 0x1aac196833101da 0x177c01f8933128a 0x13e46b1872f9086)))) (q (q (q (w 0x24cc05482b910ce 0x210c4a28281007e 0x7f447c8df49113 0x13e43978a5d839a) (w 0x2cd416a826110ce 0x24cc49d88af1112 0x210c2ef8945007e 0x2972397c8dd121e)) (q (w 0x10b440f88dd04f2 0x1fc46cb8b1f0732 0x130c3c086b91282 0xcbc0768d47124e) (w 0x1aac1408843065a 0x11ea40fc03f1266 0x12fc433c4f1156e 0x24cc355832d0662))) (q (q (w 0x207c4954889807e 0x23dc4a2872f1112 0xcb419784dc8e5f 0x282c4a485371086) (w 0xa0447b872f121e 0xb5c6b1803f1266 0x1cbc46e890f11ee 0x207e0768a7489bb)) (q (w 0x243c6518a5f11ed 0x250430e86d50502 0xd3464848898e5e 0x12fc493892b11bb) (w 0xa0401f89330986 0x23da4a0c4dd125e 0x210c356892b103e 0x251626e892f0502))))) (q (q (q (q (w 0xbc40e68bff0b75 0x210c46e8c0105ae 0x25144448781124e 0x1cbc01f89331282) (w 0x243c14084dd125e 0x15944ed42f191ee 0x18bc6f789491b0a 0x1f0c24085c9019e)) (q (w 0x1ae43f487e71442 0x37c451789370bc2 0xcbc17883510692 0xccc1968331115e) (w 0x23744958c010152 0x22243c089271086 0xfc4998941128a 0x2a614084dd125e))) (q (q (w 0x36140318d15094d 0xd246f8832b199e 0x300449d88af06a2 0x25144448781124e) (w 0x210c01f89331282 0x24bc054847108e6 0x1b46c7428189ba 0x189c6c283710766)) (q (w 0x11cc23882810b6e 0x249c60080a90d46 0x25044a288890f02 0x210c39784dd125e) (w 0x12a201fc03f1266 0x1a8c2db40a988e2 0xbc606d88f88503 0x372a26ec44b076d)))) (q (q (q (w 0x18c093472f81ba 0x210e3568b928f03 0x1b1c30e87170dd5 0x243e03b83b69113) (w 0x2762493c50f090d 0xa5a495c50f0e32 0xc4092493381da 0xf042bb4937804e)) (q (w 0x251603b81269283 0x332a4a4c55b0e15 0x4c3d64a5d8abe 0x297e4b3800f0012) (w 0x1eb2531c30117b9 0x3482551c0db01d2 0x1ad425384a90706 0x73414382929727))) (q (q (w 0x292e1308a4a97bb 0x30060f1826503f5 0xe1a637c6b10ba5 0x32462ea85d70d6a) (w 0x299a651c6b51981 0x762660c2ef05e6 0xb8c4324ccb8066 0x7f412181f89a2b)) (q (w 0xd7a690cae90522 0x1c94379435f8bc6 0xb4466c4d8585ba 0x13c43a34cd98426) (w 0x3c00987e29b13 0x375a6c7c8530012 0x5126cbc50308e2 0x10fc0074dab856a))))))) (q (q (q (q (q (q (w 0x179c4c54dcb8866 0xabc109498b8bca 0x1bbc375822f1baf 0x264c0048d089bdf) (w 0xac01081f49a13 0xbc01181f49be3 0x1acc2388d309beb 0x36ae6d581749a63)) (q (w 0x162a6fbc0dd0915 0x19526fcc42d030a 0x1e3a6fdc2550832 0x37f6030806b11f2) (w 0x6ec0db83610b99 0x380631785ca9bff 0x172a701c53917f5 0x3a43c747c78f8e))) (q (q (w 0x1f1c35c4e0581b6 0x14b45ec47c78c5e 0x28d424c4bd98e2a 0x1af430e88d0946b) (w 0x73430e8b569c0f 0x38262ef85e51186 0x292a705c6a7052d 0xb5c0d5832917ba)) (q (w 0x231c0da88a11152 0x2ba47028d569c1b 0x2ffc03b8d209c1f 0x38242dc88b3180e) (w 0x73446381b50c3a 0x78c0f28e0e9a43 0x16ac707c1f90b76 0x383439388a89c23)))) (q (q (q (w 0x3c009878e9c1b 0x179c70488cc9c27 0x383441c4e099142 0x292c0f181f69c1b) (w 0x230c0e68bdd0426 0x18a446685e11142 0xb5c46381b50c3a 0x6441914e158bbe)) (q (w 0xc8c5bf89f69c2f 0x231c0da81910652 0xb5c5f44e1985ae 0x19043588b4c9c37) (w 0x34862ef8d209c3b 0x1f6c2838c771c25 0x22cc40f846b1ba2 0x130c45d8839116e))) (q (q (w 0x22fc46384b9097e 0x1b1c70d4e139c1a 0x1e3a70dc8d51152 0x387e3ed810d020e) (w 0x20e445b88b31946 0x12e425f84c31176 0x1aec70386ec9947 0x21fc29f82f50dfa)) (q (w 0x22fc70d82d71c32 0x381e3f389df1c1a 0x34864508d211071 0x22dc45980ed1b41) (w 0x228441c84bf0986 0x38860768d629c37 0x228441c86ad116e 0x22dc70f88b29c47))))) (q (q (q (q (w 0x12fc2618e1b1176 0x381c71186b90972 0x383445f88391a42 0x3b45e34d2185ae) (w 0x22ec41c88b71166 0x381e25c84bf0986 0x3842690cd211151 0x22844618077039a)) (q (w 0x177c70485e11166 0x348446688c7036a 0x1dc0e68e0e9c13 0x16ac2f588c7036a) (w 0x230c3178c6a9c1f 0x1ae47098ca311aa 0x1d943a587e7101a 0x383445f8d21119a))) (q (q (w 0x21fc16b8e231c12 0x1d9641c88a91c32 0x235407e82f50551 0x6e40db8e131c36) (w 0x386443f8e0d117e 0x6e63b288391152 0x10ac4618e0f1165 0x14fc6358c650c5e)) (q (w 0x386443f88a105ea 0x1fc43db87e713be 0x348446681b90d72 0x20e47048e0d117e) (w 0x6e645482d71c46 0x2f746d18a4b14f9 0x228416b81b911aa 0x6e646381b51152)))) (q (q (q (w 0x1d960e685f91805 0xa6c14a81c515f1 0x22a253ec8c7036a 0x32ca57cc1b90e36) (w 0x1f1c4664c038b56 0x1f1e0dd81b70e4a 0x22a2632c3d90731 0x381453e47c78f8e)) (q (w 0x22ea53ec1e303ca 0x381445b83831672 0x176c14a835b01da 0x32ce70688bf1396) (w 0x175c45d8b31116d 0xa5434b86b501da 0x29f42f689cb1966 0x383445f88391142))) (q (q (w 0xb5c3f389bf0c5a 0x1f1c46186b91152 0x272e0dc8af911aa 0x9d433284311029) (w 0x7da40ac8a104b2 0x228453e85ed038a 0x231c0da89f71072 0x277c635887f05ae)) (q (w 0x23344e588150fce 0x1fbc3c988a90e4a 0x23543e388c30d72 0x383445f81b915f2) (w 0xc7c0c888388f8f 0x31ac43f88150f8e 0xb5c39288cd1396 0x1fbc4ef87931152)))))) (q (q (q (w 0x2be446a86b90fce 0x1f1e0dc8e0d117e 0x1f1e3e382d71c45 0x22a240aca3b0f5d) (w 0x3a414d47c78f8e 0x22cc70a87649397 0x1c9446685e71142 0x1f1c45481b905ae)) (q (w 0x383470388be8373 0x336c2e541b98372 0x29f61f383588f8f 0x2be638a869f095d) (w 0x3802598c52d1705 0x1be2659c1bb036e 0x228266dc6bd0a6e 0x1ac3c74d21839a))) (q (q (w 0x6ac0918129020e 0x7e40f18b349c03 0x17b46b181cd1bfa 0x381445488c7036a) (w 0xd62703c8a10706 0x16e42dd88cd0c3e 0x16ac0e68d2f0856 0x22dc27885830bda)) (q (w 0xe340dc88d10d56 0x1fc43db87e91386 0x13340a085269a5f 0x34bc076881f1b62) (w 0x228445481b90a5a 0x1ad470384a50af6 0x1a5f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,124521868339641412000743429),(30,12027664488512367419431),(31,67),(47,8892375589155761168519),(64,53199119357155448965939336),(65,39881383643390443131807643919503704200),(78,67103020796438582157107354),(84,1108007568822427798),(98,13023824702788267032598),(101,240188780772721991280060792854),(154,9445881516149314142367),(160,869294245227503764),(168,837758051981418645),(174,66800826099900788803485832),(220,16980025379),(236,810742502202318980),(244,105014636109975),(245,126455515504774),(246,58337681405923517195919520),(255,14499618255385133416482),(272,35063018169885751232765984),(274,9335178524913900683425),(285,1720444884831576111),(312,8633945523490613641361),(313,8892384591956164354210),(320,129757943062724),(326,609136020754357694537387278470),(334,68010194790009567702106260),(348,66498041368793302781083801),(349,1013428127148531847),(360,9335106447525364908189),(370,1062977070576345257),(376,99517144965267),(405,80273342496835),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(417,1459208065542299652),(418,1459212463857246212),(421,8560226111637156855941),(428,954875284611965060),(431,13208377720165357969481),(437,99139259480963673854910532),(438,12027736546106405347334),(439,14462706768234515324934),(441,9408884439714182586569),(450,1035945575865450695),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(461,1139516820744904852),(477,15053020595190753755202),(479,923326993851793540),(482,932334193106534532),(485,986377388634980484),(487,119860593524899),(493,128452353245149422426816524),(511,8376949637233741160043772073599049),(513,9445818439365111021737),(514,12654961887705280823366),(571,981902380739747986),(574,12544200349672429617172),(577,7822230220958086635652),(578,633902378027517763353822347440),(595,122060220711062),(598,1013428127551529110),(613,126941712488478997090025498),(621,117112082473093),(622,8892375602350102446216),(627,106390158035981287140098077),(658,1135030266232471708),(661,2535588435190149223542019976560672),(680,2555846082063747991168796903096350),(708,2292179711696774801765023678332960),(711,5192928284428498146676421292368034),(713,9335065933273747693721),(724,222108194725954),(726,135805256892580),(738,115466288296754849356906558),(744,1076488417469587590),(770,1040442026653720711),(780,1639371844329504812),(781,1639378441399271468),(789,1135039063399170220),(796,2576140873485644109582156943425570),(797,59489889652982095774036266286032928806),(798,15053047628335000698926),(799,13503584176538181550126),(809,1144046262788341966),(810,1080995317645164718),(811,1144046262788145326),(841,15790962430028167135282),(873,1157563659545469103),(897,8892402627796627202224),(904,1153061708313116862),(905,9408979023553499766974),(919,117111478493331),(922,188188649182078803550041849860),(923,14351864145614343290884),(924,14352044302795457003554),(925,14647012050793696116740),(926,1153027620096827559),(927,14942159955973048942596),(928,15089733908562725355524),(929,7748447747163028619411),(930,14352044320389790793794),(931,1032479775975929111078129664060),(932,309521886043754414385807376404),(933,3547447),(934,38386973832971928157290518),(937,3252501),(938,3318043),(939,14499618272979467206722),(940,14942340130748496445506),(941,14610298719827390726178),(942,14905446625006743552034),(943,15089914065743839068194),(946,1062960025595977897),(947,70730683680981960566825122),(948,1747430194417074204),(949,3350845),(950,129202415255684),(952,3252549),(954,3252551),(956,87971199090823),(957,9076843046387410083975),(958,3995892212767469942516154976436232),(959,869294245227503769),(960,905311496300576903),(961,126035018123768025208995866),(962,129661795582611912733114394),(963,14610298737421724516418),(964,218259904028738),(965,224307217981506),(966,15385134060406556999730),(967,80273342496803),(969,3481969),(970,12617996333166656921670),(971,9408852908469007302810),(972,3514709),(973,8560329674634894049415),(975,3449175),(976,9408884439712504553607),(977,3514711),(978,80273342496875),(979,92368775725188),(980,900800198816596040),(982,954843394345042004),(986,20771540433842114880613154476613959702),(987,3514721),(988,105562915258500),(990,1134987379439861884),(991,1143994578694602878),(992,1080944183911415920),(993,3383655),(994,3449191),(995,314470019275912684102266372134),(997,307042076882473917298936135724),(999,2271904730338006202848682145497134),(1001,42041724006838508032711102438137127057),(1002,314474553079809160784370073648),(1003,2576175539736601708340871393149008),(1005,968391031363379333),(1006,963850593599782998),(1007,15237560107816880586802),(1008,1035908187637710950),(1009,83572682702980),(1010,1008886589873487968),(1013,35063018219422047592120337),(1014,684626315781480521),(1018,98965845491844),(1019,657604719426961424),(1021,9335160511064610136211),(1022,4280108547545120710678),(1025,869294244422164616),(1026,309519165997544756919897989124),(1034,106692389603476584385929298),(1035,77078356106882334745444512),(1036,287233524764600933984861028383),(1039,990910129817165977),(1040,1044949476249239685),(1057,206715166040137),(1058,76171218831155811610493076),(1075,309520072507473557850505756740),(1076,9408893443614701092999),(1089,6973441285741343375448),(1092,140204713058524),(1093,711649014467035166),(1110,9445872513899875238061),(1112,77078319289954831235776660),(1134,120960709206217),(1135,99516809379987),(1148,99517144924307),(1159,8560226109437798326425),(1160,1693417239149740105),(1171,1139534415078768836),(1172,8892344063958369771656),(1173,1148557009039925461),(1174,116561655046231),(1176,1035937877538299975),(1177,959366238378950809),(1178,77380661380311127124476073),(1179,108312164221061),(1180,633902378470275642222282490014),(1182,1080990366486749295),(1183,1540282755446382614),(1184,9371954918370355814558),(1185,572025877991956511),(1186,905316444572688534),(1187,9445881516150522347727),(1188,77380661420849021799112919),(1189,7859263343234412232836),(1221,131956831232073),(1233,116561655111769),(1234,1085495068713197741),(1235,103366958043227526810714191),(1236,123159665344601),(1237,846776247090651269),(1238,1720444885033271358),(1239,1720444885033271327),(1240,12617996333166656921622),(1241,7708157486397560813708492415868996),(1242,9408893426020367302818),(1243,1720444882952806462),(1244,9408852908468268966048),(1245,869294245831483545),(1246,1148536116574019782),(1247,3383639),(1248,1720444885033295903),(1249,3416445),(1250,131952670482505),(1251,2535603292888878138225496202870864),(1252,2535603292888878138225496202870816),(1253,846776246755074181),(1254,14093884496544566927422),(1255,1153061708313116883),(1256,1153060609606951132),(1257,1153060609002799323),(1258,1013432525396541470),(1259,12617996333166656643094),(1260,1153061709319864540),(1261,1148539965200285846),(1262,1148536116573626521),(1263,3383679),(1264,314474553411877570211213721660),(1265,38388006981251043833643039),(1266,7822108621017824526366),(1267,138003609215111),(1268,12617964806319058239519),(1269,959382182840926341),(1270,959382182841196677),(1271,132507057422460),(1272,130304208502896),(1273,1067469668241768532),(1274,1153060609405583580),(1275,8633945526239057166495),(1276,869282149525799048),(1277,3137913),(1278,1148557007965921468),(1279,990909030104211609),(1280,77380587521268440410587296),(1281,9408947493956987871391),(1282,869283249036984350),(1283,689133215487361054),(1284,1148557008301686972),(1285,1148557007965921461),(1286,720660062952104069),(1287,314473646274705433077383626784),(1288,14130642861308324216864),(1289,77380144848956864553558185),(1290,9408852909568585900192),(1291,6641503475754548756510),(1292,13577312605488175251504),(1293,123705863905310),(1294,64987179143083960426365063),(1295,2941271),(1296,3416405),(1297,2352999702804366491168061698342932),(1298,1044952225028817032),(1299,15637938248),(1300,1062973770363863209),(1301,13023824702788267032646),(1302,74357498236005668642955430),(1303,1040449725517078678),(1304,3449173),(1305,9076811512392851906713),(1306,945889557857576023181557948438),(1307,7933005284632488460420),(1308,1139527817807634633),(1309,124826276897696022006521938),(1310,1153061709319864508),(1311,9445881489759759753369),(1312,9408852905719019782279),(1313,7121168378863580069916),(1314,57429843203460139597349006),(1315,84122639433756),(1316,135802303979668),(1317,8633945523490613698722),(1318,7822288786995836600404),(1319,959379434061930644),(1320,9445818439364976648352),(1321,67101249760377172994998414),(1322,9445818456959310438560),(1323,63778253305456582278062212),(1324,900804048113533000),(1325,1153060609002799292),(1326,77380661434359820882550991),(1327,981901280825409620),(1328,1143998427991883860),(1329,77078245219249011094184093),(1330,1080948033208582228),(1331,2150158270771006118241827568320546),(1332,9408924976506190790818),(1333,103366240968851),(1334,117110606307475),(1335,846776247359185044),(1336,9445872513898734166197),(1337,9445881489758954447001),(1338,120960709206164),(1339,8560185559446818193543),(1340,5903665252851260743816),(1341,9408852893621573304462),(1342,1067469673342738564),(1343,5192928284428055208616731950260389),(1344,9445872513898734067869),(1345,633901773306272447823716139170),(1346,1139527817807241369),(1347,1044947826982305928),(1348,633896029395852145253445492884),(1349,1134990675491397717),(1350,98966852280416),(1351,954851641957023828),(1352,963858841211764822),(1353,8892375584755768656008),(1354,7121204408210355830919),(1355,88521223381088),(1356,725165861937872926),(1357,127554691555464),(1358,3449209),(1359,4280113050045236551700),(1360,8634089654623218638983),(1361,7822234722908043788372),(1362,1013428126947205270),(1363,1720444883154198590),(1364,9335052421375286984858),(1365,116011094679716),(1366,9445872508952140120240),(1367,38387564200847578690469936),(1368,8560329678483520290951),(1369,864795044452089884),(1370,77379886544987041975279776),(1371,187474518016088),(1372,8560158544446727987336),(1373,9445818439365110866080),(1374,945889557857503962288917823510),(1375,689133764974657566),(1376,8892235973167320187016),(1377,9445872482559699689625),(1378,37783211976007207013212220),(1379,117112082866324),(1380,529901207450737286334504419344),(1381,106389051217826614903808017),(1382,8744747599968431546516),(1383,117112082432133),(1384,761196308493181061),(1385,1044959372659728548),(1386,9076816018191502762162),(1387,99139185693987379016704070),(1388,14130629347210840129558),(1389,14130629347210840129606),(1390,9445881522749001547998),(1391,76472675617387814373859476),(1392,6896603643066146632069766890299474),(1393,262470492258846274375257702404),(1394,76171182126846889913057476),(1395,76171182140357687318487176),(1396,9335106447525834768546),(1397,77682818922115706425475220),(1398,15200554017583746711632),(1399,2535603292888472296343975930331168),(1400,2535603292888472287334577115463712),(1401,103367843486943064869191750),(1402,127558517031021),(1403,1139531116677685405),(1404,631423777755100336306609701014),(1405,1139538264241840324),(1406,1139538264241840292),(1407,9335160511064274591891),(1408,106115020243117),(1409,314473645795076575262272897056),(1410,95668787273862),(1411,109413085282471),(1412,38388006895682650980876319),(1413,869299193499615293),(1414,262470492037476336092465086468),(1415,103366241001619),(1416,1720513059183648862),(1417,14020097521899197530204),(1418,9335160511064878760114),(1419,720660063085305865),(1420,102762974726248130534875156),(1421,9445818464106941382829),(1422,1148555905367113890),(1423,3514697),(1424,77379886400854259230040221),(1425,106389641527148872540094481),(1426,4706078626515515369947978233716756),(1427,9076816018191838306482),(1428,114852565098911131373248581),(1429,277331515939624790701357154348),(1430,945844527621595429099273142382),(1431,14020592917858611003484),(1432,14094316844858177626215),(1433,936861435925414024),(1434,8633945525140149616802),(1435,8633927506343123763357),(1436,12618144956902162473030),(1437,99517749108884),(1438,900799097895395409),(1439,1139548159443697837),(1440,1139538264241578148),(1441,841834289141892124979080306756),(1442,67102393472023290916814995),(1443,841834289141892124979079913492),(1444,12986944728738130296861),(1445,7121298999746992791697),(1446,9445881522749001547966),(1447,102763306749625409193877524),(1448,1044959372659425413),(1449,240188780625143531241661005846),(1450,120960574963913),(1451,129757943226532),(1452,113260906021007),(1453,72845455238512379174199438),(1454,87971199107093),(1455,102764192319445585512538194),(1456,9445818460806795862192),(1457,1108009767241474203),(1458,415998331756530938785947517062),(1459,905316444572688532),(1460,99517748904069),(1461,127558517104804),(1462,118211795779732),(1463,9445818464106941358256),(1464,113260906135695),(1465,9076797998844385591382),(1466,13208364209916567248966),(1467,1022571721747150195846537592854),(1468,633896029395861152452834492561),(1469,633902378027486212865582768290),(1470,633902377769060657947357741201),(1471,1153060604975915181),(1472,62870636662092569238446216),(1473,14093884496544566927454),(1474,124255820685381),(1475,3137895),(1476,77077839598069161934553250),(1477,9076811512392852299974),(1478,1108009218089869510),(1479,1108003719121911955),(1480,5172593872878760172897590335242388),(1481,8523395679379461947524),(1482,869298644079460476),(1483,8633945525139679756445),(1484,77380661420849020926410911),(1485,5192920848324896149781944565596316),(1486,1144046262788087982),(1487,1148541614467727510),(1488,91819959591047),(1489,1108003720128938134),(1490,1720444885033213983),(1491,9445818439365110915232),(1492,114852565098911130903347229),(1493,9445872500153832251552),(1494,633898146528692006745246269599),(1495,120960574890132),(1496,9445746393866908729503),(1497,9445818456958974943392),(1498,905311496569036933),(1499,9372081014208897974367),(1500,87971199107205),(1501,846776246755106969),(1502,9445602264932722991264),(1503,77379886400857008009109649),(1504,1153056760309465214),(1505,4685941416917932957718),(1506,138001327235220),(1507,118211795820692),(1508,4686036001856426803260),(1509,7261949420530040947505290333700118),(1510,3088727),(1511,9445881489758954578080),(1512,9445818464106471563440),(1513,38388006927205649147723805),(1514,38388006927205099391909917),(1515,210564262199384),(1516,347129557624287590738937653595645147758614),(1517,7047444454062500708488),(1518,103366643851433),(1519,4686035993059998212127),(1520,4686036001856561020990),(1521,103366240837765),(1522,16913170549),(1523,124257968619629),(1524,1153060609606951100),(1525,9445818464107209556049),(1526,8855473099851636269140),(1527,103366241058837),(1528,87421443252359),(1529,77380587377131808972079252),(1530,4612154440623094734868),(1531,188574029643864),(1532,959382182505652377),(1533,468426044132204566),(1534,103366958029716727928528918),(1535,124807187701924),(1536,8892375605646892277896),(1537,9076870068535266304201),(1538,240188780772721991280060792863),(1539,124806717800596),(1540,8781690634858913120422),(1541,968391031027835033),(1542,1153061706366836926),(1543,9408911461862038323366),(1544,1693417238478651465),(1545,14093884491596093440062),(1546,1013430327111630998),(1547,1148541614467629206),(1548,1085494518219325606),(1549,108202919607636519171989542),(1550,103366240927877),(1551,67102393539577835217404049),(1552,62871559003799854343397511),(1553,9445818463005819084976),(1554,9298023808193663434908),(1555,8560329696077853819015),(1556,117658348609669),(1557,9408965512753543889007),(1558,1035933473250549831),(1559,520012606274994458467547663709656362762320),(1560,3914973049549123985351988359127125),(1561,77077913385045457242562722),(1562,633896030576466281221019943071),(1563,954848893111279751),(1564,12544348967910376710164),(1565,1139534415078768788),(1566,9335106449725394895010),(1567,1135011022027219100),(1568,1108016365787996358),(1569,959382179284066437),(1570,1112506216687542405),(1571,103366958029716727928602697),(1572,633902378211998707192077582498),(1573,103366241173637),(1574,9445818439364506919072),(1575,138004548583588),(1576,9445872506202152796324),(1577,5192928282312435154891671529078943),(1578,7896021713497137275014),(1579,812122821762973238486863740936),(1580,9445881522749001416894),(1581,123314603042287727034376258),(1582,1139540462862303411),(1583,1130538760830238870),(1584,106389051204313617334009887),(1585,168),(1586,812121612837113087063264665670),(1587,1657386792460812336),(1588,102762974748767778006278212),(1589,1720444884026662943),(1590,106390158035981287140532256),(1591,9408911461862038323398),(1592,21103847432788343848839105142306635796),(1593,1148557007630377119),(1594,1148557007496159389),(1595,1148536116574019785),(1596,119860593524928),(1597,1144034165945630846),(1598,9408979023552426025150),(1599,13577871053491706593360),(1600,106389641527147773028835360),(1601,14093884496543291498527),(1602,999917328266420359),(1603,1711506404651393084),(1604,1711436585663029340),(1605,968387732626989206),(1606,14020088509750529450013),(1607,9408965508355497582782),(1608,589329584920792348176835461254),(1609,12987232960764153921624),(1610,1148557009039663292),(1611,1040453574143418569),(1612,9408979023553701462238),(1613,1139542110049312935),(1614,1004420927289540638),(1615,869298644079050780),(1616,77380661380308928101482672),(1617,1040431026235187235),(1618,1148557009375109293),(1619,77380587498732848476881044),(1620,210015244607582),(1621,990891432280555627),(1622,141304359002224),(1623,141295700902000),(1624,9445881516150925017278),(1625,13208440776058102145059),(1626,9408924972110828986569),(1627,990910129817288852),(1628,945892580172179104599290535968),(1629,812120101421584151194838286344),(1630,108312969494662),(1631,5172638446277916354218360879710398),(1632,2576128490155799620174094440693794),(1633,1085485721992159433),(1634,8117535783463230546077),(1635,1720444884026376251),(1636,76170591758968490734878868),(1637,887308094182588581),(1638,5192928284428313647687946682671266),(1639,579421832775745762476176982148),(1640,5172623588276476220650027312472221),(1641,277331515939624790701357154365),(1642,981902380337037398),(1643,579414276066963901515499298961),(1644,626468995135826796303411855517),(1645,14093884498193632993367),(1646,631423777865834847792350462114),(1647,9408830375624912994428),(1648,122106193731488467881656354),(1649,1148557009375207605),(1650,1153060609002537147),(1651,9372080983420290474079),(1652,5192923331761462141452026243301538),(1653,9076798001593164415123),(1654,2576175539736011349473519827648544),(1655,70730204155725630730969234),(1656,5192928282312693409309253218615455),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,77078245480477032680317118),(1660,8855446076609772716231),(1661,12617949347),(1662,7822068058931142991945),(1663,138000857333908),(1664,9445818456959444656288),(1665,869298644079370268),(1666,869294244891959444),(1667,77379074744117759553290256),(1668,1080983771162443888),(1669,67797767473017683897881850256382509088),(1670,64382642513860942950875268),(1671,5132058759699407531524040141357188),(1672,1126035162276708530),(1673,13023815695588877959188),(1674,1139516271526060060),(1675,1044949476249747589),(1676,959382182505652371),(1677,633902378359595187678180262094),(1678,5192928284428498142170624588177614),(1679,7674750867053080666247),(1680,12148056099),(1681,1720444885033402462),(1682,9445881522748665798861),(1683,77380661420849022000029855),(1684,1144046262788169902),(1685,8560226109437932544153),(1686,106389051190798420002734111),(1687,62644555070360296223113584527119294499),(1688,140202431144134),(1689,5192928280801277749776693052326048),(1690,2843679887551635504370033838338156499950862374),(1691,231454983127128),(1692,194071587782744),(1693,35062686128492424729395232),(1694,120960574963845),(1695,122608969900183),(1696,981886983952621719),(1697,287233524764609941183981158429),(1698,106389641527148872808988745),(1699,990909029500231833),(1700,968361891083649159),(1701,3088737),(1702,13909281932424078098464),(1703,515044718053547161499015979150),(1704,846776247694631065),(1705,9445746397715132653728),(1706,549707643026093256057979797638),(1707,887312492832915590),(1708,815239503753052293),(1709,905323041642455173),(1710,1139534415078654100),(1711,9445818456959444811977),(1712,609136020865038158979241525385),(1713,103366241099924),(1714,1540282755446382623),(1715,9445881516150320775343),(1716,126457260343401),(1717,633902377326325282232486584470),(1718,106389641527148872540086289),(1719,95668787273879),(1720,9445881521099398504670),(1721,9335178530960543547549),(1722,1148536116774953113),(1723,240188176162233725023968010262),(1724,29319845722928921511714845),(1725,968373436022988947),(1726,8302025743298712903840),(1727,8781695141208057897161),(1728,1153061709319905500),(1729,9445881514501254799550),(1730,9335137998564367016093),(1731,936859236700323973),(1732,1032479775975951629076266516540),(1733,9445881507354093740240),(1734,120960574455955),(1735,119860593524888),(1736,8043649699386536173714),(1737,1040449725517054102),(1738,9445872506202152771741),(1739,1139534415481462938),(1740,1148557007965921437),(1741,77380661380287483463590041),(1742,869282149525799060),(1743,633895424932888291445398864032),(1744,905316444102901908),(1745,1153061709319512237),(1746,9445872497405590118605),(1747,1108003719927685270),(1748,1013416029299327124),(1749,4503234731599910820776388678795406),(1750,1153060607593390268),(1751,6235715653377287422097),(1752,117112082899092),(1753,1148544913002610895),(1754,1013427027905642644),(1755,1108007568553951367),(1756,999917328669024391),(1757,999917328669073543),(1758,77380144857966262831538351),(1759,1139543212446990500),(1760,9076766473646993891463),(1761,99517749076116),(1762,135801834119316),(1763,1135039063399170189),(1764,1062977070576607433),(1765,8634089656273023344775),(1766,8560081976655523029127),(1767,127558852575396),(1768,1139528917520589001),(1769,74357129229057803783684231),(1770,1139528917520195737),(1771,8633936517940425097378),(1772,8781695141207319584934),(1773,9445746397715199697049),(1774,579414275993122874328551260319),(1775,1135039063399170237),(1776,1108007568822427783),(1777,1040449724912681107),(1778,314470019017617729175188652064),(1779,1153061709319905468),(1780,9445881522748665536669),(1781,77380144857964063741255856),(1782,77380144848956864486310063),(1783,633901773896631326170330546338),(1784,792726454290980997),(1785,106389051208817217095598111),(1786,792726454291046533),(1787,959382182505422995),(1788,106389051217824415410806801),(1789,131957436235919),(1790,6678482547142456057891),(1791,13208337187767973388323),(1792,557138004562429814934231629859),(1793,3837359664329901989910),(1794,815235655193903139),(1795,8523364145387252424739),(1797,116010624778388),(1803,9445602264933595340953),(1806,9445881522748665946302),(1808,959370086871015577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2592375,get4 s2592375 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2592375 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b42ad89af11a9 0x234451984a510fe 0x328c6974a338372 0x381c35a8a33117e) (w 0x3802697c7e713be 0x12ac45f80ed021a 0x1ae442184c3116e 0x6e446886ab1a5e)) (q (w 0x1ad470388a11152 0x38067028dfc9a5f 0x30640e681fd03ca 0x177c2f388cd04ee) (w 0x381c45488a11a5e 0x15ac54380089833 0x1ae446a85df0aca 0x1ecc4ef8a9d135e))) (q (q (w 0x22fc5a48ca30f5e 0x22dc0bf81ab10ba 0x1b43ed8d5b1006 0x41c296887f0f1e) (w 0x28bc252810b021a 0x231c7038c191166 0x1ad40dc88d10d56 0x1054007487f9152)) (q (w 0x43403184a7150e 0x93c59a82951c0a 0x231c0da85d30bb2 0x1a8c35388a90d6a) (w 0x17ac1bb887f08e2 0x33c69082969833 0x210c3f48a21169e 0x22a44dd885d0982)))) (q (q (q (w 0x3812651c1b911a2 0x7340fb829703ca 0x179c46688a104ee 0x30644598ca30bbe) (w 0x1a9c22f846b116e 0x84a43fc8a910fe 0x188460ccb3517ba 0x7340fb85b903c6)) (q (w 0x233445082770b56 0x231c0da85df0bce 0x78c60c4ca39152 0x6d413b862103ee) (w 0x7342dc88a9118e 0x20e260cc5ed0b56 0x3b45b3487f90fe 0x2172697c1ab1a43))) (q (q (w 0x3b407288b71872 0x381e0dc88d1019e 0x37f4704c3e715cd 0x16ea6fec5b90b76) (w 0x37f2704c5b91c12 0x6e42d585ed039a 0x288470388a11072 0x234435586b90fd2)) (q (w 0x22ec25d88390372 0x324243fcca310fe 0x21fa651c5d7080e 0x228243fc8a11832) (w 0x6446ee4c199832 0x16ac0e68e089bbb 0x22cc2f980771832 0x6e441c88a110fe))))) (q (q (q (q (w 0x30661638bdc90ff 0x17e40fe80771071 0x22a460c8a4b039a 0x160a6fec8c7036a) (w 0x14b4261842b09f2 0xd6c5198715117e 0x32cc2e688bb11aa 0x1f0c4ef87b71bfe)) (q (w 0x6ec0db87e70fe2 0x230c2f081b911a2 0xd5c5fc48d590fe 0x217446a8843116e) (w 0xb5434d86a10d4e 0x23e46b182970f1e 0x22a40f0824f1c0a 0x21fc46185e1039a))) (q (q (w 0x38023c7cdfd1166 0x92c3c748d580c2 0x292c0e688d503ea 0x231c0da88a91832) (w 0x14b41c785828f1f 0x12bc23e85cd117e 0x1f0c4ef87b71466 0x1f9c3f888bb1442)) (q (w 0x2fd426084ff0fd2 0x1a9c45b885d1086 0x33c07680e50d36 0x358c149804d00a2) (w 0x7d43c78b3503d6 0x7340dd81b711aa 0x6d44548c191496 0x17840dc88d1118e)))) (q (q (q (w 0x37f4459887f1186 0x235441c41b79072 0x6dc46685f703fa 0x6d40e68c191496) (w 0x6d645088a9118e 0x313459a89b5174d 0x18408f41b79a66 0x9dc2f881fa8373)) (q (w 0x6d60da88a48377 0x37aa1c7c62d0cc1 0x73c0fe478f8c8e 0x21761f083b69073) (w 0x320243fc72313a1 0x1c5c5f448a189de 0x22a63248c3c914b 0x482459c2631701))) (q (q (w 0x10242d248b780ee 0x22fe03581289177 0xd62461c1071bc5 0x144c50048c78066) (w 0x6a422885a2919b 0x234635d870e88a3 0x1e222d4c3330b51 0xccc3c547898666)) (q (w 0x1e2e1f78dc68667 0x387246ac71b1b45 0x3b45514a018e2e 0x251e38e89469467) (w 0x37a2551c3df1b49 0x17c46004b818e2e 0xae616a82b8974f 0x22c2600c50713a5)))))) (q (q (q (q (q (w 0x1c6c53f48b18d8e 0x1d1e357874694ff 0x2ada3e5c6010f95 0x1a1c5624ab78d56) (w 0x32063598d1c958b 0x33320dbc71f036d 0x9846cf4cb38e3e 0x8862618220999b)) (q (w 0x32fa1ffc54707fd 0x1aac69d4cbf8d62 0x163e38f858e9a3b 0x116a699c6ab1a69) (w 0x176a22dc45d077a 0x2a7a22ec5d70d2e 0x10841ff45d78d5a 0x176e05f8b8e87ff))) (q (q (w 0x1bcc653869f1599 0x3cc171851d0dde 0x2b360098cee953f 0xaac3ad86390f11) (w 0x26b437c821d0482 0x1e0c4058c890dae 0x1e743d189c30f1a 0xa1407f80bd1362)) (q (w 0x6d423086af007e 0x904155875a817b 0x1b5c4d686f9043a 0x1e8c4e1880b1912) (w 0xd8c081849b0f3a 0xfc3a887530e6e 0xaac6704753836a 0x322436b89ad043a)))) (q (q (q (w 0x1e743d189c31016 0x8743ad4b8f836a 0x201c3fc8ca90dae 0xaac179878d0fbe) (w 0x1e12653c1b5054a 0x32241dd80d5029a 0x1bf4403880b1386 0xd741b08333194e)) (q (w 0x1cfc3a08b8f092e 0x1d4c01f81030e76 0x5340964753836a 0x186431a87590996) (w 0xaac17987390f92 0x1b5c4d686f9043a 0x270c40587551912 0x1e743d1879f171e))) (q (q (w 0xfc05e87531362 0x12cc5ef84610d5e 0x2f60da833f0682 0xa943a083330fbd) (w 0x26b41b1836101fe 0x26fc4ef84970932 0x11fa096c1b5007e 0x1fe43c886db017a)) (q (w 0x12cc3578341025a 0x1d7c19940bd88c2 0xaac179821d0d26 0x1b5c36d8361054a) (w 0x125c24c89ad1952 0x1e644df89df1002 0x1abc05e847b0f22 0x2f60da84610966))))) (q (q (q (q (w 0x1cd2096c0d30589 0x1c6456e414d836a 0xcce1f386f2858b 0x172230cc0e111f1) (w 0x1c6c6ca469386c2 0x1ae46a5858c8e6b 0x2c00180fa8ea7 0x1d5c3d5854e8eab)) (q (w 0x1e161b0849a8a9f 0x5123d5c0f51a19 0x1f260bd817d0312 0x288427d8b2908f5) (w 0x1d4406a4b299386 0x283206ac1b50e6e 0x36c091473781d2 0x6ac0944b8f820e))) (q (q (w 0x329e216875297bf 0x1e2a654c24f03e9 0x2d442de80350bee 0xa6c60382d706ae) (w 0x3386076806b0396 0xf2c19a85270919 0x60c1104cef877e 0x14fc29c897a9a1b)) (q (w 0x224429b889e9a6b 0x14e41104d359a6a 0x367e327845c9a97 0x1c0638287010d51) (w 0x2af2382c64f0e29 0x2af6080854b05ea 0x368e2a582f517c1 0x1f926d2c1e103e9)))) (q (q (q (w 0x36941094dc7820a 0x33bc1e680611496 0x70435382891992 0xb1c16a81cd052e) (w 0x3b471082d305ae 0x61c42d4cc999c2 0x61440848139026 0x2e22408c8130306)) (q (w 0x204e35885dd0c16 0x10c44ab82711045 0x130c4a74b898856 0x10b44ac4ce18972) (w 0x4c3fb4cef8862 0x3696416800f0012 0x35245dc8bb0b3d 0x12ba6f1c0ff0206))) (q (q (w 0x16826f4c6b30ab6 0x19922d0c4450a2a 0x2e6211bc237047e 0x8643e5423f85fe) (w 0x2e0a3e5c6610cca 0xc0c04e4a119422 0x9441168dd6813b 0x5dc529816102c6)) (q (w 0x13402884a682c3 0x10402284a694a7 0x1ad41bb8b8c9733 0x1dde3bb836c971b) (w 0x299a6ebc94518c5 0x37ae0da85410a8e 0x37f62c583d30b0d 0x231cc1b50c71))))))) (q (q (q (q (q (q (w 0x6d43a04001836a 0x1cee0da873a8e83 0x1d7239fc1b50e7d 0x6d43af475d836a) (w 0x1d6e0da875a8ebf 0x7fa39cc1b50e71 0x6d453341ff836a 0x6d60da8cc094cf)) (q (w 0x299a660c4cd0ae9 0x13342bb4dff883e 0x300e2f58c029c03 0xcda702c73f0eb9) (w 0x17b42ea4e0781d6 0x383603881f49c13 0x383e4ad842d1061 0x49a708c42b0cc9))) (q (q (w 0x3c3f24e1380c2 0x38564c080130012 0x386631184410ced 0x363a70dc7410775) (w 0x2a0470ec51f0a16 0x2f8c14487e29503 0x12e45794e1f8526 0x213428788489c43)) (q (w 0x363a711c4b9096a 0x363a712c4cd082a 0x1c4c62c864d099a 0x282c1f5871b0d62) (w 0x3162713c2d7192a 0xfac38d87131c4a 0x389616b8c951416 0x109c714c42b1619)))) (q (q (q (w 0x26fc3a9847b134e 0x1f9c069817f1442 0x1ae42eb83250fd2 0x215432a85e10492) (w 0x13144278851007e 0x212423086ad1b1e 0x140c2838835109a 0x138416b8d8f1502)) (q (w 0x20f24d3ce2307d6 0x214c11382131832 0x269c32883211076 0xb5c64a86c70e36) (w 0x338c50586b31096 0x34da4d3ce271c4a 0x32c3d98a818d0e 0x31d441a81830b0e))) (q (q (w 0x20dc0808bfb1092 0x363c2af8571109a 0x269c388852d099a 0x1acc4258e230bc2) (w 0x1c6c7138e25109e 0x325450583eb09c2 0x269e671885505ae 0x214c4d388d51369)) (q (w 0x17dc33c49a79076 0xcce1f2833298eb 0x1bb437986c90a45 0x22a6454871299c7) (w 0x211a711c6a517cd 0x16923f6c8550fda 0x6fc3b34e258356 0x482713c45d0ecf))))) (q (q (q (q (w 0x2872090c10d1732 0x28760868a531732 0x38ae5c98389094d 0x794716c3830bb1) (w 0x2ec06a4e2f8d6a 0x14d429787868177 0x38c6118808a81ab 0x24b44a784c112bd)) (q (w 0x297c2608956925b 0x1acc5e04a5f8012 0x386a5e0c00918f6 0x34c0688c7b867e) (w 0x1aac25d8c3908f6 0x38ce1b1835d08c2 0xd6401380310251 0xd3c075848e9c6b))) (q (q (w 0x38e607a848c9c6f 0x38ee4c9827711d9 0x255c66a85eb1afd 0xf0c30584c1096a) (w 0x38f630683cd0792 0x1824305844b0ced 0x182430786ec9c7f 0x16dc46385b89c83)) (q (w 0x231e30686090786 0x3722721c5e71c75 0x391630686090bd6 0x391e416827b1325) (w 0xdaa724c045070d 0x17a42ea436b867a 0x355c3538bf89c97 0x39360768779052a)))) (q (q (q (w 0x16cc2ea80510ba5 0x1a9c144848b197a 0x182c14d82950d36 0x39144ab45b38c1a) (w 0x393e0f788ec9c8b 0xdb63c3877506d9 0x33c0728bf510ed 0x1e263c487869ca3)) (q (w 0x214a729c10117f5 0xf241e18a5f1ab6 0x2f8c6ac4a5f879a 0x395634d8c4a9ab3) (w 0x23b260ec0e91839 0x259a72bc5b9039a 0x2f2728c0ed1ca2 0x1db205ec6bd0a6e))) (q (q (w 0x1de409182950192 0x39442ef8e569cb3 0x307430686091cb2 0xc2c1898e41132e) (w 0x1844764e578622 0x2e3c3b6810d024e 0xf0c60e8e5719aa 0xc2c18883cd0792)) (q (w 0x2fc0944311920e 0x178471d4c1d824e 0x395e21887529c77 0x363a4e6c6bd1399) (w 0xf0c1e483cd0622 0x18343048dc88623 0x26b42a286389b93 0x13cc3a94e598df6)))))) (q (q (q (q (q (w 0xb5c3764e5b830e 0x183c3558997120e 0x39344b34e5d8c12 0x11f272fc4bf10a6) (w 0x4343b64e61867a 0x299a731cc1d024e 0x3743b64e658c2a 0x4a40758e629ccf)) (q (w 0x265c5ca8e409cd3 0x3ac5ef4e6b841a 0x1c6c7204e6d80da 0x39061068997172a) (w 0xc41ac80ed1b1d 0xa5c2dc85bd0bf2 0xf341e483c3039a 0x3722737c60d0c12))) (q (q (w 0x39bc4834e718bf2 0x183c305870d0d36 0x259c66489069cdf 0x1fc43db858309e2) (w 0xf2470a84b90d72 0x39ce35583cd0786 0x2c0a28d51120d 0x8340bb817b013e)) (q (w 0x35461e683c90422 0x4243b68e55120d 0x226434d8d51020a 0x39cc29685390e2a) (w 0x3854218860f0c16 0xf246d28e6f0e42 0x398a6a8c3c3079a 0x255c2fc80771042)))) (q (q (q (w 0x15bc44c81850442 0x183c35987150a5a 0x35444ba48218c16 0x1c8470a86ab1042) (w 0xf341e48da51cde 0x1c8422c8d8f0786 0x9d47378319063a 0x264c1e183cd0792)) (q (w 0xc4471d88ed04ee 0x208472089069043 0x1bb45ca89069043 0x265c304820d0c1e) (w 0x1ae435689669aa3 0x2a744838e5f1992 0x38542188a190fb2 0x354418c831d0e4e))) (q (q (w 0x369412c8e3b10a6 0xf0c1e683c904ea 0x264c410899b0c5e 0x35464cb88ed04ee) (w 0x14a272ac3610731 0x37242cd85a3034a 0x107421889810bf2 0x1e4c5c18a190a5a)) (q (w 0xf0c3f387ef13be 0x1af436a862f079a 0x356c56882ea9b93 0x1dc0d58e630646) (w 0x12fc4298cd51302 0xf0c1088207096a 0x363a568c3cd0792 0xf341e483c31a42))))) (q (q (q (q (w 0x34bc6644d21920e 0x2b444b38853120e 0x38ec36a8dc90d72 0x264c410899b0d56) (w 0xf2413a8da504ee 0xc4447683c3079a 0x2602568cd5104b2 0x244426188531bb6)) (q (w 0x286429687d9153a 0x255c22b842f0faa 0x96471d86ab15a2 0xf341e482751b4a) (w 0x264c6a8862f0786 0x20844cd88ed04ee 0x259c72689068fab 0x398c66a47d98982))) (q (q (w 0x241c4b38a5f096a 0xf341e483c31a42 0x23b43ec895700ee 0x1f663ea831d0632) (w 0xedc02780310ed9 0x2d9c1da8c1d024e 0x10bc4ab85f900ee 0x1fbc3c98a19083a)) (q (w 0xf341e48da50d72 0x266c4c9862f0786 0x9643ec85e10d56 0x23b413b899304ea) (w 0x1f5418e8d511042 0xf341e483c31b1e 0x1f56358870c863b 0x391a3bbc7410eed)))) (q (q (q (w 0x8444658b89085a 0xc41ac47d992ae 0xf241e18d8e9043 0x33244764853879a) (w 0x265c48389670e4e 0x1ae43558e5d0d5a 0x7344834a5f90a6 0x23b430686090b72)) (q (w 0x47a52fca5f0bbe 0x3fc24c4ad181c6 0x1c4e35887129713 0x1c3438a87210ae9) (w 0x5a455e899b0d62 0xf341e4860b0c1e 0x3a43b64d218922 0x12c3e44d2f81b6))) (q (q (w 0x48a3e4c00b009e 0x356c19b80db020a 0x2ee45c783369aa3 0x214c0c888cb0216) (w 0x36946a883869b4b 0x214c0c883c91196 0x12d407589669aa3 0xeac0948c1d066e)) (q (w 0xf241c389751196 0x35466a889068757 0x1cc13e87291c7d 0x39b419b8c1d00ee) (w 0x83446582070756 0x214c0d583c9070e 0xeac25c89808757 0x12d44b343ab92ea)))))))) (q (q (q (q (q (q (q (w 0x34821d5c9750756 0x297c3f389bf13be 0x262418889750756 0xeae6a88899063a) (w 0xc6469f85290b3d 0x35645dc82d705aa 0x232c0d58b8f066e 0xeac1bb83cd0786)) (q (w 0x214c483831d1312 0x41c06d811e9aa3 0x75c13e8337034e 0x231c2f485bd0bda) (w 0xe7c1cc8055067a 0x11e46a889810fb2 0x182410688cb040e 0x214c483835b0c1a))) (q (q (w 0x390c52f87f1163e 0x26241d5837712ae 0x1f544cd47d9863a 0xafc5ca83191792) (w 0x28cc40f85b309c2 0x241c72187d912ce 0xc44106860b0c1e 0xeac1bb895710a6)) (q (w 0x328a2d9c31d1312 0x168c582827d0cea 0xcdc4c0806b00ce 0x48c69f81070986) (w 0x81c18c83170252 0x183410688cb0c16 0xeac1bb895710a6 0x19d62d9831d1312)))) (q (q (q (w 0x2c1413e86731921 0x4a4191806b00ce 0xf24106860b040e 0x262442983110c1a) (w 0x130c4c04207863a 0xcda339c8530356 0x19d40918207020e 0x16cc33988531196)) (q (w 0x26241d5837712ae 0x37419b4207863a 0x19cc1038e690046 0xddc4ab88531196) (w 0x16cc18e89890756 0x81c2608966840f 0xeac1bb89570b66 0x2262103c31d1312))) (q (q (w 0x1e544f4852d0f92 0x12cc52f87e7137e 0x214c18883cd0422 0x255c1c1897506b6) (w 0xc744c4820706f6 0x34840c888988757 0x3b44df89df023e 0xc4452f89070fce)) (q (w 0x25d4027804510a6 0xc744c482070706 0x255c25d83ab12ce 0x81c1c1837b12ea) (w 0x3912103c31d1312 0xc4618e89890976 0x174c25581ef1add 0x25d435a846b0bba))))) (q (q (q (q (w 0x1834106860b0622 0x7be103831d1312 0xc462ee8e4f0ba5 0xc744c4860d0c16) (w 0x13844ff43ab840e 0x2e5435e86ab0db6 0x1ac414a899b057e 0x270c1d586990d36)) (q (w 0x297c48387e901da 0x2624429820d03de 0x1af45d441ef863a 0x265a1d5c2bf172a) (w 0x11fc61c84e10de2 0x11841d58295019e 0x266c4ba88770d5a 0x1a6c35886b51376))) (q (q (w 0x12ce304820d0c1e 0x39ac39385230de1 0xf341e1860f132e 0x12cc18845b38c12) (w 0x241c3f48a211386 0x214c306860b14be 0x259c103831d1312 0x7bc4b38e3d03de)) (q (w 0x4920f7c31d1312 0xb92103c10701ba 0x34f2172c60d0c12 0x399a188c50f08d6) (w 0x1acc4a4431d81d6 0x7e2259c60b0c1e 0x18ea304c06b0396 0x40c5e5463b86c2)))) (q (q (q (w 0x7bc48f436986d2 0x19ce06c876c83df 0x19d635f84e90dad 0xa4a3ecc10b094d) (w 0x1446e048c78d36 0x26fc3e1863a9197 0x25261a683ae8c77 0x299a4c4c0510711)) (q (w 0x12c42c34a5f8c66 0x1af436c4b0589e2 0x2b865108ae09753 0xeca5e5c0ed0529) (w 0x14dc2c14c3980ee 0x328e21584b71923 0x2e0a690c0e70245 0x1f143494adb95b6))) (q (q (w 0x2e0c56d88090d1e 0x49a3e2c3610c5e 0x12c1c44d3f80b6 0xb9617288ec8097) (w 0x300a2cec44d0b39 0x131c36b4c038d6a 0x1af45c14d518d7e 0x199410c86609ab3)) (q (w 0x3696277858c9adf 0x184c36b83d30cc1 0x1fbc3c987e91386 0x265c3938e6a9b83) (w 0x2ca62308b289b93 0x214a6edce5110a5 0x123a6d4cddb1b52 0x1846974e3b804e)))))) (q (q (q (q (q (w 0x38f64298123024e 0x1db471fc06b17bd 0x22646d481050212 0x1ae43f389df174a) (w 0x376c5b389570976 0x372435588530356 0x34bc45f876c9b53 0x38f4697cb8f021a)) (q (w 0x247c0d58da912ea 0x26044838c6310a6 0x1ac178876c9b53 0x167a6e4c85300c2) (w 0x11dc29486a90e12 0x183c06d80ed051e 0x214c30683cd0786 0x4541788c62851f))) (q (q (w 0xb5414787790246 0x1b5453983270652 0x247c72081ab0e42 0x266c4c0885303de) (w 0xa3e48384911b52 0x25d42598721123d 0x26046d4899b051e 0xb962ef82e4851f)) (q (w 0x20b2147c907051e 0x3940914477885a 0x183634485ca8967 0x259a384c62f1706) (w 0x260648f8bfb1992 0x15ec42982a111da 0x36a6147899b0a6e 0x394721c0fd0245)))) (q (q (q (w 0x259c2d98e4597f6 0x247c6648191172a 0x241c6d48be111da 0x12e42bd8853041a) (w 0x16ce147899b0a6e 0x4044768981120d 0x266c29b85b31132 0x16ce147857b10a6)) (q (w 0x7aa4c0c06b15a1 0x2b460fe81f50be2 0x1afc71985351009 0x1b7c43b84990936) (w 0xb5407e89930db6 0xc7c091871f057e 0x17fc17f819114e6 0x118423d81ef1276))) (q (q (w 0x15ec664896709e2 0x12e472086ab10a6 0x40470145ff851e 0x11ec00e85ff1132) (w 0x259c23084f10bae 0x270c4df88ed1992 0x1ae43f487e71442 0x247c72086ab1bb6)) (q (w 0x12e42bd8853120e 0x1cea2d9c5b3051e 0x77c1b445ff8206 0x2016075812486d3) (w 0x6743b681431af5 0x48c031806d0322 0x214c1e68211024a 0x36a60c38b489277))))) (q (q (q (q (w 0x5fc0ce8b4910ed 0x38f46edc28f10a6 0xa3c2bd8cc912ce 0x1edc6ed8d2f10a6) (w 0x1ab425f86b90fe2 0x214c4768cc912ce 0x16cc4ba828f0af6 0x214a697c907123e)) (q (w 0x674690431d863a 0x214c07186729a43 0x69c23b87528ce7 0x11de147885302fe) (w 0x25d4305860f191d 0x182e697852d0b66 0xeac44c8191063d 0x834305899b0a7e))) (q (q (w 0x1ab4697828f03de 0xc14305460f90a6 0x83444c853f1336 0x376e697828f0422) (w 0x3946e4cdc9023d 0x214c476891f033a 0x38f44764e03920e 0x6444ed83089c7b)) (q (w 0x33c23f845f1c7a 0x25d44298211041a 0x13cc697852d0b66 0x1fa44e1860f1442) (w 0xa3c25f86ad0d72 0x183e48f8e0310ee 0x24ec4ab84771b91 0x1ab42d989750c1e)))) (q (q (q (w 0x23b4429891f097e 0xa3c701887709e6 0x39c41c44477920e 0x27e4183460f8792) (w 0x226430780610f92 0x276c35a899b0a7e 0x259c23584a70952 0x84410688ed08ee)) (q (w 0x25d41478853079a 0xc1e697852d0b66 0x8446a0867302c5 0x14b45e08315061e) (w 0xf2408681070eda 0x182c6ed83cd0786 0x42c44c853f1336 0x214c2d98975060e))) (q (q (w 0x20b223bc28f1a5e 0x1d4c20e8431016a 0x1ac23b88770306 0x12fc278852111da) (w 0x2842bd81ef08f2 0x264c3058315041a 0x1c6c4cb86ab0e3e 0x41c3b6852d1782)) (q (w 0xf341e183c9021a 0x34bc44c853f1336 0xc1c0858ddb051e 0x7be2d9897510a6) (w 0x84247815f0a4d 0x259c18e8e69004e 0xc3c38d831503de 0x14fc4cd8bc10c16))))))) (q (q (q (q (q (q (w 0x350444c8ddb0eda 0xc1c085810d020e 0x16cc4ba8d2f0a5a 0xf341e483c30422) (w 0xb94147857b10a6 0xfdc3324021920e 0xec05d41ef8802 0x8460818740841b)) (q (w 0x3452147c71918b1 0x19844c842e585ae 0x62c0d28892860f 0xf0e12c8324863b) (w 0x199a1c7c38f0e29 0xb646244217842e 0x2ca41dd43c999a2 0xf362a085470d7a))) (q (q (w 0x11de2f7844b0759 0x386a2d9c61d1845 0xca2305c34106ba 0x2162307c2d70e4e) (w 0x199e41f8857134e 0x19ce3778b110645 0x34c27584fd1c35 0x1db619f83ba89d7)) (q (w 0x320a3e4c1ab0c1d 0x187433e482d8d8a 0x214e31485bc8cfb 0x1b1636282ab0df9) (w 0x17a432085ab18dd 0xd741b0878890ef 0x18742fa85be8f13 0x215c61e89fc9133)))) (q (q (q (w 0x16f2476c0211076 0x1db423d49078dd2 0x247e35f8e328edb 0x261c4808a0b1309) (w 0x255e65589049277 0x259e4918d811241 0x11ec24b801d0419 0x1fa43f38a21137e)) (q (w 0x118435686b917f6 0xa6a106c03f096a 0xd8c3054975972a 0x64c42d460b867e) (w 0x1c8c39289189327 0x266e3938986932f 0x269e38d87191231 0x266e4d3899b1249))) (q (q (w 0x126a4d3c62918b9 0x19043ea4b1181fe 0x16ac3208e4a8fab 0x1a742db4bc18d62) (w 0x13ae06884ea9847 0x2ba4358864f0589 0x32ae2f485b69907 0x28244558c831235)) (q (w 0x2fca641c0211416 0x235c4c389250356 0xc8a5f9c99b10b2 0x334601081ab1722) (w 0x243268ac62903b1 0x16ac6554bf397e6 0x240c4f889091957 0x26d601089b49a5f))))) (q (q (q (q (w 0x2ad2109c0210425 0x844fb4ab58042 0x29fe0108a7e93ef 0xb42590c0211641) (w 0x8459b42d18042 0x2b960108ae4966f 0x2e5a59ac0211669 0x8440b4b978042)) (q (w 0x2eb60108bac902f 0x30f261ac0211869 0x845744c3d8042 0x314e0108c5295d3) (w 0x225bcc02116f1 0x845be40098042 0x2a0e0108a8296fb 0x3a138c02104e1))) (q (q (w 0x84009400f8042 0x21a601088688027 0x33a23e9c0210fa5 0x8466e4ce98042) (w 0x2e460108b9099bb 0x2efa2c7c0210b1d 0x841394bbf8042 0x6de01081b684e7)) (q (w 0x30ca659c0211965 0x846674c338042 0x2a860108aa0999f 0x2a2266bc02119ad) (w 0x846f74a898042 0x292e0108a4a9b03 0x33626e4c0211b95 0x840b04cd98042)))) (q (q (q (w 0x372e0108ddc82c3 0x389a566c0211599 0x843b34ddb8042 0x8601088a88ecf) (w 0x1632141c2830fbd 0x32244ca48a9830e 0x219e35688669bbb 0x235c4678bc11189)) (q (w 0x281408f4def837e 0xc9c1248b349c07 0x334639081ab19a2 0x20da141c6c10505) (w 0x386e502884d0332 0x389e0ce81ab10e1 0x2e465c88cd10e21 0xc7a668c4f10bad))) (q (q (w 0x243fa4e3d84b2 0x1da639c87689c83 0x2462723c2d50645 0x4c3de493b9276) (w 0x4c00787e09c97 0x192459a4e4d8012 0x1c8417f8e469c9f 0xb1c5254e47831a)) (q (w 0xbfc39083270646 0x216441b884d1c36 0x21ea728c83b1082 0x391e44e89851c8e) (w 0x3976390871f1305 0x2942723ce471245 0x242272fc2d5034a 0xe626cdc8851b36)))))) (q (q (q (q (q (w 0x30d21fbc3fb07ee 0x398e3948277189a 0x26d2727ce4f0641 0xc9c1948e6785a6) (w 0x39ae4da83229cd3 0x39a4130826b166a 0x39be30889349cd3 0x39c603b85fb09b9)) (q (w 0xcb43a988a11c51 0x1ab435c87f10f6e 0xa5c71186de9c53 0x388e6b181cd057e) (w 0xc74438819910b5 0x5060a08870863b 0x270c23d833d1c45 0x39ce35c87e91442))) (q (q (w 0x20f425a86ad08c2 0x1a6c66e4e75819e 0x7346b1829705a6 0x175c73a88569cef) (w 0x1b041ec8e649ceb 0x2e5c36d86df046a 0x39d441f4e79857e 0x39ee0078e409ceb)) (q (w 0x9ac4da4e7d8026 0x16e273fc3230652 0x17dc740c1c90c42 0x42403587c09d07) (w 0x14e409181f51136 0x1c5472e831b049e 0x1a6c35089b50e1e 0x292c14b82d3166a)))) (q (q (q (w 0xbc460c81cd1ac6 0xa5a742c52d119e 0xe3a743c1c1037a 0xc3c34d86a10c22) (w 0x358c60382970b7a 0x5fc2bf8e69039a 0x11ec19e801d1c52 0x1fa43f78a210f26)) (q (w 0x118429a852f0d72 0x3a1c29684b50d5a 0x6ac5c8438f819e 0x39cc4c24b918e42) (w 0x12d43568461071e 0x14b40678e871722 0xe3c73b8e84871f 0xe3e067852d1d0e))) (q (q (w 0x7aa739c5391b35 0x7f40fb893500c2 0x17dc4da81c90c42 0x9dc38f88a71cef) (w 0x1c7c73b4e8585fa 0x7da73bc2fd04ee 0x39dc0de81bf0bee 0x9dc7398a8d064e)) (q (w 0x318c1c789090e3e 0x1ac3fa4e739cea 0x48c0948779020a 0x38a40bf80cf110a) (w 0x1fa4510847b003a 0x14e429a852f0d72 0xe3c25a86ad08c2 0x38a67398e7518c6))))) (q (q (q (q (w 0x153c539825903dd 0x2404390803f110a 0x39e471988629cef 0x132473b854913d2) (w 0x26fc3c986db067e 0xafc51089c30e8e 0x23ec3f487e70fde 0x1c845b386b91cfe)) (q (w 0x1ab448588a71202 0x38a4546803f096a 0x318c067838f1ce6 0x18842df438f9cea) (w 0x2cd2264c5f70392 0x24324f4c1cd199a 0x270c23d833d1c46 0x268435c87e91442))) (q (q (w 0x1ab423080cf071e 0xe3e2eb8c63096a 0x289c2f687851235 0x388c47a4a2791b6) (w 0xd6403581fc9c53 0x11ec19e8e289c67 0x1fa44e184611442 0x248c06784b50d72)) (q (w 0x175c1c786ad11b6 0x27dc525831e871f 0x1f603e83da9c53 0xe3c1edc6d50ccd) (w 0x29fc1438a4a9ce7 0xb5c67d829b052a 0x39fc1658a4a94ff 0x229c442819114e6)))) (q (q (q (w 0x32cc2014e758e36 0x39e652583269cef 0xb6c1658e89936a 0x39da745c71b1cfe) (w 0x39de16b8cfb0e36 0x3a364538a8d1d15 0x29fc747c0cf0bad 0x290e0c88a429d23)) (q (w 0x5444582dd147d 0x3a2c0088007001a 0x39d251fc71b1486 0x39cc29c8c631d22) (w 0x26d41904e91871e 0x306467d88d51496 0x318c746871b05ae 0x3a46739838f1d22))) (q (q (w 0xa2408481cb0f7d 0x3a4e14a81230536 0x64447982d71d1e 0x372c0e481fc9d1f) (w 0x34d4747890c9d2b 0x30645254e978922 0x2434307c60f1d33 0x235c74b89870356)) (q (w 0xe3c7398e9111e6 0x32ba748c8411ce7 0x349c6294e979cae 0x3a6e1818d669a4f) (w 0x349c34d829515d2 0x2482652c6c7194a 0x207474b8ca51cae 0x22ac36a817f031e))))))))) (q (q (q (q (q (q (q (q (w 0x326c0fa418f924a 0x1a6c1818bd90492 0x72c14d829715d2 0x41408487b900d6) (w 0x22ac0c7812301fa 0x33c47a89250d8e 0x236c25a86ad08c2 0x84a0c7c8870bae)) (q (w 0x14e40c74bd98606 0x3a44739838f0a5a 0x1a6c1438938831f 0x3162652cdc31937) (w 0x2ba465283031b8a 0x22ac46d852d1ac6 0x5ea652c8f5019e 0x26e084809b1b56))) (q (q (w 0x266c4928ca50bad 0x63e739818f071e 0x1a841438a690e29 0x29a62f68dce871f) (w 0x3296004800f1c95 0x24a2693c19f16cd 0xd8c24d4dab80ee 0x37161718d629b87)) (q (w 0x326c6e7c30318b1 0x358c14b8ae90d36 0x5ea64dc1cd1d0e 0x1ac418087111bf6) (w 0x35aa725cc530426 0xc0c3824d6b8606 0x35ac72547058d62 0x40e0818dc29c97)))) (q (q (q (w 0x264e54c899310e1 0x215c54cca0b1081 0x370e0c784f109c2 0x1ef44d582d51245) (w 0x62409181050212 0x33c44e88f110f6 0xb946b188da9ce7 0x370c7398e919416)) (q (w 0x13c429c84e1019e 0x37c2739c18f09e6 0x2740bc824716b2 0x2cdc0ab807f0606) (w 0x1ac0e589ab006a 0x41408487bd000e 0x21ec07281890246 0x3a4204ec89d11e2))) (q (q (w 0x55e505886501ca 0x120419e8dc3013a 0x138429684611ce6 0x288427984f10a72) (w 0x1ab40c786b90fd2 0x694734409d896a 0x69442042478e42 0xb543908e7e9b87)) (q (w 0x21346e1883b1082 0x215a6e1c835107a 0x2a640c78dc309fe 0x2a6604e818f09c2) (w 0x256a6e1c1571c8d 0x370a6f8c8f116ce 0x131c270854f09f6 0x2a6404e803f031e))))) (q (q (q (q (w 0xb543908a889b87 0x126a723c0e50572 0x1ae43f389bf1c86 0x12d4356846101ca) (w 0x217c7344e739326 0x21c4748c8650e42 0xfec4c98e7310c2 0x218654c809d1b86)) (q (w 0x2fda4c9ccdf11b5 0x2e425fbc4b50d5a 0x2e4649187bd0022 0x3a1c4438d6b15d1) (w 0x1b1c50587190dde 0x47c03580611722 0x11845fb849b01fa 0x39a25c8c993096a))) (q (q (w 0x248c3de8721001a 0x2ba40848d6a97ef 0x1bbc44388ab0f72 0x2fdc3638a0b0e32) (w 0x264c5c880db01d2 0x153c1fd893b1436 0x14b443084ff09fa 0x2740c784c709c2)) (q (w 0x5022a7ca99007e 0x239c48c887101ca 0x50427f893a8283 0x2a6404e818f09c2) (w 0x6ac0cf8864813b 0x289c6cf414189fe 0xb3416f8ab30ece 0x126c1ad80e51ac6)))) (q (q (q (w 0x21860e68a6885bf 0xb7c48d493b867a 0x1ae43f389bf0f0a 0x244c25a86ad08c2) (w 0x13fc72380e516ce 0x504631810109c2 0x63c54c854f013a 0x286e3908e6885bf)) (q (w 0x318c0a082df1d21 0x27454c818f09fe 0xb7e1228c0c8283 0x264e0c784e11325) (w 0x7d2513c7191935 0x7841f08c7905be 0x5443dc859b0f2e 0x36c0748291023a))) (q (q (w 0x2ba449c8699144e 0x1c6450486eb059e 0x6ac49188ab0d8e 0x5a40c784e10a5a) (w 0x234c50d42df9326 0x1c642cf4a279416 0x264c16f8a271246 0x2a642a7809d0282)) (q (w 0x2760c784e10a5a 0xb647444141907e 0xb7e3908e7f0592 0x67c45388d911ea) (w 0x24040a084ff10c6 0x153e04e818f09e2 0x236429c8e7511e9 0x24040a0854f1216)))))) (q (q (q (q (q (w 0x3a3447a4993813a 0x153c48589930af6 0x27604e88d90282 0x506132826f0425) (w 0x153e5218189110d 0x244a4c9c1a505bd 0x1dfc4864a99928a 0x13fc43e88f3124a)) (q (w 0x1dfe04e8859031e 0x3a4a559c09d10b1 0x62448682e301ca 0x124469a84f310fa) (w 0x1dfc4d088f3031e 0x24920c7cab3013a 0x63c4c38ab30356 0x183c4924ab3813a))) (q (q (w 0x23cc5c8c98711ae 0x63c04e877f1342 0x27604e890d1566 0x12d43568d391609) (w 0x1dfe3338840831f 0x388a559c5f90765 0x33c19e87e91386 0x13c466888670d72)) (q (w 0x1ab4230883f0efe 0x48a433c83d096a 0x33c3db858702fe 0x1ab435c85d70fe2) (w 0x10542ba4b05896a 0x2c125a6cc59169a 0x242a582cbfb01fa 0x28fc521887b0966)))) (q (q (q (w 0x13c45fd80fd0202 0x219c6318b0509e6 0x153c2594a3f813a 0x924574454f90ca) (w 0x110470c86ed0d02 0x15c463c42498c46 0x2c144334bf78ad2 0x55c47a4c9b813a)) (q (w 0x138427984f11246 0x55e51f88671936 0x219e0f0809900a5 0x24009800f0029) (w 0x326e04e8bfa947f 0x20f441f8e531ca1 0x175a66fc157013a 0x30b269cca0516ba))) (q (q (w 0x11ec616c4971276 0x1fa43f38a21137e 0x1ae425a86ad08c2 0x246444381931532) (w 0x2fec07e81011a72 0x217a69cc4b50d5a 0x391c50d8a2709fe 0x21c2513c4e10356)) (q (w 0x261427f8e271c8a 0x289e2708a0b144e 0x5c030812f0f71 0x21946f1811f02c2) (w 0x248c24084ff019e 0xd8448d8c831276 0x1f9c51089bf092e 0x12d435684610fd2))))) (q (q (q (q (w 0x3f445584e1007e 0x40444381930ac6 0x221c0c98a990d72 0x246464d80fd0202) (w 0x12d43568d39144e 0x2740ab8cdf18c6 0x125c48f88fa944f 0x270c4df8b670db6)) (q (w 0x2adc3f487e7019e 0x1ab423086b90bae 0xafc27f803f096a 0x1c8448588631cfe) (w 0x229c4808e8d05be 0x318c5138a8d11ea 0x55e0ab809d19be 0x20d406f80ef0fc5))) (q (q (w 0x1e0e35f878285bf 0x1c403582f10fed 0x4bc3fa491f80c2 0x47c0b0806b00c2) (w 0x17b42dd4161914e 0x7341b08c07131a 0x219a513c33d12b6 0x1dc559486780c2)) (q (w 0xebc2fd84589567 0xcf42644c838766 0x1c1434e881299bf 0x216269cc2130ece) (w 0x13c45824d9f82ae 0x12cc279887c9b87 0x40444f81911d1e 0x326c07e8dc31342)))) (q (q (q (w 0x24946cf809d130e 0x1efa64dc157121a 0x380c035806105e2 0x3945fa887c9b87) (w 0x3f40808dc3019e 0x6ac5c889a117f6 0x2744868c9b0af6 0x55c49288f31b3e)) (q (w 0x8340a78bc8813b 0x14dc25a84f1031e 0x5fc5918854829f 0x17418f8725101e) (w 0xc8404c81e100a6 0x292c10987e313ee 0xa1c14481c50396 0x215c16b82950536))) (q (q (w 0x21046b28837029e 0x318c067883b107e 0x1edc29b8bfb01fa 0x26fc579835b0fe2) (w 0x27435686b90fce 0x1c220a7c4b508c2 0x17cc4278c13054e 0x371416f80650766)) (q (w 0x211c339872510aa 0x20dc3058c9f0316 0x20fc4208857106a 0x138c2798d6501fe) (w 0x11fc668833d09c2 0xcbc1ad814f0902 0x26fc3e189df15e6 0x1ae43f487e71442))))))) (q (q (q (q (q (q (w 0x1ab4230853717f6 0x53e631809d096a 0x55e61880cf1ac5 0x63e420809d18c6) (w 0x8360bc804702ed 0xe043028e4903e9 0xb7e31681e50bba 0x714339c1311c51)) (q (w 0xa7616a829d0536 0x83633989f70419 0x273437d82df109d 0x9ac0da8bff118e) (w 0x1f8c1068215038a 0x21544d5829d01be 0x20dc41a8e6305aa 0x124418e884d1076))) (q (q (w 0x152c296814f18c6 0x1af459485470a82 0xcb45fa87e713be 0x63c23f84e10902) (w 0x1ae43f48a2108c2 0x210425a86ad013a 0xa763398162831f 0xa720c7c18f107d)) (q (w 0x1fd216fc31f04d6 0x9d4044431d817e 0xa740af831f07da 0x215a0afc67313ee) (w 0xa76426883b0c1e 0x53c2a5818f1c36 0x5da0c7c09d18c6 0x63c42049a18182)))) (q (q (q (w 0x55c04e418f907e 0x55c1cd885682af 0xdb20abcc63019e 0xa9430587df0b8e) (w 0xcb401d83fd01fe 0x277c24084970df2 0x13ec2748a21137e 0x175c5fd87e90fce)) (q (w 0x118435e8be10d72 0xa9604e84b50d5a 0xe6e16b8bc514e1 0x386c2e3c1011785) (w 0x2740ab82a5053a 0x21040c7814f18c6 0x1ca472f414f907e 0x27342d4828282af))) (q (q (w 0x21e430a81b51bd6 0x8d442d88711cc6 0xb5459a8bd50db2 0x28142308d63057e) (w 0x1d643f389df1386 0x12d435c87e91652 0x151c2a086ad0d7a 0x27429b854b007e)) (q (w 0xa6c1d58d02831f 0x270c0c781bd0412 0x12d435686b90fd2 0x1d043b6418f813a) (w 0x28844df810309d6 0x34435c87e90fce 0xb5c64f8df101a6 0x1184067818f1ac6))))) (q (q (q (q (w 0x150401f84b50d5a 0x14dc2a58a050a8e 0x4245034283813a 0x5442d829d80c2) (w 0x63c07280db01d2 0x2742a5853717ea 0x2c443a0418f8506 0x12040818341144e)) (q (w 0x13f451089bf0776 0x1ae42eb87e90fce 0xb5c64f8df116ce 0x12d435684611ac6) (w 0x28142a38541007e 0xa0c04e85370a96 0x292c0fe4283831e 0x13ae0e68c190bf2))) (q (q (w 0x152c449829d0fc9 0x3a406d809d0a6e 0xa743de45a98506 0x1bd4248860f176e) (w 0x27429b854b140a 0xa0c07480db031e 0x2e5467d42838b52 0x318c0c782830412)) (q (w 0x42408f418f829e 0x22fc3dc428380c2 0x64c2d4c28305e2 0x14dc48c854b110e) (w 0x3fc3c2460b813a 0xd0449d87411236 0x28844df83bb0902 0x175c3f487e709fa)))) (q (q (q (w 0x12d435684610d72 0x2a6404e85470a82 0x21943dc80370212 0x33c07280db01d2) (w 0x246444381930c16 0x53c01f8c63031e 0x63e04e854b0a6e 0x1d0414287890f19)) (q (w 0x41424d87f5002e 0xa0c01f86ad01fa 0xa1623084b50206 0x34c270816110c5) (w 0x1cec1a0848108f6 0x47c03587f50172 0x1ab42308103050a 0x2884141803f096a))) (q (q (w 0xf3459489bf0f0e 0x1af435c87e90fce 0x14b401f84b50d5a 0x152c44285470a82) (w 0x2a346318b6711f6 0x63c04e8537029e 0xa1613589f68207 0x30d21e6ce170652)) (q (w 0xb6c16585479496 0x1fd22ebc727079a 0x218c07180d9053a 0x242c08180cf17ea) (w 0x2a3447a88850bae 0x152c0c788a71202 0x53c631809d0a6e 0x290c4df8d648207)))))) (q (q (q (q (q (w 0x2c1435c84f30fce 0x28120c7c4b50d5a 0x40c0a7818f1ca6 0x3a47098014831f) (w 0x3f4259812301b6 0xa765828bfb09e6 0x63c259ce4317f5 0x49a305c14f0206)) (q (w 0x1f940308bfb01fa 0x384c3de429d853a 0x33ec307473b81fa 0x1db439d8bfa8edb) (w 0x1840fa429d853a 0x1ef4525873b83c2 0xb1c5ca829111a6 0x3a4152829d05ae))) (q (q (w 0x63c30580cf01b6 0x63e081814f18c6 0x13cc07e81010a9d 0xa7648c8b0517f6) (w 0xa740c98e53110d 0x153e2798b04853b 0x63c081829d029d 0x394c2d48886853b)) (q (w 0x53c081818f053a 0x30b424045a998c6 0x3f451089bf1532 0x1ae45fd87e90fce) (w 0x33c25a86ad08c2 0x318c0c7829d0b52 0x218a0c7c103029e 0x23d4546819d0a9e)))) (q (q (q (w 0x53c08184b3053b 0x17dc0fd4481831e 0x24244f88c748967 0x1fd22d4cc3d04a6) (w 0x3f407180d91c26 0x24042a78bfb10c6 0x1204631814f053a 0x22122a7c18f0206)) (q (w 0x242c2a785d70b8e 0xa7424080cf054a 0x40c0c788a711ea 0x27604e8c63029e) (w 0x2c32081c34118f5 0x18dc37d414f865a 0x155c2b08e7c831f 0xa960c985d6853b))) (q (q (w 0x27442fb861d1845 0x120642b88550683 0xe622a7c41d0b15 0x9cc19243d387a6) (w 0xafc71e8c668aaf 0x183c7318c871322 0xbb44bf891d0332 0x1be437d88970a6e)) (q (w 0x26fc4ef8793157a 0x1fa43f387ef1386 0x180c30388c90d72 0x27447584b50d5a) (w 0x349a2b0c09d120a 0x91c4bf45c781ca 0x1b5c27f84f110ea 0x91e30388c90c02))))) (q (q (q (q (w 0x26542708b5f14fd 0x270c48e824712ae 0x118435c87e91442 0x241447584b50d5a) (w 0x27604e85611332 0xd2123ca1f0f09 0x175e2df85618f16 0x904303c21d0ed1)) (q (w 0x183e2968c2a8c17 0x2d023c4c62f0f8d 0x29bc0af478d8392 0x17523e3c2d51356) (w 0x2c7453147df8c8a 0x393c38848758426 0x16e244bc71f04ee 0x1f22475c61d0bee))) (q (q (w 0x2eea49dcc191496 0x2d04109495785c6 0x36ac2fd8a76932b 0x17cc3cd49ab80ee) (w 0x2f745ff89948f37 0x7e40fe824315d2 0x73403b85f9132b 0x2ba434d8dce940f)) (q (w 0xc7a50fc29b052e 0x13c405e4a278342 0x1ac03087bc817b 0x298e53e85b89487) (w 0x29be0728b370535 0xb5c7438a1f1271 0xa5c34d829b059e 0x73454d89949273)))) (q (q (q (w 0x16e40188a7c932b 0x1a6c14b8a1f8b76 0x1943cd4a778d2e 0xa1c0e282128f37) (w 0x2cdc53ec2950536 0x2bce1a48dde9533 0x77631981dd0b95 0x1fd2582c6131cc9)) (q (w 0x14540094b0d820a 0xb7447a4b298a0a 0x30743fa4b4190c6 0x194438a4b91976a) (w 0x2eee0e78358976f 0x2fa25e1ccf118a5 0x112c55a4bc58d2a 0x2f567388dab0356))) (q (q (w 0x23ac03580610675 0x73417885f7132a 0x24de614893697bb 0x2fd632686b10589) (w 0x2fee30f83490b7d 0x148a615c5ab11d5 0x2ffc50f4c2d899a 0x7344634c319ac6)) (q (w 0x14145948e7a98a7 0x84c3b387de9653 0x140c2898e7c98cf 0xedc203838a98eb) (w 0x37ec38a4c7b8766 0xd442df4c8782f6 0x158464dc5f9039e 0x1efa2b0c1cf06a2)))))))) (q (q (q (q (q (q (q (w 0x2602668c109020a 0x90c0f54cf18312 0x349e0fe81f91a07 0x367e13583190419) (w 0x5922b0c06f0ac1 0x59613583190ce6 0x370e13a85ed03f9 0x326c1a8885d15cd)) (q (w 0xafc0bf831e90bb 0x336c32e87489b8b 0x160c27884610d7a 0x1e4451089df0f62) (w 0x1d26278846108fe 0x1d22202c6890809 0x2ad473847498a6e 0x169255ac44b1b56))) (q (q (w 0x2e5c73f4dab888a 0x378e27f88349b9f 0x37c60ce8b970651 0xc9a6e7c19d1b9d) (w 0x373e6e782fd04c2 0x380e0de81bf03ed 0x5926e7c19d1b9d 0x15cc1e0850b0112)) (q (w 0x367c3398a45082e 0x3a5413582750626 0x5960ce898105ba 0x84a20bc5f90f41) (w 0x98c1094573812a 0x27dc73c426d84da 0xf3416d82cb0ce7 0xafc0b347a18322)))) (q (q (q (w 0xb741308a829303 0x308c3754d9f9586 0x1ee2611c6270692 0x125a709c1050212) (w 0x18bc1b08adb080a 0x6f447588ce880b 0x40456c8c6a95b7 0xa141914ad98a6e)) (q (w 0x2a0a142c1990652 0x23544da4e17848a 0x39aa711c70f1c33 0x38a646a82dd033a) (w 0x1b1c386841518b1 0x40e19681029c87 0x27da459c0751165 0x391637683210c4a))) (q (q (w 0xcca0ecc22903b1 0xcc665835905b6 0x18742f485b70b72 0x13cc6bc40338b56) (w 0x332e21185828453 0x34562db8d150b75 0x30a407d85171b3d 0x30a65b38945183a)) (q (w 0x16ea723c0771571 0xd62727c35103ae 0x39460eb83338666 0xd2456684350d01) (w 0x16e42db86c904e6 0x30f43228aac9ca7 0x398e67282729cbf 0x7ea5aec0fd16b9))))) (q (q (q (q (w 0x394a732ca9b1496 0x18745f48ce50d3a 0x2419a8d1499cb 0x390c266800f0026) (w 0xfac4518e1918b2 0x23cc35889fd147a 0x1c4a68ac5df0b56 0x1c4e70c8c3d0c9e)) (q (w 0x345668a88f31146 0x27f462c84cd1699 0x3a2c0d586b11c32 0x1dc54d4b4d8f42) (w 0x193c2ea4e53916a 0x30ae0e68c2a9cd7 0x2a0c0c284e11809 0x2a0e13a82611036))) (q (q (w 0x2a0c561822910c5 0x8a63d0888508c2 0x8a44808a8d1851 0x1e8403b88850a96) (w 0x124423c883f11f6 0x292c3b381f68453 0x16ac60c81cd0f1a 0x8a62ef82291507)) (q (w 0x8a4602ce531075 0x8a604e85df18c6 0x20fc47d80771cc9 0xb6c16582d70ece) (w 0x2742ef8c630452 0x240c50388e88453 0x8a442788c512a6 0x6ac0c88cc08453)))) (q (q (q (w 0x282c40b8c591c86 0x33ec4798e190d62 0x23a468a82d71a2a 0x2a0c5a6890c91d3) (w 0x240a5a6c5df0922 0x7ea614c953140e 0x292c3b388fb00ee 0x2d3416d82cb05ae)) (q (w 0x1dfc4748c051852 0x177c36a84910452 0xb5c7284229813a 0x187401985b90b6e) (w 0x177c6b488ef0b56 0x73c19985b68067 0x11e42d588eb0c3a 0x24244678a828667))) (q (q (w 0xcce2ef833311d3 0x69c1ef840b08a9 0xca434086790356 0x213c13b861d14b6) (w 0xcc2ef83331316 0xcce23c838d0bce 0x2d3613b8e031cbd 0xb5c48182d71212)) (q (w 0xe342f380330666 0x2742ef84790452 0xd440e78a688067 0x3014541883e8453) (w 0xcce04e85df18c6 0x2b820b2c10902c9 0x58c3ce84e10dc6 0x48c07e80c7127e)))))) (q (q (q (q (q (w 0x1b8e356846101b2 0x1174442862d15b1 0x1fd41bd81e502ca 0x1184248819d0dc6) (w 0x14dc2d580770e36 0x59611487271202 0x61c0658b5d1445 0x64474a82751036)) (q (w 0x1b8e48084f308c2 0x13cc3718d791109 0x1dc29b816510c6 0x177c23088fb1202) (w 0x1c6c48687270d5a 0x1b8e3b38e6482cb 0xcc1998a8302c9 0x2742ef8c63180a))) (q (q (w 0x1dc275890282cb 0x177c602884f12a6 0x20fc03b88fa8667 0xb2c16b876703f6) (w 0xccc0b282db0632 0xcc04e85df18c6 0x23bc39288e882cb 0x1c940b285e71316)) (q (w 0xce04e85df0066 0x1c220b2c0770dc5 0x2152199c7c313be 0x1b8e41d884719ca) (w 0x23844518ce511dd 0x2b66672888c91d3 0x296c67183df0d01 0x2b0c19481ab0c3a)))) (q (q (q (w 0x2742ef847904ee 0x2d76503890895c3 0x23a46028ae112b2 0x23a604e85df0dc6) (w 0x23bc42a88cf16b9 0x1784474872512b2 0x19e2474c033013a 0x228a570ce65049e)) (q (w 0x292c5704b5d9ca6 0x24244f88077187a 0x23ec41f88a711b2 0x23a416b82cb0daa) (w 0xcc04e85e10bbe 0x2b84392890895c3 0x23a416b809d0bc2 0x179404e48e98066))) (q (q (w 0x28f2019c03311d2 0x17d467248e98c4e 0x16ce22585b295c3 0x1ea22abc9f70aad) (w 0x30a60098009001e 0x30c262cc2771c05 0xcc47a4c31839a 0x84c3b38e6a9983)) (q (w 0xd2457d4ce38d62 0x22ac503884095f7 0x33964898a0791b6 0x33946604d158bce) (w 0x30ac48d4ce58066 0x330404e8ce50bca 0x2482615c03311b6 0x2746608c2b1a2a))))) (q (q (q (q (w 0x90c33c40338066 0x330632586769857 0x2f62615c24f1855 0x17a45ab43018602) (w 0x2f6615782e696af 0x176252fc63114bd 0xfbc71843818702 0x2fee2fa8bfa87df)) (q (w 0x8fa52ec71914b9 0x1aac589423f8e42 0x16760d4859c9627 0x16ca56dc1c315b5) (w 0xcb40a645b38e46 0xcb63558910829b 0x34ba05dc03f0175 0xcbc3bb49118daa))) (q (q (w 0x21d659b88748eef 0x59254cce871531 0x14fc6b641658be6 0x29f667d8a7c99cb) (w 0xdb268ac6af1b11 0x1a6c1c7436d865e 0x26e005809a871f 0x38a21e6c1910799)) (q (w 0x18045824d2f8e36 0x2a0e2f68a82960b 0xf2252fc60314bd 0x178c3e243c985fe) (w 0x10162f184048f8b 0x83216fc18b05bd 0x62c0af420d801a 0x5860c4816082bf)))) (q (q (q (w 0x2b7a6b6c2e3161d 0xb8c079829b0a3a 0x1db616b876c85c7 0x26a1c7c1c1071d) (w 0x62c3e3409b878e 0xf2638f83c88f8f 0x288a106c18b0419 0x192c33f4a2388c2)) (q (w 0x734475464b886a 0x18d4317877695bf 0x10fc21980088eef 0x38a609981769b13) (w 0x33620aac1551489 0x15546e44a458416 0x15c41818bb69c63 0x28041258bc0976f))) (q (q (w 0x91426687109403 0x17d412486790a46 0x19245c089d10c3a 0x1c5c3638be915d2) (w 0x22ce22788b28493 0x155443480131c81 0x2ba453e4b818abe 0x23864e288e094fb)) (q (w 0x112c57486490ced 0x1b1c38b824917d2 0xdec19b42498c3a 0xce25a80328cef) (w 0x303a4e2c13d09bd 0x6fc0e188d70c82 0x2e9c7248dda981f 0xcea5d3c20b0c8a))))))) (q (q (q (w 0x390600780130012 0x392648485e11205 0x2c32728c28b0579 0x1dc4ac4b0d8212) (w 0x17844a94e5390aa 0x14746ca4e5f92b2 0x1c4e38989fc9b2b 0x22b636388ad13b1)) (q (w 0xfd465c868b1c41 0x1fc078816693b3 0x16ac2f58ad281e3 0x189c1a985bc9973) (w 0xc8c70b83289c43 0x39ae12282129c2f 0x39c62d581cf16a1 0x150423386c30995))) (q (w 0x15065d58d8e8997 0x1982739c00f070d 0x10447394e798bce 0x1d9c1a985d90baa) (w 0x1a7c36586c9091a 0x12362f685ab0d2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,124521868339641412000743429),(16,631425893670518123384773517474),(25,16979255381),(30,12027664488512367419431),(31,67),(37,1035941177416278159),(47,8892375589155761168519),(62,1052281677784264068520481103889),(64,53199119357155448965939336),(65,39881383643390443131807643919503704200),(77,67103020661321796974485639),(78,6980034645),(84,1108007568822427798),(93,126113435359428612),(94,4686035998007800537161),(98,13023824702788267032598),(101,240188780772721991280060792854),(106,119687567288493311217205314),(120,66498779238544706290983045),(129,262470492295739760873408970758),(144,8191322730618124664967),(150,95508275970799701485330437),(154,9445881516149314142367),(160,1085469776657326242),(166,2804229396311381688324),(167,32039854985043498058162180),(168,837758051981418645),(170,470474342540193060394013728910),(171,8892344059559182409885),(174,66800826099900788803485832),(175,3914970570949589667401711255453828),(176,4503239680035853999751134773952660),(178,69822882543159460287029401),(199,14093884496544566591535),(218,314468809833471633322033012780),(219,9408924951217087725728),(220,6235720156976914792583),(221,8892371081156141301896),(236,851279296895164548),(238,13208377720715449483311),(244,105014636109975),(245,126455515504774),(246,58337681405923517195919520),(247,13577312602189103489072),(255,1769972931565568044),(259,968391028141875336),(262,549703715050255731682994004103),(264,15089828501747421822980),(265,102266259734690),(267,111225344855152482161500205),(272,4280153585191131619360),(274,9335178524913900683425),(276,127007083274373),(283,13577312602188096593959),(285,1720444884831576111),(287,9408965512753745240223),(291,108504892736056754065448982),(292,631425893486010160697130262690),(310,837766848812695697),(312,869296994543485073),(313,1085473625552068770),(320,129757943062724),(321,6235720160275651002503),(322,77379554359467529997664415),(326,609136020754357694537387278470),(327,9408979023552627589310),(334,1013432525396541599),(338,76472859994746112286384281),(348,8117436686676624883865),(349,1013428127148531847),(354,9408979023553500029150),(360,1139514621251829917),(367,4462608015089444818718515073884308),(369,139102516584605),(370,139100905971740),(376,99517144965267),(384,1148522919883980959),(387,111230030337156604477898832),(392,1139534415213011077),(398,810730956054904964),(405,80273342496835),(406,1693422186952065097),(409,124826276857169123925016614),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(416,9445872508950931865769),(417,1459208065542299652),(418,1459212463857246212),(421,8560226111637156855941),(428,954875284611965060),(431,13208377720165357969481),(436,108211478896886720471162887),(437,99139259899807235830317129),(438,262474119257666047147497807878),(439,14462706768234515324934),(441,9408884439714182586569),(448,74357498236005668105797767),(450,1035945575865450695),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(455,77077913330979720920457388),(461,9445872497404247711892),(469,7707793551371222399728139849343005),(477,15053020595190753755202),(479,923326993851793540),(481,9445602264933595349041),(482,932334193106534532),(484,631423777865780788651822932125),(485,986377388634980484),(486,77378373745318368619258009),(487,119860593524899),(489,812120101274010197505650245700),(493,139101174169726),(503,130302598054029),(507,99135754559057272326660164),(511,124826276857160326758129737),(513,9445818439365111021737),(514,314470925933343369032054227017),(523,1148544912062750855),(552,9445818456959444263057),(557,1080987069898621072),(558,1071984270166769830),(571,8892371098750475092164),(574,12544200349672429617172),(576,77379369905527145282633840),(577,7822230220958086635652),(578,633902378027517763353822347440),(582,42041926823503278015949640880467812500),(595,122060220711062),(598,1013428127551529110),(601,1085464278562291848),(612,132504305901737),(613,15495837029652341907482),(621,117112082473093),(622,8892375602350102446216),(627,106390158035981287140098077),(629,7416460411876467294344),(658,1135030266232471708),(661,2535588435190149223542019976560672),(672,633901772974222057194904617112),(675,633893309312749000191349375135),(679,12987449133546267672608),(680,2555846082063747991168796903096350),(683,5192893603971370791764669741924511),(688,9298239987572444135557),(697,6862963503626974273679),(708,2292179711696774801765023678332960),(711,77078356160951919358419106),(713,9335065933273747693721),(718,8302034753246343667857),(720,77380144799411770892746909),(724,348491184477385688279142185379460943937648),(726,135805256892580),(729,1139543211977023664),(738,115466288296754849356906558),(739,8301940156211544694937),(744,1076488417469587590),(747,623994323909180582197724250245),(749,1108003719121903763),(767,14647106643978392584196),(770,1040442026653720711),(771,4021867623168180863004),(772,8560104494653659881605),(773,33551713361930227492012060),(774,13208422760010325221414),(775,9408965512751395758175),(780,117110136447123),(781,1639378441399271468),(789,1135039063399170220),(796,314470321470415540720478142508),(797,1022569908321500267456127115302),(798,15053047628335000698926),(799,13503584176538181550126),(805,77380144830928721678827695),(809,1144046262788341966),(810,1080995317645164718),(811,1144046262788145326),(819,106113073660028),(825,633883637647874614081497596063),(826,14020088509751603454037),(827,8523301094991194112132),(830,9445872508952139923632),(841,108202919607636519910301769),(866,1720444882952626235),(873,1157563659545469103),(881,633901773232363874337260699720),(896,9482775003198496850098),(897,8892402627796627202224),(898,9408965504507206557855),(900,945894393560867997995703713830),(904,1153061708313116862),(905,9408979015305954599074),(919,117111478493331),(922,9408979018054733668509),(923,815239503753126021),(924,1751958533056086060),(925,6494042136800291659911),(926,1153027620096827559),(927,1823994134176776196),(928,1842008532686258180),(929,7748447747163028619411),(930,14352044320389790793794),(931,126035128795223068785541180),(932,2576175539736601658792478325252116),(933,3547447),(934,38386973832971928157290518),(937,35062686128491324949266464),(938,954862087519248519),(939,14499618272979467206722),(940,14942340130748496445506),(941,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(946,1062960025595977897),(947,1040433780048076967),(948,3910984495092619116572),(949,3350845),(950,9335065917328211648672),(952,3252549),(954,3252551),(955,314470926228392185669124931588),(956,87971199090823),(957,9076843046387410083975),(958,3995892212767469942516154976436232),(959,10201579644),(960,905311496300576903),(961,126035128804232467466305562),(962,103366958002694580072947734),(963,14610298737421724516418),(964,314470925970277395074147401766),(965,138554573168781),(966,1139538264241578153),(967,77380661380308926490812592),(969,3481969),(970,12617996333166656921670),(971,9408852908469007302810),(972,3514709),(973,1040442026183917703),(975,3449175),(976,77380587377125211902304409),(977,3514711),(978,80273342496875),(979,92368775725188),(980,900800198816596040),(981,7859209291242790887558),(982,954843394345042004),(986,20771540433842114880613154476613959702),(987,3514721),(988,105562915258500),(990,1134987379439861884),(991,1143994578694602878),(992,1080944183911415920),(993,3383655),(994,314473646385412919117136715849),(995,58337349278957948676317332),(996,9335065917328211706009),(997,61147003104704681136571173945312116802),(999,2271904730338006202848682145497134),(1001,5132046386947922168615372374401169),(1002,9445881521099398504638),(1003,2576175539736601708340871393149008),(1004,999917328065093785),(1005,968391031363379333),(1006,963850593599782998),(1007,74357830281905344559308966),(1008,1035908187637710950),(1009,83572682702980),(1010,1008886589873487968),(1013,35063018219422047592120337),(1014,1080973871933423697),(1018,98965845491844),(1019,657604719426961424),(1021,9335160511064610136211),(1022,4280108547545120710678),(1025,869294244422164616),(1026,959350843336884357),(1032,711654512695975969),(1033,631419243840446821342454792354),(1034,106692389603476584385929298),(1035,9408978994412616171680),(1036,287233524764600933984861028383),(1039,990910129817165977),(1040,954875284611965077),(1046,1720444882952609823),(1052,1044931881915711621),(1057,206715166040137),(1058,76171218831155811610493076),(1065,1139534963693428900),(1070,76171182117822644402323589),(1072,127006747828393),(1075,59848285192545700959928455),(1076,1148541615004549255),(1082,77075699505508196780597405),(1083,140203907670214),(1087,1139548160853287132),(1089,6973441285741343375448),(1092,140204713058524),(1093,711649014467035166),(1099,631422266007399389527205552290),(1100,1139543210366369956),(1104,106389641527145573804253216),(1106,1148557009979580604),(1108,106389051208817216625811473),(1110,1153061709319733421),(1112,9408969986663605567636),(1113,72845197011121893276901521),(1115,7416352313939464470676),(1117,1153045214430617760),(1119,761196308224704645),(1121,1040449724912705683),(1123,135802303979684),(1125,1108003719927357575),(1126,9445872500153832145056),(1128,9445881518899099844731),(1130,140204712665261),(1134,120960709206217),(1135,99516809379987),(1136,131954818482281),(1140,1153061709319610556),(1141,1139543212043870372),(1142,9408830375624443101308),(1148,99517144924307),(1155,9335070436322008604836),(1159,8560226109437798326425),(1160,1139518469944770662),(1167,815244451555385360),(1171,1139534415078768836),(1172,8892344063958369771656),(1173,1148557009039925461),(1174,117661972889689),(1176,1035937877538299975),(1177,959366238378950809),(1178,77380661380311127124476073),(1179,963878632757076101),(1180,77380661434346622715986068),(1181,76472859994752709825937561),(1182,1080990366486749295),(1183,1540282755446382614),(1184,9371954918370355814558),(1185,572025877991956511),(1186,905316444572688534),(1187,1148550411231920335),(1188,959381083329708168),(1189,7859263343234412232836),(1195,1139510222534189209),(1203,9445881504603434877040),(1210,7121258459652959666300),(1216,8117288054694178029629),(1220,1035941177416278183),(1221,131956831232073),(1225,9408852893622244491421),(1226,1139538261221646472),(1227,141304224686176),(1229,141304223744096),(1232,67102393472023290447044755),(1233,116561655111769),(1234,1085495068713197741),(1235,1139531664621723821),(1236,123159665344601),(1237,72846082571931021915398279),(1238,1720444885033271358),(1239,1720444885033271327),(1240,12617996333166656921622),(1241,7708157486397560813708492415868996),(1242,1148524020670759074),(1243,1720444882952806462),(1244,9408852908468268966048),(1245,869294245831483545),(1246,1148536116574019782),(1247,3383639),(1248,1720444885033295903),(1249,3416445),(1250,75566055071195379099197599),(1251,2535603292888878138225496202870864),(1252,2535603292888878138225496202870816),(1253,846776246755074181),(1254,14093884498193834369086),(1255,1153061708313116883),(1256,1153060609606951132),(1257,1153060609002799323),(1258,1013432525396541470),(1259,12617996333166656643094),(1260,63477777053699592164183603969190912032),(1261,1148539965200285846),(1262,1148536116573626521),(1263,3383679),(1264,314474553411877570211213721660),(1265,38388006981251043833643039),(1266,7822108621017824526366),(1267,138003609215111),(1268,633895424932946841539089547424),(1269,959382182840926341),(1270,959382182841196677),(1271,132507057422460),(1272,130304208502896),(1273,1067469668241768532),(1274,1153060609405583580),(1275,869299742987010207),(1276,869282149525799048),(1277,3137913),(1278,1148557007965921468),(1279,990909030104211609),(1280,1148557009375518895),(1281,9408947493956987871391),(1282,869283249036984350),(1283,139101711368373),(1284,1148557008301686972),(1285,1148557007965921461),(1286,720660062952104069),(1287,314473646274705433077383626784),(1288,2576168111189302646921681460396064),(1289,77380144848956864553558185),(1290,9408852909568585900192),(1291,6641503475754548756510),(1292,13577312605488175251504),(1293,77077322904560024413290656),(1294,8191322753158112985223),(1295,8560307180278673342613),(1296,3416405),(1297,2352999702804366491169161411297300),(1298,1044952225028817032),(1299,7121298999746992775313),(1300,1062973770363863209),(1301,13023824702788267032646),(1302,74357498236005668642955430),(1303,1040449725517078678),(1304,3449173),(1305,815235655193903188),(1306,945889557857576023181557948438),(1307,7933005284632488460420),(1308,1139527817807634633),(1309,124826276897696022006521938),(1310,1153061709319864508),(1311,981897982155915292),(1312,9408852905719019782279),(1313,9297920205609078169724),(1314,76473265944722820111286429),(1315,84122639433756),(1316,135802303979668),(1317,869296994543542434),(1318,7822288786995836600404),(1319,959379434061930644),(1320,9445818439364976648352),(1321,122060220457095),(1322,9445818456959310438560),(1323,63778253305456582278062212),(1324,900804048113533000),(1325,1153060609002799292),(1326,9408979023553701355727),(1327,279808000370424893023302664236),(1328,1143998427991883860),(1329,70126036420842894237401220),(1330,1080948033208582228),(1331,262470492037476332793191841836),(1332,127006747730084),(1333,103366240968851),(1334,117110606307475),(1335,6678505071188846551193),(1336,9445872513898734166197),(1337,9445881489758954447001),(1338,120960709206164),(1339,9113736524087724253348),(1340,5903665252851260743816),(1341,9408852893621573304462),(1342,9334867748498441519252),(1343,9408978994412616229012),(1344,231454177689683),(1345,9335092938925975871650),(1346,1139527817807241369),(1347,1044947826982305928),(1348,77378373745324965554774164),(1349,1134990675491397717),(1350,98966852280416),(1351,954851641957023828),(1352,963858841211764822),(1353,8892375584755768656008),(1354,7121204408210355830919),(1355,88521223381088),(1356,815247201408360596),(1357,127554691555464),(1358,3449209),(1359,1153060607123431581),(1360,1013428127148482695),(1361,1153060607123661005),(1362,1013428126947205270),(1363,1720444883154198590),(1364,9335052421375286984858),(1365,116011094679716),(1366,9445872508952140120240),(1367,38387564200847578690469936),(1368,8560329678483520290951),(1369,905332389907341465),(1370,77380144799400223604736153),(1371,187475121995864),(1372,8560158544446727987336),(1373,9445818439365110866080),(1374,14094852773211552800799),(1375,689133764974657566),(1376,8892235973167320187016),(1377,9445872482559699689625),(1378,4612154443372075573308),(1379,117112082866324),(1380,529901207450737286334504419344),(1381,106389051217826614903808017),(1382,981897982156251301),(1383,117112082432133),(1384,72844274669414608440197254),(1385,1044959372659728548),(1386,9076816018191502762162),(1387,99139185693987379016704070),(1388,42540427911504255559920003829935439902),(1389,139099563647088),(1390,9445881522749001547998),(1391,1139543212043968681),(1392,77380587593315588282744994),(1393,262470492258846274375257702404),(1394,9298240004618700030148),(1395,76171182140357687318487176),(1396,1139514621721690274),(1397,77682818922115706425475220),(1398,15200554017583746711632),(1399,2535603292888472296343975930331168),(1400,2535603292888472287334577115463712),(1401,9298240007365801320637),(1402,127558517031021),(1403,1139531116677685405),(1404,631423777755100336306609701014),(1405,1139538264241840329),(1406,1139538264241840292),(1407,9335160511064274591891),(1408,106115020243117),(1409,314473645795076575262272897056),(1410,309519165997544756919495245870),(1411,109413085282471),(1412,38388006895682650980876319),(1413,869299193499615293),(1414,810735354369990788),(1415,103366241001619),(1416,12617969311018801217555),(1417,1711437685778645084),(1418,9335160511064878760114),(1419,720660063085305865),(1420,102762974726248130534875156),(1421,9445818464106941382829),(1422,1148555905367113890),(1423,3514697),(1424,9445602257235269116061),(1425,106389641527148872540094481),(1426,4706078626515515369947978233716756),(1427,9076816018191838306482),(1428,8302030241950336450717),(1429,277331515939624790701357154348),(1430,945844527621595429099273142382),(1431,14020592917858611003484),(1432,14094316844858177626215),(1433,936861435925414024),(1434,869298644079460514),(1435,851279847053607069),(1436,12618144956902162473030),(1437,99517749108884),(1438,900799097895395409),(1439,1139548159443697837),(1440,139100905963548),(1441,841834289141892124979080306756),(1442,67102393472023290916814995),(1443,841834289141892124979079913492),(1444,12986944728738130296861),(1445,7121298999746992791697),(1446,633901773564580931691752169641),(1447,102763306749625409193877524),(1448,1044959372659425413),(1449,240188780625143531241661005846),(1450,120960574963913),(1451,132506990731428),(1452,113260906021007),(1453,72845455238512379174199438),(1454,127554288820296),(1455,102764192319445585512538194),(1456,9445818460806795862192),(1457,1108009767241474203),(1458,415998331756530938785947517062),(1459,905316444572688532),(1460,99517748904069),(1461,127558517104804),(1462,118211795779732),(1463,9445818464106941358256),(1464,113260906135695),(1465,9076797998844385591382),(1466,13208364209916567248966),(1467,1022571721747150195846537592854),(1468,77378373754332164943773841),(1469,633902378027486212865582768290),(1470,77380661164111952100982929),(1471,1153060604975915181),(1472,1148541615004549300),(1473,14093884496544566927454),(1474,124255820685381),(1475,3137895),(1476,12617996333166656897043),(1477,9076811512392852299974),(1478,1040455223679312073),(1479,968373436425642131),(1480,60755163984163913778397318),(1481,8523395679379461947524),(1482,869298644079460476),(1483,869298643609600157),(1484,122060220211335),(1485,5192920848324896149781944565596316),(1486,1144046262788087982),(1487,1148541614467727510),(1488,91819959591047),(1489,1108003720128938134),(1490,1720444885033213983),(1491,4888635188481643205678709427503273),(1492,14020097521899197530172),(1493,9445872500153832251552),(1494,77380144655277888233537695),(1495,120960574890132),(1496,9445746393866908729503),(1497,9445818456958974943392),(1498,905311496569036933),(1499,9408965512752537133215),(1500,87971199107205),(1501,7822338331541218074789),(1502,9445602264932722991264),(1503,9445602259984048185489),(1504,140203907670182),(1505,633902378211998707190869541023),(1506,1153060609405624508),(1507,118211795820692),(1508,4686036001856426803260),(1509,959370086871089305),(1510,3088727),(1511,9445881489758954578080),(1512,9445818464106471563440),(1513,38388006927205649147723805),(1514,77380144799400225215422617),(1515,210564262199384),(1516,7084410015749225414812),(1517,7047444454062500708488),(1518,1139543209023971481),(1519,1013416029299310728),(1520,4686036001856561020990),(1521,103366240837765),(1522,16913170549),(1523,124257968619629),(1524,1153060609606951100),(1525,9445818464107209556049),(1526,8855473099851636269140),(1527,103366241058837),(1528,87421443252359),(1529,1144053403506163808),(1530,9408979015306290381007),(1531,1148540514217754783),(1532,959382182505652377),(1533,132504910110884),(1534,103366958029716727928528918),(1535,124807187701924),(1536,1153060609002791125),(1537,130857387614409),(1538,127554691555400),(1539,124806717800596),(1540,8781690634858913120422),(1541,968391031027835033),(1542,1153061706366836926),(1543,1085495069048594558),(1544,1693417238478651465),(1545,14093884491596093440062),(1546,1013430327111630998),(1547,1148541614467629206),(1548,106115422920873),(1549,108202919607636519171989542),(1550,87971199082632),(1551,67102393539577835217404049),(1552,62871559003799854343397511),(1553,9445872504003129614537),(1554,9298023808193663434908),(1555,8560329696077853819015),(1556,981897982156275784),(1557,9445818463007429484711),(1558,8265145769249046364316),(1559,520012606274994458467547663709656362762320),(1560,8560244123286015221929),(1561,9408924972108614082722),(1562,77379554359460933129224351),(1563,954848893111279751),(1564,8560194582591139291289),(1565,1139534415078768788),(1566,1139516821281816738),(1567,1135011022027219100),(1568,1108016365787996358),(1569,959382179284066437),(1570,1112506216687542405),(1571,103366958029716727928602697),(1572,633902378211998707192077582498),(1573,103366241173637),(1574,9445818439364506919072),(1575,138004548583588),(1576,9445872506202152796324),(1577,135802303979689),(1578,7896021713497137275014),(1579,812122821762973238486863740936),(1580,1085495066498506915),(1581,123314603042287727034376258),(1582,1139540462862303411),(1583,1130538760830238870),(1584,106389051204313617334009887),(1585,168),(1586,812121612837113087063264665670),(1587,4990069519723467428909853051265186),(1588,102762974748767778006278212),(1589,1720444884026662943),(1590,106390158035981287140532256),(1591,9408911461862038323398),(1592,21103847432788343848839105142306635796),(1593,1148557007630377119),(1594,1139534415615606964),(1595,1148536116574019785),(1596,119860593524928),(1597,70126184003803232857030790),(1598,9408979023552426025150),(1599,13577871053491706593360),(1600,633902378470248625024578281678),(1601,4543769844176793034921651578470536),(1602,999917328266420359),(1603,42374213577184149730500987348122329238),(1604,1711436585663029340),(1605,968387732626989206),(1606,14020088509750529450013),(1607,9408965508355497582782),(1608,106390158035981836896362576),(1609,12987232960764153921624),(1610,1148557009039663292),(1611,1040453574143418569),(1612,9408979023553701462238),(1613,129755862343813),(1614,1004420927289540638),(1615,869298644079050780),(1616,77380661380308928101482672),(1617,106390158108042179981795401),(1618,1135026966690889852),(1619,287233524764600933983921111057),(1620,8818336396986193051784),(1621,132506990731460),(1622,141304359002224),(1623,141295700902000),(1624,9445881516150925017278),(1625,77078356138407532808282274),(1626,9408924972110828986569),(1627,990910129817288852),(1628,127007888842916),(1629,812120101421584151194838286344),(1630,108312969494662),(1631,631425591586592153365460287678),(1632,77380144848956864553672879),(1633,1085485721992159433),(1634,8117535783463230546077),(1635,1720444884026376251),(1636,8265100717857529208985),(1637,106389641527148872808988751),(1638,77379812613877415105822880),(1639,65894390187793823386845316),(1640,9371662145907978174590),(1641,277331515939624790701357154365),(1642,981902380337037398),(1643,58337681405932862709162129),(1644,76473265944715673285705885),(1645,14093884498193632993367),(1646,77078097884006443927306402),(1647,132502762364997),(1648,117661166739545),(1649,631419546256495266526410383522),(1650,106390158108042179712901137),(1651,9372080983420290474079),(1652,633901773896662832675353378978),(1653,9076798001593164415123),(1654,2576175539736011349473519827648544),(1655,1080973868241920017),(1656,6235715655576512020613),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,77078245480477032680317118),(1660,8855446076609772716231),(1661,12617949347),(1662,7822068058931142991945),(1663,138000857333908),(1664,9445818456959444656288),(1665,126455716831366),(1666,869294244891959444),(1667,77379074744117759553290256),(1668,1080983771162443888),(1669,67797767473017683897881850256382509088),(1670,35063018169885750225788957),(1671,5132058759699407531524040141357188),(1672,1126035162276708530),(1673,13023815695588877959188),(1674,126035128817741066922393660),(1675,1044949476249747589),(1676,959382182505652371),(1677,633902378359595187678180262094),(1678,37782769222625340372484128),(1679,7674750867053080666247),(1680,959372834039341206),(1681,1720444885033402462),(1682,9445881522748665798861),(1683,8560325171035266678918),(1684,1144046262788169902),(1685,8560226109437932544153),(1686,106389051190798420002734111),(1687,9408978994411341062297),(1688,140202431144134),(1689,347128892523393005904102419914097005396006),(1690,1144031963700273247),(1691,231454983127128),(1692,5172586444332014540822760685584543),(1693,35062686128492424729395232),(1694,120960574963845),(1695,720660063086321799),(1696,981886983952621719),(1697,287233524764609941183981158429),(1698,106389641527148872808988745),(1699,990909029500231833),(1700,968361891083649159),(1701,35063018169881901935099935),(1702,13909281932424078098464),(1703,515044718053547161499015979150),(1704,14020088509751603486811),(1705,9445746397715132653728),(1706,549707643026093256057979797638),(1707,887312492832915590),(1708,14093884498193834369118),(1709,905323041642455173),(1710,1139534415078654100),(1711,9445818456959444811977),(1712,609136020865038158979241525385),(1713,103366241099924),(1714,1540282755446382623),(1715,9445881516150320775343),(1716,126457260343401),(1717,77380661294709194334920854),(1718,139100368904339),(1719,13577312605488242360365),(1720,9445881521099398504670),(1721,9335178530960543547549),(1722,1148536116774953113),(1723,240188176162233725023968010262),(1724,29319845722928921511714845),(1725,968373436022988947),(1726,8302025743298712903840),(1727,8781695141208057897161),(1728,77380587633858430155210914),(1729,9445881514501254799550),(1730,9335137998564367016093),(1731,936859236700323973),(1732,1013429776953188485),(1733,9445881507354093740240),(1734,120960574455955),(1735,119860593524888),(1736,8043649699386536173714),(1737,1040449725517054102),(1738,9445872506201683009693),(1739,1139534415481462938),(1740,1148557007965921437),(1741,633902376256369086662053855262),(1742,869282149525799060),(1743,633901772789642006123542454425),(1744,905316444102901908),(1745,4686036001856158359583),(1746,106389051190801168849281056),(1747,1108003719927685270),(1748,12986944728738130272273),(1749,9445818456959310471328),(1750,1153060607593390268),(1751,6235715653377287422097),(1752,117112082899092),(1753,1148544913002610895),(1754,1013427027905642644),(1755,1108007568553951367),(1756,999917328669024391),(1757,999917328669073543),(1758,77380144857966262831538351),(1759,1139543212446990500),(1760,933444573054567718107344601165),(1761,8523265049701634941064),(1762,869299193498804257),(1763,67705712652168438530211936),(1764,1013429776953188487),(1765,58337607564905675761115289),(1766,8560081976655523029127),(1767,77380661164101506740494489),(1768,1139528917520589001),(1769,74357129229057803783684231),(1770,1139528917520195737),(1771,110511657263254),(1772,8781695141207319584934),(1773,71939646596761015184359593),(1774,1711506404651393116),(1775,1135039063399170237),(1776,1108007568822427783),(1777,702645113142878293),(1778,314470019017617729175188652064),(1779,1153061709319905468),(1780,9408852905719624155286),(1781,2576128491667288936085707345477676),(1782,77380144848956864486310063),(1783,89618654298214),(1784,77378373691277921869865113),(1785,106389051208817217095598111),(1786,792726454291046533),(1787,959382182505422995),(1788,106389051217824415410806801),(1789,131957436235919),(1790,12986944728738331992096),(1791,17614238560735380151456110419145769004),(1792,9371954918371362455710),(1793,127555161366691),(1794,262463237744553761983627837444),(1795,64382642428287602228609158),(1796,9076870067985174569126),(1797,116010624778388),(1798,6494015113553259995281),(1799,9298059812248247607377),(1800,111225344864159682557190192),(1801,864778549898436740),(1802,1008926177124515936),(1803,77380587498735597725696160),(1804,1148557006153965730),(1805,106113677393950),(1806,1139532215585317016),(1807,6936791013417500614790),(1808,1139534964834541732),(1809,633902378470293669816944828578),(1810,9445746396615688069273),(1811,869283249036984348),(1812,67103463518288104782012566),(1813,549710364806472495737670254724),(1814,74357498236005668642668679),(1815,8560329705974398263431),(1816,9408852910117603582087),(1817,4706043976286440924873786215661721),(1818,7822338331541218001049),(1819,990909029500002437),(1820,8117526774614708363397),(1821,990909025943101573),(1822,869299194304921649),(1823,8301904120816382148741),(1824,124809201172684),(1825,9445881522749001294014),(1826,5192923331761461956805540697096351),(1827,70125113998060368868745369),(1828,131956831846505),(1829,5192928280498603478425379494158486),(1830,1035947774888738918),(1831,1044959371854258309),(1832,9224227824150619832467),(1833,1080956828496298056),(1834,812120101642945084477869203524),(1835,287236245105972004129664663569),(1836,519972560685230346670207241320874834755615),(1837,287233524764582917936613924881),(1838,1157565304919687264),(1839,1080990367828746312),(1840,12544673229832528240660),(1841,77380587593311189900599458),(1842,8560158547195238596744),(1843,9408708777335999340706),(1844,77380661164108104280064160),(1845,860289795288826018),(1846,8301994210403799998597),(1847,77380661380308374654361709),(1848,1044962121438535813),(1850,77078355922227602392293406),(1851,9408979020801700700329),(1852,13577312605488510795849),(1854,119860593524916),(1855,77380661164111952570761376),(1856,1085495068713132201),(1857,132506319167657),(1858,77077913200375881415336089),(1859,12148039828),(1861,9408978994411810865312),(1866,4705996929728359232140798472691848),(1868,869294245764472994),(1869,9445881516150320652447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2592375 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c00780130669 0x153a739c35706a6 0x1b2443f4e7b8f5e 0x3a3628c8e7c9d13) (w 0x3a32747c6a315f5 0xac41734e8d8a0e 0x2e262348b889d23 0x3a749c7271c2d)) (q (w 0x333274bc3dd0816 0x1bac49385ed0b6a 0x30f42bc86c908da 0xa942c98e931176) (w 0x143c47a8a8d0e4e 0x124463188a71202 0xcd449345b5907e 0x2400983cf0672))) (q (q (w 0x3004222800f1d27 0x1c8c28785a51176 0x18f63af863c9d3b 0x1bcc36586250aad) (w 0x92c61e45578dde 0x2b1a312c3270652 0x18741a685f50502 0x141c23684868503)) (q (w 0x390e70c8e429d3f 0x1612750cc051145 0x161627086e917d6 0x141c37484850ae9) (w 0x192444484858e22 0x222603b8ac08aeb 0x155e28e818b0aad 0x15d2556c5f11559)))) (q (q (q (w 0x229c61e89b504e6 0x15ec16b82db0596 0x15d63638be90922 0x15ec4798cc910b1) (w 0x99446d48f3921a 0x12163248491090a 0x17d44df8bfd1225 0x9142c286790f5e)) (q (w 0x1b544b3861d090a 0x21940c185390af6 0x19244438101153e 0x248445588f515d2) (w 0x1214500891a890b 0x23d449088ab15d2 0x121649086c717d2 0x39f410985691d35))) (q (q (w 0xb5c16d82cb114e 0x34946f382ff026a 0x84c60c88ee826b 0x15c4388865111aa) (w 0x282c28385191a12 0xbfc09a8909119e 0x16160e28292826b 0x100c72289f70d42)) (q (w 0x2fa246ac2d704ee 0x259e14a88db8d42 0x280610082050611 0x8616d89b50041) (w 0x2fa254fc101106d 0x1b247394beb8d3a 0x363a1a0c9d10682 0x6ac74e4bfd8a0e))))) (q (q (q (q (w 0x391625d89509bcf 0xed274dc5551ae1 0x37b41094e9d886a 0x1a74365878d0282) (w 0x30f20a0c5f70c3a 0x360a6f6c2771bda 0xb5c1494d8385fa 0xd02751c1bd0382)) (q (w 0x143c56d89d10282 0x25d607689748683 0x314a695c5f31a55 0x21a47494ea585ae) (w 0x189c28785930aaa 0x2a1474845939256 0x2824236879713fe 0x6ac45d47978a1e))) (q (q (w 0x360e3288d82950b 0x30344e789ff17b1 0x22ec2cd819f0816 0x1bd41ed4bd98abe) (w 0x397e4c58e5e87b7 0xa4a2c9c59307b5 0xb5c53881cd0d42 0x1b546c188ec9d23)) (q (w 0x166a476c50f150a 0x17b46714a858866 0x3a4e1e7833899c7 0x30f25fac55f17e9) (w 0x4d42ba4ea784d2 0x15d625c8e44826b 0x20d22abc2dd0aad 0x1632722c5870306)))) (q (q (q (w 0x4d227bc42509ee 0x8b46a741358cb2 0x25c6a74ea98166 0xb6c1658c3d04e2) (w 0x3aae55e889a812f 0x3ab642a8b23101d 0x3abe41a8187101d 0xcbe1978331092d)) (q (w 0xeda172c2e51681 0x1a2c202433180e6 0x33ec45344058f8a 0xcbc5c482108f8b) (w 0x12e44ec858a8423 0x1edc3f389df137e 0xec1b6432f8fe2 0x311a4ecc4970932))) (q (q (w 0x4d44794b41936e 0x60c44f48f38e4a 0x6fc44488b49d63 0x3ac6758887c9d67) (w 0x1dc3fb827503e9 0x6fc46788b50862 0x44003800d037a 0x3ade07587f49d6b)) (q (w 0xca419382511879 0x9d403881a7016a 0x121624289249d73 0x30f2509c7251425) (w 0x3aee74a81fb03c6 0x3af60f280c70229 0x284c489834d121d 0xeda487c5f70c3a)))))) (q (q (q (q (q (w 0xd3403b8ebf8bf2 0x332447989089d83 0x277c55e8caf090a 0x126434386b90fce) (w 0x15ec36a81690202 0x1e82242cc630972 0x221445389090e4a 0x38343fb48f39992)) (q (w 0x1c00681bd037e 0x39ec5094e0d8022 0x2f7424288f5137e 0x12e432c85f70c3a) (w 0x3142c54e7b98c6 0x12e4110842b0d0e 0x24846648908818b 0x15ec0808e7b018a))) (q (q (w 0x23cc47a4e7b98c6 0x162a761c65917ba 0x24343418687102a 0x23cc73a82210856) (w 0x318c25c857b1992 0x246c67189249d8b 0xa8c3d7863b1476 0x82c34186870b16)) (q (w 0x10ac0628c070402 0x7340768a7d0442 0x3b1445588f51242 0x12e42bd8e7b1d86) (w 0x277c5a040c598c6 0xf1c0414b41937e 0xad43fa8147008e 0x1c9408f831f018e)))) (q (q (q (w 0x58c078807104ea 0x218c40d851d1b3e 0xb946b187c511ea 0x5a40c18185148e) (w 0x2482078c17f0af6 0x9d475d414791e6 0x218a15ac5ed00e2 0x61c52382e502be)) (q (w 0x39c43c682b51036 0x101448185ab0bda 0x23d44538e75121a 0x3c47618147110a) (w 0x51e2bd8033071a 0x1ee41ab89071c71 0xa5c60382830d4e 0x3b41788d63110e))) (q (q (w 0x3c40a38cc9039a 0x318c25c857b0066 0x316062817f071a 0x206c486871b1d71) (w 0x10742bd8cc91d6a 0x3c44ff88f481e3 0x126432c843108be 0x12e40808485157a)) (q (w 0x492078c0c518c6 0x1dc71b80ed1c26 0x51e489888711ea 0x27e460e81090fe9) (w 0x221403b8e370322 0x3c40a38cc911f6 0x1edc2c5858709c2 0x1f9c3f889bf13be))))) (q (q (q (q (w 0x31463184b90af6 0x23ec664891281e3 0xd6c515858a828f 0x17e476083b3083a) (w 0x1a1c0a3834d00ee 0x12e42bd80f10d72 0x2212078c0c518c6 0x291c3fa81830212)) (q (w 0x49c60e80ed01d6 0x15ec0a3807716ce 0xcc06280f102fe 0x3fc2ff40c598c6) (w 0x332473a890c81e3 0x1804301830681ff 0xe6400d834482bf 0x384c4334307873e))) (q (q (w 0x2edc1ab8335070a 0x29f434d8aeb0e0a 0xbc436382971272 0x249444381cd01da) (w 0x124407f88f51156 0x14dc2968c630af6 0xd161c680c50a72 0x1d3c00084691621)) (q (w 0xe641cf801b00b2 0x16601f836106d2 0x3fc1b4ca0711e9 0x14dc631857b028e) (w 0x3161a280c50a72 0x1bd406286d50efd 0xd16328825681ff 0x20221c2c72511a9)))) (q (q (q (w 0x40455e84991502 0x1f9c40585c488d3 0xbb423489bf0f46 0x1c941c28403106e) (w 0x27621c2c2d71076 0xc7c1768c13136e 0x3ab4215819504ea 0x1edc2c58dfd09ce)) (q (w 0x1f9c3f8832f13be 0x215429b88510972 0x2a0c3c4884e865f 0x1a1c24c82a10546) (w 0x20dc19786b90d0a 0x14dc41d84b908d2 0xa8e42a883f05ae 0x10ac423807509d5))) (q (q (w 0x26fc3d7858b1d5a 0x20d41c288550546 0x216429b883f05c6 0x318c25c88411076) (w 0x1f4a151c0ff018a 0x155c75788b3187a 0x20ec0bf87250bf6 0xccc2708aec865f)) (q (w 0x1074118884f0de2 0x2d405681db03ca 0x1f8c02e808f03ea 0x161407a80e10d42) (w 0xbec4fb8a7d038a 0x60c13a8837063e 0xb8c42a88351d5e 0x14dc41f82d7070a))))))) (q (q (q (q (q (q (w 0x12e4420883b10b2 0x5fc07f80c518c6 0xd341d840c58546 0x17e44ca40ff8bf2) (w 0x1a3c24985c88547 0xec634186b8870b 0x2422234c5f915a5 0x3142f08cad026a)) (q (w 0x1d3420e890e826b 0x179463182f50202 0x30ac5604485818a 0x223430e8c3d00ee) (w 0x318c3d0848515b2 0x1c9406285e50bbe 0x12042208bfc890b 0x18741a68a131bda))) (q (q (w 0x1c9424288470dc6 0x177c60285e10daa 0x243463180c50bca 0x17844844135826a) (w 0x1ee474f800e8903 0xd3407584350882 0x244c140890f0e5e 0x318c24081351082)) (q (w 0x2b3209ac0c50bca 0x16dc60081410a32 0x18745f48a5b11d6 0x1c942ef8b4d0b56) (w 0x177c13b8e031206 0x4d44848c63018a 0xd3433b83b28283 0xa0673880770e5e)))) (q (q (q (w 0x318c2ef857b028e 0x301448180c50bce 0x177c63181410bce 0x4d609a883f018a) (w 0x244a0a0c5e712b9 0x22ac2ef85e70502 0x4d609a88f48903 0xa0665c81bd0501)) (q (w 0x2b7c42082d717fd 0x2262242cbdd039a 0x2f740e68847069a 0x124e06285e518c6) (w 0x155e4278cc91235 0x17fe09a848518c5 0x73416b8bff08d1 0x178472f89210cef))) (q (q (w 0x120449046e38b82 0x246c33b8e5e8903 0x233c54146778dc6 0x22d454146e39242) (w 0x32e437185e71226 0x318c33bc677039a 0x4d62ff8135018a 0x17fe42785e110a9)) (q (w 0x9dc39286251111 0x17940a388468dc7 0x51e0628c630af6 0x28e474f843518f1) (w 0x196456d8ec10dc6 0x113c40846e3869a 0xcbc3928a131b2a 0x16dc35186e31082))))) (q (q (q (q (w 0x177c4818147069a 0x318c0bf861d018a 0x51c2498556828f 0x51e09a8c630af6) (w 0x9dc3928b4d0651 0x12140bf85df11ea 0x51c63180c5026a 0x3c7478a38828f)) (q (w 0x3a7c1d984070716 0xcbe1a680771d82 0x1244242ce5f0bfe 0x51c06285df18c6) (w 0x5060a0899e8927 0x233c41782b51135 0x208c15a888c8aaf 0x61c2ab85e7116a))) (q (q (w 0x179c43c42b58306 0x3af40fd455790d6 0x9d454d811f1d2a 0x35cc313808900e2) (w 0xb74246816702c6 0xad42ab851d01ce 0x20fc3c682810902 0x124c33b85ab1ce2)) (q (w 0x3142ef8c630922 0x2260a3813502fe 0x244a062c5df0909 0xce209ac91b0bca) (w 0x17944ae41478012 0x179447d4167931e 0x179442342b59206 0x178448d4481909e)))) (q (q (q (w 0x117c49344859242 0x14b41cc8c47067a 0x6ac2d2859f083a 0x31e2246c3610a1e) (w 0x189c249cbd90f2e 0x143c4958a09115a 0xedc02283ac8a3b 0x147628e88408cef)) (q (w 0x229a371ca6110b1 0x3d43f1474d9d46 0x10d422080088e9f 0xd0632c83408eff) (w 0x14742c9c8ed0b25 0x1e262fc832e8a3b 0x143c50487190925 0x124e49586290c4e))) (q (q (w 0x1e5e5bb82a70b9d 0x3aaa3d1c9970681 0x1f4e4678921054a 0x22323cbc7c30f2d) (w 0xa9648988b5054a 0xd843e9862f0f2d 0x12443c482a50976 0xbd40448c630f46)) (q (w 0x12323cbc9df137e 0x123649089590e4e 0x152c34486930549 0x12343178c130df6) (w 0x26fc3e189df163e 0xa9635c87e70fe2 0x21321a0c7230681 0x17941a08951065e)))))) (q (q (q (q (q (w 0x2462062c5df018a 0x318c42689011992 0x1b8c5f9432f8112 0x224019899b0a3a) (w 0xa8412385cc891b 0x1ae43428687053e 0xcbc24687970fce 0x318c2488089018a)) (q (w 0x24ec490424786c2 0x1a4a28ec8cf1212 0x1a0c34286fb170e 0x18bc3c48247054a) (w 0xcbc24683410a3a 0x318c2488089018a 0x22d449d8912818b 0x12ec062424791f6))) (q (q (w 0x318c3c4832f048e 0x1c9c74840c58922 0x31441f82479082 0x316631832f0a1e) (w 0x7344ff86a71265 0x143c631884f1206 0x31604480c512fa 0x1f92152c2751695)) (q (w 0xd5c2de434180c2 0x20fc24985b4891b 0x1232249c0c50112 0x1c6c2c9448d83ae) (w 0x31404485b50926 0x7941c04089865e 0x11bc23683391ce6 0x16ac61d8d5d0d32)))) (q (q (q (w 0x3b474385ed1ce2 0xe0428782468703 0x3141978c630112 0x31639c87608113) (w 0x1292123ca470251 0x17cc2ec432f8ab6 0x10ac0af438186ee 0x1b4402415f9322)) (q (w 0x164e23584a48927 0x121a2dac6431881 0x345c19a45cd9ce6 0xc8415e82728c87) (w 0x175458385d28d0f 0x30d416382728d27 0x2ef2371cc4d175a 0x1a5c57247398496))) (q (q (w 0x1e2638c8c808ec3 0x31c1588153027d 0x1e8e377879782da 0xf041e38c0108ad) (w 0x1f4e236850316aa 0xf1c402c87f08ad 0x208e36485030782 0xcc433c0891091)) (q (w 0x6f40eb83ca90ff 0xe8c1d380a90b5a 0x21fc48b82bb094e 0x5b409d859b0326) (w 0x6640c6813d05ce 0x1bbc375822f0b3e 0xf1c40286c90a06 0x166c2cf81970782))))) (q (q (q (q (w 0x245a09dc6c90a06 0x64c43f813b1b2e 0x4ee281859f0332 0x1bbc15881510249) (w 0x365c3d184a70752 0x167c2cd813b0d92 0x167c2bd8a910a06 0xcc42541518a06)) (q (w 0x6bc538883e82db 0x6362cd844d0b3e 0x6340cbc1530ddd 0x1b240a8816d1b2e) (w 0x140c019813b0b3e 0x129c005838882a3 0x1bbc1588797027e 0x167c0cb8d96827f))) (q (q (w 0x211a0c6c5030d92 0x140c74441978982 0xaee0198916835f 0x4fc35a87a30151) (w 0x68c15d8d97027f 0x5440d78457035a 0x166c36483c1078e 0x54609d85030b3e)) (q (w 0x167c36483c7027d 0x6346cb813b0a06 0x245404489168277 0x166c41181ad027f) (w 0x54409d85030b3e 0x15ec54788488277 0x4ec22687d30b3e 0x4ee0a885030b36)))) (q (q (q (w 0x1aa20a8c6b3047d 0x23fa0c6c1c10386 0x1eb20d1c8fd0066 0x12920d7c0890066) (w 0x1564542423f86e2 0x25e16e809685cf 0x354a11fc559047d 0x333c23b444d8ab2)) (q (w 0x246848e4d066a 0x3ea2d6c00f0026 0x1a8c2ee46ef8026 0xb123cbc6b5094a) (w 0x3c1c442c58d66 0x37d404647a3880e 0x3ae43128bdb088e 0x2b0c09482db187a))) (q (q (w 0x1c419483271c1a 0x6ac39380a304ea 0xe2460a80128c4b 0x2ab43aa80fb0232) (w 0x1ce43b68de70966 0x98419382531586 0x1f4e0d58c630e4e 0x389428785030ddd)) (q (w 0x6ac3b687d308ae 0x318c1308ac30c4a 0x1a7470446ef8e4e 0x98419382530e72) (w 0x358437581ab0e4e 0x41c60e847313ea 0x389455183e101f6 0x2b0c3b686ef0a26)))))))) (q (q (q (q (q (q (q (w 0x6ac631872704c2 0x1f4e08387f48ddf 0x1db437781230ef2 0x22fa377c1ab18c6) (w 0x98439c86ef1bea 0x1bbe63181ab0e4e 0x3142402c5530275 0x30f41f083dd037a)) (q (w 0x1c9c28988cd1c4a 0x20143778e7d0356 0x318c0d5876d0e4e 0x130435687ea8ddf) (w 0x23ec28e881b11fa 0x22ec28786250eda 0x2ecc631832904b2 0x1bbc0d586ed0c22))) (q (q (w 0xc8c52582b70e4e 0x1c9c6318c3d0652 0x1ce40fa451d8356 0x1ac45f802f04c2) (w 0x41c45383c50a3a 0x168c20384a7021a 0x318c3b686ef0ab2 0x7d228ec7270356)) (q (w 0x2acc631462584c2 0x4c1e78335199e 0x20145d58009001e 0x1c9c0d5851d089a) (w 0xcbe359832e8a3b 0x1f8a376c55d0225 0x1ab447e46ef8a3a 0x208e2fc8c628e73)))) (q (q (q (w 0x3c2ac8b99076a 0x201466786ef1b92 0x664089487f8e4e 0x341e7844d095a) (w 0x1c9c402851d10fe 0x10fc0208b3290ff 0x1a5462f489986f2 0x226431386eb1137)) (q (w 0x1f8c393851306f2 0x44a43fc51d10fe 0x1a0c36f48998006 0x13542bb46dd8dba) (w 0x1bfa26ac4a70956 0x39522bbc53b0c6a 0xdf463745e38bc6 0x27452348ad8c9a))) (q (q (w 0x88449048b391fe 0xa3a466c9131232 0x23ea147c6b30ab6 0x27da46ac81b00e6) (w 0x1445e042db85b6 0x143424348eb90ee 0x1a9c6d848ed9ce6 0x75c6038b5091e7)) (q (w 0xb4c1638546920f 0x1292142cc63050a 0x12922a3c69b0d4e 0x52487c3370672) (w 0x13c427c87ad198a 0x27448b492789c2 0x1d7c3e6861a9257 0x101629b84048c37))))) (q (q (q (q (w 0x1b6c3e6c6bf1609 0x1f324cbc4f9191a 0x12dc20247cd8d82 0xd060358340880b) (w 0x17624cdce9903e9 0x1ad41bb81bf0386 0x159473e49b7917a 0x232c32149d98ad6)) (q (w 0xddc35a88c3075a 0x23fc04481a28c87 0x70c0df8c088347 0x1aac4ba88a6940f) (w 0x18aa4bac209037a 0x12dc5a94a098692 0x2d5a515c3610856 0x11ac0c64a398c3a))) (q (q (w 0x3400387b8831b 0xf5c1e94a618022 0x636363818c87a7 0x281a162c55b0589) (w 0xa9c3fe4a7d86ee 0x6f40e08932854f 0x636359818c9503 0x2a1635684bf168d)) (q (w 0x2a462ef85e516b9 0x229254dc471079d 0x18742de48a58d8e 0x2be2551c1c3037a) (w 0x5ec35984130832 0x35542098174955b 0x17d45694ab3894e 0x3a82566c1c3037a)))) (q (q (q (w 0x2b4e04e85df0bca 0x1a7c3238389095d 0x2b66359870f0e22 0xe2256dc5f718b1) (w 0x13443854adf880e 0x2732575c655079e 0x33c0944aed85ea 0x13842608bc895f3)) (q (w 0xc8c2cf87a9057e 0x1f040d587291a02 0x26bc4e688c10a5a 0x42c1848a911382) (w 0xbd437a8209041e 0x22e456987dd157e 0x29840e081bd1266 0x4400680071076))) (q (q (w 0x228c2fc8c04960f 0x202454e8843116a 0x6f441d89331172 0x6ac6eb48a38382) (w 0x1f12588c83b14c2 0x2cce2788bc9057e 0x2c1c58888c1097e 0x6f449988b91146)) (q (w 0x229c41d8a910382 0x2cce2608b329623 0xeac22f88c71ac1 0x33c0728015169e) (w 0x23040d581270246 0x1fa451089c31666 0x2c443d484c11086 0x170410488a3160e)))))) (q (q (q (q (q (w 0x2b4c3ee8a910d5a 0x7040de89331172 0x1c41d8a61114e 0x14a21d5c011001a) (w 0xf7c56f8d311376 0x1c842ad85a30b3e 0x2984499800d0356 0x228e0e081bd1076)) (q (w 0x11fc583c2bf1589 0x33c51087c51623 0x13c44218e870fd2 0xe3426088a31182) (w 0x20ec49988b90d5a 0x234c0e081bd114e 0x2cce562847e9147 0xa5c3e280cf1621))) (q (q (w 0x1ab445381bd0382 0x1ae43f48a210f8b 0x234c35684bf09e2 0x229c49988b91522) (w 0x2c4641d81c1037a 0x11342cf83df15d5 0x1c842ad85a31a02 0x22d458888c10356)) (q (w 0xeac3df86b31146 0x2a442e0820911a6 0x24cc45c8ad30fba 0x6f4453883b14c2) (w 0x3400880070382 0x22021d5ca610e9a 0x14b429e8c7d05fe 0x2a4629e85829147)))) (q (q (q (w 0x168a569cbd71a45 0x2daa575c7210ab6 0x16e431581c3037a 0xdf454d8d0e9623) (w 0x3400380110bba 0x2c4254dc1c3037e 0x2c460e181bd0406 0x6ba5a3c5ed0f4d)) (q (w 0x2d2e00680070022 0x2d3642f89bb0fe9 0x1fc43db858309f2 0x20ec5a588d3065a) (w 0x3400381c10022 0x1fd25a5c8ab0856 0x1edc2c184e1103e 0x10ac4ba86b90fe2))) (q (q (w 0x1f743d685e71156 0x3400880071696 0x3400880070fc6 0xd6c56b85bc92eb) (w 0x2a6c5038ad78c4e 0x18bc31688c50d6a 0xb744fe88d7185e 0x13c427988d310be)) (q (w 0x1edc3c9858309c2 0x1fc43f789df163e 0x6f44ba88430fce 0x1f74455842b0386) (w 0x3400880071696 0x31412f49758bce 0x2d2e6898582818b 0x441d58b471189))))) (q (q (q (q (w 0x1964588800d000e 0x2d5e1d587e096a7 0x2d7600680070022 0x1ad454d8b9d0949) (w 0x388429682090cb2 0x11ac5a981c3037a 0x25d446b85370fba 0x2d5c0068011000e)) (q (w 0x2dae00680070022 0x6360c680891179 0x2daa5c3c2ef198d 0x2a6a0c6cb53031a) (w 0x1ad454dc5dd15ae 0x1f2c316862f118a 0x1fc43f78b1f0f26 0x235c29d85e71086))) (q (q (w 0xb7401987dd13fa 0x13cc278885f11a6 0x4427084c709de 0x6fc0de800d000e) (w 0x22ac21588af0386 0x217e0c688b912ea 0x70c0df81bd1535 0x22bc3e5862d16ae)) (q (w 0x4400387dd0856 0xdba54dc8d3001a 0x119400c80010756 0xe6423d847d0072) (w 0x2744578a9b067e 0x2884356842b10be 0x1e4c3f88b1f0fd2 0x22e42f388430fde)))) (q (q (q (w 0x228c46b4001831a 0x31cc44040198a76 0xe6298853311ae 0x234c01c80190001) (w 0x22e42f3809d0fba 0x340088007031a 0x2d5a000c8ab12ea 0x2743ee80010d6a)) (q (w 0x179c0068011000e 0x2c12000c18d1172 0x14ec58982ef05e6 0x1f8446b89cd0a62) (w 0x1c00886b50d66 0x175200cc8af001a 0x1bec462862d168e 0x185430981b5139a))) (q (q (w 0x1c0088b130d7a 0x22bc0e181bf001a 0x277c3f489c31192 0xdbe2f388430fce) (w 0x440c18b4d1075 0x1d4c00680070382 0xcfc30989b29103 0x22bc1b785509147)) (q (w 0x270c451809d1192 0x179c42187e91442 0x2e14330436f8d5a 0x70c0de840107ee) (w 0x1fc458f89750856 0x179c42187ef0f26 0x31a21fbc18d1172 0xfdc1b78d51170a))))))) (q (q (q (q (q (q (w 0x277c00080191102 0x1fa43f38a211386 0x27435688430fba 0x3400380110bce) (w 0x22ac21581c3037a 0x217c0c688b912ea 0x22e42f3809c8003 0x35442a84019831a)) (q (w 0x2f9c46488af1626 0x70c0de84f11102 0x270c35680191156 0xe8419f833d0fd2) (w 0x1fc458f839f07f6 0x40c688b91086 0x70e4ba842b0bce 0x1f2c3168a0716ad))) (q (q (w 0xfec0e188d30072 0xe841cf833f06b6 0x1fc43f78b1f0f26 0x10ac45785e71086) (w 0x63445c89751156 0x1c00c87dd0002 0x6261800d0022 0x283c3d986831a6d)) (q (w 0xf42e440198b0e 0x1d3445540398b96 0x23140b287a6807b 0x80c41d8a610756) (w 0x1c00088b5041e 0x123a000c00d0022 0x6645d8418d8a22 0x16942ad8d288387)))) (q (q (q (w 0x177c588436f8b3e 0xdbc390865687ef 0x6ac1048a7d1afa 0xdbe1d588c51076) (w 0x195a200cab70f89 0x14a41de843f15d6 0x22d453e8b8d06de 0x23141fb84010982)) (q (w 0x196441d83ab0356 0xba400088c10412 0x22e427f8203041e 0x1c008800d002a) (w 0x1f8a000c03d11a6 0x80e0de81c11266 0x3400880070002 0x4400382028003))) (q (q (w 0xfdc04e87ad001a 0x340088007007a 0x467d403d8cb2 0x44003803d0fba) (w 0x1ab45994001801a 0x29840728d04807b 0x4101c1bd1076 0x3400880070fea)) (q (w 0x143428083ce8003 0x1e2c4c086d88413 0x42c552420f8c22 0x273435a87e086df) (w 0x10062b784ae87ef 0x12941d7852d0a9d 0x1e2e2ef8ae48a9f 0x1b5a3e2cc611a15))))) (q (q (q (q (w 0x1ab43d6485f8c26 0x13ee27d88a29103 0xab410c835f14cd 0x2e0c330823d0d12) (w 0x179c31783331432 0x2afa11ec9df0f86 0x8f2156c49105ea 0x138c3f387ef0f26)) (q (w 0x121c3d6884309de 0xcd419587a509c2 0x10ac2f080010672 0x1ebc14f8332847b) (w 0x10ac261823d0b06 0x25143d3423d8bc2 0x64470a823d1852 0x1f8417a888b06de))) (q (q (w 0xce419b84ab0d6a 0xefc1e583c518f2 0x129c29682ad0002 0x8f60008337055a) (w 0x17642e9824f0cad 0x8f611e87e2855b 0xcd419d865915c9 0x1f8435a890e8657)) (q (w 0x277c4d689cd0a5a 0x8f400086db0ff2 0x1eb21afc6ab0d7a 0xd7c27084ff090e) (w 0xb5c16a87bd002a 0x31e419c8335057e 0x41df83cb078a 0x363c2e38c2886bf)))) (q (q (q (w 0x202454e884318c6 0x19643c545c7935a 0x151c4dd87e28f17 0x28fc3c585c70a5a) (w 0x138424387ad09fe 0xce419b83350676 0xefc1e583c518f2 0x171e3de823d0002)) (q (w 0xcdc2528c5318c5 0x1e961af80010672 0x18442de81cd18c5 0x26b440389c30dae) (w 0xcec2e387a50a5a 0x1af411e8001066a 0x1eb22e3c7bd0d56 0x1e9625f8d8f1816))) (q (q (w 0x1f9c25289df07ed 0x1e945f086b90a5a 0xce419b85c71c2a 0x1e2c3de86ab047a) (w 0xf2c19a83c5077e 0x31e21fbc33b0002 0xefc1e583c50dde 0x1e9a2e3c3f70002)) (q (w 0xcd460987e110c2 0x243a11ec001047a 0x8f429687a71d4a 0xefc1e283f718f2) (w 0x28ca11ec0010796 0x17846c786b90d5a 0xd7c35a8a490fc2 0xefc2e38e150f4a)))))) (q (q (q (q (q (w 0x41e58335078a 0xd7e11e8809153a 0x177c2f082ad0fc1 0xf1419b833b0cb2) (w 0x302c3f143f78002 0xfdc35c86ad0f5a 0x38543d286f506be 0xcd41e283bf0b8e)) (q (w 0x202454e80010796 0x1ae211ec7f5047a 0x1fd43d28c0b1102 0xfde278858286bf) (w 0x5fc4938e8b0f79 0x31e421582210b06 0x156c70a87a50a5a 0xf141df823d0f7e))) (q (q (w 0x171e00083cb066a 0x200c2a781830029 0x1e9c2e38c2900ee 0x1e9460587ad0d5a) (w 0xce419b83350fea 0x38542b7888b0d66 0x31e411e87bf0ab6 0x41df83cb078a)) (q (w 0x1e9c61c8c288a9f 0x2a741af85df0bce 0xcdc19a854f0f66 0x8f43df855b1c2a) (w 0x41e583bf078a 0x419c8337094a 0x1f8c11e87bf0d66 0xd7e17f82a4847b)))) (q (q (q (w 0x8f466a81af0655 0x41df83c50796 0xefc1e28c290bf2 0x6be3d380010796) (w 0xcae215852f0b05 0xce419a8bf90fe9 0x6bc2f3809d0f5a 0xf1411e8cd50fc6)) (q (w 0x8f600083cb077e 0x36da2a7c5591b6d 0x6ac50a45c78aa6 0x1e2e345849a8ddf) (w 0xabc10082fd05d1 0x4ee38c813a8f4b 0xcea3d3c0eb0915 0x12a46db810709b6))) (q (q (w 0x1f7226dc6a30d2e 0x1f72440c0db01d2 0x1f72457c06700b6 0x2ac2462c06100d6) (w 0x73448648c980ba 0x16d61be85b491af 0x68405b840d0159 0x249e29c8a2a8343)) (q (w 0x168c280850d0f45 0x103c73949758b3e 0x11ac5c984ab099a 0x105425349818d6a) (w 0xdf45c544158822 0x14346d54a078d6a 0x28ae2378d18942b 0x28fe16186150db9))))) (q (q (q (q (w 0x29f635584f9194d 0x161a54dc02f117d 0x318a552c4f90306 0x61c53e48d791ae) (w 0x28e45dd8caa94fb 0x2b5e2a980a89563 0x11da588c27703ed 0xd3c3d3447786ee)) (q (w 0x2cce2848488869f 0x2b9a0c6c0e70319 0xd4464d83b7087e 0x27a64f48c3095cf) (w 0xcda5a3c2d71bbd 0x38aa5a6c02f0186 0x184631455d8aba 0x252a5b5c12716a7))) (q (q (w 0x1de40948489004e 0x6360cf8511031a 0x1a024a5c71d1941 0x12aa5c2c61f0bee) (w 0xf1c2934b8b820e 0x14dc6764b9d877a 0x2ede46a883e9757 0x225ddc40908b1)) (q (w 0x1d9a5decccf06e2 0x1e341c087f50ff6 0x16ac1148e2f0d6a 0xe062ef88d91c92) (w 0x133420483df1cf9 0x2f0605f8bc68ff7 0x39f21a9c3531b69 0x10ec73e4bd78a02)))) (q (q (q (w 0x4343e94447888e 0x2f660c888f48fa7 0x39cc73e8519090d 0x94c1094bdd8aca) (w 0x5be0b785a297cf 0x1d5c67a86c31705 0x39f25f9c7730eea 0x20145d98c751b56)) (q (w 0x10e42228e7c97fb 0x1684594859e9803 0x154c60045a19766 0x346a594c59f0b4a) (w 0x2f9a602c37106ee 0xabc340867f045e 0x1fd40278a24845f 0x2a347368127183a))) (q (q (w 0x12ec41f88fb00ee 0x28545eb4a258af6 0x39f25d9cb291766 0x13c447e4bd785ce) (w 0x2c344424be78b06 0x23f452380eb0306 0x13c43578a229813 0x1b7c3e686da9447)) (q (w 0x1b7e15f8b97046a 0x2f3e0ce8bcf1be1 0x1da617782f30ed1 0x2dce296853716e5) (w 0xe2614c18310c5 0x11045b04bf397e6 0x9a461e8e6296c3 0x30e62618a7c986b))))))))) (q (q (q (q (q (q (q (q (w 0x47a61dc0e7178d 0x23b473e4c479166 0x12a426b86a891db 0x1aa2061c0bf0186) (w 0x122c26889810192 0x1ad423580c30912 0x1ad42da40c38b56 0x135e30f8caa8193)) (q (w 0x30c0648e7d1ce6 0x24247178e710fea 0xad42f385ab11b2 0x30e2ef88a711f6) (w 0x325c1bb87fb0759 0x19418e84a68b6b 0xeb41d987fb00de 0x2606397883e863b))) (q (q (w 0x73c64d867103f9 0xea473e89810796 0xde466188a70882 0xd345e388dd063a) (w 0xc74760883e863b 0x23742da8e4911b2 0x30e2ef80c3069a 0x3dc1c187d30955)) (q (w 0x276a07bc6b50fea 0x220c485431d93b2 0x34c46f083888753 0x260654681228b6b) (w 0x314647d85e71211 0x140c98b0d0245 0x314e04e88fd01ba 0x221262fc07111b1)))) (q (q (q (w 0x61441f8c698fb2 0x136c0e7846898fb 0x1f4c46c87530e72 0x68c270883f094e) (w 0x1f4c235834e88d3 0x12fc253883f11fa 0xe0440d8c7d08d2 0x10cc21a84371202)) (q (w 0x101c0d187fb083a 0x23f418887d288d3 0x1304253883f1202 0x23d2188c1a30986) (w 0x206a653c1a30a3a 0x1d4c0bf8185141a 0x3102506c0e3083a 0x31062ef82b50d6a))) (q (q (w 0x1d4c0c18a0d10c5 0x23ec18884e1083a 0x329c48084691882 0x42c44287d30816) (w 0x68c3fd8407094e 0xd5c23587a68623 0x1f4c188873908d3 0x101c0d187fb094e)) (q (w 0x29c0934311907e 0x221440d810b02ea 0x1d4c0bf8183030e 0x68c3fd84e1083a) (w 0x142c431873909a6 0x23f425f83df1cfa 0xc4463a89011d1a 0x12a40e787d2814f))))) (q (q (q (q (w 0x7ac30e8c2a8f4f 0x7f452987a70d6a 0x236413b80771112 0x68c1c087250bbe) (w 0x39f426787fb11ea 0x1e9e053831107be 0xad430e8ab111b1 0x29c3d38453141b)) (q (w 0xc4463a8e8d07be 0xec05d40a7907e 0x11ec24b89b1003a 0x1ebc51089bf08fe) (w 0x118429b85830f62 0x33414582128177 0xd643fa84c901b2 0x23c46c8cf1114e))) (q (q (w 0x5d4128845508a6 0x42c3fd84d302ee 0x1aac0a480bb11fe 0x107458488850312) (w 0x240425f84e11216 0xf7c29083c7099e 0x29c292883f11fa 0x2acc2278e4884a3)) (q (w 0x6241288c85145e 0x2c2447f88850216 0x1fec270841d0176 0x240425f890b0d56) (w 0x133c41f814909a6 0x29c29283df0a42 0x19a4385425191fa 0x392446c8c9b0cde)))) (q (q (q (w 0x12a469887d306ee 0x1c7c47a43118d66 0x114c15a86699ae2 0x133c41f87fb0622) (w 0xf7c29083c709a2 0xc46128890d014e 0x19be43b88eb070d 0x23623d3c453056a)) (q (w 0x229c47a871f1b9e 0x6bc5cb8e5091d7 0x73c0f18165136a 0x9d40fe81fb0392) (w 0x23d420b8075071a 0x242422c88d91c92 0x243418887a711d6 0x1344269883f04a2))) (q (q (w 0x229c2908525078e 0x5962ef80a707be 0xc9c15784c905d5 0x236413b83291c6a) (w 0x141441f81af91ea 0x179c4848c01039f 0x165405383df11f6 0x2d9a128c1650b2e)) (q (w 0x2b9c60e831181f6 0x2364282883f00ee 0x944219844b1cfa 0x165c2ef80a707be) (w 0x2e3473e416582ca 0x10cc62842518866 0xf7c2808e7d1802 0xbdc0bc4ab182ca)))))) (q (q (q (q (q (w 0x23d4442812f0316 0x24340f28b090fea 0x103443b845d1bb6 0x39f4293840b080e) (w 0xf7c3fd84e1083a 0x240425c80a71216 0x3a0406188ff1562 0x39c42d585e71212)) (q (w 0xad40b288fb11b2 0xa9444242f78bbe 0xafc17682f511ea 0x270c4ef86db0dfa) (w 0x14dc2c187b10f5e 0x1e9c22a890d0d7a 0x107446c82f7078e 0x242c35583df09c2))) (q (q (w 0x2ac448084b9014e 0xa960b280c311fe 0x177c1a685ab15c9 0x1e9e140883e85ef) (w 0x122c64180dd1c0d 0x11b41e388a700ee 0xa942ef87a69567 0x320a3d3c8d902ca)) (q (w 0x1dc559888900a2 0x23641a683c7107e 0x1e9c724844f11ea 0xa940b28ab107be) (w 0x10d417b8e488f4f 0x59415287a71cfa 0x2c320b2c0a707be 0x1c540bd869f13d6)))) (q (q (q (w 0x14dc48686b105fe 0x23d43db80e70b06 0x5fc44287f1107e 0x12e43a988190d72) (w 0x103421989010a4e 0x138420e8e7d0816 0x29c48586ab07be 0x1fec64b88ff02ca)) (q (w 0x5dc6048ac6854b 0x14dc48682f785fe 0x20fc47a87b70b06 0x1ae40bf88850fe2) (w 0x240425c87531032 0xa94236850109a6 0x107423c8c9711fe 0x59435587fb09c2))) (q (q (w 0xab2152c0a71216 0x133c25242ad8b56 0x1ad412883770a42 0xa9447e809d11fe) (w 0x59405383df0ff6 0x19c54d8dc2854b 0x2a43e988f518c6 0x23f404e88ff0d6a)) (q (w 0x1fec73e84570a02 0x20fc152816507be 0x39c41e244578b2e 0x27444288fd18a6) (w 0x1ad448688ff174a 0x11742e98c6f03ca 0x1f9c4ef85ab0bda 0x1ae4203840b114e))))) (q (q (q (q (w 0x594355845718c6 0x115e41f80a71216 0x20613680811a71 0x1fc0ac8b0d02e9) (w 0x1de45b241598336 0x1ccc385869d0bba 0x2040ac80ad04e2 0x221448686b11406)) (q (w 0x107445388191946 0x102c48088fb09c2 0x116c0cd8c5f081a 0x1fc43db8b9d01ce) (w 0x114c1e385210d72 0xf7c152845719f2 0x24240b287fb107e 0x206053890b0d56))) (q (q (w 0x20447f86b50b25 0x114c67c83c70a42 0x29c1ef87fb08ae 0x281c73e4081854a) (w 0x240447e846b0a02 0x12ec26184c111fe 0xf7c15288fb0102 0x300428081ce8103)) (q (w 0xf7c2ca85970896 0x24320acc081014e 0x42c4428b090cd2 0x9b638f8d70839f) (w 0x73e05481cf107d 0x20448084d10d6a 0x107427087fb1216 0x56405383df0a42)))) (q (q (q (w 0x138426881ce84e3 0x101c2c941cf8d6a 0x1fec20e81cf1cfa 0x564480808107be) (w 0x9c435a80a71216 0x9c62688668839f 0x9c429383c911e9 0x160c29b890d0d62)) (q (w 0x1ae444287f10f6e 0x229c0e788ff1032 0xf7c3fd84e1083a 0x240404081650d56) (w 0x206053890b02b2 0x23fc47d8c9711f9 0x20425c84c3097e 0x2063fd81591202))) (q (q (w 0x15ec1ef8c3b0a4d 0x1f4c1d384a682b3 0x2f1c26d80eb15ca 0x29c1ef87fb069a) (w 0x37407583ca839f 0x229c1bc83a30916 0x566053815908d6 0x564253834f0fa5)) (q (w 0x23fc47d88fd08d6 0x12e426184bf107e 0x31143e941598ff6 0x20fc47f8593094e) (w 0x101c21988fb0976 0xf7c3fd85011cfa 0x9c60ac89010b2e 0x184463183511451))))))) (q (q (q (q (q (q (w 0x1f4c48686970fae 0x1aac60a8d31094a 0x318a152c9091206 0x24343eb86111936) (w 0x1aac25187d31a36 0x2a21a7c9091206 0xe8c1d3834f0ec2 0x39f426884cf054a)) (q (w 0x23ec41f8d010866 0x23f404e84c111fe 0x24042ca859704e2 0x1fec270841d02b2) (w 0x594053890b07be 0x2bd458941598102 0x1a5c35c87e91386 0x1aac18e80a9121a))) (q (q (w 0xf260c2875284e3 0x113c225881b1202 0x2ed222bc6ab083a 0x73c3a9852502fe) (w 0x1f4c355841d1202 0x9c4085888508ae 0x2ef41d183a7099e 0x5643fd83df114e)) (q (w 0x29c48584e102ca 0x73c2ca834e839f 0x9c4085888508ae 0xe8c1d384d1099e) (w 0x10744538407177a 0x242c1ef87fb09c2 0x5640408165014e 0x39f426782a4839f)))) (q (q (q (w 0x115c1ef841d0866 0x73c253810b110a 0x59404081590ff6 0x9c627080a71216) (w 0x206c69884371cf9 0x1d4c5848185121a 0x42c44282711202 0x138420e81cf094e)) (q (w 0x242c35583df0ff6 0x20fc0ac8165014e 0x13c0478174839f 0x221408584a715be) (w 0x5fc04087fb04e3 0xd3e26981cf107e 0x14fc486871f179d 0x39f441f88a7069e))) (q (q (w 0xd3e13d83df087a 0x1fec431818304e1 0x9c60bf81cf0102 0x134c138834f11e9) (w 0x160c1ef843d1cfa 0x1d4c35c87f10f6e 0x29c48586ab02ca 0x20fc0ac84e1083a)) (q (w 0x6142038c6884e3 0x20fc138881b08aa 0x138420e857b0ea6 0x242c35583df0ff6) (w 0x73c0ac8165014e 0xd3e3aa812084e3 0x2ecc0e783df035d 0x16542cb87fb0b42))))) (q (q (q (q (w 0x20fc05382711202 0x2b7c1a7883e835f 0xbb419288f484e3 0x24345e489cd057e) (w 0x199412c82711a62 0x228c6468a3f14be 0x140428288fd10c6 0x138420e88f7098a)) (q (w 0x28840b286ab0ff6 0x1f9c4ef87e91386 0x242419687ef0f26 0x73c47d8159035e) (w 0x29c48580811206 0x26f2138c5970b2a 0xf0c47a4325939e 0x273415f866505da))) (q (q (w 0xc944868bc9127a 0x9c473e87a30816 0x138420e85950b2e 0x277c0b283df0ff6) (w 0xcb43f787930fce 0x23ec0ac81af1212 0x242c0408903039e 0x8743b44271814e)) (q (w 0x24345e487d7139a 0x14840a4846b137a 0x114c67c83c7173a 0x138420e890504e2) (w 0x277c0b286ab07be 0x6bc484832d0fce 0x240c0e788fb02b2 0x6be053890b0102)))) (q (q (q (w 0x2c3466b8bb508b5 0x5fc47a88a7107e 0x5ec0bc8131110a 0x5fc44286df05fe) (w 0x1d4c40c83f3081a 0x144428489011cfa 0x138420e88a711ee 0x27447e83df0ff6)) (q (w 0x270c32c81af11fe 0x5640b286b90fd2 0x23d4053890b0d56 0x1e145838e7e8263) (w 0xbfc442810111b2 0x39f42198c0d11f6 0x229c2ca85970a02 0x27447e83df09c2))) (q (q (w 0x1f9c4df81af11fe 0x1aac0ac81650d72 0x20448180a71216 0xbdc41f417991ea) (w 0x133c229817f110a 0x2e743a9881909a6 0x4c40bc89010a4e 0x1fec270841d11ea)) (q (w 0x23f40ac86ab07be 0x5940d788ff013a 0x4c6053890b0cb2 0xc9a0bcc5011801) (w 0xbfc38f87110cda 0x20640bf888511ea 0x24240bc89010ea6 0x1fec270841d0262)))))) (q (q (q (q (q (w 0x564053890b0d56 0x6bc47f809d11fa 0x96c6f5413182ca 0x206c5c186130cca) (w 0x111c484893d191a 0x1444280817910c6 0x2c4c10e8c911202 0x270c4ef87b70f26)) (q (w 0x1fa43f387f10fde 0x243435e8bc90d72 0x23fc04e88fd0262 0x2044818159035e) (w 0x29c48586ab02ca 0x138420e890511ee 0x102c20383248103 0x4c65da87d2814f))) (q (q (w 0x31a201ecab70079 0x2b2a0acc52d0a7e 0x20446e41658862 0x2214099886282f3) (w 0x14b429f84f309be 0x4ce25f858b0b1a 0x6be3928c3d15c1 0x192c04089d31cf9)) (q (w 0x6be0d78b610d02 0x177c4538725186a 0x23d40d183810c3a 0x159c2b68e7c839f) (w 0x9c63928c3484b7 0x53a17bc8a711ea 0x1c940d7414f803a 0x18742fa82f711ea)))) (q (q (q (w 0x96c60f41af914e 0x60c442883f0216 0x116425f84f30ea6 0xc3c17287271202) (w 0x1bc4375831b187a 0x229c1e383c10d92 0x20420e88f50346 0xd3e49e890c85ef)) (q (w 0x1e4c39a83818f96 0x138c27987ef10c6 0x31f43a986b909de 0x300c40d8901097e) (w 0x102420584370866 0x23dc73e8bbd07e6 0x6bc48481cf114e 0x237439c88fd083a))) (q (q (w 0xe8e36a81a30102 0x1bc425f8e5b05c9 0x110c34e89011036 0xbdc1d18afb087e) (w 0x107447a81af039e 0x20446e873911fa 0x36641c042f78346 0x13cc3f788630f26)) (q (w 0x1d4c35c84ef09c6 0x206c48084bf18fa 0x102c21b84331806 0x39f45de83f30812) (w 0x24240e788a711ee 0x1ce447e841d035e 0x1b540d1808111ba 0x18b4601893c8703))))) (q (q (q (q (w 0x277c3c98c2f0747 0x14fc35c87e70fde 0x366457b890d110a 0x23d40e7886305ca) (w 0x237447e84bf0e72 0xf060d789090346 0x31cc0858a2f069d 0x1e4c442883f0cc2)) (q (w 0x1ae43a987ef0306 0x13cc48481cf0346 0x23f40d784bf0782 0x68c23888dd0e72) (w 0x1c9c40243c391ea 0xf841c083c31202 0x107404082f70c22 0x2f5a17bc8f50346))) (q (q (w 0x68c39388051846 0xf0e3598e428703 0x1a7c5b984f30b05 0x1bcc37589f505ca) (w 0x2eda1f0cc7f097e 0xe341da83e10862 0x1e4c3f887b705ee 0x12fc48486b90fde)) (q (w 0x73c47e83811202 0xe8c47a88dd0e72 0xf0c48681a3035e 0xf8647a81a3114e) (w 0x31f44508c6d0f95 0x10c4672888504b6 0x242425f81cf11ee 0x1b540d181af0746)))) (q (q (q (w 0x43c0888cbc881b 0x1a7c25785b70b72 0x43e37886950d3a 0x18a433189f71c79) (w 0x65404b810f0c22 0x1e4c0d188a704b6 0x221204bc6b90fde 0x1f9c4ef809718d6)) (q (w 0x2434206881b0746 0x1e4c1f983e10e36 0x1ae43f887b70fde 0x73c25f81af1212) (w 0x23d41c089010e72 0xbdc0d188dd11fa 0x68c4538e7d177a 0x76c03a8e64812f))) (q (q (w 0xb2c31785cb010e 0x7640e4890d05ba 0x1c6c01586f11206 0x1a742d385ab0b7e) (w 0x2bec1a48c2307e2 0x1ae43f387c30c4e 0x240425f81af1212 0x1ce40e788fd0702)) (q (w 0x62015c1a311ba 0x221400cc53f0306 0x243475483a3012a 0x73c0d1871b0636) (w 0x30f413382dd035e 0x2547544087914e 0x3202087c267032a 0x14b429f890d0e26)))))))) (q (q (q (q (q (w 0x43c44281831692 0x30f417284f3010e 0x1fc43db88a705ba 0x23f425f81af0d72) (w 0x68c46e8739039e 0x4f42b9408791ea 0x2bdc0ca8aa91a9e 0x964635888504b6)) (q (w 0x184431483a30cc6 0x21c4fe86f1121a 0x1e4c3f389df114e 0x6bc48486b90fde) (w 0x1ce40e788fd097e 0x11c41e388f511ba 0xf02043c6c90346 0x21c40d84311cb6))) (q (q (w 0x240425f802b012e 0x237447e87390702 0x6bc48481cf0346 0x27e2015c2f711ea) (w 0x221403980878216 0x60c41f881b012f 0x23d40e78753030e 0x142c43181a309c2)) (q (w 0x141c47e84bf0e72 0x25c41f410f8056 0x218c0d188f50306 0x11ea04bc02b0a16) (w 0x4f625f8a85029e 0x240c35a83770559 0x31cc2a883a30072 0xe340d1849102d2)))) (q (q (q (w 0x1dcc1e381af039e 0x23dc48284c50eae 0x1c6c3598e2283b3 0x1a3c0ec8b48855b) (w 0x1edc40d813d012e 0x10c42118a210f86 0x1fa43f387f1084e 0x6435c810f110a)) (q (w 0x12fc156890d0746 0x133443188fd0e72 0x1314364850b0a0e 0xe340d188a7120a) (w 0xac27088f5039e 0x240a00cc1af1212 0x16ac3e189df17e6 0x1ae457d87e70b4e))) (q (q (w 0x11e435684bf0a46 0xe34248890511ee 0x68c1d1857b039e 0x6bc4848423084e) (w 0xd345de83ac812f 0xcc440d410f9ba2 0xd243a98187107e 0x73c0a48523012e)) (q (w 0x12fc39c857b09c2 0x229c0d1810f11fa 0x1d603a8c62812f 0x1a94066413d876a) (w 0x103409e881a835f 0x147c73e8bbd07e6 0x1fc43db809710c6 0x12fc35c87ef0f26))))) (q (q (q (q (w 0x43c39c81cf11fa 0x350a04bc8a70346 0x276428f88630306 0x31cc15688850a5a) (w 0x12fc04b890d0d8e 0x6408788fd0e72 0x23d40e781a3114e 0x20fa00cc02b05ee)) (q (w 0x68c00c89010a3a 0x17e446c401991ea 0x1c6c1e140198032 0x12941ad85c88057) (w 0x176204bc45f0d1e 0xddc2d585eb049e 0x43e32986570d6a 0x1e2209ec9fb0dfd))) (q (q (w 0x1b452b41cf8ab6 0x42c12d84a683b3 0xb2e6148586855b 0x250216ec0dd0fe9) (w 0x1acc64c42f7877a 0x2d0a198c6470ad6 0x17a40644381867e 0x14ec20f85828193)) (q (w 0x1b5c3058d228783 0x1f9c15589c313be 0x1ae45f08bc90fd2 0x9dc25943c38d7a) (w 0xfc65468ba087c3 0x206c29f8431155d 0x9d444282ed1212 0xc8c486825904ee)))) (q (q (q (w 0x2e5c6e78df1079a 0x250c442440d914e 0x218c0ce8ba0886f 0x243438f8e48887b) (w 0x277c54e8abd0d72 0x161c3d787b3137e 0x14b46a644478a72 0x23fc0618a1d0d72)) (q (w 0x6448586ab088e 0x3fe0bc80fe888f 0x13e422384b911fe 0x14402480191216) (w 0x644442812501f6 0x7941f88ba102fe 0x2c001804d00c2 0x1eba223c43d0292))) (q (w 0x24342968b230666 0x1c9438d8a531212 0x130c53e890b0346 0x206c22388fb056a) (w 0x10f45d0817f034e 0xfc40f2890303b6 0x667 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1335409),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16980189364),(15,124521868339641412000743429),(16,77078356160951919358484642),(21,9408979006508989161634),(25,16979255381),(28,7261909808262209505806627541467208),(30,37782769200104043230756884),(31,67),(37,1035941177416278159),(44,59489890207579535826675440385354440720),(47,8892375589155761168519),(58,13490069641),(62,1052281677784264068520481103889),(64,14832771252),(65,39881383643390443131807643919503704200),(67,968380033428299912),(68,16980287575),(75,886439425257561279649062641747),(77,67103020661321796974485639),(78,6980034645),(83,9445881505704490705103),(84,1108007568822427798),(93,2576153251072722074993999223586844),(94,4686035998007800537161),(97,118211795648617),(98,3910970979345934680080),(100,132506655056079),(101,240188780772721991280060792854),(106,119687567288493311217205314),(120,1787976885251268612),(123,571993285661093217984381599876),(127,64987622022594107243045000),(129,262470492295739760873408970758),(135,9372026984761090752713),(144,8191322730618124664967),(150,95508275970799701485330437),(152,64987179206139853774463127),(153,479159115462222029193281110708416307396640),(154,126457260540009),(157,1148557008301703387),(158,1697926885889785918),(159,139102583783508),(160,1144046260170244201),(163,65894242622850079749456006),(166,2804229396311381688324),(167,32039854985043498058162197),(168,9408965501208202059935),(170,470474342540193060394013728910),(171,8892344059559182409885),(172,64987068525671561212731487),(174,66800826099900788803485832),(175,13577884560991651110985),(176,4503239680035853999751134773952660),(178,106389641527148872808505361),(179,1144040762612105321),(182,139102583455829),(183,77379554490082915784056983),(188,968391031900414132),(198,8301994188960907337876),(199,14093884496544566591535),(203,109961364054101),(208,62569032400989367489888392),(209,16980295860),(215,8375767650058347118739),(218,314468809833471633322033012780),(219,9408924951217087725728),(220,6235720156976914792583),(221,8892371081156141301896),(225,9445746393866908999839),(231,77078356133924276428005582),(236,7785431311701242953865),(238,13208377720715449483311),(244,105014636109975),(245,126455515504774),(246,58337681405923517195919520),(247,13577312602189103489072),(255,1769972931565568044),(257,12148039837),(259,968391028141875336),(260,1013431426489106595),(262,549703715050255731682994004103),(263,517271073270058844266171789271034418380916),(264,123625283051928999770120196),(265,102266259734690),(267,111225344855152482161500205),(272,4280153585191131619360),(274,9335178524913900683425),(276,127007083274373),(279,633898146454972586095898132642),(283,13577312602188096593959),(285,1720444884831576111),(286,80273342496881),(287,9076811512392852299977),(291,720660062146297884),(292,631425893486010160697130262690),(296,69823768085966836679123124),(301,1004420928095289503),(310,9408965510005369061569),(312,1139543209829343394),(313,1085473625552068770),(320,8560329698826633158809),(321,6235720160275651002503),(322,9445746381770468901023),(326,609136020754357694537387278470),(327,1148557008301646014),(334,1013432525396541599),(337,1139521218791415944),(338,1471367846218907846957600683330768029676923906506470686800),(339,35062649221489628862210087),(342,7933018794882822824089),(346,126457260441705),(348,8117436686676624883865),(349,139102583783509),(354,1148557009174143191),(357,871564195074611423686301515807),(360,1139514621251829917),(365,9334921801041160978591),(366,7859123707455835521156),(367,4462608015089444818718515073884308),(369,139102516584605),(370,16980090908),(371,9445746396616157946057),(376,99517144965267),(379,1144037465621373086),(384,1148522919883980959),(387,6653432566578523140756518742859846),(392,4300368542277844455564265965895812),(398,9408807866974168580246),(402,77380661366792630587482310),(405,871543943390394558302225358921),(406,1693422186952065097),(407,1148541614467727558),(408,1148557009375387855),(409,77680605164193229229465735),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(416,8264902537481343279200),(417,1459208065542299652),(418,77076658808259823610937486),(421,8560226111637156855941),(423,1144046262183952495),(425,123709353992340),(428,954875284611965060),(431,9408708775685389541521),(436,16980189376),(437,99139259899807235830317129),(438,262474119257666047147497807878),(439,1013428126947205273),(441,9408884439714182586569),(448,841834289141892124979080306761),(450,108202919607636519708975187),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(455,77077913330979720920457388),(461,9445872497404247711892),(465,8855405539813468659823),(468,76169300315699259112128600),(469,1335399),(472,206716441264216),(477,15053020595190753755202),(479,923326993851793540),(480,106390158035981836896297033),(481,2576175539736343435903942653575196),(482,932334193106534532),(484,287233524764600933984390864913),(485,986377388634980484),(486,77378373745318368619258009),(487,119860593524899),(489,99135754550050072937701446),(493,140204712665240),(496,1085473624411127944),(503,130302598054029),(504,810739752416370784),(507,106390084249006641569767504),(511,124826276857160326758129737),(512,77078097766906256881344662),(513,9445818439365111021737),(514,4685981958111478079561),(518,42539210815881821356923942257392672865),(522,131406069620886),(523,1148544912062750855),(539,6641539505103940804693),(550,9445746393866841956512),(552,9445818456959444263057),(557,1080987069898621072),(558,1071984270166769830),(564,118211795427461),(571,8892371098751414640836),(574,12544200349672429617172),(576,126457260212329),(577,7822230220958086635652),(578,131956831944809),(582,1062973771169046661),(585,959377231817392261),(595,122060220711062),(598,1013428127551529110),(601,1085464278562291848),(612,132504305901737),(613,15495837029652341907482),(618,628947897159989211547749826710),(619,132506654974148),(622,8892375602350102446216),(627,106390158035981287140098077),(629,7416460411876467294344),(635,106389051190796770332639261),(637,7708157486397560836224291328073801),(654,1139534415212847257),(658,1135030266232471708),(661,2535588435190149223542019976560672),(672,633901772974222057194904617112),(675,122060220711091),(679,9076811512392852299911),(680,2555846082063747991168796903096350),(683,1080973872201539612),(686,4564074537305577696359785356640388),(688,9298239987572444135557),(698,123158724812887),(699,14093884491595690663998),(706,846776247694762153),(708,2292179711696774801765023678332960),(711,77078356160951919358419106),(713,1108007568553976006),(718,8302034753246343667857),(724,348491184477385688279142185379460943937648),(726,4564081967666118052877509807964262),(729,1139543211977023664),(730,631423777459952433327421112520),(738,115466288296754849356906558),(739,9076811514592211124359),(742,990911779084845262),(744,1076488417469587590),(747,623994323909180582197724250245),(749,1108003719121903763),(753,812122821726039217393512292420),(767,131956831617129),(770,1040442026653720711),(771,4021867623168180863004),(772,8560104494653659881605),(774,13208422760010325221414),(775,9408965512751395758175),(780,117110136447123),(781,37480722275684918933962796),(786,7121231435306550722696),(789,1135039063399170220),(796,314470321470415540720478142508),(797,1022569908321500267456127115302),(798,277332120402588641210264829996),(799,13503584176538181550126),(801,4706091021332848757699276466045081),(810,1080995317645164718),(819,106113073660028),(823,9408924972110023606472),(825,633883637647874614081497596063),(826,14020088509751603454037),(827,1044949476249731207),(830,9445872508952139923632),(835,5192915901399372249449100794413210),(841,74357719601440902301991080),(866,1720444882952626235),(873,1157563659545469103),(878,1711436585126035516),(881,633898146196650609570183643295),(886,68010305569537258440245382),(887,9408852909568585900185),(896,9482775003198496850098),(897,8892402627796627202224),(898,9408965504507206557855),(900,945894393560867997995703713830),(904,1153061708313116862),(919,117111478493331),(923,815239503753126021),(924,14228553845),(925,6494042136800291659911),(926,1153027620096827559),(927,1823994134176776196),(928,1842008532686258180),(929,7748447747163028619411),(930,14352044320389790793794),(931,126035128795223068785541180),(932,2576175539736601658792478325252116),(933,3547447),(934,16980123811),(935,7859128210505707176070),(937,35062686128491324949266464),(940,14942340130748496445506),(941,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(946,1062960025595977897),(947,1040433780048076967),(949,3350845),(950,9335065917328211648672),(952,3252549),(954,3252551),(955,314470926228392185669124931588),(956,87971199090823),(957,9076843046387410083975),(958,3995892212767469942516154976436232),(959,1085487370991116421),(960,905311496300576903),(961,126035128804232467466305562),(962,103366958002694580072947734),(963,14610298737421724516418),(965,12618126937555850543126),(966,1139538264241578153),(967,77380661380308926490812592),(969,3481969),(970,12617996333166656921670),(971,8781690632659889864870),(972,3514709),(973,1040442026183917703),(975,3449175),(976,77380587377125211902304409),(977,8486484173537817460935),(978,9408974489714014150812),(980,900800198816596040),(981,7859209291242790887558),(982,954843394345042004),(986,20771540433842114880613154476613959702),(987,3514721),(988,105562915258500),(990,1134987379439861884),(991,1143994578694602878),(992,1080944183911415920),(993,3383655),(994,555399311138960866491448108291436992266271),(995,58337349278957948676317332),(996,9335065917328211706009),(997,61147003104704681136571173945312116802),(998,37783470270965980770877486),(999,2271904730338006202848682145497134),(1001,968372886200049796),(1002,9445881521099398504638),(1003,2576175539736601708340871393149008),(1004,999917328065093785),(1005,968391031363379333),(1006,963850593599782998),(1007,74357830281905344559308966),(1008,1035908187637710950),(1009,83572682702980),(1010,1008886589873487968),(1013,35063018219422047592120337),(1014,1080973871933423697),(1018,98965845491844),(1019,657604719426961424),(1022,4280108547545120710678),(1025,869294244422164616),(1026,1153060607929049303),(1032,711654512695975969),(1033,631419243840446821342454792354),(1034,106692389603476584385929298),(1035,9408978994412616171680),(1039,990910129817165977),(1040,954875284611965077),(1041,1908937),(1046,1720444882952609823),(1052,1044931881915711621),(1057,206715166040137),(1058,76171218831155811610493076),(1065,1139534963693428900),(1070,76171182117822644402323589),(1071,114852565098911132782657613),(1072,127006747828393),(1075,139098422173780),(1076,1148541615004549255),(1082,77075699505508196780597405),(1083,140203907670214),(1087,76472860093842898354847876),(1088,7896021699202881994838),(1089,6973441285741343375448),(1092,8892235973167320187033),(1093,711649014467035166),(1099,631422266007399389527205552290),(1100,711652314142883973),(1101,138003139313814),(1104,106389641527145573804253216),(1106,140204713058492),(1108,106389051208817216625811473),(1110,9408884439714182652111),(1111,7895895594564756512854),(1112,9408969986663605567636),(1113,7896017195603254378524),(1115,7416352313939464470676),(1117,1153045214430617760),(1119,761196308224704645),(1121,1040449724912705683),(1122,7895967656007152246870),(1123,135802303979684),(1124,8560329678483520364679),(1125,1108003719927357575),(1126,72543814219048258737258528),(1128,9445881518899099844731),(1130,810732054760718352),(1131,17047003262),(1133,1153060609002537139),(1134,120960709206217),(1135,99516809379987),(1136,131954818482281),(1140,1153061709319610556),(1141,1148550408211505305),(1142,8302016735000147902644),(1145,117111747141780),(1148,99517144924307),(1155,1044952223686230149),(1159,74357129229031411410845828),(1160,1139518469944770662),(1167,815244451555385360),(1171,279805582297411222430007156758),(1172,8892344063958369771656),(1173,117660629925973),(1174,117661972889689),(1176,1035937877538299975),(1177,959366238378950809),(1178,77380661380311127124476073),(1179,963878632757076101),(1180,77380661434346622715986068),(1181,76472859994752709825937561),(1182,1080990366486749295),(1183,1540282755446382614),(1185,572025877991956511),(1186,905316444572688534),(1187,1148550411231920335),(1188,959381083329708168),(1189,77077913376038260135559344),(1195,1139510222534189209),(1203,9445872508948784259220),(1210,633894821650777291323883446432),(1216,810732055633756256),(1220,1035941177416278183),(1221,131956831232073),(1225,9408852893622244491421),(1226,1139538261221646472),(1227,517249969260299925194123394567616422330397),(1229,58337349278960148035158152),(1232,67102393472023290447044755),(1233,116561655111769),(1234,1085495068713197741),(1235,1139531664621723821),(1236,123159665344601),(1237,72846082571931021915398279),(1238,1720444885033271358),(1239,1720444885033271327),(1240,12617996333166656921622),(1241,7708157486397560813708492415868996),(1242,1148524020670759074),(1243,1044962120633180246),(1244,9408852908468268966048),(1245,869294245831483545),(1246,1148536116574019782),(1247,3383639),(1248,1720444885033295903),(1249,3416445),(1250,75566055071195379099197599),(1251,2535603292888878138225496202870864),(1252,2535603292888878138225496202870816),(1253,846776246755074181),(1254,14093884498193834369086),(1255,1153061708313116883),(1256,1153060609606951132),(1258,1013432525396541470),(1259,12617996333166656643094),(1261,1148539965200285846),(1262,1148536116573626521),(1263,3383679),(1264,314474553411877570211213721660),(1265,38388006981251043833643039),(1266,7822108621017824526366),(1267,138003609215111),(1268,5192871326793504051477124830478496),(1270,959382182841196677),(1271,132507057422460),(1272,130304208502896),(1273,1067469668241768532),(1275,869299742987010207),(1276,869282149525799048),(1277,3137913),(1279,990909030104211609),(1280,139650795937950),(1281,9408947493956987871391),(1282,869283249036984350),(1283,1040455223410835663),(1284,9298240007365801320620),(1285,1148557007965921461),(1286,76473450376144107915870313),(1287,314473646274705433077383626784),(1288,2576168111189302646921681460396064),(1289,76473450484245892672528553),(1290,9445818456958840709280),(1291,6641503475754548756510),(1292,13577312605488175251504),(1293,77077322904560024413290656),(1294,8191322753158112985223),(1295,8560307180278673342613),(1296,3416405),(1297,309514329740854973941332312084),(1298,574472188164952039540010983511),(1299,7121298999746992775313),(1301,117111143178387),(1302,74357498236005668642955430),(1304,3449173),(1305,815235655193903188),(1306,945889557857576023181557948438),(1307,7933005284632488460420),(1308,139104396042404),(1309,124826276897696022006521938),(1310,1153061709319864508),(1311,14020088508101261893661),(1312,9408852905719019782279),(1313,9297920205609078169724),(1314,76473265944722820111286429),(1315,84122639433756),(1316,135802303979668),(1317,869296994543542434),(1318,7822288786995836600404),(1319,959379434061930644),(1320,9445818439364976648352),(1321,122060220457095),(1322,9445818456959310438560),(1324,900804048113533000),(1325,1153060609002799292),(1326,9408979023553701355727),(1327,279808000370424893023302664236),(1328,1573027),(1329,70126036420842894237401220),(1330,1080948033208582228),(1331,262470492037476332793191841836),(1332,127006747730084),(1333,103366240968851),(1334,117110606307475),(1335,6678505071188846551193),(1336,9445872513898734166197),(1337,9445881489758954447001),(1338,120960709206164),(1339,9113736524087724253348),(1340,5903665252851260743816),(1341,9408852893621573304462),(1342,37782769222622040562049041),(1343,9408978994412616229012),(1344,117110136397977),(1345,9335092938925975871650),(1347,1044947826982305928),(1348,77378373745324965554774164),(1349,1134990675491397717),(1350,98966852280416),(1351,954851641957023828),(1352,106389051208817216626221087),(1353,8892375584755768656008),(1354,7121204408210355830919),(1355,88521223381088),(1356,815247201408360596),(1357,761199057473577093),(1358,3449209),(1359,86871619854359),(1360,1013428127148482695),(1361,139104395755683),(1362,106390084249006641569325085),(1363,1720444883154198590),(1365,116011094679716),(1366,631416523351564853400065794198),(1367,38387564200847578690469936),(1370,77380144799400223604736153),(1372,8560158544446727987336),(1373,9445818439365110866080),(1375,689133764974657566),(1376,8892235973167320187016),(1377,9445872482559699689625),(1378,4612154443372075573308),(1379,117112082866324),(1380,529901207450737286334504419344),(1382,132505446981795),(1383,117112082432133),(1384,72844274669414608440197254),(1385,38388006981260940579422296),(1386,9076816018191502762162),(1387,1108009218089869462),(1388,42540468476322859470383818767812706438),(1389,132504104542371),(1390,9445881522749001547998),(1392,77380587593315588282744994),(1393,262470492258846274375257702404),(1395,623994323909311206929292394629),(1396,1139514621721690274),(1397,9408852905719489896608),(1398,14093884498193834369055),(1399,2535603292888472296343975930331168),(1400,2535603292888472287334577115463712),(1401,9298240007365801320637),(1403,1139531116677685405),(1404,87971198992405),(1405,1139538264241840329),(1406,1139538264241840292),(1407,9335160511064274591891),(1408,106115020243117),(1409,314473645795076575262272897056),(1410,309519165997544756919495245870),(1412,38388006895682650980876319),(1413,869299193499615293),(1414,810735354369990788),(1415,103366241001619),(1416,8892375584755768672420),(1417,1711437685778645084),(1418,9335160511064878760114),(1419,720660063085305865),(1420,102762974726248130534875156),(1421,9445818464106941382829),(1422,1148555905367113890),(1423,3514697),(1424,9445602257235269116061),(1426,4706078626515515369947978233716756),(1427,9076816018191838306482),(1428,77380144799410672052371616),(1429,277331515939624790701357154348),(1430,945844527621595429099273142382),(1431,14020592917858611003484),(1432,14094316844858177626215),(1433,986405430476644500),(1434,869298644079460514),(1435,851279847053607069),(1436,12618144956902162473030),(1437,99517749108884),(1438,900799097895395409),(1439,1139548159443697837),(1440,1022576859644949537476464681022),(1442,67102393472023290916814995),(1443,8855504620655411175605),(1445,240188780772721990180415242260),(1446,7342610376390283010182),(1447,102763306749625409193877524),(1448,1044959372659425413),(1449,10268778631),(1450,120960574963913),(1451,1035917534291869828),(1452,113260906021007),(1453,72845455238512379174199438),(1454,1884323),(1455,102764192319445585512538194),(1457,1108009767241474203),(1459,905316444572688532),(1460,99517748904069),(1461,87971199107207),(1462,118211795779732),(1463,9445818464106941358256),(1464,113260906135695),(1466,13208364209916567248966),(1467,1022571721747150195846537592854),(1468,77378373754332164943773841),(1469,633902378027486212865582768290),(1470,77380661164111952100982929),(1471,1153060604975915181),(1472,1148541615004549300),(1473,14093884496544566927454),(1474,9445818447612454764713),(1475,210015244632123),(1476,1540282755513507859),(1477,9076766473646993776787),(1478,1040455223679312073),(1479,968373436425642131),(1480,60755163984163913778397318),(1481,8523395679379461947524),(1482,869298644079460476),(1483,869298643609600157),(1484,122060220211335),(1485,5192920848324896149781944565596316),(1486,1135030266232430748),(1487,1148541614467727510),(1488,91819959591047),(1489,1108003720128938134),(1490,1720444885033213983),(1491,4888635188481643205678709427503273),(1492,14020097521899197530172),(1493,2576175539736011340464121482543136),(1494,77380144655277888233537695),(1495,120960574890132),(1496,9445746393866908729503),(1500,87971199107205),(1501,8855446084306689687696),(1502,8043748802220925706402),(1503,9445602259984048185489),(1504,968391031363133587),(1505,633902378211998707190869541023),(1506,1153060609405624508),(1507,118211795820692),(1508,4686036001856426803260),(1509,959370086871089305),(1510,3088727),(1511,77380661164105355031191705),(1512,9445818464106471563440),(1513,38388006927205649147723805),(1514,77380144799400225215422617),(1516,98966852329625),(1517,7047444454062500708488),(1518,631425892821850813400281104564),(1519,1013416029299310728),(1520,4686036001856561020990),(1521,103366240837765),(1522,16913170549),(1523,871573867366738158696725676112),(1524,1153060609606951100),(1525,1153060609002856636),(1526,8855473099851636269140),(1527,103366241058837),(1528,87421443252359),(1530,1148557008704381135),(1531,1148540514217754783),(1532,959382182505652377),(1533,132504910110884),(1534,77380587593328783898607776),(1535,124807187701924),(1536,1085491219885858996),(1537,130857387614409),(1538,5192928283521803777455254190760135),(1539,124806717800596),(1540,54407307266470331844034593),(1541,968391031027835033),(1542,1153061706366836926),(1543,1085495069048594558),(1544,1693417238478651465),(1545,14093884491596093440062),(1546,1013430327111630998),(1547,1148541614467629206),(1548,106115422920873),(1549,108202919607636519171989542),(1550,87971199082632),(1552,62871559003799854343397511),(1554,9298023808193663434908),(1555,8560329696077853819015),(1558,8265145769249046364316),(1560,8560244123286015221929),(1561,9408924972108614082722),(1563,954848893111279751),(1564,4612154446119847567377),(1566,1139516821281816738),(1567,1135011022027219100),(1569,959382179284066437),(1571,529892744379672652772230889500),(1572,633902378211998707192077582498),(1573,103366241173637),(1574,9445818439364506919072),(1575,138004548583588),(1576,131954818580585),(1578,7896021713497137275014),(1579,812122821762973238486863740936),(1580,1085495066498506915),(1581,123314603042287727034376258),(1582,1139540462862303411),(1584,106389051204313617334009887),(1585,168),(1586,812121612837113087063264665670),(1587,4990069519723467428909853051265186),(1589,1720444884026662943),(1592,21103847432788343848839105142306635796),(1593,1148557007630377119),(1595,1148536116574019785),(1596,119860593524928),(1597,70126184003803232857030790),(1602,999917328266420359),(1603,42374213577184149730500987348122329238),(1604,1711436585663029340),(1605,968387732626989206),(1606,14020088509750529450013),(1607,9408965508355497582782),(1608,106390158035981836896362576),(1609,12987232960764153921624),(1610,1148557009039663292),(1611,1040453574143418569),(1614,1004420927289540638),(1615,869298644079050780),(1616,77380661380308928101482672),(1618,1135026966690889852),(1620,8818336396986193051784),(1623,141295700902000),(1624,9445881516150925017278),(1625,77078356138407532808282274),(1626,9408924972110828986569),(1627,990910129817288852),(1629,812120101421584151194838286344),(1630,108312969494662),(1631,631425591586592153365460287678),(1632,77380144848956864553672879),(1633,1085485721992159433),(1636,8265100717857529208985),(1637,106389641527148872808988751),(1638,77379812613877415105822880),(1640,9371662145907978174590),(1641,277331515939624790701357154365),(1642,981902380337037398),(1644,76473265944715673285705885),(1645,14093884498193632993367),(1646,77078097884006443927306402),(1647,132502762364997),(1648,117661166739545),(1651,9372080983420290474079),(1652,633901773896662832675353378978),(1653,9076798001593164415123),(1655,1080973868241920017),(1657,122408425186410819356295234),(1659,77078245480477032680317118),(1662,7822068058931142991945),(1663,138000857333908),(1664,9445818456959444656288),(1665,126455716831366),(1666,869294244891959444),(1667,77379074744117759553290256),(1670,35063018169885750225788957),(1672,1126035162276708530),(1674,126035128817741066922393660),(1675,1044949476249747589),(1677,633902378359595187678180262094),(1678,37782769222625340372484128),(1679,7674750867053080666247),(1680,959372834039341206),(1681,1720444885033402462),(1682,9445881522748665798861),(1683,8560325171035266678918),(1685,8523332621290513440921),(1686,106389051190798420002734111),(1687,9408978994411341062297),(1688,140202431144134),(1689,347128892523393005904102419914097005396006),(1690,1144031963700273247),(1692,5172586444332014540822760685584543),(1693,35062686128492424729395232),(1694,120960574963845),(1695,720660063086321799),(1696,981886983952621719),(1697,287233524764609941183981158429),(1698,106389641527148872808988745),(1699,990909029500231833),(1700,968361891083649159),(1701,35063018169881901935099935),(1707,887312492832915590),(1708,14093884498193834369118),(1709,905323041642455173),(1711,9445818456959444811977),(1713,103366241099924),(1714,1540282755446382623),(1715,9445881516150320775343),(1716,126457260343401),(1717,77380661294709194334920854),(1718,139100368904339),(1719,13577312605488242360365),(1720,9445881521099398504670),(1721,9335178530960543547549),(1722,1148536116774953113),(1723,240188176162233725023968010262),(1724,29319845722928921511714845),(1725,968373436022988947),(1727,8781695141208057897161),(1728,77380587633858430155210914),(1729,9445881507353221144751),(1730,9335137998564367016093),(1731,936859236700323973),(1732,1013429776953188485),(1733,9445881507354093740240),(1734,120960574455955),(1735,119860593524888),(1736,8043649699386536173714),(1737,1040449725517054102),(1741,633902376256369086662053855262),(1742,869282149525799060),(1744,905316444102901908),(1745,4686036001856158359583),(1746,106389051190801168849281056),(1747,1108003719927685270),(1748,12986944728738130272273),(1750,1153060607593390268),(1751,6235715653377287422097),(1752,117112082899092),(1753,1148544913002610895),(1755,1108007568553951367),(1756,999917328669024391),(1757,999917328669073543),(1758,77380144857966262831538351),(1759,1139543212446990500),(1760,933444573054567718107344601165),(1762,869299193498804257),(1763,67705712652168438530211936),(1764,1013429776953188487),(1765,58337607564905675761115289),(1766,8560081976655523029127),(1767,77380661164101506740494489),(1768,1139528917520589001),(1769,74357129229057803783684231),(1770,1139528917520195737),(1771,110511657263254),(1772,8781695141207319584934),(1773,71939646596761015184359593),(1774,1711506404651393116),(1775,1135039063399170237),(1776,1108007568822427783),(1777,702645113142878293),(1778,314470019017617729175188652064),(1780,9408852905719624155286),(1783,89618654298214),(1785,106389051208817217095598111),(1787,959382182505422995),(1788,106389051217824415410806801),(1789,131957436235919),(1790,12986944728738331992096),(1791,17614238560735380151456110419145769004),(1792,9371954918371362455710),(1794,262463237744553761983627837444),(1797,116010624778388),(1799,9298059812248247607377),(1800,111225344864159682557190192),(1802,1008926177124515936),(1803,77380587498735597725696160),(1804,1148557006153965730),(1805,106113677393950),(1806,1139532215585317016),(1807,6936791013417500614790),(1811,869283249036984348),(1812,67103463518288104782012566),(1813,549710364806472495737670254724),(1814,74357498236005668642668679),(1815,8560329705974398263431),(1816,9408852910117603582087),(1817,4706043976286440924873786215661721),(1821,990909025943101573),(1822,869299194304921649),(1823,8301904120816382148741),(1824,124809201172684),(1826,871556941372119783321576865823),(1827,70125113998060368868745369),(1828,131956831846505),(1829,5192928280498603478425379494158486),(1831,1044959371854258309),(1833,1080956828496298056),(1835,287236245105972004129664663569),(1836,519972560685230346670207241320874834755615),(1838,1157565304919687264),(1839,131956832010345),(1840,12544673229832528240660),(1842,8560158547195238596744),(1843,9408708777335999340706),(1844,77380661164108104280064160),(1845,860289795288826018),(1846,8301994210403799998597),(1847,77380661380308374654361709),(1848,1044962121438535813),(1849,119861063303365),(1851,9408979020801700700329),(1852,13577312605488510795849),(1854,119860593524916),(1855,77380661164111952570761376),(1857,132506319167657),(1858,77077913200375881415336089),(1861,9408978994411810865312),(1862,1139532216055480500),(1864,9445872497404247711913),(1865,65894242622850078675615876),(1867,1076480171736342663),(1869,77380661420846272550281435),(1870,8892375592454497812616),(1873,139101174407331),(1874,1139546508364259497),(1875,9335137974922786513058),(1879,702645114417979425),(1880,9371657643955940237345),(1881,8892199931175758929992),(1883,7859123707455835619462),(1887,936859236566376584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2592375 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c5f486b3069d 0x1ce42e5846b1136 0x1f0c54e86b90d0a 0x1440ed87af0f66) (w 0x6415a8903009a 0x37e42968a52869f 0x6461e88fb069e 0xad461c434f914e)) (q (w 0x30c69d443d91f6 0x368450e80fb0a5a 0x242c35584f9087a 0x2e840d3881b069e) (w 0x7940f080030016 0x524199804d0092 0x39221a7c3f10306 0xaa435c82ed0806))) (q (q (w 0x2bbc3a58a9d057e 0x1a4434587bb0f66 0x1aac27c8d770b0e 0x68c29c81011216) (w 0x76c0c1834f11fe 0xd3e19983f103ca 0x23f2201c04d1529 0x12fc47f88fb01fe)) (q (w 0x22141a784b90986 0xfc402880610806 0x218c0ce840c81ff 0x240c1f8833301fe) (w 0x23ea07fc1e103ca 0x17e429f8be10986 0x177c17688851216 0x39941938b211586)))) (q (q (q (w 0x1034486820b04c2 0x3fc03088a71b9e 0xd140414333833a 0x43469043458122) (w 0x14e427888ff11fa 0x206c0c28df90ea6 0x1fc417e87b7068a 0x1b54355832d0e56)) (q (w 0x23ec21584c30af6 0x14fc09e43459212 0x24341768843127a 0x375438d831f11fa) (w 0xd1448581a305ca 0x4f647d8863033a 0xbec04c81551b95 0x4f44428b0d0506))) (q (q (w 0x399425985df0bf2 0x229c100820b04c2 0x67407f80610006 0x26643189030666) (w 0x1cac313851f19b1 0x834459856f04b6 0xc7c13582770506 0x229c4318b97033a)) (q (w 0x243438d890a827b 0x8843a9853f09e2 0x91c21584c30d5a 0x206c09e8885030a) (w 0xc7c13b82751212 0xccc2bd819d00c2 0x229c04c8b971206 0x4f615a88fb10c6))))) (q (q (q (q (w 0x23f437f89fb1085 0x22146b9893d0a7e 0x27dc15b890d0e56 0x16c40e48213136a) (w 0xc4c0fd81f50bee 0x3fc030813d05da 0x2e5c48183330af6 0x23ec43188a70132)) (q (w 0x12fc1234099856a 0x5565238b66827b 0x27447f810d1289 0x2645608e4902aa) (w 0x218c0ce80ff00c2 0x23fc21880ba8133 0x38bc278881b121a 0x9d42d584171212))) (q (q (w 0x181456085eb1216 0x67409e80ff0032 0x1ab404c806110c6 0x16ac2f68e2e8177) (w 0x179c04e88ff027b 0x6ec48480bb11f6 0x2ee03080ff0132 0x242c35581851a95)) (q (w 0x4f440d88ff0346 0x6ec48481fb04ea 0x22142f6806101fe 0x291c0aa828311f6) (w 0x218c0ce80990176 0x4a43e988b28133 0x2c3421b40bb824e 0x68c4a281551216)))) (q (q (q (w 0x179c09e88fb11fe 0x243407f81bb1212 0x240405d88a71326 0x184431819d0132) (w 0x9dc72440998006 0x2ec2ef81fb0132 0x1840018863033a 0xa04188409981fe)) (q (w 0x242472485e711f6 0x2c2ef81fb04ee 0x52407f80610006 0xa0447d40bb8132) (w 0x12e44858a7d11fa 0x206c47f81a3013a 0x1840fd8275027a 0x242a0ddc09901fe))) (q (q (w 0x83626181a314fa 0x6ee05d85ed0375 0x17dc484842b00b1 0x83440d827503f6) (w 0x26fc04c80ff00c2 0x1fc458f87e70f86 0x240c05d86ab0d72 0x12e40d1890b0376)) (q (w 0x37cc44241bb91fe 0x2d9c0938b0d1812 0x1fc43db81bb11f6 0x242c35584f90d72) (w 0x23fc0d1809d0972 0x2ec04c80610006 0x299c0ee836c8377 0x184c34486bf0a92)))))) (q (q (q (q (q (w 0x1b7436d84990936 0x270c6468a3f158a 0x1f9c3e189bf0fd2 0x167a0eec6ab0d72) (w 0x77427089b91c62 0x24343908e7f057e 0x229c48288f71b46 0x68c48588ff006e)) (q (w 0x49c586888501fa 0x2646a481bb1202 0x2b0448480030176 0x77603080ff11f6) (w 0x23ec0ee85f91449 0x240447f809d11fa 0x18405d8d490376 0x168c040859e83bb))) (q (q (w 0x126422f88ec848f 0x242419687e7137e 0x1554434855f142a 0x243439082470a5a) (w 0x22140ee84bb1b46 0x23f409380fd161a 0x6ec04e890b1202 0x2ec6a488ff0346)) (q (w 0x242205dc0610006 0x13e456087530862 0x83448588fb0d56 0x6ee24884b90346) (w 0x276c235856b17b9 0x3dc1bc843d1216 0x49407d846b0956 0xc005810d0d66)))) (q (q (q (w 0x2a3404c814900c2 0x77605d81a71036 0x39242f3841711f5 0x177c0fd82771212) (w 0x1840ee88ff0376 0x2a340bf809901fe 0x77605d81a71036 0x2724507865b1211)) (q (w 0x1aac27c86bd04ee 0x68c2ef890b03f6 0x6ee24884b90376 0x7ec12c82f5155d) (w 0x130c2fc88fa841b 0x18bc10682f51bca 0x11ac07b89030862 0x2c001814901f6))) (q (q (w 0x6ec47f810d024a 0x24340c888850a7e 0x2a340d3881b03ba 0x3fc04c80bb02fe) (w 0xf84484409980c2 0x26607f80610132 0x364a05dc6b319b9 0x5e44a440f78706)) (q (w 0x23ec1bc883f00c6 0x1fd406e898081f7 0x3ac62140ff8af6 0x3fe23580ff0293) (w 0x3fc3e981191885 0x3ac71d40ff88d6 0x30542ac88ec82f3 0x3fc08680451732))))) (q (q (q (q (w 0x9c5b640ff88d6 0xb2a08cc7d30232 0x276c18e852d0a36 0x277c3db89c1121a) (w 0x1aac35c87e70fe2 0x6ee27080c308d6 0x1ecc4ef8a9d0b89 0x14fc17a85870f5e)) (q (w 0x218c18e8183121a 0x6ec4858dd50a32 0x6ee27080c308d6 0x1fd406e8bd90245) (w 0x3a340a4856d1732 0x77608c888508d6 0x52419e8df70fe9 0xab45cc835b073a))) (q (q (w 0x83602a846b04b6 0x4e40b882730165 0x23cc32e80cd1212 0x14b406e8d230b06) (w 0x16c0338e2b0fea 0x30e447a881b0322 0xef428d83ed10c6 0x2c7c3db8b13041a)) (q (w 0x1f9c3f889c313be 0xe3426186b90fd2 0x1384061846b114e 0x46450b88850102) (w 0x242c35584790922 0x1cbc3fa406783ba 0x20647d80fb00da 0x130c04040b380ce)))) (q (q (q (w 0x20608c80b30376 0x2ce3fa80dd14ea 0x33647d80fb00da 0x121a07dc1a711e9) (w 0x61404081398efa 0x2e6440d852d085a 0x30c02a846b00b6 0x2ca040c0cd0986)) (q (w 0x20623580810292 0x20604080ff1201 0x56421681870271 0x1fd45f880451036) (w 0x5e453a8a4701ba 0x240406684c300ce 0x2044428a1701fe 0x11ac23c84910186))) (q (q (w 0x91a033c11900aa 0x2ce2ad80818e42 0x2b3a061c53314cd 0x11a43e940cd88d6) (w 0x3ac04c87f481ff 0x81c09288d911ea 0x3432033c0ff00ce 0x143473e40ff8a7e)) (q (w 0x4e6033883e8233 0x5662a985591cf9 0x10ac4e685770f95 0x240c47b8909127a) (w 0x1aac5d44171954e 0x6ee3668d1a82f3 0x32c20eec357196d 0x1c5c69242078e3e))))))) (q (q (q (q (q (q (w 0x36041298adc841b 0x34b2156c6c70e1e 0x1c5c15642b7883e 0x46628081188597) (w 0xbee1e6835f0e55 0xc462d585ed0f19 0xb601683e906b1 0x23ec43580e5108d)) (q (w 0xabc1118e6a863b 0x305c23981128667 0xd16359855b094a 0xd3e1c3840f19ed) (w 0x233a1afc47515a9 0xdb60de80011472 0xe1e2dd8b510669 0x75c1cec23d0f81))) (q (q (w 0x44674387870e 0xfc62388b1487db 0x100e0eb83550b79 0x37e06f80ef0739) (w 0x2122077c02d0b79 0x74c429416d82da 0x103e73985b6881b 0x10de47e809d11fd)) (q (w 0x111e23184e90f05 0x115e06e80eb0789 0xeca22cc0e10e9d 0xcdc19a839d0bde) (w 0xaae155860688eb 0x21142ea81e3166d 0x73450f8a771ac6 0x8f2245c5f10b56)))) (q (q (q (w 0xa6c0eb82950512 0x1bd41d58dee847b 0x2b34467449b8002 0x17bc60744a38002) (w 0x26d2259c001119e 0x17946f7449b8936 0x13946ff40018002 0x133e6fe85870b16)) (q (w 0x3192268c3890955 0x270c1e98b1307aa 0x1ae43f88b1f0fd2 0x303c1f644db8d56) (w 0x13a655183ec89bf 0x360a284c5ed1ce1 0x3acc1f6450b8e42 0x146e62c83ec8a23))) (q (q (w 0x2d3209dc5550275 0x3b422c451f837a 0x1486751893a88b3 0x16121b6c36d1505) (w 0x644141453385a6 0x15ce3948bd48507 0x241a140c5f90501 0x6ac575458581ea)) (q (w 0x165e23885c68b2b 0x29a2d0c4731715 0x1abc33a40a78ad6 0x17163928ae08b63) (w 0x186a2b8c5711559 0xccc11745c78c02 0x94621f8250845f 0xe02192c56b0649))))) (q (q (q (q (w 0x18041554333897a 0xe06301863c8557 0x922300c3ed1c95 0x1ca437142498bea) (w 0x16b61e785ac8c07 0x288a303c1bf0c85 0x8045d3460b8962 0x18f629c8e448c37)) (q (w 0x2632321c06f15cd 0x2112325c95b0bca 0x122c50f86451532 0x8a423a46458b56) (w 0x211a20bc4170453 0x17fc2f2872917a2 0x2cd43b3824f109e 0x20ec60c8a4b05a6))) (q (q (w 0x194c0218e1e8ca7 0x73452581f703fa 0x177c41d88411832 0x194e41f8c63013a) (w 0x179c48d86451241 0x22ac2ef89130bca 0x1e6c1144645839a 0x7ac4d584848453)) (q (w 0x7f40fc82430452 0xbc40e6864500ee 0x11e447a88ab0bbe 0x194c6318033013a) (w 0x72471984c88453 0x195e30d82b48c8b 0x10e422286450426 0xc9c194822f055e)))) (q (q (q (w 0x146c0d5872904ee 0x196e6288c630bbe 0x1ca40fb81e31cbd 0x30c44f48a4b166a) (w 0x6ac32d81cd1832 0x196e63185df0a36 0x13ac60e80990739 0x196c2b980770c86)) (q (w 0x194c11481ab0a36 0xcc23c849118c6 0x13aa114c09d0bbe 0x17844c6464380ee) (w 0x1d640c7875c8ca7 0x194e329899c8cc7 0x73460c87671621 0x3402334c5ab134a))) (q (q (w 0x53a33ac7290356 0x53e23d847f1912 0x3a6a26bc34909ad 0x2952342c71d0d9a) (w 0x1a3e0d58675099a 0x1a7458e82430ba9 0x445a42438d62 0x256c2f3899c8003)) (q (w 0x1a5e004839c8d23 0x16ac43081cd14c5 0x9c33581fc8d4b 0x734352848b0b72) (w 0x122e33485ab10c2 0x3245c683490b59 0x11de32c85c108ee 0x37922d6c2011849)))))) (q (q (q (q (q (w 0x3692335c53f05ea 0x8a448b46bf884a 0x1ca452846c9922a 0x1b8e07488be8dbf) (w 0x90432e83f90701 0x2f8469185830c72 0x17ac1a885ba8483 0x16ac2f58a2c87f3)) (q (w 0x313c5f446398d6a 0x36da32ec7250c3a 0x157237fc6b30ab6 0x64c5dc8127008a) (w 0xe222aec10b06de 0x166c4f384a5087e 0x1c4e34f8695077a 0xfee1fd83fd1a45))) (q (q (w 0x38a21ebc3d710bd 0x29c2d143fd8312 0x167c1ef85a28e6b 0x11b42808b548e9f) (w 0x306452581f68eab 0x6ac4914757839a 0x3a43b4c1290ec3 0xd3e1a788128ee7)) (q (w 0x234c3bec4eb1215 0x274478869100ee 0x1df23c4c92310ae 0x234c32588f100ee) (w 0x23c23bec857013a 0x177c3be890b0cd2 0x1df63c48923013a 0x24d45bd86210935)))) (q (q (q (w 0x1da23c4c2770e3e 0x1df44b586191486 0x1da466489228ed3 0x1da6631877d12d6) (w 0x1ef23c6c71f1941 0x27fa3d3c10d020e 0x4923ddc46d0a02 0x23c407686191486)) (q (w 0x302c1ab87a68f83 0x1f04076876912f2 0x5240128e0a8ed3 0x17a4349414981da) (w 0x1a44245864a8d27 0x122e3b488d30bbe 0x7344638aab0955 0x36c3d387bd06f2))) (q (q (w 0x25ac3be897901d2 0x72c3d3464b8ed2 0x25e43258da10536 0x192e3b4896b0efa) (w 0x345c0fe866d1afd 0x20c2336c5fb1a4e 0x1d4c4918431034e 0x12fc0bf86ad133a)) (q (w 0x349a348c76912d6 0x19b62fd866d06ee 0x1a442798c9f1245 0x72c4c28c070cda) (w 0x4a408687a70ee6 0x25ac3be89791b42 0x192e32580770ed2 0x39443d84f30d21))))) (q (q (q (q (w 0x1df44bc87a7128a 0x19b6074876912d6 0x19b4348c7611309 0x25e407487a7128a) (w 0x194c3b4896b0efa 0x107419e8b4a8ca7 0xed41d984bf09e6 0x194c49485fb130a)) (q (w 0x21ec06780770f36 0xde4253852d01ca 0x3a43d380db0f7a 0x1da44b5877d12f2) (w 0x2ac0d94653839a 0x78c695831714de 0x18240fe829b06ee 0x1dcc2ef81cb1a4e))) (q (q (w 0x192c085810d0f4e 0x1dc3298da10252 0x25ac3be897911a6 0x343465746098ed2) (w 0x156c4c28923193e 0x256c38687150a5a 0x1acc37a86ad0c12 0x1da44b5877d12f2)) (q (w 0x194e18789228c97 0x194c491830d1cd1 0x234c4ee889d0c96 0x1da44b5877d12f2) (w 0x2e5418b8ca88c97 0x192c52181291246 0x192e705829b19fe 0xac40a984d90285)))) (q (q (q (w 0x41c3a18b8f13b6 0x1df44bc89dd0c96 0x382c14d876912d6 0x49446f8a4282a7) (w 0x339c6a18c9e89b3 0x46c3b989851246 0x5fc26c810b0f4e 0x122c356877d12f2)) (q (w 0x25ac304895b0982 0x290a26cc29b0ed2 0x54c26c8129171e 0x1da44b5877d12f2) (w 0x1ab43a94153839a 0x248a26cc95b0982 0x122c26c8e0f034e 0x25ac279860902fe))) (q (q (w 0x54c072887b0ed2 0x1194081448b8d22 0x122c093410388c6 0x3a406d87a71486) (w 0x25ac3be897902a6 0x40c23f41538ed2 0x54c631410388fa 0x1196086878082a7)) (q (w 0x122e0838473173d 0x1ae226cc3750769 0x40c51087e90cb6 0x13041c686ad09fe) (w 0x22f42758c628c13 0x1f744a78063122e 0xf0a325c0db01d2 0x132c2c38bc90296)))))))) (q (q (q (q (q (q (q (w 0x1fc43db8a9d09ca 0x23fa0a5c5370972 0x12e441f88fd00ce 0x14f466543c3897e) (w 0x1edc36d86dd0f9a 0x132e3f487f11386 0x194e21881850b19 0x1edc2c1860f0cc9)) (q (w 0x183e3f787930fe2 0x218c46a84651721 0x5fc47d8183107e 0x19b672486b88cb7) (w 0x1c7450a8b81048d 0x23d454680808d23 0xd7465d40819202 0x1fd4220834a8e87))) (q (q (w 0x11cc0ec8379177a 0x229c25484a70152 0x1d861a887f48697 0x195632a8b1d0e29) (w 0x1aac58982ab0db5 0x1b1c39942ab8d7a 0x1ab42608c108ee7 0x1e6e20f858a8f03)) (q (w 0x1e9e1e18cdf08f9 0x19b21a5c5fb0695 0x1aac1e18cdb13f6 0x2f343c247c1927a) (w 0x1b5a3c2c4bb1822 0xf5627a858307aa 0x124e6d0849305b9 0x30823fdca790fe9)))) (q (q (q (w 0x20e213dc27b089e 0x14fc6fc481380de 0x6440d388851036 0x2c5c62b48198786) (w 0x1a2c0a7447d88fa 0x18fa2d8c5b10dae 0x1dc43e8830706c2 0x14d429780d50eb2)) (q (w 0x64454d8b0c81ab 0x1e7c4eb82a88a5f 0xbd440688090e96 0x3f429788851382) (w 0x222424981fd03b6 0x9dc41f860500ee 0x6448583c311ea 0x240409c88ff0a6e))) (q (q (w 0x31ea297c8d90bf6 0x1dc2fd8099069a 0x2364297883f0c7f 0x20fa297c13911ea) (w 0x242c29787c10502 0x4e447f89010032 0x204c586452f91b2 0x33c4848d9d04ee)) (q (w 0x2c4c23f8c910cbe 0xf0c3fc87910f5e 0x177c23084f10d56 0x23d44a18885013a) (w 0x236429788fd107e 0x28ec48080191216 0x1af41e184610a6e 0x242c480852f11fa))))) (q (q (q (q (w 0x61432d47718032 0xbd429f8b030cb7 0x1dc47a8087110a 0xe3446c83c3107e) (w 0x14bc47e84f10d7a 0x23fc00c890b1202 0x19641d1452f8ee2 0x174c1b585b68747)) (q (w 0x18b449e86b50b56 0x1bec345833286d7 0xf0c47b836b0f96 0x2a9c09c873911fa) (w 0x97a199c9090856 0xcfc3b18c57014a 0x39e410c85c703fe 0x16342c186f71c22))) (q (q (w 0xff417540a58856 0x5dc73e86450562 0x348c679852d07a2 0x23dc48283810eba) (w 0x9dc18f852f1202 0x64455d87251216 0x7fe47a88d9107e 0x348c224862d0e05)) (q (w 0x5dc04f852d04b6 0x319c10582b102e6 0x1edc1e081ff042a 0x1b6c3fc880113be) (w 0x1c9415f890b0d7a 0x1ad406485ab063e 0xad42f282771576 0x229c2ef8c510bce)))) (q (q (q (w 0x14bc47d89010786 0x236404c81390e72 0x42c17982ef05da 0x23d417a88850322) (w 0x1c941d4409f907e 0xf0c13b8abb063e 0x2c120b9c8d91202 0x2942c18b130a62)) (q (w 0xf040b989090856 0x270c58f87b70f26 0x1ae43f487f10fde 0xbcc4428191013e) (w 0x241417682ef05ea 0x23ec48083c311ee 0x4e439c88fd0a5e 0xf3204fc8f5107e))) (q (q (w 0x1b545e4872b057e 0x7b42ea40a58dea 0x18b43728a6913ee 0x1f2c19987a10622) (w 0x16ac2f680a51216 0xcf419f81710d6a 0x14fc442810b08fa 0x229c484842b0b06)) (q (w 0x288447e88d911ee 0x1fbc3c98b1f0fd2 0x27c3f389df154e 0x1fc43db88190782) (w 0x4e439c83c30d72 0x23d441f852f11f6 0x16a419440a59202 0x1964453890b0e4a)))))) (q (q (q (q (q (w 0x7b646c88f504ee 0x206c2168cdf0741 0x33c08f8daf00aa 0x221408589f70f4e) (w 0x2940b981ed1382 0x277c58f87b71032 0x1fa43f387f11442 0x23641e188a70d72)) (q (w 0x23f429788fb1202 0x23d441f81390e72 0x8cc1878b84814b 0x1324322802d07ba) (w 0xb613b86210392 0x10b440d817f16b5 0x2c24050841d1606 0x319c442820b0a7e))) (q (q (w 0xf0c453802d13ee 0x26429788fb1202 0xb635e85ab11b2 0x2c0c1cb8dc51a29) (w 0x270429f8b09100e 0xbc24141738d7a 0x1c46d78b9703fa 0x5dc2ea8b5903c6)) (q (w 0x1bec296862d02f6 0x1b6c3fc89df135a 0x42c0c8831f057e 0x1af40168173110a) (w 0x23ec48083c3114e 0x20fc09c873911fa 0x23d413b85df013e 0x314406486b511b2)))) (q (q (q (w 0x14bc05282b50b56 0x24441ee8a12805b 0xb448589f1141a 0x177c62885e70bca) (w 0x23ec46c88f5014a 0x319a016c1390a5e 0x1ad42d58311148a 0x31442f382b513e2)) (q (w 0x242c47d88a70bbe 0x218c6c288f4805f 0x2404278890b09e6 0xb4270813911fa) (w 0x27c27889ee813f 0x4e4480802d11fa 0xbcc10c85c6813f 0x5c450c8b871cf2))) (q (q (w 0x17b448180a5927a 0x1e4c3f389df09de 0x218c01786b90fde 0x138447e84f109e6) (w 0x1ce41e188d9005a 0x27c484842b0272 0x5c629788fb1202 0x242421585c10149)) (q (w 0xdac10c8e10814b 0x1fc458f86110b8e 0xf0c35c87ef0f26 0x242421581390e72) (w 0x39f20b9c2f305de 0xdac2e9862706fa 0x2bdc0b98e790c5a 0x1fc458f82f5110a))))) (q (q (q (q (w 0x1ad448589090856 0x1e4c05289030b56 0x1ae43f389df0fde 0x5ce09c87390786) (w 0x29a428f817f02c5 0x11c41f88133026e 0x39f416886cb067a 0xdf40f187670732)) (q (w 0x18b42e985d506b6 0x15dc19987cb0c4e 0x4f42d5831102e6 0x229c05289030d6a) (w 0x242c27184ef11ee 0x1f9c4ef87e91442 0x1e4c3f887b7163e 0x218c01786b90fde))) (q (q (w 0x138447e84f109e6 0x1ce41e188d9005a 0x27c484842b0272 0x5c429788fb1202) (w 0x6d410b8178805b 0x1edc3c983d5160a 0xbbc17989c307fe 0x1f9c3f887ef0296)) (q (w 0x10ac1968be10fd2 0x23dc482890918a2 0x1aac29b88fb0786 0xa9c31d402f8d7a) (w 0x5fc27c8c46813f 0x1d0c02a858b1922 0x127407e883f163e 0x196404f87cf06ba)))) (q (q (q (w 0x270c1ea814b005e 0x1af43f887b70fd2 0x2f8417989df19b6 0x14bc47d890511ee) (w 0x1aac35c87e7137e 0x23fc29b81a31216 0x107c48083c3005a 0xf5466d809f0f9e)) (q (w 0xbcc4e189df0f6e 0x1fa43f387f10296 0x23dc48286b917c2 0x1aac29b88fb0786) (w 0x242c01786590d7a 0x14bc01688ff0346 0xa8424e409f9202 0x139459740a58f3e))) (q (q (w 0x336c31687cf0cf6 0xbcc05287ff1012 0x196435e86ab0a6e 0x47c3db88188267) (w 0x12743fa80fd01ba 0x20fc3cf88c900e2 0x4cc4d688091016 0x109420f83931036)) (q (w 0x23dc482841d085a 0xbc13b85370786 0x14242f285df11ea 0x68c48580bd11fa) (w 0x23ec480802d11fe 0x14bc04f82b511b2 0x138406e8d8c8267 0x1edc04c8c910fea))))))) (q (q (q (q (q (q (w 0xf0c4d6880b107e 0xad428488f50a6e 0x2f447e809f11b2 0x23fc0d1890b11f6) (w 0x4cc480852f005a 0x1d0406b801e826f 0x13e410d821f0ea2 0x1b640da87450776)) (q (w 0x270c3db83d50db6 0x2414403880b13be 0x1af435583c311ee 0x13d430b89c6803f) (w 0x7c66d87cf0702 0x14dc1e188f7120a 0xbcc17786bd0d56 0x119c40a8582803f))) (q (q (w 0x1fd405c801f09ca 0x20fc6e58099057e 0x1af429b83c3114e 0x179447a82770cb2) (w 0xad42d58e830a12 0xbc05e88fd11b2 0x4cc48081a31216 0xd7409b82f5110a)) (q (w 0xe4401688ff06c6 0x14bc47d809f072a 0x372c30d8b96803f 0x218c1f9883f04ee) (w 0x336c27284f90f9e 0x1ecc4048c9107aa 0x221400f80a50ffe 0x4cc09b82f505e6)))) (q (q (q (w 0xad42f285ab1d06 0xbc32c809f0bbe 0x242c35586bd11ea 0xb447f81a30a6e) (w 0x2414453852f11f6 0x236448083c311ee 0xb638f8aba803f 0x3144211828117cd)) (q (w 0x1ebc46c89090cda 0x1f9c41f86ab0d72 0x218a017c9010786 0x1c7c6cd8bcf154a) (w 0x20fc017865904ee 0xf0c45387af11ea 0x242c00f890d11b2 0x240429a84910346))) (q (q (w 0x271c7378902805f 0x13e41fa83650d16 0x404431849d0932 0x9dc38f8d9b179e) (w 0x24341e188a70cb2 0x68c48586ab003e 0x26fc48085350922 0x53204fc8d9005e)) (q (w 0x11fc23d8367003a 0xa0447e84610f2a 0x1ae4336832d18a2 0x1ec43d98a21153a) (w 0x242c35588d90b06 0x2e241dc84910346 0x14d41e1802f137e 0x29648089090846))))) (q (q (q (q (w 0x2c7c08f80550e85 0xcb424e87f101fa 0x2d9c47d8c5106ba 0x13e44318a47033a) (w 0x27c48480a509e2 0x68c48588d90786 0x26fc48085350922 0xbe41f88f5005e)) (q (w 0x243204fc71f1b9d 0x218c41f801f11d6 0x68c485890109f2 0x34e449840a58922) (w 0xb64164830706b6 0x2c7c44282ff05be 0x8843f8852d0a72 0x23ec628832d0856))) (q (q (w 0x242447a819d02aa 0x23641e188a7014a 0x1384355801f121a 0x13c427c8a4710c6) (w 0x13d43a2876f107e 0x2404272890511ee 0xbc24881a31216 0x7241458766814b)) (q (w 0x174c2ec87010fea 0x16ac04c8dcf0b72 0x117c10788f50bda 0x236445384990d16) (w 0x291c43184e10d56 0x5fc41f84f109f2 0x243435887e91386 0x2e243a08017003e)))) (q (q (q (w 0x15f41e187e7137e 0x139427a83bb014a 0x12440d1890b1202 0x2e647b802f120a) (w 0x4bc0f181af069d 0x2e5c16486d308de 0xb7c0b087f505b2 0x23d404c8dcf05fe)) (q (w 0x23f427088d9114e 0x13c427c8a4710c6 0x12440d1890b1202 0x7c48686b1107e) (w 0x2e4080888501fa 0x24c41b18741002e 0x139427a83bb06b6 0xe34482802f11ee))) (q (q (w 0xcb43f389bf1712 0x242424881a31216 0x2404052857d0786 0xe7c00d8210802f) (w 0x2c7c00b849d0732 0x179c3f387f1137e 0x13d41dd83c3065a 0x12440d1890b09ca)) (q (w 0x15f401788f7120a 0x242448080a50b02 0x23645b388fa802f 0x240427884f9148e) (w 0x20fc24881a31216 0x23d2052c0a502fe 0x218c0528017013e 0x236448088a709f2)))))) (q (q (q (q (q (w 0x68c485801f121a 0x272200bc83f0922 0x1ff434589031cde 0x40429c8d770306) (w 0x1c7c04f8d9b10c6 0x23641e188a704ee 0x242c355801f121a 0x20fc48084910346)) (q (w 0x29647a8659002e 0x236447a871f1b35 0x196441f801f121a 0x184449a863e8173) (w 0x1a2c23089c911fa 0x27c4318d770306 0xf0c45382770e3e 0x1aac00f890d11b2))) (q (q (w 0x20fc24881a31216 0x40405288fb002e 0x23d448080b90a72 0x2e606e8eb6814b) (w 0x12541cf8055023e 0x314421584370b06 0x242424883c311f6 0x35e07e87b7163e)) (q (w 0x47c47e80cf1631 0x35c03b80dd8926 0x3f408088850322 0x242c35589010786) (w 0x29400b84910346 0x236441f88f50132 0x35e3f48a210fe2 0x1aac48083c301b9)))) (q (q (q (w 0x5c24881a31216 0x236403b88f50132 0x33c2b040dd907e 0xf0c47e846108fe) (w 0x242c35588d91202 0x29400b84910346 0x4bc0758b66825f 0x23d40c880dd161a)) (q (w 0x1fd206ec83f11b2 0x352075cb0d168a 0x178c3c5863307ae 0x1424481893116ee) (w 0x24140c3886301d6 0x236441f809911ee 0x27421b80d7071a 0x179c355875302fe))) (q (q (w 0x1f9c4df87e91386 0x221417f852d163e 0x1fc43db85830a72 0x12440d1890b065a) (w 0x294484842b002e 0x7c48689010786 0x8e415440d591ea 0x1aec3e6860f046e)) (q (w 0x1ac436d86dd0d1a 0x16417d8903057e 0x221417f80d51036 0x1edc3c985830a72) (w 0x270c4df87c3163e 0x1fc43f780d70e96 0x179c3f987e90fce 0x23dc453842b065a))))) (q (q (q (q (w 0x1aac00f890d0786 0x240424881a31216 0x2944848017005e 0x35641f88d911ea) (w 0x2c343fa89a1023d 0x64417f885d01af 0x24342968539110a 0x240424881a3003e)) (q (w 0x1dc47a8099014a 0x35447d85f3107e 0xafc17d40eb91b2 0x10c432f881b0dba) (w 0x1fa440085830d72 0x37451087990f62 0x242c35583c3114e 0x5c48084910346))) (q (q (w 0x236447a80a51212 0x4be06a88fb107e 0x160c213865f0b61 0x26fc51089c30f5e) (w 0xa0447e8d650f3a 0x242c35588d90786 0xbc48084910346 0x2944848017107e)) (q (w 0x4bc44280d511f6 0xa0421b402f81d6 0x20fc24888d9005e 0x3072017c0d511f6) (w 0x221408a85391926 0x124c51087b701ba 0x19b421b87e90fe2 0x23ec03b802f1c92)))) (q (q (q (w 0x29447a809901aa 0x242c355883f002e 0x24041e184910346 0x196c480401791b2) (w 0x22da017c01711fe 0x2774085845f16be 0x161c0bf802f110a 0x1fa43f88a210f6e)) (q (w 0x7c48688d90786 0x242c278838d0e72 0x19c47e89010032 0x7aa052c01711fe) (w 0x27c1f08321187e 0x19b474282770e3e 0x1ce400f890d114e 0x26400b88ff00ce))) (q (q (w 0x236448083c311ea 0x230c3b083b281ab 0x23d404c80d506ee 0x1dc05286b90bbe) (w 0x236448083c30032 0x5c47f80670e72 0xad43c488f4814b 0x243446c88a718a2)) (q (w 0x218a06ac0a5003e 0x10ac0c18909013e 0x242c27885830b0e 0x37e440d81a71d16) (w 0x7c48688d9114e 0x1edc05288fb11fa 0xf0c06a86b90fe2 0x23fc03387391202))))))))) (q (q (q (q (q (q (q (q (w 0x242206ec8f5002e 0x242c01684f11a8a 0x2214639819105fe 0x1fc43db88f501ba) (w 0x24041e180d50d72 0x23f400f890d11b2 0x5c47f80670e72 0x29641f80a511f6)) (q (w 0x5c47f81311289 0x35641f819d11b2 0x23ec628842b0ea5 0x3a2c48584f101aa) (w 0x229c04f819d1212 0x243446c89010786 0x19c39c88fd003e 0x35600b88ff107e))) (q (q (w 0x2a425384131cf9 0x243400b88ff0d66 0x376052852d003e 0x35643180d511e9) (w 0x37404280bb11e9 0x14b400f890d114e 0x2d6c00b88ff014a 0x23640388279016e)) (q (w 0x21641f80fb107e 0x23fc359834b11b1 0x14b400f890d002e 0x1e3206ec83f014a) (w 0x242a075c2770be2 0x3ac21e8ad91c32 0x14b445380851036 0x5c47f80d5014a)))) (q (q (q (w 0x236441f80991202 0x7c48688f50e3e 0x1e2415a408581ba 0x374042841d0ea6) (w 0x243446c83c3114e 0x3542798739003e 0x23fc41f806711fa 0x21647a8901002e)) (q (w 0x1f4c03581c715a1 0x9dc05d8201010a 0x236445388f50132 0x5c47f801f121a) (w 0x21641f80a50a5a 0x4a405b80290fe9 0x23540d38275183a 0x107421584311036))) (q (q (w 0x236441f80991202 0x1dc46184168053 0x23644538c511c92 0x5c47f801f121a) (w 0xa447a40b7907e 0x21448480b70ea6 0x24041e180d509e6 0x20fc033873911fa)) (q (w 0x3012014c01711fe 0x277425387330d3e 0xbc442810b13f2 0x23641c6801900ee) (w 0x243400b88ff0d66 0x20fc052852d003e 0xbfc2b840198052 0x1f4c3fd402f8216))))) (q (q (q (q (w 0x218c13a81a100fe 0x221432981831036 0x5fc00f890d005e 0x1fc43db89090afa) (w 0xa41e180b70d72 0x19c39c8901014a 0x23d404c801711fe 0x132a017c8d9107e)) (q (w 0x28411a82fd1616 0x206c43182750106 0x23dc44286530306 0x1fc43db89090afa) (w 0x2941e180b70d72 0x23fc03387391202 0x242c04c8019002e 0xa40bf88f51d16))) (q (q (w 0x236400f890d107e 0x206a017c02f114e 0x218c15f818705f6 0x35c06780e3007a) (w 0xbc08582ff023e 0x19c47e852d0786 0x24042be801711fe 0x242c04c80b7014a)) (q (w 0xa40bf88f51d16 0x236400f890d107e 0xd6c675402f914e 0x1ac1cf87d30fea) (w 0x23d404c802f00aa 0x1fc458f801911f6 0x23641e180b70d72 0x14b400f890d0d66)))) (q (q (q (w 0x23fc41f80670e72 0x294014857f002e 0x60c6cd40179202 0x229c04f871f10c6) (w 0x7c48688d91202 0x5c32c8029107e 0x66348801791ea 0x8a447f855b048d)) (q (w 0x5c38e801911fa 0x68c3918bfc8033 0x10c0f5401f802e 0x68c6d1890a8053) (w 0x5c2a989d511fe 0xc242ef8656805f 0x300425d829d005e 0x169445d88ff088a))) (q (q (w 0x270c36d84e11652 0x23ec15f86fd100e 0x15cc19482ed055e 0x1af463182771576) (w 0x2434485852d0d56 0x2a3400c801f048e 0x15ec47a8729107e 0xb745b34019802e)) (q (w 0x2642bd8a8d1cda 0x20fc47a801718c6 0x318c04c80b8803f 0x3672017c83f11ea) (w 0x23d463188bf161a 0x5c2bd883f151a 0x12ec6d1888480cf 0x23ec628802f00ce)))))) (q (q (q (q (q (w 0x8a448588fd003e 0x6400b88ff0346 0x48c45f87d2803f 0x5c2bd8a8d18c6) (w 0x6d40c74067907e 0xe7c23183fb14ce 0x277c58f8b4f09f6 0xb041618a211386)) (q (w 0x1fa43f387f1085e 0x1ae440d84ff007a 0x15403888630982 0x49c06c88fb18a2) (w 0x24143e987f51bae 0x2642bd8a8d11ee 0x23f400c890918c6 0x242c35e81390e72))) (q (q (w 0x23d400b883f0a3a 0x15600f8067019e 0x270c4ef84fb0cc5 0xb0c2a685451442) (w 0x2f843f487e70582 0x23ec628832d1792 0x6448488f7120a 0x1fe17a84ff0d7a)) (q (w 0x1f9c4ef83a30df5 0x34aa041c0191212 0x20c336825106ee 0x1af439c801900fe) (w 0x23f403380e310c6 0xbd428e890b0272 0x1540358087110a 0x7c41f801718c6)))) (q (q (q (w 0x1ac75f407f91ea 0x19c02a803118c6 0x1fc26088fb107e 0xc600f813911fa) (w 0x39f41d384710549 0x10fc2198d2702b2 0x23ec018841d04a2 0x13fc03f84c10d6e)) (q (w 0x1ac0718a9b10c6 0x23f4485806700aa 0x6400f81390a3a 0x318c04c857b151a) (w 0x6641f88f5002e 0x4642d283dd091d 0x39f411488fd005e 0x2cc2aa855f11fe))) (q (q (w 0x6448687210102 0x15ec41f8a8d11ea 0xf1c0dd4017802e 0x199410c80c48033) (w 0x344702401f8cc2 0xc6209804a805f 0x1f72025c3cf1779 0x2fc455f812301b6)) (q (w 0x212c41388910e6e 0x161c0bf81870306 0x21bc27984bf0f6e 0x102404d405592de) (w 0x2d405683e308a6 0x232033c08f00b6 0x99c5ed80b507c6 0x18c275407f8402))))) (q (q (q (q (w 0x22f435c892d18c6 0x1ab406d80e90fba 0xed2040c0ed12be 0xdec2f580631b92) (w 0x2c144b8894f098a 0x18d431b862f0c12 0xdc4af892f12e6 0x209c217864a8107)) (q (w 0x1674023815c810b 0x1824457894f024e 0x14b40f7841d010a 0x25cc04186f90cca) (w 0x3a43ee8037019e 0x9640d586bd01b6 0x1fbc3c987e713be 0x2043f489c31626))) (q (q (w 0x21bc076895f09fe 0x19d44a7408581ca 0x26bc2a6852d0c12 0x25cc45e86031122) (w 0x257c072886f019e 0x3a43ee803701da 0x25da043c1ab01b6 0x277c0438c8d010a)) (q (w 0x2043f487e71386 0x3b44af84ff0d5a 0x2cb2040c0e510de 0x2c4c36d8083057e) (w 0x6ac35687e91386 0x20e35e895f09fe 0x181455f8aed12e1 0x1ae44968c631bae)))) (q (q (q (w 0x3232042c95f0d5a 0x2143f480831386 0x3a43ee80cf0102 0x13fc0d586ad01b6) (w 0x39443780ed12be 0x25c40f287568103 0x22f42ef85e111ca 0x24b43b28c628107)) (q (w 0x1b6c35c8611057e 0x20244e18a9d1626 0x13fc35e8081100e 0x257c35680e510de) (w 0x3a43ee808301da 0x22bc057408181b6 0x23413e843b0126 0x144c281824519aa))) (q (q (w 0x385c3b6832316fe 0x54c16b87270f92 0x39445e86590102 0x6ac06d80e90fba) (w 0x20e13887c88103 0x1b6c15f86df11c9 0x1af404388071386 0x25dc041815309fe)) (q (w 0x39443788bd0102 0x6ac076895f0d5a 0x31c406789668103 0x34d44bd817f05da) (w 0x20c4b783290322 0xb5c13883211966 0x25bc25f88bd0e4a 0x2f2a042c8bd0106))))))) (q (q (q (q (q (q (w 0xb5c042895f11b6 0x171467040858e4a 0xbb404286831606 0x64469a897b02fe) (w 0x32cc041896f0652 0x138445e82710642 0x20e16b872514b6 0x17dc042c8c503f9)) (q (w 0x21e13b82f1039a 0x5a046c2710b65 0x16ac349408f836e 0x5a049c6b10c82) (w 0x306400b4099966a 0x28616b80168137 0x2962cb854f001d 0x2be2d585e91349))) (q (q (w 0x84a059c4f312d5 0x12ec35c40b78566 0x36e41ab83c48173 0x18642868c790ab2) (w 0x5c40f87bb17f2 0x316631846b1156 0x5a06ac10d01ed 0x31448b40d79162)) (q (w 0x246426089150976 0xe72062c8410986 0x1df44b540d9820a 0x9c419440dd92f2) (w 0x159400c40e385ae 0x3ee278847e81d7 0x182a082c24b03d5 0x159405441198a6e)))) (q (q (q (w 0x11941ce412f8d66 0xeb2098cd5b171e 0x394c275413386ea 0x5c4ac83ed11de) (w 0x4e66ab8b6c826f 0x156417385930a51 0x4f61de83c706e2 0x5364bd822912d9)) (q (w 0x556437822910d9 0x318a0acc5ef136d 0x5ac223415d8bf6 0x1b142c383d50482) (w 0x277c35e853f17c2 0x8743f887b70fce 0x1ae43f489c31626 0x58627884bf0d5a))) (q (q (w 0x215a0b1cce9002d 0xf54120416b82a6 0x270c4ef87b71626 0x1fa43f387f10296) (w 0x2f2435c82c30582 0x13e435e86ab0972 0x5c60e889ca8297 0x5ce27884f910d9)) (q (w 0x21220c7c5fb1c8d 0x8c1e241a1897e 0x6be1af80128347 0x38a20dac40b08a5) (w 0xd5400441b78ad2 0x6d61f181b48377 0x71e436803310dd 0x336c4d8803b0eed))))) (q (q (q (q (w 0xee25885371672 0x3ea0e4c6af0e91 0x1df435784610962 0x38414c41d18066) (w 0x3cc68241ed8512 0x3a5c1da41ef802e 0xea0ffc3b308ba 0x28c45c4847b003a)) (q (w 0x1fe43ff89bf13be 0x72423084f10d5e 0xee05e85370962 0x7264ca82f11189) (w 0x2e4c100c10d0739 0x4e609c80168417 0x82e10581071725 0x2c0a107c10b1915))) (q (q (w 0x84629f82f50306 0x8565be8e6716f1 0x309a10bc46d1665 0xa5400b42198ef6) (w 0x87615f8d148437 0x51a10fcd891a2d 0x51e21f84331b92 0x7fa11cc0091d25)) (q (w 0x1a5a0ffc041009a 0x2452120c013001e 0x33bc41742478576 0x8e6007823884a3) (w 0x96e28385190481 0x6ba12fcd310481 0x10fc12041af8516 0x29c0b7841484cf)))) (q (q (q (w 0x5be2ad81cf058a 0x1c2c1de840b1735 0x14a200cc0191a36 0xef42cd85a3033e) (w 0x372426c427d878e 0x159c4e242818482 0xb5400b428b88e2 0xa76317866a852b)) (q (w 0x15ac4de841115b9 0x14d42c142a58d66 0x42c6ce42a78846 0xabe62580168553) (w 0x2f22159cbef002d 0x58625f84f102c2 0x3762107c371041d 0x3a9c19142b58bde))) (q (q (w 0x3cc00b42bb864e 0x19246de870c81e7 0xb562b78bc28593 0x16d2072c0e5002d) (w 0x5a16bc3c70aca 0x8ec33242898512 0x36b4120423b8c6e 0xb761b6801685b3)) (q (w 0x29a16fc5ed1861 0x5a173c5950e42 0x26ec00b41c5838a 0xa4e149801685d7) (w 0x5a14bc297002d 0xb4c00b42c7858e 0x3b6076801685a7 0x5a14cc299002d)))))) (q (q (q (q (q (w 0x36c00b429b8536 0x386070801681b7 0x5a074c0e9002d 0x72c00b40f581ea) (w 0xa1e14380168397 0x5a166c2cd002d 0x73400b42cf859e 0x74e0e98016839b)) (q (w 0x5a0ebc1d7002d 0xb8400b42918522 0xbbe401801685c3 0x5a179cab9002d) (w 0x313400b42fb902e 0xc3e5f18016860f 0x5a188cbf9002d 0x2dfc00b43339816))) (q (q (w 0xd3e59d80168697 0x5a1aacae9002d 0x2de400b435d96d2 0xd8e5ff801686bf) (w 0x5a1b3cc07002d 0x23e400b436b98aa 0xdf64f6801686db 0x5a1c0ca0b002d)) (q (w 0x163c00b43919a0e 0xe565df80168727 0x5a1cbcd5b002d 0x358c00b43a19a8e) (w 0xe9e6ab80168747 0x5a1d4ca89002d 0x35ec00b43b994e2 0xf0651980168777)))) (q (q (q (w 0x5a1e1c933002d 0x1f6c00b42b98572 0xf4640f8016879b 0x5a178c2f1002d) (w 0x332400b43d59492 0xf865c7801687af 0x5a1f1c737002d 0x1eac00b43f18c32)) (q (w 0xfd670f801687e7 0x5a1fdc8c7002d 0xe3c00b43fd912e 0x104e2758016871f) (w 0x5a20bc875002d 0x39a400b44279436 0x10ee3b68016886f 0x5a0abc157002d))) (q (q (w 0xe6c00b443d923e 0x10fe53f80168737 0x5a223ce77002d 0x148400b44498f8e) (w 0x118e537801688a7 0x5a237ca77002d 0x255c00b447d9272 0x123e58780168907)) (q (w 0x5a171c2e3002d 0x35b400b44939862 0x12667278016892b 0x5a262cea5002d) (w 0x92400b44c99d22 0x132e29980168493 0x5a151c2a3002d 0x161400b448d891a))))) (q (q (q (q (w 0xa16142801689b3 0x5a271c99b002d 0x2a0400b44eb8c06 0x13ee4f4801689df) (w 0x5a284cb47002d 0x28ac00b42038406 0x148653680168a3f 0x5a297c669002d)) (q (w 0xe1c00b44038806 0x14ce3528016870f 0x5a2a7c9a5002d 0x37c00b445988b2) (w 0x8f611e801681bf 0x5a206c40d002d 0x1d5c00b45558dc6 0x54e0a980168abf))) (q (q (w 0x5a2b0c769002d 0x382c00b456799fe 0x5260a480168ae3 0x5a098c131002d) (w 0x15400b40818102 0x5ae0b5801680ab 0x5a071c0e3002d 0x220400b40838106)) (q (w 0x21e04380168ae7 0x5a0f6c1ed002d 0x29ac00b417182e2 0x63e0c780168aef) (w 0x5a2bec643002d 0x72400b40af815e 0x85610a80168393 0x5a2bfcb01002d)))) (q (q (q (w 0x2d9c631401785be 0x212c0d5808105bf 0x15fc24d4581925a 0x1c8421b8c628b07) (w 0x22f42c08585829a 0x318a2c0c84b0356 0x16ac1fc443b8876 0x10ec0d5816c87f3)) (q (w 0x163e0d5884a8b17 0xa545e484ff02a9 0x253c2f383a3057e 0x5344bb808116ce) (w 0x318c4258427010e 0x3742c0895f117a 0x292a040c58f0b16 0x160618f814d8136))) (q (q (w 0x16fa2c5c4ff0079 0xf7630f868107ba 0x1ac438a87730e21 0x16bc1aa8a3c8b1f) (w 0xd145cc8281075e 0xef40b788050ab6 0x1c640e784110866 0xa3c162825307da)) (q (w 0x1b3c14386a882df 0x99e219826684a7 0xa0614382cd0531 0x1732147c4d30285) (w 0x1a8c56342cd88d6 0xedc02283f3070e 0x16ea1a2c51f075a 0x15bc3ec443386ce)))))))) (q (q (q (q (q (w 0x1e5c0f4871489a7 0x129c1b9864d0be6 0x1ad425286a30d3e 0x347c5d141e986ee) (w 0x168e05f81128b3b 0x44c56b804b0955 0x3962025c23f014a 0x2f0425645a58d7a)) (q (w 0x237428685010026 0xebc5cc81a28b53 0x1564235834d158e 0xfb41208267177a) (w 0x16a446e850d0a02 0xeb22d7ccc30347 0x2419b833502ba 0x112c2d7800f0412))) (q (q (w 0x140428685a90346 0x144c5de41a391ba 0x2a3c21d42098a06 0x86a2d4c57b1092) (w 0x15f463145af8142 0x22e42be88e28b63 0x1c2c18a87148b67 0xfbc201808a862b)) (q (w 0xd9c0ce81a705a6 0x1b41a8829b006a 0x23a045c1d7072e 0x15943854397834e) (w 0xa621f7c6b30d9a 0x19741f286a11042 0x1c9452d8be90b8a 0xa2402544038142)))) (q (q (q (w 0x1df2025c69b0d4e 0x43c60145b58066 0x171e2a382968b8b 0x1cd22e6c69b052d) (w 0x3a7463c45d58ab6 0x318a2ecc8ab177a 0x59c0a0852f8a5e 0x16d44a1809d0bbe)) (q (w 0x12544574141871a 0x6140e3882705de 0x20c4bb822101fe 0x2044b7853f0d5a) (w 0x2394043897681ff 0x3fc4bc81610bce 0x5044bd808112de 0x101c5d840ff807e))) (q (q (w 0xf1c29488ba8283 0xf7c3774167877a 0x35020c2c55b0b2a 0x71e5b184af0216) (w 0xd2430f85f50b6d 0x125604089a885df 0x16562fc81cd0b7d 0xbc41eb88c517bd)) (q (w 0xc822f7c8e501da 0x245a2fcc71f04d2 0x10b441345ef8bde 0x17ee0bf81a70b1a) (w 0x1c9415d82db1759 0xb6e0e684828577 0xa6a301c1cd0e75 0x3b4302c49b03a6))))) (q (q (q (q (w 0x10742188ac88c13 0x7d42ef80490ea6 0x71413588c505e6 0x25dc279818311ca) (w 0x23c2b980db10de 0x1254356896f01ca 0x1814304895f0102 0xbfc448849b117a)) (q (w 0x182e2ef81fc8c13 0x22f417e80990c11 0x160445e80988c13 0x185e4bd88bd0c12) (w 0x2be230cc8bd0af9 0x257c61c803d087a 0xa541eb886f02e6 0x25bc30c894f19c2))) (q (q (w 0xc9c18f8721057e 0x3a2c4bc861704c2 0x10f64bd8609117a 0x10f42f3857d129d) (w 0x182445e802d12ee 0x18aa016c8e512f6 0x34fc2b9443d8dd2 0x15ce48b81a70246)) (q (w 0x15429f83e3157d 0x69c040896f12be 0x15f439584fa87c7 0x177c47281c9010e) (w 0x1ab445e81c98d72 0x17bc24a808112be 0x245c0d3802d0dea 0xa541d188e489f7)))) (q (q (q (w 0x1fc41f1860981ca 0x69c2b9802d09f6 0x1b6a1f1c5ef122e 0x25e435e8b1319a6) (w 0x10c421489770106 0x61c29d85310b1a 0x25cc437805509e6 0x270c4b786ad125e)) (q (w 0x18243f887b70fd2 0x17bc24a808112be 0x245c01683e3104e 0x22f401686f50392) (w 0x1254040895f0d5a 0x2392016c5ef122e 0x1bd407f894f0afa 0x22442f7895f117a))) (q (q (w 0x20e48b802d0322 0x7341788a4b0109 0x1ae42ef88e50136 0x12544af86ad117a) (w 0x2caa042c5ef122e 0x1a2c36d86d70586 0x25dc1248979029e 0x194c29e894f0852)) (q (w 0x1542fd858d18c2 0x1fc451089c30f6e 0x20c4bd80850fd2 0x644437889109e6) (w 0x209c016817f033a 0x20424a896f07c6 0x17bc4af86ad122e 0xb649788bd12e6))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,109962102554729),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1040448075578441897),(12,348491517981192895277601423239033053151388),(15,7464206541842064429518990009024528),(16,77078356160951919358484642),(20,126455515504777),(21,9408979006508989161634),(22,14362550358),(23,17613995112392062015314716584002502660),(24,126457260597391),(25,16979255381),(28,7261909808262209505806627541467208),(29,115154870354300233455427669),(30,37782769200104043230756884),(31,67),(37,68010010372119423100371096),(44,59489890207579535826675440385354440720),(47,8892375589155761168519),(51,39881383628527908515178591336019402887),(58,13490069641),(62,1052281677784264068520481103889),(63,3914977999496187675971710406951044),(64,1013427578131193942),(67,8892294519962475896918),(68,16980287575),(69,905329638242418821),(70,9335137992515777994914),(71,1148550409083961504),(73,1148550411634196648),(75,886439425257561279649062641747),(76,106115557081250),(77,12953542825),(78,6980034645),(79,77077913200363785579372697),(80,16980123837),(82,9076811512392852275335),(83,1153061706769506511),(84,1108007568822427798),(87,16175128749),(89,9298113844446847803421),(91,1130507421997170850),(92,1693417238545752137),(93,77077913330993465621053602),(94,4686035998007800537161),(97,17614238573113873849913672600012554271),(98,12885631049),(100,132506655056079),(101,240188780772721991280060792854),(102,118211795386501),(106,1040449725516685447),(107,1148555906574942356),(108,8855153311844110745732),(109,10268876947),(110,138552828133500),(111,131951932645510),(112,14295408787),(113,9445872508949119647904),(114,10537345173),(116,10268876933),(117,77380661402831324217827543),(118,14295441557),(119,8707881132868349755533),(120,1787976885251268612),(121,14295474325),(122,14295408773),(123,1040449725516660871),(125,841837009926003066741801500692),(129,56494542842844045061542538519756570630),(130,126456656355462),(135,9372026984761090752713),(140,38388006895679902000087060),(144,8191322730618124664967),(150,95508275970799701485330437),(151,140202431144086),(152,1080982121559097497),(153,8560226112736668975239),(154,126457260540009),(155,131954348261448),(156,968391030490693766),(157,140204712927451),(158,633901471517561934779009015964),(159,139102583783508),(160,77379554458557169173528735),(163,68010121084113462272213138),(164,117108257136773),(165,2576175536713955068365877151285277),(166,106114751733922),(168,9408965501208202059935),(169,16912687228),(170,1013427578130890780),(171,1085491218207809693),(172,1085494517279514710),(174,16175145161),(175,13577884560991651110985),(176,38388006927210596950097951),(177,77380587633869974691758242),(178,106389641527148872808505361),(179,77380550627775895078961308),(181,2064508),(182,139102583947416),(183,631425893449107672498221686936),(184,103365704097925),(185,954848891298914397),(188,1711437685778645052),(194,9408852905719288570009),(198,8301994188960907337876),(199,8892235973167588647065),(203,109961364054101),(208,116558433886297),(209,123709488275657),(215,9076816011044274528403),(218,8855513638850856026253),(219,77077101530108795473338518),(220,6235720156976914792583),(221,119860593467525),(225,9445746393866908999839),(226,11611218085),(227,4990032378499494653592716675604633),(229,11342749829),(230,1384613),(231,77078356133924276428005582),(232,1531277205459083284),(233,1417381),(235,1351813),(236,7785431311701242953865),(238,990910129816895621),(244,9408879931166014693577),(245,126455515504774),(246,117110606168211),(247,117110941712541),(255,70126220915305778919956615),(256,8855405513423243591812),(257,1335453),(259,9408924972110560370878),(260,76472860120872193237770402),(261,72544072572557129944342660),(262,1148557009375371469),(263,968387732828315801),(264,38387896215218208723165213),(265,102266259734690),(266,9445881489758014931089),(267,120410818715796),(268,74357498236005668173193351),(269,12617924756),(270,126037490127088239315165252),(271,8560302679977648242821),(272,4280153585191131619360),(274,9335178524913900683425),(276,15100207189),(279,77380144830929270763659426),(283,13577312602188096593959),(284,981900731069595794),(285,945897415875457571913156132911),(286,103364026220657),(287,9076811512392852299977),(288,131956026753228),(289,631425288912419899384035377314),(291,139102583947456),(292,9408979020802975932578),(296,8855337954478413062225),(297,1148553160078016699),(301,1139542661952872654),(303,9408920459713766326470),(307,1080987620258488521),(310,9408965510005369061569),(312,1139543209829343394),(313,1085473625552068770),(317,72845197092181738700021895),(318,633901470742785171235125452953),(320,102815344337044),(321,7121204408210355814535),(322,1153045212618309791),(323,1532083),(324,1466515),(325,9224362949183750496415),(326,609136020754357694537387278470),(327,995397782834741403),(328,12684927125),(329,12617924772),(330,12953559197),(331,11946721428),(332,103366039732372),(333,12617810068),(334,314470925933356879830466166815),(337,139101711179912),(338,9445881522746920943823),(339,106389641527147773028917327),(340,968380033428299924),(341,114852638899385029007622172),(342,77380661434359819607441570),(343,12617924741),(345,12617809941),(346,8892402627247341117606),(347,106389051190797869844267039),(348,990898031430942873),(349,9335137974920974434463),(354,1148557009174143191),(355,12953559227),(356,633902378359595188228338614447),(357,77078356160951921304895650),(358,990911779219087566),(359,16980091067),(360,1139514621251829917),(361,12953559213),(362,633902378211998703342578843807),(363,9408947489558740263112),(364,77380587588822435693707452),(365,139099563597977),(366,139103724642473),(367,110511657263252),(368,16980091053),(369,16980287645),(370,16980090908),(371,9408852905719422787737),(373,106114818744473),(375,132506319429833),(376,11342651539),(377,1044941228033253512),(379,1144037465621373086),(381,1148557006153728160),(384,1148522919883980959),(387,1153054008711422112),(391,12617588869),(392,117112082825369),(394,77078245480485829779923105),(398,109961162588188),(402,9445881514500583710918),(405,871543943390394558302225358921),(406,1693422186952065097),(407,1148541614467727558),(408,1148557009375387855),(409,118211795779737),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(416,8264902537481343279200),(417,1459208065542299652),(418,72544109425509035044012194),(421,140754468348077),(423,11946795156),(425,123709353992340),(426,139100905914530),(428,954875284611965060),(430,11946590341),(431,9445602264931850518673),(433,15235252388),(435,15235055764),(436,16980189376),(437,963868737152409734),(438,11342610579),(439,1013428126947205273),(441,9408884439714182586569),(446,117112082866309),(448,140204712886465),(450,108202919607636519708975187),(451,72544109484058576361242758),(452,1035941177416278150),(453,1035945575865442438),(455,9408924967160610447532),(456,9445687834968802443280),(457,9408979023553701093538),(458,1153027618351866001),(459,9408924951215812583569),(461,1153060607593291924),(462,131951194325124),(464,120960574890137),(465,12617851028),(467,108314513014918),(468,9445602263832204632212),(469,1335399),(472,206716441264216),(476,1153060609606779073),(477,118207836004499),(479,923326993851793540),(480,84122639843412),(481,117109935079577),(482,932334193106534532),(484,287233524764600933984390864913),(485,986377388634980484),(486,118211795820677),(487,119860593524899),(488,120960709206169),(489,99135754550050072937701446),(490,16577429652),(491,1008923427472744601),(493,140204712665240),(494,9445818460806594298020),(496,118208238657683),(502,1966243),(503,1153061708313092311),(504,14295572627),(505,959376132909736070),(506,846766900100800646),(507,106390084249006641569767504),(508,127007083233413),(509,16577429668),(510,77077913330981370791796898),(511,124826276857160326758129737),(512,77078097766906256881344662),(513,9335137985368415305890),(514,4685981958111478079561),(518,139103389122733),(519,8707908162163903733966),(521,905329639316275336),(522,131406069620886),(523,9408623198495906717853),(531,9408852893622244491424),(537,127556503502996),(539,9445881489758484709536),(541,139103321989280),(542,8855504630001998209196),(543,1148557006153785492),(547,1148557009375207593),(548,7121204409860025983124),(550,9445746393866841956512),(552,9445818456959444263057),(553,1139534413736255641),(555,7859245309593845407878),(556,14295408774),(557,1080987069898621072),(558,1071984270166769830),(561,783716505988866201),(562,968384431541919879),(564,118211795427461),(567,1112516665538052260),(570,69822882403525879189782660),(571,1085494518890553545),(574,9445881522747390328980),(576,126457260212329),(577,139099228053657),(578,131956831944809),(581,1148541614467260563),(582,129757540425861),(583,12617752723),(585,1044951675205812393),(588,127558517072005),(589,140200686117036),(593,14295834787),(595,122060220711062),(598,1013428127551529110),(601,127007083225214),(610,139104798384297),(612,1153060607593291945),(613,106114818875561),(615,3925101313739088712783034078501311690052042784),(616,609136020496080757307890385030),(617,1148536115768320153),(618,628947897159989211547749826710),(619,132506654974153),(620,15571001477),(621,38388006927205648610959430),(622,8892375602350102446216),(623,127558852305022),(625,7121204412059384823944),(627,106390158035981287140098077),(628,16980148387),(629,8892344059557907267743),(631,14295523481),(635,106389051190796770332639261),(644,1080994216388599997),(645,1148541613930717359),(648,869287647755051080),(653,127556302217379),(654,1139534415212847257),(655,14295793811),(656,14295728275),(658,1135030266232471708),(661,2535588435190149223542019976560672),(663,132506722296001),(665,8560329698276810236036),(672,633901772974222057194904617112),(675,122060220711091),(679,132506722255021),(680,2555846082063747991168796903096350),(682,92919471218821),(683,1080973872201539612),(686,68010010381126071458455705),(687,1044941227764793506),(688,138552760541308),(691,16845668500),(696,14161313940),(698,123158724812887),(699,12617719955),(702,905329639316275353),(703,12953469101),(704,7121298999746523054240),(705,140200686117042),(706,68009973514655673512886398),(708,2292179711696774801765023678332960),(709,37782769182087993775857684),(711,631421964366411451708906930366),(713,1108007568553976006),(714,129755862565033),(715,1108009218089869447),(718,609131486950461216205479379079),(720,1108003719121936531),(721,711652314142908550),(722,63473212974265539158703144723340951583),(724,1139534415011520596),(726,1135012671898640540),(727,139101174382740),(728,110513871929497),(729,954873634874400852),(730,8322211925),(738,9372026980363044241609),(739,999917328065134740),(742,16577233044),(744,1076488417469587590),(746,9445881507353758130336),(747,623994323909180582197724250245),(748,596757224676839743214436483208),(749,1108003719121903763),(753,812122821726039217393512292420),(759,117662039613526),(764,9408924951217691918511),(767,131956831617129),(768,633902377990552182424838856854),(769,792729753027289223),(770,1148524020670890132),(771,574474001627545014367587459225),(773,792726454156722281),(774,13208422760010325221414),(775,4204037599480646630904705795870343019765563440),(786,7121231435306550722696),(789,1135039063399170220),(796,127008023060646),(798,871556941372119782221796794399),(809,106389641527147773028458513),(810,42374132432687432042625728914939805858),(819,106113073660028),(821,38387453493358240133808159),(823,9408924972110023606472),(825,633883637647874614081497596063),(826,8892344075503443386521),(827,1044949476249731207),(830,9445872508952139923632),(834,1148550411634614491),(835,5192915901399372249449100794413210),(839,77380144799410121357140121),(863,106389051190801168647921696),(868,123709421158592),(878,1711436585126035516),(886,68010305569537258440245382),(895,1148541614467727495),(898,9408965504507206557855),(900,945894393560867997995703713830),(904,1153061708313116862),(905,633901168695811224612172914893),(919,117111478493331),(925,6494042136800291659911),(926,1153027620096827559),(927,1823994134176776196),(930,14352044320389790793794),(931,126035128795223068785541180),(934,16980123811),(935,1153045214564819104),(937,35062686128491324949266464),(938,123709756711113),(940,14942340130748496445506),(941,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(947,1040433780048076967),(949,3350845),(954,3252551),(956,87971199090823),(957,9076843046387410083975),(959,1085487370991116421),(960,206715098931273),(961,126035128804232467466305562),(962,4280108543696494469142),(963,14610298737421724516418),(964,9408924972108614017186),(966,77077913376038258994585776),(967,77380661380308926490812592),(969,3481969),(973,106389051217824415813804064),(977,8486484173537817460935),(978,9408974489714014150812),(980,900800198816596040),(982,954843394345042004),(986,20771540433842114880613154476613959702),(987,3514721),(988,105562915258500),(990,1134987379439861884),(991,1143994578694602878),(993,3383655),(994,555399311138960866491448108291436992266271),(998,37783470270965980770877486),(1002,9445881521099398504638),(1003,2576175539736601708340871393149008),(1007,74357830281905344559308966),(1008,1035908187637710950),(1009,83572682702980),(1010,1008886589873487968),(1013,35063018219422047592120337),(1014,1080973871933423697),(1019,657604719426961424),(1022,4280108547545120710678),(1026,1153060607929049303),(1032,711654512695975969),(1041,1908937),(1046,1720444882952609823),(1052,1044931881915711621),(1057,206715166040137),(1075,139098422173780),(1083,140203907670214),(1087,76472860093842898354847876),(1089,6973441285741343375448),(1092,8892235973167320187033),(1093,711649014467035166),(1100,711652314142883973),(1101,138003139313814),(1104,106389641527145573804253216),(1106,140204713058492),(1108,106389051208817216625811473),(1110,9408884439714182652111),(1119,761196308224704645),(1121,1040449724912705683),(1126,72543814219048258737258528),(1128,9445881518899099844731),(1131,17047003262),(1136,131954818482281),(1140,1153061709319610556),(1159,74357129229031411410845828),(1171,279805582297411222430007156758),(1173,117660629925973),(1174,117661972889689),(1179,963878632757076101),(1183,1540282755446382614),(1185,572025877991956511),(1187,1148550411231920335),(1189,77077913376038260135559344),(1210,633894821650777291323883446432),(1220,1035941177416278183),(1221,131956831232073),(1227,517249969260299925194123394567616422330397),(1233,116561655111769),(1235,1139531664621723821),(1236,123159665344601),(1238,1720444885033271358),(1239,1720444885033271327),(1241,7708157486397560813708492415868996),(1242,1148524020670759074),(1247,3383639),(1249,3416445),(1254,14093884498193834369086),(1255,1153061708313116883),(1256,1153060609606951132),(1262,1148536116573626521),(1263,3383679),(1264,314474553411877570211213721660),(1265,38388006981251043833643039),(1266,7822108621017824526366),(1267,138003609215111),(1273,1067469668241768532),(1275,869299742987010207),(1280,139650795937950),(1281,9408947493956987871391),(1282,869283249036984350),(1283,1040455223410835663),(1284,9298240007365801320620),(1288,2576168111189302646921681460396064),(1292,13577312605488175251504),(1294,8191322753158112985223),(1295,8560307180278673342613),(1296,3416405),(1299,7121298999746992775313),(1306,945889557857576023181557948438),(1307,7933005284632488460420),(1308,139104396042404),(1309,124826276897696022006521938),(1311,14020088508101261893661),(1312,9408852905719019782279),(1315,84122639433756),(1317,869296994543542434),(1318,7822288786995836600404),(1319,959379434061930644),(1320,9445818439364976648352),(1321,122060220457095),(1324,900804048113533000),(1325,1153060609002799292),(1326,9408979023553701355727),(1327,279808000370424893023302664236),(1328,1573027),(1330,1080948033208582228),(1331,262470492037476332793191841836),(1337,9445881489758954447001),(1341,9408852893621573304462),(1347,1044947826982305928),(1349,1134990675491397717),(1352,106389051208817216626221087),(1353,8892375584755768656008),(1355,88521223381088),(1358,3449209),(1359,86871619854359),(1360,1013428127148482695),(1370,77380144799400223604736153),(1379,117112082866324),(1385,38388006981260940579422296),(1389,132504104542371),(1390,9445881522749001547998),(1393,262470492258846274375257702404),(1399,2535603292888472296343975930331168),(1400,2535603292888472287334577115463712),(1401,9298240007365801320637),(1405,1139538264241840329),(1406,1139538264241840292),(1407,9335160511064274591891),(1409,314473645795076575262272897056),(1410,309519165997544756919495245870),(1412,38388006895682650980876319),(1421,9445818464106941382829),(1422,1148555905367113890),(1423,3514697),(1424,9445602257235269116061),(1426,4706078626515515369947978233716756),(1427,9076816018191838306482),(1432,14094316844858177626215),(1438,900799097895395409),(1439,1139548159443697837),(1440,1022576859644949537476464681022),(1448,1044959372659425413),(1449,10268778631),(1451,1035917534291869828),(1454,1884323),(1461,87971199107207),(1462,118211795779732),(1463,9445818464106941358256),(1464,113260906135695),(1466,13208364209916567248966),(1473,14093884496544566927454),(1475,210015244632123),(1478,1040455223679312073),(1483,869298643609600157),(1484,122060220211335),(1486,1135030266232430748),(1488,91819959591047),(1489,1108003720128938134),(1490,1720444885033213983),(1493,2576175539736011340464121482543136),(1495,120960574890132),(1501,8855446084306689687696),(1502,8043748802220925706402),(1506,1153060609405624508),(1507,118211795820692),(1508,4686036001856426803260),(1512,9445818464106471563440),(1513,38388006927205649147723805),(1519,1013416029299310728),(1520,4686036001856561020990),(1522,16913170549),(1524,1153060609606951100),(1525,1153060609002856636),(1526,8855473099851636269140),(1528,87421443252359),(1530,1148557008704381135),(1531,1148540514217754783),(1533,132504910110884),(1537,130857387614409),(1542,1153061706366836926),(1545,14093884491596093440062),(1547,1148541614467629206),(1549,108202919607636519171989542),(1558,8265145769249046364316),(1561,9408924972108614082722),(1563,954848893111279751),(1564,4612154446119847567377),(1572,633902378211998707192077582498),(1581,123314603042287727034376258),(1582,1139540462862303411),(1584,106389051204313617334009887),(1585,168),(1589,1720444884026662943),(1595,1148536116574019785),(1596,119860593524928),(1602,999917328266420359),(1603,42374213577184149730500987348122329238),(1606,14020088509750529450013),(1607,9408965508355497582782),(1608,106390158035981836896362576),(1610,1148557009039663292),(1611,1040453574143418569),(1614,1004420927289540638),(1618,1135026966690889852),(1626,9408924972110828986569),(1630,108312969494662),(1631,631425591586592153365460287678),(1632,77380144848956864553672879),(1638,77379812613877415105822880),(1640,9371662145907978174590),(1646,77078097884006443927306402),(1657,122408425186410819356295234),(1662,7822068058931142991945),(1665,126455716831366),(1672,1126035162276708530),(1674,126035128817741066922393660),(1675,1044949476249747589),(1677,633902378359595187678180262094),(1678,37782769222625340372484128),(1680,959372834039341206),(1686,106389051190798420002734111),(1687,9408978994411341062297),(1688,140202431144134),(1689,347128892523393005904102419914097005396006),(1690,1144031963700273247),(1694,120960574963845),(1695,720660063086321799),(1708,14093884498193834369118),(1711,9445818456959444811977),(1715,9445881516150320775343),(1716,126457260343401),(1717,77380661294709194334920854),(1719,13577312605488242360365),(1720,9445881521099398504670),(1722,1148536116774953113),(1724,29319845722928921511714845),(1731,936859236700323973),(1733,9445881507354093740240),(1735,119860593524888),(1736,8043649699386536173714),(1742,869282149525799060),(1744,905316444102901908),(1745,4686036001856158359583),(1747,1108003719927685270),(1748,12986944728738130272273),(1752,117112082899092),(1753,1148544913002610895),(1755,1108007568553951367),(1757,999917328669073543),(1759,1139543212446990500),(1760,933444573054567718107344601165),(1763,67705712652168438530211936),(1765,58337607564905675761115289),(1766,8560081976655523029127),(1768,1139528917520589001),(1769,74357129229057803783684231),(1771,110511657263254),(1773,71939646596761015184359593),(1774,1711506404651393116),(1775,1135039063399170237),(1776,1108007568822427783),(1777,702645113142878293),(1780,9408852905719624155286),(1788,106389051217824415410806801),(1789,131957436235919),(1792,9371954918371362455710),(1800,111225344864159682557190192),(1802,1008926177124515936),(1804,1148557006153965730),(1805,106113677393950),(1806,1139532215585317016),(1811,869283249036984348),(1813,549710364806472495737670254724),(1814,74357498236005668642668679),(1822,869299194304921649),(1823,8301904120816382148741),(1824,124809201172684),(1835,287236245105972004129664663569),(1838,1157565304919687264),(1839,131956832010345),(1840,12544673229832528240660),(1849,119861063303365),(1852,13577312605488510795849),(1861,9408978994411810865312),(1879,702645114417979425),(1880,9371657643955940237345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2592375 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc48b808711c9 0x66427540559096 0x16f411880348107 0x10f414c408583aa) (w 0x2ebc04281d7091a 0xef41ba8457066e 0x17d41d786a30d4e 0x1cbc25181d9076e)) (q (w 0x3b40924085869a 0x11ac042838b009e 0xd341d783b70bd6 0x13e39784a303b2) (w 0x2492042c3df0a4d 0x1ae43f887b71922 0x1aac17589190972 0x10740448561010a))) (q (q (w 0x1cca043c5ef09c2 0x17bc044808505d6 0xecc2ef80870e16 0x10d420584070812) (w 0x51c1d083df0472 0x11b423581d9009e 0x128c34c869f0d4e 0xd34188872f069a)) (q (w 0x390430e840e809f 0x10d409940878a4e 0x12641e240ff801e 0x85c351823901fe) (w 0x128c0798a4f158e 0x4ce1a6851f0bea 0xeb4243844b010d 0xcdc1df83c50672)))) (q (q (q (w 0xd3428f85f50946 0x110433b40878266 0x1a8c1be40ff81fe 0x3fc04341338932) (w 0x21e2fa8133069a 0x7ea07fc04f1079 0x14407f85950ce2 0x4cc1e58677008a)) (q (w 0x17d4043851f0946 0x19463140ff869a 0x3fc0a3c3b300cb 0x128c09980870796) (w 0x21e1a685f50a3e 0x1a7436682ef1c29 0x4ce35586d681ff 0x53e3738cc106a9))) (q (q (w 0xe720e4cddf0535 0x21c5e383cd01c2 0x1f0c5ba849683ab 0x14d43188365137e) (w 0x26fc29b8a348463 0x14dc0a542eb93be 0xd96133859a85df 0x19821bac42b07ed)) (q (w 0x43408f437d8842 0x8dc306438b80b6 0x277c3e1862f0476 0x8de3f787930fce) (w 0x12942cd87130f45 0xdc08143a18d3e 0x1a2c59880968207 0x191c19243ad8c5e))))) (q (q (q (q (w 0x4ec1b24325977a 0x20209dc55b0e32 0x16ca1b2c4790066 0x5b21dfc365009e) (w 0x5b61df884b0112 0xefe402844d0a81 0x12b46c785130991 0xf2e39388050a3a)) (q (w 0x1a842ed82af10fd 0x894250849f0736 0x89605087270b22 0xabc10d80bf10fd) (w 0x8942cd85130096 0x70c050883d0796 0x14741df880504ce 0x20ec046872702da))) (q (q (w 0x2262046c16d0a3a 0x1304424416d800a 0x70c0cb894c8387 0x8962298c628387) (w 0x1322157c5df0925 0x318c2d487270a1e 0x156450383a08737 0xb621d0c69f0d2a)) (q (w 0x226a16cc0a10e4e 0xf3c19b890f0dda 0x188c05280090026 0x1a5434f83a105b2) (w 0x28404683b90de6 0xb663938805044a 0xe8616c85910875 0x4c1e781131c55)))) (q (q (q (w 0xa621dfc00f0012 0xf1407c81c1037a 0x6f614485ae81f3 0x6f405f8bc50951) (w 0x1c9c1d080a108e6 0x3e44f38be88383 0xe6c23c80a10382 0x144c1d083bf0a2e)) (q (w 0x894393880505b2 0x72c14d40f9811a 0x1054138867c8383 0x10e407c800702da) (w 0x89404683a1077e 0xb642898727100a 0x3e40cc843a81f3 0x33c1d6847e81f3))) (q (q (w 0x5c1d184c5109e 0x1f9c51087c313be 0x215433386b90fd2 0x3e463186ad055e) (w 0x28436a82d909c2 0x8941cd819708f2 0x18b420d408d811a 0x2341b2839a81f3)) (q (w 0xce019813f011b 0x2db205ec0bd0b69 0xafc1b1413f8046 0x133c15b80c282db) (w 0x65e58e860e8187 0x17b404d87670abd 0x17b415bc2f30333 0x5cc059887a85b3)))))) (q (q (q (q (q (w 0xbce21888a88167 0xd9651089c31365 0x175a197c377065d 0x193c18241bb8376) (w 0xe6e0e68c62860b 0xe861de83c70a45 0xa54163828f0775 0xf4427783a7066a)) (q (w 0xa3e07682a90666 0x13341ea80a10a4d 0x6ac0228b991746 0x4343bc81251a42) (w 0xf4419983e501da 0xaa41ab828e8553 0x6ea147c02d0666 0x19242b281f50bfa))) (q (q (w 0x1c3c328824f0c9e 0x7f463141bb8e1a 0x261c5e485df0553 0x54c27f84c10376) (w 0x26418b830d0636 0x1a8414d82bf0142 0xd740eb89510d36 0x1c0948e270116)) (q (w 0x318a045c96101d2 0x22e002808b0682 0x6ee07481d70535 0x22e147808b0059) (w 0x3a40458e3f18c5 0x13844418a508117 0x14b4228859f00f6 0x1ee39481ab17c2)))) (q (q (q (w 0x177c2f2852f0fc1 0x2f4c00a43a7873a 0x1ca45288157057e 0x318c1d384c1073a) (w 0xf843d6851d02a6 0x81c5ab41578356 0xc1c2ad808f0936 0x6ac1f0839d0e52)) (q (w 0x1ea455a8c62840f 0x1ca410387bf02ae 0x55e0d583e1073a 0x318a103c2950535) (w 0x1f9406d83ad86da 0xa3c016808b02ae 0x15342a28a668117 0x370411b82c10586))) (q (q (w 0x210c2178bc915a6 0x1af427f86ad0982 0x239a0abc62f0bc2 0xfc0ab89510afa) (w 0x20a4502897f001a 0x318a0abce27034e 0x10542ee83bf83ca 0x3dc1c184d50d46)) (q (w 0x4340ab897d0d6a 0x135207bc6f50322 0x1bd435a83830192 0xe0e2098c6282af) (w 0x2a743c0895100c6 0x129c29689af1012 0x55c4be8a05001a 0x25840c880f71306))))) (q (q (q (q (w 0x277c2d243c7821a 0x1f9c17a82c10586 0x1e042f28bc909b6 0xd6c1bc89510982) (w 0x260c0ab897d078e 0x43401f84ff01ee 0x25847138a050322 0x2fa470089e681ef)) (q (w 0x55e37a837f14b6 0x226c17b8c2d0771 0x1c940ab82c1894e 0x138a0abc0a10dea) (w 0x1140288c63039a 0xcfc03e42c3801a 0x9743618a6709fa 0x1fac37e86350c6e))) (q (q (w 0x1bc430882f50cc2 0x14b417b882d185a 0x1e4c16184a71136 0x210c3f387ef13be) (w 0x55c4c1842f0bce 0x1ab44bf89510982 0x1f605086f512c2 0x318c0abc0630545)) (q (w 0xfc07b815300fa 0x28140c88a97021a 0x1f60d388291c4e 0x2841c083eb1929) (w 0x18c006838281ef 0x93c12a805280c7 0x26418d830d0e1a 0x342b88293023a)))) (q (q (q (w 0x2d4c09240538d4e 0x160c34342558522 0x1fa419689831cba 0x86c067847f1442) (w 0x2544260805304aa 0x3dc0a984ff00c6 0x15ac353845f0472 0x34253889b0956)) (q (w 0x36443598e270d5a 0x43403e8987025e 0x318a005c9610016 0xb0c005405384c2) (w 0x2e147802d0116 0x25f4031c01718c5 0xa6a11cc5e500fb 0x180c63142558736))) (q (q (w 0x9865a9811e84bb 0x1892031c46500c5 0xa440f38c6300c2 0x3413080630132) (w 0x28fc3ae4063821a 0x3444e1873f191a 0xcb42c587e901a6 0x2f244c3808f1306)) (q (w 0x54c438823509fe 0xafc05082950132 0x1304356897f007e 0xc7c0a68c6281a3) (w 0x18c4be85e501a2 0x11944a88037001a 0xaec4c1403792c2 0x28044d6870902a6))))))) (q (q (q (q (q (q (w 0x12bc2968707130e 0x138c35381db00a2 0x84c0e284cb07f6 0x1f9c3e189df0136) (w 0x1840a683290d72 0x1304356810d001a 0x318c176846512a2 0x254411c803700fa)) (q (w 0x972031c96108ca 0x2c01b8063048a 0x18e016828f0116 0x2f242ef8dcd18c5) (w 0x26d412584ff130e 0x264185815310e2 0xafc050829505a6 0x2544260803700c6))) (q (q (w 0xb44b0800b08ca 0x2e045800d051e 0x43400581ab16d5 0x21f2005c02d0116) (w 0xde4ae88331872 0x81a031c6a70435 0xa2414b407d81ca 0x5c2068c0db0117)) (q (w 0x32f41d7417185a6 0x76e08681070b8e 0x56623a81590739 0x5fc0d38cfd0ea5) (w 0x2cf412841e78d56 0x22340b0895c840f 0x38e39280e28473 0x1fa0dec0db0379)))) (q (q (q (w 0x16c03383090122 0x2a202dc1a70006 0x45c1d08241185a 0x3a2c1c080f71a5e) (w 0xfb435983d7087e 0x47c063820080cf 0x7c414386cf057a 0x7144da831f1496)) (q (w 0xa540ce807d0382 0xe7203fc3ed01ca 0x246083810d117e 0x14b42b788111a39) (w 0x1ac1b6839c818f 0x246048811f00c2 0x15fa08fc3ed0b01 0x7d402884af0d4e))) (q (q (w 0x126c3838313038a 0xc6439d41f18d66 0x7c408f80990522 0x36c1ce810d00c2) (w 0xfb421b809101d2 0x2a7415786b88123 0x268c103858d0f66 0x7c61f68412823f)) (q (w 0xb4c3a981991cbd 0x268c10383ed023e 0x81e0bf86ab023f 0x81c0f8c07703e1) (w 0x1fc0b98091034e 0x15ec1eb806702a6 0x1dc288841280cf 0x294c082407f871a))))) (q (q (q (q (w 0x1edc2c3852d07fa 0x23c35c817f0fe2 0x177c2f88173037e 0x734549807d03ea) (w 0x111c0a986ab04ee 0xb4033807f1346 0x2c2bd8c6307ae 0x13c421683c88123)) (q (w 0x1eb43fb888b074e 0x6fe4d186ab0f52 0xe2417c86cf0fa9 0x16840978da70286) (w 0x41c23983bb013e 0x18403881bf0022 0x9dc53986b30122 0x1fc22381530e3e))) (q (q (w 0x2c2bd83d700ce 0x31a048c02d18c6 0x2ec54981730bbe 0x72c0358397013e) (w 0x268c048800702e2 0x19c223815300fe 0x15ec63183d7005a 0x17dc54940678016)) (q (w 0x24663181cd18c6 0x6f439283370581 0xdb40df409f8e9a 0x47408d809f02a6) (w 0xf5c03f819d0322 0x1c403580610af6 0x222c1d38160813f 0xbc43df87ad0f52)))) (q (q (q (w 0x1841eb807f007e 0x19c631809100d6 0x31e0a9800b0af6 0x46e10180e50891) (w 0x1ea43fb83a71871 0x46c178811d802a 0x184005807f018e 0x318c048807100d6)) (q (w 0x8e44a6407f82a6 0x1fc3a680e2818f 0x318c005802d013e 0xae203fc09100ce) (w 0x39414a819d0752 0x13842bd872b0166 0xe7408681b88123 0x27e0de80a10382))) (q (q (w 0x60c33582dd17d9 0x25a4436888f0856 0x5c439411b92da 0x14fc17a89df1826) (w 0x21f443c885b0fce 0x28408d84f31086 0x13cc43540179346 0x13cc2ab4143929a)) (q (w 0x50c4d1811b002e 0xa4c4d38dca802f 0x28404d81cd1496 0xfb409882db002e) (w 0x15ec1eb809109c2 0xf5c00b809082c3 0x5e0c8819d0af6 0x5c60e082011b41)))))) (q (q (q (q (q (w 0x5c407481570739 0x6f40b0801702af 0x15ec1eb80910142 0x6f40508156802f) (w 0x1ab408d8a588123 0x15ec1eb89a3023e 0x6440d383a30237 0x28400b817f033a)) (q (w 0x204408d41578122 0x26c02d411b81ca 0x28408d8275063e 0x3a41ce80e50af6) (w 0x3bc119405b837a 0x372c0e2862906c6 0x16c0a680a107da 0xf5c0488157013e))) (q (q (w 0x16e00b83ed0af6 0x47a048c3ed0299 0xf5c194817f034e 0x3ac4061409b8af6) (w 0xe544d180c7113e 0xdc36086130c2a 0x2f2436d86dd133e 0x1fc44e187b71bba)) (q (w 0x1cac1f686b90fd2 0x397c4d186ab0af6 0xb4c04c8199046a 0x73403e809b057e) (w 0xfb41eb803f0122 0x1aac2bd872b002e 0xfb42be805b02a6 0xb4631806700fe)))) (q (q (q (w 0x1841ce400b8016 0xde3538292802f 0x134202dc0e50715 0x494012806d0ae2) (w 0x34fa001c0e90006 0x18c2554025834e 0x18e0868125008a 0x1abc51f8c8d005d)) (q (w 0x19e350821a805f 0x1b64b08539111d 0x1af469a80b31605 0x318c1eb896080fb) (w 0x261c449894300ff 0xf5c63140918016 0x27e0b385788137 0x2932061c1ab05bd))) (q (q (w 0x368a063c8d70786 0x25b44b484bb0bce 0x5a077c94d111e 0x5e5ef83f10292) (w 0x2e1a077c22901dd 0x5e40cc8b0517da 0x270c4ef83ff09da 0x179c3f487e71792)) (q (w 0x25b44b484bb065a 0x55411483ed129a 0xfb404c8235002e 0x124401f87210e52) (w 0xb4c14a82bf0016 0x30c12a80a102a6 0x8a4005401798c6 0x146c66680988237))))) (q (q (q (q (w 0x253425d807a823f 0xdac1f880c701de 0xb4c0058491022a 0x6ac2aa80a102a6) (w 0x13bc4f2407b85da 0xc9c03d816913ee 0x73408f85df03e6 0x1de409481230aaa)) (q (w 0x5c08d81ab05a6 0x5e12a80c318c6 0x22d43d683a70139 0x44003800d09de) (w 0x30c6318017084e 0x47200bc00b0356 0x155400888c100e2 0xa5421b87790252))) (q (q (w 0x1ee12a80a102a6 0x1c006811d1181 0xe9c3d440c38022 0x10cc49b873b018f) (w 0x2742ef81cd06da 0x30c04c800b0922 0x1ec0c881a7062e 0x9540508153052a)) (q (w 0x303422a407b802e 0x9cc3248b6f0cfe 0x2642ef88e1072e 0x1ec04e849b0002) (w 0x95416382d30016 0x318a000c6f5002e 0x5cc295407b83e2 0x15f4308841d11ce)))) (q (q (q (w 0x26432486790cfe 0x2840a98295057e 0x177c00584911352 0xb4c24d832702fe) (w 0x3be2598b5c8187 0x27407782730185 0x11e4357800100f6 0x2840a982c70016)) (q (w 0x637a801704aa 0x1ed203dc4ef1171 0x5cc08086ab1352 0x12444b0806d111e) (w 0x54c14a82bf0016 0xc9c0bf809b0142 0xb4c4da801714e6 0x30e12a800100f6))) (q (q (w 0x224c43881811051 0x292c631411b9022 0x1ec06182c7023b 0x265a000c2550002) (w 0x30e27c86dd054e 0x1ec44e186ab0db5 0x5cc35e853702ca 0x26c436896d104a)) (q (w 0x54c14a82bf0016 0xc9a03fc07f0142 0x224c70d89f7023a 0x261c43884ff13c6) (w 0xb4c14a82bf0016 0x1abc32c83ed058e 0x54c00b800100fe 0x1b6a08ec2550142)))))))) (q (q (q (q (q (q (q (w 0x13c435786bd0076 0x14d407880ca8077 0x18540e8801d0eb6 0x288468a86c10f9a) (w 0x61c3d88af10a56 0x21f441982f30862 0x12c4278803b1332 0x1fc23086af023a)) (q (w 0xa5415f800b007e 0x400b80a102a6 0x19641f68099046a 0x35e444f401d84aa) (w 0x1af44f0403b90fa 0x12c42788d350076 0xee35784610922 0x21c444984ff13c5))) (q (q (w 0xee357803b130e 0x1ce09480730ae9 0x25b41c8818300f9 0x1cc63183d710da) (w 0xd7c176803b0122 0x7405181a7072a 0x2c248865907da 0x2840a98295057e)) (q (w 0x76000801704aa 0xee0d380710251 0x146c339407398c6 0x2c04e85df18c6) (w 0x64412a82c705a6 0xe34470814a80fb 0x4dc4c888790a6e 0x292c134899f1306)))) (q (q (q (w 0x1ec04c89f7064e 0x2c01f819100fa 0x54c16382d3052a 0x400b82550142) (w 0x26c0b9401d803a 0x1aac14a82bf1756 0x2c25c80a102a6 0x13e408087b480fb)) (q (w 0x12e403e887d113e 0xafc00584911a6a 0x2840a986ab052a 0x405081530122) (w 0x5c039801d0236 0x242000c255052a 0x95405081530dea 0x5c04d401d802e))) (q (q (w 0x239c0cc897c80e7 0x1cc4b0809d0bc2 0x230400e89871cba 0x5c12a82d30016) (w 0x1cec08a401d8002 0x124409181cd06da 0x26418d83190016 0x954000871f07da)) (q (w 0xec408407d98c6 0x48c0b980fd0f6a 0x1aac25c8c6307ae 0x124400e807d1a6a) (w 0x54c14a82bf0016 0x418d80170142 0x376c4b1401d84aa 0x1274316835b0b86))))) (q (q (q (q (w 0x1fe44df82eb127e 0x3f45e486db0bbe 0xafc1eb8d9d02e6 0x5c16382d3052a) (w 0x1aac29b86bd003a 0x12e412a80a102a6 0x36201dcc630016 0x418d8d9d0aaa)) (q (w 0x1f600e828304aa 0x27403581cb0c15 0x1f438f896d19a2 0x5c00583d71b3a) (w 0x7412a80010632 0x20e201dc03b18c6 0xc640028c630682 0x371c6ce407d8bbe))) (q (q (w 0x27403e8c630506 0x7401d807312c2 0x95400580170002 0x375c3c28a588003) (w 0x27344f283850542 0x1f0c4ef8ba51706 0x1aac076822901d2 0x5e31785e10d7a)) (q (w 0x2e4030841314b1 0x178400b87e718c6 0x1aac1e081ab0756 0x2c114822502a6) (w 0x1a3c04f40178002 0x152c3fe8a590cea 0x1ca4041888f0202 0x124437a801714ca)))) (q (q (q (w 0x1aac0d583ab01ca 0x2c114822502a6 0x12442c2800101da 0x2c1d5800101da) (w 0x61c08c40178356 0xee1d585b0803b 0x964215806d0b11 0x18444f9817f0322)) (q (w 0xbec70c832109c2 0x28438d8381192a 0x5c4b083ab02a6 0xec52c85e50016) (w 0x249a036c00101da 0x25a444780fd0306 0x20940478bf1004a 0x1b427c8c3903ce))) (q (q (w 0x12dc1e08a470756 0x3b4005801712c2 0x401d8a590bca 0x37e45a087ae804b) (w 0xc84447882505da 0x38c1388191034e 0x52c0a980a10e4a 0x25b4202853714ca)) (q (w 0xeac01f85e5004a 0x296425b8965148e 0x407689610076 0x2a4a00bc00b002e) (w 0x35a4012c061039a 0x1ea404e85df1cbe 0x406d80e90016 0x179400b803b0b82)))))) (q (q (q (q (q (w 0x5e0058017013a 0x318c01285331cbd 0x3b4074838d074e 0x962ef800101b6) (w 0xee6318061056d 0x318c01d857d1cbd 0x36c07483ed073a 0x263a01dc5df0002)) (q (w 0x9ec047882b003a 0x5cc6bc88950322 0x33c4be887312a6 0x5c00080ed01ca) (w 0x8a425a84610b6a 0x222200ec00d0016 0xec00e8c6303ca 0x4245b5401d804a))) (q (q (w 0x50c6bc888d0322 0x39400e831d12a2 0x12d4230800101da 0x760058229004a) (w 0x1dc0fe82911b95 0x318c28d8277031e 0x31c0b98d791116 0xec00e87e5002a)) (q (w 0x3940748229096a 0x118400080db01da 0x2742ef800b0b6a 0x18416c400b8016) (w 0x5c4b1807b18c6 0x4076800b0782 0x2e073818c8003 0x56200ac1f918c5)))) (q (q (q (w 0x19fa00bc4911186 0x19043378c33080e 0x762f4871f10ee 0x3242f48b6f1c29) (w 0x22b434e826c804b 0xfbc012403b8ad6 0x2304619871f0c82 0xbf43c48092804b)) (q (w 0xdcc07f40619182 0x9446085e9003a 0x1ac4030870d0d3a 0x1f5a00ec71f0c82) (w 0x902012c61309ea 0x362a030c5650ad6 0x2b6c631406d8e3a 0xcd2039c39d066a))) (q (q (w 0x13a4039c07314c2 0x42c200407b8f7a 0x112c133407d8d66 0x1ee008807a80ff) (w 0x199a041c00107b5 0x1b4414540918002 0x26e2b68dba8127 0xb5a04fc6b301d5)) (q (w 0x15ac0f440a38d66 0x32e17e85f8818f 0x92206cc74d0725 0x12f435f40db810e) (w 0x39e35780fa81c7 0xb52075c3ed0415 0x1aac56940f18d66 0x3fe1f6838681f7))))) (q (q (q (q (w 0xd92080c4bd06e9 0x1ba40a741098d5e 0xd3c05b8066822b 0x9ac63140678d42) (w 0x4661378c62816f 0x318a08dc27518c5 0x17dc631411d84ee 0x48e2f68c62823f)) (q (w 0x318a0a1c5f118c5 0x9e463141498be6 0x5361328c628297 0x318a0a7c26318c5) (w 0x1dc631407180e2 0x1ae0358c6280ef 0x318a034c06918c5 0x784631405d80ba))) (q (q (w 0x55e0f18c6282ab 0x318a037c06f18c5 0x7d4631415983ee 0x5960fd8c6282c3) (w 0x16ea0b3c11f0739 0x1cc19d81698736 0x1dc1d9407382ce 0x244c027891482cf)) (q (w 0x5ce08f816882e3 0x190426f83370ba5 0x50c3df833b073a 0x1efc3588179873a) (w 0xc0c327858e8303 0x4640a68212831b 0x1a7c01881c6831f 0x321c0bd81770d3a)))) (q (q (q (w 0x42c359856f036e 0x5741da41778312 0x18c41be417b80ee 0x6461cd81ee8313) (w 0x9020ccc86710ad 0x314489419d8a02 0x86468b8072818b 0x17ac2d5810f0816)) (q (w 0x43e1bb86b51806 0x11720d3c0011231 0x2c20d5c37b077e 0x5941db8b7107d2) (w 0x110c1de815d0296 0xaa20b2c1b30163 0x75c5a841b78296 0x21320dcc1230b56))) (q (q (w 0x3a41ae41bd834e 0x7062398a36837f 0x4fa0e2c0451745 0x1040e24027804e) (w 0xaa46818014827f 0x71e08c82a8838b 0x72e30983d30265 0x820e6c069036d)) (q (w 0xf7c16440218d66 0x188c47486eb06aa 0x19241f741e18d8e 0x1acc0f0835518f2) (w 0x8645280210662 0x1ee003800d00f5 0x6aa0f0c1d30935 0xaa20d5c15d0c82))))))) (q (q (q (q (q (q (w 0x554021821303a6 0x2dbc0538ca483c7 0x19040a1878d07de 0x19fa0f2c0dd023a) (w 0x15fa0f3c647014e 0x15ac18a80bb0d42 0x7a604786b30c8e 0x5820f8c6050641)) (q (w 0x1cc0b18155027e 0xa4c07a86a1050e 0x2840f683fb0536 0x1a746df413f823a) (w 0x50c0ab87de82c7 0x7646c3807283e7 0x1ca0ecc473143a 0x26004800f0026))) (q (q (w 0x2452007c5130a06 0x29c0ec4013811a 0xb140078419054a 0x1ec09d82090ab6) (w 0x111463c40a78daa 0x6ec2bb87b88277 0x4545f58dbe83b3 0x1b5403d811f0736)) (q (w 0x188408c868080f7 0x251c09d4115823e 0x9f2036c0a300da 0xe6c2df41198872) (w 0x1bfc146413b823e 0x7120fac6b30ab6 0x1dc1bc84dd197a 0x122c225815d02f6)))) (q (q (q (w 0x39cc30f813a83ef 0x252c58d824283f3 0x8c03c41fb8c82 0x27c0c282408047) (w 0x6160d6821480f3 0xc5203cc2e700f1 0xfcc4ba850b00ce 0x164c0fa86ff0822)) (q (w 0x19e2ad86b308d6 0xfcc2448db10339 0x6b60f18158833b 0x1e345b784390011) (w 0x19043428143023a 0x7f61ee800883c7 0x96405a81b50159 0x2b63168dfb1432))) (q (q (w 0x13cc37882d110c9 0x74c2dc40b589c2 0x8ac15441b58c52 0x268c0de4201844e) (w 0x81e1cd84828407 0x24520afc15f12a9 0xc0c05a42099256 0x21940c481770c22)) (q (w 0x1d4c26384f30aa2 0xfb437a88cd01c6 0x1b1c72f815f0922 0x244c490842b1236) (w 0xe6c0b040b5910e 0x5de2b3870a81c7 0x626279820710c9 0xb94432805b03b1))))) (q (q (q (q (w 0x194c0bf8183103a 0x10ac35681890ea6 0x16e42187f10f6e 0x1c405680e502ed) (w 0x60c40e839b10ca 0x1d4c329852d02fe 0x1ccc0a984f10202 0x10ac356891b00b6)) (q (w 0x1fc43db86b31242 0x244c42187ef0f26 0x3984206405b9cbe 0x74c14d8363019e) (w 0x5fc643830105c2 0xfb436380b50312 0x1fa451086b30d5a 0x1fbc3c987f10f6e))) (q (q (w 0x327472f89131086 0x16c443810b0dea 0xc44e7807c80e3 0x8140a281751bf6) (w 0x18046b5846301a2 0x13c43a9817f0736 0x1c43998153013e 0x16c4438c9d0216)) (q (w 0x248410486ad0856 0x80c37a89151226 0x69c01f8e5f07da 0xcf410e40319082) (w 0x47c1cd84330536 0x1c6035807280b7 0xa040a681ad0552 0x34408f80e508c6)))) (q (q (q (w 0x1c5c010407d8736 0x179410488ab0062 0x2a42010c9131236 0x5b42c540b5883e) (w 0x16c43280cf143e 0x80c08f839b00fa 0x1fa42f288ab0062 0x244c48a891b0f02)) (q (w 0x246442080211246 0xe6c08b85c68043 0xb142ea8411082a 0x156c0a98719039e) (w 0x48403881288063 0x16f202dc0e5033e 0x33c19e861106ce 0x13fc2c587470dba))) (q (q (w 0xc402d88650736 0x130472f88410916 0x1e043f489c30ab6 0xe6c01b40319236) (w 0x122c0dd80730dfe 0x1b2401882bf1082 0xc648a89130042 0xde1568a5d001d)) (q (w 0x4640cf874f0011 0x1c62ad871d0146 0x44003800d00e5 0x3600782ac800f) (w 0x1acc2ad871d006d 0xf941f5813a8023 0x1b400880710a52 0x1b2445580310146)))))) (q (q (q (q (q (w 0xc8a008c8410042 0x42010c0b70936 0x14c0cb40318002 0xde18f8259016e) (w 0x105a036c6f50121 0x62c18f80b700a6 0x1b4008407185fe 0x33c08180de8203)) (q (w 0x60c41a82950536 0x2154215839b0ea6 0x1edc05a87e91442 0x13c435686b90fe2) (w 0x1ae43f7879302be 0x2d6423884d0d5a 0x8d406981df005d 0x26401e8d33106a))) (q (q (w 0x5fc01b82bf052a 0x10ac17f856f0ea6 0xfb43598855106e 0x1ae43f489c3007e) (w 0x1e4c0af84f10d5a 0x213435686b90fde 0x213c1018847016a 0x4472f80310202)) (q (w 0x47c1cd81fc805f 0x1c7c08e883b03d2 0x4401780310146 0xa540108328805f) (w 0x215a010c721034a 0xc6046872100f2 0x1c2c08985d11bd1 0x1a9c1448c37143e)))) (q (q (q (w 0xa4c1b1829b0d42 0x234201bc55b0d66 0xafc16986db0936 0xdc3508150807b) (w 0x13fc1cd803d0526 0x1ae43f489c3106a 0x70c01880210d5a 0x156c72f872100f2)) (q (w 0xc6008802f0d66 0x30dc082802302c1 0x74c0c2832103e2 0x1c84000802105a6) (w 0xc405d8011023a 0x44017855b000e 0x2c743168c8e8047 0x96405b80531c22))) (q (q (w 0x4424402f863e 0x8e01180110063 0x397c01bc09d1095 0xf600880010046) (w 0x196402a84810139 0x440008023007a 0x4600880011092 0x6f2011c4231a59)) (q (w 0x1c64053403d897e 0x29e2b2824080f3 0x41c0e281d700e5 0x74c0e340b5821a) (w 0x277400181c08177 0x1acc107810b09a6 0x1dc05a81268007 0x4061b4892281a7))))) (q (q (q (q (w 0x11ec36d812d0685 0xe404b868901ce 0x219451f8c8d14be 0x1dac3b787750336) (w 0x1d143c3852d103a 0x318401186530f8a 0x5fc44388a10b0e 0xe3442081310006)) (q (w 0x246c455891d0d66 0x27408084f10cb2 0x1fa44e18a21007e 0x1fc43db87e70f86) (w 0x246401e86ad0d72 0x3940b285d88047 0x2d40018125025e 0x22ac420807701a6))) (q (q (w 0x44011892102ba 0x1e40b740238412 0x290403940398022 0x1e624580e9022e) (w 0x7ac116827f02c1 0x6ec1d285ad006a 0x166403981db03ae 0x49400c810d016a)) (q (w 0x16c0d4807901ae 0x210403b848b0262 0xe4008855b0d66 0xe201ac0230cb2) (w 0x16e003801101b6 0x4449081f71081 0x1414192800880f3 0x1c746af80070a2a)))) (q (q (q (w 0xd403c40978ab6 0x1214011c2090046 0x39405a8124806b 0x8c2ef884100ee) (w 0x2ef40bd40798022 0x4bc0d9844f0162 0x1dc00180d3016a 0x8c2ef80791082)) (q (w 0x4437a80ef006a 0x4bc2d182988007 0x12c294822f0b2e 0x4545fd80f11892) (w 0x25c22586b30736 0x7dc2ad871d1abe 0x44001805b090a 0xe00380230bbe))) (q (q (w 0x210201ac14d0551 0xa4a025c00700fa 0x63c0be838f0562 0xaa402683010092) (w 0x7145fb80bb002a 0x35e4420888700ee 0x12c4328461000e 0x1214278839b17f6)) (q (w 0x91c48b89191246 0x8c2ef8011007a 0x245400186c90006 0x5402881c48007) (w 0x27c47480088047 0xae1f6871b0056 0x1261f288230b6d 0x202025c11b144d))))))))) (q (q (q (q (q (q (q (q (w 0x28401540518452 0x28dc63b825e8057 0x5a424c86a70692 0xa541b1848f0526) (w 0x16e1cd882307da 0x1d608d80750551 0x1e67578e57101d 0x1d442686ad0166)) (q (w 0x208c1cd802b00b6 0x4008838d026e 0x1c2015c03d0006 0x17fc015405b852a) (w 0x122015c0030002 0x1a74120859b07d6 0x27c00c813d00fe 0x1c84010855b0072))) (q (q (w 0xc00886b30056 0x17fc00080368033 0x6600180190002 0x6600c80310005) (w 0xaa40ac806503d5 0x78408e815d0196 0x8638f811d0642 0x2422785690361)) (q (w 0x359c5b7867f17a2 0x23c04c87a50c92 0x284000871f0f1e 0x57408e8021052a) (w 0x1c00880030032 0x24842f382088007 0xd4400b40119226 0xddc0a4807702ce)))) (q (q (q (w 0xfe200cc639077e 0x11c457f818103ae 0x2bec0da80090426 0x55c1df85ab0292) (w 0x2a1c12040218c72 0x52403b8d31018e 0x7fc19c402b86ee 0xcbc60b821f08e6)) (q (w 0x1dfa01bcb8d06ee 0x1dc30380171a62 0x190415a81ab0286 0x5e65a86a306ee) (w 0x7ec45684450011 0x1c742ad8d710d3a 0xec00440398d0a 0xee320871f07de))) (q (q (w 0x211a01bc149006d 0xa6a024c8550bce 0xe6c2dc8a1f0dca 0xdcc01040718b56) (w 0x52435886f50b56 0xf9c0e44021800e 0xe6c2dc85bb143e 0xa5a040c5ab0246)) (q (w 0x7cc50f8213050e 0x1c2d580af0736 0x29c23e40978286 0x1c44568a1f15fa) (w 0x1c62d581230736 0x54a04fc2870525 0x1c6001802b00e2 0x94c089818d0425))))) (q (q (q (q (w 0x11c46f080a9000a 0x2bf412083590aca 0xe6c0da85bb115a 0x48c35880070b56) (w 0x160b5800300e2 0x1c6032806f0301 0x5ac00180210009 0x184419e8108800b)) (q (w 0x48c1cd85b902d2 0x13c419687e90b56 0x244c01588408043 0xf400189210042) (w 0x1c12002c919000a 0x8635881f30d3a 0x1ac404b80171081 0x245a002c003000a))) (q (q (w 0x80200bc0050b6a 0xf9c315884100ee 0x16ac1cd85b90b76 0x5c36a80110292) (w 0x25a002c0050006 0x602008c0030d62 0x7cc1b98213035e 0x2bc1cd84d707f2)) (q (w 0x50c35886f50b56 0x4600380110356 0xa6a002c0050006 0x16ec50f83e70a12) (w 0x16ac091839b0b72 0xae0018005002f 0x16ec1b983e704bd 0x5242d5839b0b72)))) (q (q (q (w 0xea053c02b06ee 0x1c7c320814316de 0x14053803b823a 0xa2403840a78006) (w 0xf9c315857f0402 0x16ac1cd85b90b76 0xac03686d50292 0xae00180050dea)) (q (w 0x28840f880cf03a1 0x163429587b1057e 0x79420e861109e2 0x1543c6867902fe) (w 0x50c00e808f01b2 0x196408e871f0c82 0xf400280a70056 0x1ab400186b1000e))) (q (q (w 0x1c645fa800c800b 0x202006c55b0d62 0xc002800d006e 0x4400286c9000e) (w 0xdc00b400d8006 0x34390805103c6 0xe0018007000a 0xc0c04a814f04ad)) (q (w 0x377a002c64f02ae 0xc448a400d87ce 0x1c2a001c0030023 0x1a841438cbf060a) (w 0xae1b18a1e803b 0x2c9a018c0df0479 0xa540184037850e 0x1b9c03181388063)))))) (q (q (q (q (q (w 0x1ccc01ec3d101da 0x5da028c0030d66 0x164c6db8411197a 0xf941d680610482) (w 0x14419983d101da 0xc23586b30146 0x374a028c003009e 0x14442040558222)) (q (w 0x186283800880a3 0x1acc10683310596 0x56c013812880c7 0xf94293813900e6) (w 0x3b40518db7075a 0x11ac359833307a2 0x2d740318841004f 0x12ba036c00300a2))) (q (q (w 0x1ca038c989009a 0x1bfc420848b08d2 0x146001846b00a2 0x2dc029849b0ca9) (w 0x114071408f800e 0x38a022c3891312 0x11425780710082 0xbfc0568714812b)) (q (w 0x30e418d880f00d2 0x159c14d88351a36 0xe7408981d700b6 0x12bc04a8459075a) (w 0x11ac359808f008a 0x1bd40488e5f0006 0x2154426842b109e 0x16e0038001108e)))) (q (q (q (w 0x46c708845b01f1 0x11c02080e304b2 0x1acc1bf84af009a 0x10672f800308d6) (w 0x75c0f78b9d03b9 0x10422c83ad073a 0x20c001884d00b6 0x1fbc3c98855108e)) (q (w 0x24435580010d72 0x10672f86f500a2 0x11e003872100cd 0x10600180510082) (w 0x1acc0208db703a9 0x2b72020c00308d6 0x130c4238027007a 0x36dc1c48411037a))) (q (q (w 0x1acc001846b094a 0xf402380c4807b 0x36dc0ea80030082 0xf6001846b0d66) (w 0x3ac6d9825b1a79 0x130c423404188d6 0x740eb83c2808f 0x1ccc3598d7501d6)) (q (w 0xc01e88410082 0x1404c802e803b 0x5fc0c1883705fe 0x20d427c80790b1a) (w 0x1fc43db88550856 0x1aac35c87ef0f26 0x211c26186f50122 0xc01e8c970002))))) (q (q (q (q (w 0x44268191000e 0x672002c003003a 0x1acc37f8593140e 0x38b200ec00708d6) (w 0xa240bc802f877e 0x16ec73986cd1a22 0x6e41cd85ab115a 0xf400e80050bbe)) (q (w 0xc23586b30dea 0x14043806c800b 0x1c40b0401d8006 0x1cc385805d0c8e) (w 0xa4c0d880f50d42 0xc1c29081f103de 0x1c7c66e82d303a6 0x11ac359801d023a))) (q (q (w 0x140318087004e 0xc82013c0070006 0x1c7c66e82ff05a6 0x1acc013801d023a) (w 0x4a200ec007000a 0x85c03581cd0366 0xeb40048073197a 0xccc0768db31b62)) (q (w 0xec0a1846b01aa 0x9c01d8840804f 0x9e00e8003000a 0x8450180af0425) (w 0x1acc00e8641004e 0x79a00ec007000a 0x1c2c367818f023e 0x68c23581f50c8e)))) (q (q (q (w 0x86003871d0d66 0x8400381430071 0x160018005003a 0x3dc28c83d11081) (w 0x142b585650012 0x36c200ec16b0006 0x2104010c46b01da 0x142b585650012)) (q (w 0x64441a40278006 0x215441b82210306 0x74355856f0a5a 0x15ac2b280090042) (w 0x7e40138003000a 0x142b585650012 0x84426401d8006 0xc2b585650012))) (q (q (w 0x7600e80050ab6 0x1672013c087108d 0x3cc22c8a37010a 0xd1c6d8851f090e) (w 0x8442383cd1ba2 0x156c001846b0d66 0x142b585650012 0x1992002c007003a)) (q (w 0x7617686f71c7a 0x248a01cc1230b71 0xee48a891909e2 0x1c4201eca8b1091) (w 0x156416640419bf6 0x378c42440518aa6 0x176003821280b7 0x2c82031c00713ed))))))) (q (q (q (q (q (q (w 0x1c04c4067800e 0x1b60038b9680d3 0xf12038c00706a9 0x1c1424083800e) (w 0x21e003855c810b 0xd12047c0070805 0x1c0054091800e 0x1f6003807c8017)) (q (w 0x6b204ac007031d 0x1c09f4099800e 0x1e00381848147 0xc8a053c35b06dd) (w 0xdc40bd40a980c6 0x2dc05440ad886a 0x22054c0670316 0x1462ac80510a1a))) (q (q (w 0x20e041810d1b4d 0x14c46798c5b0049 0x56401482a8804b 0xe62d580388053) (w 0x19c054805300d9 0x150c095878280cf 0x16e405b862a80db 0x101448940a98552)) (q (w 0x2482058c9211236 0xbfc02040b3811a 0x3f454f8a7b0ac6 0x306c14f89cc8083) (w 0x2d631787c313be 0x1be037806500e5 0x356205bc16313a1 0x13941954025804a)))) (q (q (q (w 0x4e009896a8177 0x245a063c08d10ad 0x1d62065c925000a 0x13dc2738cf30f36) (w 0xe641ec86dc819f 0x182069c42509ea 0xc4b640618a32 0x35e2da819881ab)) (q (w 0x17140878473047d 0x154c02840d98d6a 0x245405e891280a3 0x33e0c380ce81b7) (w 0xe6c1d685cd0105 0x20e234846b01da 0x37e0a983d100c2 0x37c0a980890059))) (q (q (w 0x39cc01b805c81bf 0x2bc06481f302e6 0x1ca01bc6b50b56 0x1dec039408b8116) (w 0xf9c6ef80a90a42 0x48c01c81b902d2 0x2be1cd86b50b56 0x51a064c0df10ad)) (q (w 0xd340ea882306f2 0x28e39280a281c7 0x35bc3ae80cf003d 0x277c3178237170e) (w 0x1e4c3f887b70fce 0xba00fc42b0fde 0x1b8468840cf8246 0x3fa072c28903da))))) (q (q (q (q (w 0x16ac01c80e5005e 0xe6c2ef898b0d6a 0x14c02e402f88d6 0x1cc04d806081cb) (w 0x112030c0e101ea 0x12bc02a8b3f01ca 0x20dc29680610222 0xfec235829d1422)) (q (w 0xa1c350829b08b2 0x215421580a10526 0x38c423839b0146 0x2cfc0314045909e) (w 0x46c41b831f00c2 0x20d40bf8eaf0306 0xa4c350829b05c6 0xec202ac0a10736))) (q (q (w 0xfc4278045003e 0x2164171883510a2 0xbc42a8047000a 0x38c423839b0146) (w 0xfec22c80cf00aa 0x2841cd829b06c6 0x37c42080c7109a 0x324044884b0192)) (q (w 0x47c05b402f81be 0x2462022c39b0e46 0x13346f040558162 0x1734068800900e6) (w 0x3b404183d108d2 0x18e016884a80c3 0x86010839b00c1 0x47c03e854f05d1)))) (q (q (q (w 0x584026812480c3 0xd5c111807316a6 0x344188828705d2 0xa6c2b882970016) (w 0xe6c01786d501da 0x20e1b185b88017 0x208c3aa807f0121 0x1dec1fa407f869a)) (q (w 0xf9c28480a907f6 0x16ac091803902d2 0xe400685ba8113 0xe6c01786d50246) (w 0xa1c0308055001b 0xd9c14d8297005a 0x13c1cd80210016 0xbc36a80ed0002))) (q (q (w 0x22e22c808a80ab 0xa426c815902aa 0xe6c01b811f023a 0x11c00f832c806f) (w 0x2943f14047807e 0xa5c06683530512 0x1a2048c46b0b9a 0x294c1fd816100a6)) (q (w 0x11640288db71732 0x213c023884d0122 0xdc42a80af0092 0x1b5423580e3108e) (w 0x7bc41a8851005e 0x10c04540378736 0x47426c81590552 0x222023c39b023e)))))) (q (q (q (q (q (w 0x11c1cd802f0daa 0x14e05a87e680a3 0x213403f88470172 0x14442785ff05de) (w 0xdc425804710aa 0x21041cd81ef106a 0xbc02a88510d56 0x15c5714037807e)) (q (w 0x178c02c80d3073e 0x26fc01f83610462 0x1edc05d842b0f86 0x1f9c3f889c3163e) (w 0x9c03f40558fd2 0x13b40364027908e 0x15435c405788ce 0x5c448e89211236))) (q (q (w 0x3400086ab1cbe 0x15d414382bf00c2 0xa5c14d8367034e 0xe6c010800b005a) (w 0x11e40768001009e 0x30a005c02f0daa 0xc7c15f8069046a 0x18f441b82ff032a)) (q (w 0x1fc408d89c30f6e 0x13e435c80790fd2 0x212c355803f0972 0x2b8a006c835000a) (w 0x1a2c1cf801b0396 0x2c7c02b85e30a92 0x1fb43fe87851386 0x1043f487f1106e)))) (q (q (q (w 0xd8405c8085000e 0x9c390807f0976 0x17fc41a800d109a 0x212c0f78855109e) (w 0x141cd804700a2 0x214442c86ab1082 0xbc23c80370016 0x53404c4005807e)) (q (w 0x2e8404981b2800f 0x714004805f012a 0x2fec01182a9002a 0xe6c056801900ee) (w 0x12aa004c07d023e 0x712005ca1f0d46 0x2eea006c07300d6 0x27c02e401b8156))) (q (q (w 0x541a5815500e2 0x1c2010cb530552 0x1ac0dd801502ae 0x3440108073001a) (w 0xed4543801a8043 0xaa400a802314a6 0x208c03b8131001a 0x661cd80d10032)) (q (w 0x403e85250011 0x23c1b44009800a 0x5f200dc39b000a 0x84457788370a5a) (w 0x92c12680c1017e 0x1a414b88351d5e 0xfd414482bf052a 0xaa40ac806500de))))) (q (q (q (q (w 0xf4420811d00ea 0x2f9400486bd0342 0x15ec002801b02d6 0x2072004c11f0736) (w 0x3461c8b53036e 0x344489813510ca 0x11bc04b800100fa 0x6e002811f0736)) (q (w 0x56415f804307e9 0x120408e8bc90552 0x5ac00d803d1082 0xe6c23780971346) (w 0x3200dc005023e 0x34403882cf000e 0x23c6df884106c6 0x2423780970036))) (q (q (w 0x1e08f839b000a 0x26065800110b1 0xc004800700c5 0xaac4e64007800a) (w 0x1af448d823b003e 0x15ec0b5803b0102 0x270c21584bf123a 0x1e4c3f389df0fd2)) (q (w 0x24842f388430fde 0x6e4898005122a 0x48c432801f1235 0x210c00d80210906) (w 0xe6c00c89130bce 0x248448e857b007e 0x140008915097e 0x242bd80010e62)))) (q (q (q (w 0x18c00380050006 0xafc1598b248033 0x3abc2ff8af10b56 0x2c2441b806700f2) (w 0x5ac395803d0d7a 0x1ab40d080030af6 0x203c21880051092 0x21541cd882300ea)) (q (w 0x1740aa80148037 0x6d424c806f00e6 0xa4c1b18289050e 0xe6c411801b0142) (w 0x5ac70e8c5c8037 0xc401282930136 0x1d743088837052a 0x2e1c6b788350ebe))) (q (q (w 0x277c3c98e7918d6 0x1fbc317801f046e 0x10ac421884f0fce 0x6c4238049002e) (w 0xc004803f0736 0x1c42a88510342 0x2124356884100c6 0x1c2003c0050032)) (q (w 0x341b18b53006a 0x34408f8a391b7e 0x80404140178736 0x661cd82a90446) (w 0x52c3d78da91039 0x1dc43282a91476 0x118425c839b00fa 0x14dc24882090bbe)))))))) (q (q (q (q (q (w 0xc49280db0d7a 0x1400089150b6a 0x16e400c8a08803f 0x16ac1cd807702d2) (w 0x177c06d801f090a 0x41238209124a 0x7e00280030922 0xafc14a8eaf1755)) (q (w 0x1d4154806507ea 0x13c4420839b023a 0x1ab425c80051092 0x211c04e85df01ae) (w 0x21240018859017a 0x2f4423801b000a 0x7c42488591082 0x1e00380050006))) (q (q (w 0xa54247830f00e5 0xaa400c80e48037 0xc41498065050e 0x66411839b052a) (w 0xaa400d8065143d 0xa5408e829b06c6 0x6e08f839b000a 0x7e002802b0535)) (q (w 0x1ea008c0050021 0x1c8c022800f0872 0x3e0038017109a 0x3444118aa10019) (w 0x2cc4c140178736 0x3e0b58007001e 0x1400b846f0015 0x2d4c00a804d0046)))) (q (q (q (w 0x1b241cd80d1001a 0x2541438297037a 0x3440068b530552 0x170400380050002) (w 0x2f22005c11f0736 0x2f4415f81c30902 0xa402d824f0e7a 0x1ca408e801b02b2)) (q (w 0x1400188591082 0x213408f839b0b82 0x2e003800f0016 0x3642a80011241) (w 0x1c0de400b8016 0x1ad40028096801f 0x2c48d801588ee 0x8a4031800f0002))) (q (q (w 0x212a00dc011001e 0x6c4278229002a 0x2e007800b0022 0x48c01086e5003d) (w 0x32008c39b0072 0x234443400b8016 0x14009400d913a 0x6fc0394013801e)) (q (w 0xd6c2538547021a 0x1bec29686890b92 0x3200ac62f1826 0xa7c17a85cf014e) (w 0x18bc3e189df002a 0x397c35c891b0fce 0x3441b480c50022 0x2c32c86ad1082))))) (q (q (q (q (w 0x3c0b5808d0736 0x277c00a400d8026 0xafc04140118f86 0x4e09986db0c22) (w 0x5a42dc8af307e9 0x20dc64285a7038a 0xa7c17a852d0b96 0x1f0c4ef89cd1ab2)) (q (w 0x6402d80130ff2 0xe6c32c85ff1082 0x1abc41186bd0daa 0x18bc00680051092) (w 0x2c0078017109e 0x64c0a080868027 0x4417a888706de 0x31448d86b90fce))) (q (q (w 0x1bd4000872d01a2 0x1aac36a839b001e 0x4600586591cbe 0xa5402587ed0039) (w 0x1fb200ac2ed0cb2 0xafc18f801d0236 0x386c00a805b1792 0x1e4c4e682ed05ea)) (q (w 0x21043f387ef13be 0x70c317884301f6 0x44424884f108e 0x196400380051cbe) (w 0x46009800b001a 0x1b5400880d90101 0x2c32c8005001a 0x5c2006c00f0dea)))) (q (q (w 0x8a400288490002 0x6006800f00c6 0x258c49680530659 0x20411485e7071a) (w 0x14031803301ba 0xe34006800b0cb2 0x261a000c00f0002 0x22005c0030452)) (q (w 0x2c00280010006 0x4003800501aa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h60 h64 h91 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2592375 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z3962,Z287,Z287⟩,Z1235,Z2141,Z2911⟩,⟨⟨(R u27 Z531 27),(R Z4041 u26 26),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1595,Z2356,Z3239⟩,⟨⟨Z779,Z4136,Z779,Z779⟩,Z1810,Z2450,Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2017,(R u114 Z2792 114)⟩,⟨⟨(R Z352 u69 69),(R Z3981 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 (R u27 Z1347 27) 28),Z2215,(R u121 Z2941 121)⟩,⟨⟨(R Z613 u108 108),(R Z4075 u32 32),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1654 u92 92),Z2376,Z3300⟩,⟨⟨Z817,Z4167,Z817,Z817⟩,Z1844,Z2485,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3925 u12 12) u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),Z2049,Z2837⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1510,(R u60 Z2237 60),(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),Z4095,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1727,Z2394,Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),Z2594,Z3774⟩⟩,⟨⟨⟨Z175,(R Z3943 u20 20),Z175,Z175⟩,Z1213,(R u57 Z2067 57),(R Z2880 u64 64)⟩,⟨⟨Z495,(R Z4022 u20 20),Z495,Z495⟩,Z1544,Z2329,Z3193⟩,⟨⟨Z719,Z4115,Z719,Z719⟩,Z1773,Z2417,Z3545⟩,⟨Z968,(R u101 Z1934 101),(R u60 Z2652 60),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u101 Z1986 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R (R Z2166 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z543,(R Z4046 u26 26),Z543,Z543⟩,(R Z1605 u91 91),Z2362,Z3256⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,Z1814,(R Z2459 u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1107 85),Z2026,(R u114 Z2797 114)⟩,⟨⟨Z398,(R Z3987 u32 32),Z398,Z398⟩,(R (R u27 Z1367 27) u59 59),(R Z2219 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4080,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1658 u92 92),Z2380,Z3310⟩,⟨Z821,Z1851,(R Z2511 u50 50),Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3929 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2053,Z2841⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1529,(R u37 Z2290 37),(R u121 Z3137 121)⟩,⟨⟨Z671,Z4101,Z671,Z671⟩,(R u114 Z1750 114),Z2400,Z3333⟩,⟨(R u114 Z922 114),(R u101 Z1896 101),(R Z2615 u59 59),Z3810⟩⟩,⟨⟨⟨Z179,Z3948,Z179,Z179⟩,Z1217,(R u57 Z2080 57),Z2888⟩,⟨⟨Z499,(R Z4027 u20 20),Z499,Z499⟩,Z1550,Z2335,Z3204⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,Z1785,Z2424,Z3598⟩,⟨(R Z983 u91 91),(R u101 Z1938 101),(R u114 Z2674 114),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z2753⟩,⟨⟨Z332,Z3971,Z332,Z332⟩,Z1331,Z2170,(R u57 Z2928 57)⟩,⟨⟨Z556,(R Z4066 u32 32),Z556,Z556⟩,Z1640,Z2368,Z3261⟩,⟨⟨Z809,Z4154,Z809,Z809⟩,Z1821,Z2465,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2031,Z2812⟩,⟨⟨Z402,Z3992,Z402,Z402⟩,(R u85 Z1481 85),Z2224,(R u121 Z3036 121)⟩,⟨⟨Z647,Z4084,Z647,Z647⟩,(R u37 (R u1 Z1677 1) 37),Z2385,(R Z3315 u124 124)⟩,⟨Z825,Z1867,(R u114 Z2580 114),Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3934 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2057,Z2852⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,Z1536,(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨⟨Z698,Z4105,Z698,Z698⟩,(R u114 Z1754 114),Z2408,Z3412⟩,⟨Z926,Z1905,Z2626,Z3824⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,Z1222,(R u121 Z2102 121),Z2901⟩,⟨⟨Z503,(R Z4032 u20 20),Z503,Z503⟩,Z1569,Z2341,(R Z3209 u122 122)⟩,⟨⟨Z765,Z4126,Z765,Z765⟩,Z1796,Z2428,Z3635⟩,⟨Z1027,Z1957,Z2680,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3900 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R Z2776 u50 50)⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,(R Z1339 u122 122),(R Z2193 u59 59),(R u121 Z2937 121)⟩,⟨⟨Z593,(R Z4070 u32 32),Z593,Z593⟩,Z1647,Z2372,Z3293⟩,⟨⟨Z813,Z4160,Z813,Z813⟩,Z1839,Z2481,Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3920 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2045,Z2823⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R u85 Z1490 85),(R u60 Z2229 60),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,(R u101 (R u65 Z1703 65) 101),Z2389,Z3319⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R (R u114 Z2589 114) u122 122),Z3763⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3939 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1182,Z2061,Z2859⟩,⟨⟨Z486,(R (R Z4017 u20 20) u26 26),Z486,Z486⟩,Z1540,(R u101 Z2317 101),(R Z3180 u64 64)⟩,⟨⟨Z706,Z4110,Z706,Z706⟩,Z1760,Z2413,Z3519⟩,⟨Z930,(R u37 Z1911 37),Z2644,Z3828⟩⟩,⟨⟨⟨Z189,Z3957,Z189,Z189⟩,Z1227,Z2117,Z2907⟩,⟨⟨Z507,(R Z4037 u26 26),Z507,Z507⟩,Z1583,Z2345,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,Z1800,Z2434,Z3652⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R u114 Z2689 114),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,(R Z3963 u20 20),Z288,Z288⟩,(R u57 (R u27 Z1248 27) 57),Z2143,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z532 27),(R Z4043 u26 26),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1599,Z2358,Z3240⟩,⟨⟨Z781,Z4137,Z781,Z781⟩,Z1811,(R Z2456 u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),Z2019,Z2793⟩,⟨⟨Z353,(R Z3982 u20 20),Z353,Z353⟩,(R u28 (R u27 Z1349 27) 28),Z2216,(R u121 Z2942 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4077 u32 32),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1655 u92 92),Z2377,Z3304⟩,⟨Z818,Z1845,(R Z2486 u108 108),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3926 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),Z2050,Z2838⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1520,(R u60 Z2240 60),(R u57 Z3117 57)⟩,⟨⟨(R Z668 u69 69),Z4096,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1735 u50 50),Z2395,Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z2600,Z3784⟩⟩,⟨⟨⟨Z176,(R Z3944 u26 26),Z176,Z176⟩,Z1214,(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨Z496,(R Z4023 u20 20),Z496,Z496⟩,Z1545,Z2330,Z3198⟩,⟨⟨Z720,Z4117,Z720,Z720⟩,Z1774,Z2418,Z3546⟩,⟨Z969,(R u101 Z1935 101),Z2653,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3968,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1280 121),(R (R Z2167 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z545,(R Z4048 u26 26),Z545,Z545⟩,Z1634,Z2365,Z3258⟩,⟨⟨Z806,Z4150,Z806,Z806⟩,Z1817,(R Z2460 u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2028,Z2803⟩,⟨⟨Z399,(R Z3988 u32 32),Z399,Z399⟩,(R u21 Z1449 21),(R Z2220 u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,Z1659,Z2381,(R Z3311 u124 124)⟩,⟨Z822,Z1854,(R u121 (R u114 Z2516 114) 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3930 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2054,Z2842⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1530,Z2299,(R u121 Z3138 121)⟩,⟨⟨Z674,Z4102,Z674,Z674⟩,Z1751,Z2401,Z3339⟩,⟨Z923,(R u101 Z1898 101),(R Z2616 u59 59),Z3816⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z1219,(R u121 Z2093 121),Z2889⟩,⟨⟨Z500,(R Z4028 u20 20),Z500,Z500⟩,Z1551,Z2336,(R Z3205 u122 122)⟩,⟨⟨Z727,Z4122,Z727,Z727⟩,Z1787,Z2425,Z3604⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R u114 Z2676 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2767⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,(R (R Z1336 u92 92) u122 122),Z2181,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z559 u91 91),(R Z4067 u32 32),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1641,Z2369,Z3262⟩,⟨⟨Z810,Z4155,Z810,Z810⟩,Z1824,Z2471,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2042,Z2813⟩,⟨⟨Z403,Z3993,Z403,Z403⟩,(R u85 Z1482 85),Z2225,(R u121 Z3037 121)⟩,⟨⟨Z648,Z4085,Z648,Z648⟩,(R u37 (R u1 Z1678 1) 37),Z2386,(R Z3316 u124 124)⟩,⟨Z827,(R Z1868 u108 108),(R u114 Z2583 114),Z3760⟩⟩,⟨⟨⟨Z139,(R Z3935 u12 12),Z139,Z139⟩,(R u85 Z1170 85),Z2058,Z2853⟩,⟨⟨Z477,Z4014,Z477,Z477⟩,Z1537,(R u101 Z2311 101),Z3155⟩,⟨⟨Z700,Z4107,Z700,Z700⟩,(R u114 Z1755 114),Z2409,Z3415⟩,⟨(R u114 Z927 114),(R u37 Z1907 37),Z2641,Z3825⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,Z1223,(R u121 Z2106 121),Z2903⟩,⟨⟨Z504,(R Z4033 u20 20),Z504,Z504⟩,(R u27 Z1571 27),Z2342,(R Z3210 u122 122)⟩,⟨⟨Z771,Z4127,Z771,Z771⟩,Z1797,Z2429,Z3644⟩,⟨Z1034,Z1958,Z2683,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3901 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2009,(R Z2778 u50 50)⟩,⟨⟨Z344,Z3977,Z344,Z344⟩,(R (R Z1340 u92 92) u122 122),(R Z2194 u59 59),(R u121 Z2938 121)⟩,⟨⟨Z596,(R Z4072 u32 32),Z596,Z596⟩,Z1648,Z2373,Z3294⟩,⟨⟨Z814,Z4161,Z814,Z814⟩,Z1840,(R Z2482 u108 108),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3921 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),Z2046,Z2824⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1493 85),(R u60 Z2231 60),Z3105⟩,⟨⟨Z657,Z4092,Z657,Z657⟩,(R u101 (R u65 Z1704 65) 101),Z2390,Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R (R u114 Z2591 114) u122 122),Z3764⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,Z1192,Z2062,Z2860⟩,⟨⟨Z488,(R (R Z4019 u20 20) u32 32),Z488,Z488⟩,Z1541,(R u101 Z2320 101),(R Z3181 u64 64)⟩,⟨⟨Z713,Z4112,Z713,Z713⟩,Z1765,Z2414,Z3521⟩,⟨Z936,Z1931,Z2645,Z3829⟩⟩,⟨⟨⟨Z190,Z3959,Z190,Z190⟩,Z1228,Z2138,Z2908⟩,⟨⟨Z510,(R Z4038 u26 26),Z510,Z510⟩,Z1587,Z2346,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,Z1801,Z2435,Z3653⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),Z2692,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z1983,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z289,(R Z3964 u26 26),Z289,Z289⟩,(R u57 (R u27 Z1251 27) 57),Z2161,(R u57 Z2916 57)⟩,⟨⟨Z539,(R Z4044 u26 26),Z539,Z539⟩,(R Z1600 u91 91),Z2359,Z3242⟩,⟨⟨Z786,Z4139,Z786,Z786⟩,Z1812,Z2457,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),Z2022,Z2794⟩,⟨⟨Z370,(R Z3983 u26 26),Z370,Z370⟩,(R u27 Z1353 27),(R Z2217 u108 108),(R u121 Z2943 121)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4078 u32 32),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1656,Z2378,Z3305⟩,⟨Z819,Z1847,(R Z2487 u108 108),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3927 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2051,Z2839⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1521 u26 26) u32 32),Z2276,(R u57 Z3118 57)⟩,⟨⟨(R Z669 u69 69),Z4099,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1737 u50 50),Z2398,Z3329⟩,⟨Z920,(R u101 Z1894 101),Z2601,Z3787⟩⟩,⟨⟨⟨Z177,(R Z3946 u32 32),Z177,Z177⟩,Z1215,(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨Z497,(R Z4024 u20 20),Z497,Z497⟩,Z1546,Z2332,Z3199⟩,⟨⟨Z721,Z4118,Z721,Z721⟩,Z1782,Z2420,Z3572⟩,⟨Z972,(R u101 Z1936 101),(R u60 Z2655 60),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1319,(R Z2168 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z547,(R Z4049 u26 26),Z547,Z547⟩,Z1635,Z2366,Z3259⟩,⟨⟨Z807,Z4152,Z807,Z807⟩,Z1818,(R Z2461 u64 64),Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3913,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2029,Z2806⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,(R u21 Z1462 21),(R Z2221 u108 108),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z639 u5 5),Z4082,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2382,(R Z3312 u124 124)⟩,⟨Z823,(R Z1865 u108 108),(R u114 Z2577 114),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3931 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2055,Z2849⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,Z1532,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨Z677,Z4103,Z677,Z677⟩,(R u114 Z1752 114),Z2402,Z3341⟩,⟨(R u114 Z924 114),(R u101 Z1901 101),(R Z2618 u59 59),Z3817⟩⟩,⟨⟨⟨Z182,Z3950,Z182,Z182⟩,Z1220,(R u121 Z2096 121),Z2895⟩,⟨⟨Z501,(R Z4029 u20 20),Z501,Z501⟩,Z1553,Z2339,(R Z3206 u122 122)⟩,⟨⟨Z751,Z4123,Z751,Z751⟩,Z1788,Z2426,Z3613⟩,⟨Z1016,(R u101 Z1940 101),(R u114 Z2677 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u101 Z1998 101),Z2768⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R (R Z1337 u92 92) u122 122),Z2188,(R u121 Z2935 121)⟩,⟨⟨(R Z564 u91 91),(R Z4068 u32 32),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1642,Z2370,Z3263⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,Z1828,Z2475,Z3710⟩⟩,⟨⟨⟨Z87,(R Z3918 u12 12),Z87,Z87⟩,Z1129,Z2043,Z2814⟩,⟨⟨Z404,Z3994,Z404,Z404⟩,(R u85 Z1487 85),(R u60 Z2226 60),(R u121 Z3039 121)⟩,⟨⟨Z651,Z4086,Z651,Z651⟩,(R u101 (R u65 Z1692 65) 101),Z2387,Z3317⟩,⟨Z830,(R Z1869 u108 108),(R u114 Z2586 114),Z3761⟩⟩,⟨⟨⟨Z141,(R Z3936 u12 12),Z141,Z141⟩,(R u85 Z1171 85),Z2059,Z2855⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4015,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,Z1538,(R u101 Z2313 101),Z3158⟩,⟨⟨Z703,Z4108,Z703,Z703⟩,(R u114 Z1757 114),Z2411,Z3447⟩,⟨(R u114 Z928 114),(R u37 Z1908 37),Z2642,Z3826⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,Z1225,(R u121 Z2109 121),Z2904⟩,⟨⟨Z505,(R (R Z4035 u26 26) u32 32),Z505,Z505⟩,(R u27 Z1572 27),Z2343,Z3211⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,Z1798,Z2430,Z3645⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),(R u114 Z2685 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3903 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),Z2011,(R u114 Z2790 114)⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,(R u28 (R u27 Z1342 27) 28),(R Z2195 u59 59),(R u121 Z2939 121)⟩,⟨⟨Z602,(R Z4073 u32 32),Z602,Z602⟩,Z1652,Z2374,Z3298⟩,⟨⟨Z815,Z4163,Z815,Z815⟩,Z1842,(R Z2483 u108 108),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3922 u12 12) u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),Z2047,Z2829⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1496,Z2234,(R u57 Z3106 57)⟩,⟨⟨Z660,Z4093,Z660,Z660⟩,Z1712,Z2391,Z3322⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R u114 Z2592 114) u122 122),Z3769⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,Z1198,Z2063,Z2862⟩,⟨⟨Z489,(R Z4020 u20 20),Z489,Z489⟩,Z1542,(R u101 Z2322 101),(R Z3182 u64 64)⟩,⟨⟨Z715,Z4113,Z715,Z715⟩,Z1770,Z2415,Z3524⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),Z2646,Z3830⟩⟩,⟨⟨⟨Z262,Z3960,Z262,Z262⟩,Z1231,Z2139,Z2909⟩,⟨⟨Z512,(R Z4039 u26 26),Z512,Z512⟩,Z1588,Z2347,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1808,Z2439,Z3654⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),(R Z2698 u124 124),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u101 Z1985 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z294 u69 69),(R Z3966 u32 32),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1268 121),(R (R Z2164 u108 108) u122 122),(R u57 Z2917 57)⟩,⟨⟨Z542,(R Z4045 u26 26),Z542,Z542⟩,(R Z1601 u91 91),Z2361,Z3247⟩,⟨⟨Z792,Z4140,Z792,Z792⟩,Z1813,(R Z2458 u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),Z2025,(R u114 Z2796 114)⟩,⟨⟨Z386,(R Z3984 u26 26),Z386,Z386⟩,(R u27 Z1358 27),(R Z2218 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4079,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1657 u92 92),Z2379,Z3306⟩,⟨Z820,Z1850,Z2488,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3928 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),Z2052,Z2840⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1527,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1749,Z2399,Z3331⟩,⟨Z921,(R u101 Z1895 101),Z2606,Z3789⟩⟩,⟨⟨⟨Z178,Z3947,Z178,Z178⟩,Z1216,(R u57 Z2076 57),(R Z2885 u64 64)⟩,⟨⟨Z498,(R Z4025 u20 20),Z498,Z498⟩,Z1547,Z2333,Z3200⟩,⟨⟨Z723,Z4119,Z723,Z723⟩,Z1783,Z2421,Z3579⟩,⟨Z981,(R u101 Z1937 101),(R u60 Z2664 60),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3895 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3970,Z331,Z331⟩,Z1320,(R (R Z2169 u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z551,(R Z4065 u32 32),Z551,Z551⟩,Z1636,Z2367,Z3260⟩,⟨⟨Z808,Z4153,Z808,Z808⟩,Z1819,Z2463,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2030,Z2811⟩,⟨⟨Z401,Z3991,Z401,Z401⟩,(R u85 Z1475 85),Z2222,(R u57 Z2952 57)⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,(R u37 (R u1 Z1672 1) 37),Z2383,(R Z3313 u124 124)⟩,⟨Z824,(R Z1866 u108 108),(R u114 Z2579 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3933 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2056,Z2850⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1533,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨⟨Z683,Z4104,Z683,Z683⟩,Z1753,Z2406,Z3352⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R Z2619 u59 59),Z3820⟩⟩,⟨⟨⟨Z183,Z3951,Z183,Z183⟩,Z1221,(R u121 Z2100 121),Z2899⟩,⟨⟨Z502,(R Z4030 u20 20),Z502,Z502⟩,(R u27 Z1566 27),Z2340,(R Z3207 u122 122)⟩,⟨⟨Z756,Z4124,Z756,Z756⟩,Z1791,Z2427,Z3632⟩,⟨Z1022,(R u101 Z1941 101),Z2679,Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3899,Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z1999 101),Z2773⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R (R Z1338 u92 92) u122 122),(R Z2191 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z592,(R Z4069 u32 32),Z592,Z592⟩,Z1646,Z2371,Z3292⟩,⟨⟨Z812,Z4159,Z812,Z812⟩,Z1830,Z2476,Z3712⟩⟩,⟨⟨⟨Z88,(R Z3919 u12 12),Z88,Z88⟩,(R u21 Z1130 21),Z2044,Z2815⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,(R u85 Z1488 85),Z2228,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z654,Z4089,Z654,Z654⟩,(R u101 (R u65 Z1698 65) 101),Z2388,Z3318⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),(R (R u114 Z2588 114) u122 122),Z3762⟩⟩,⟨⟨⟨Z154,(R Z3938 u12 12),Z154,Z154⟩,Z1180,Z2060,Z2856⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4016,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,Z1539,(R u101 Z2316 101),(R Z3179 u64 64)⟩,⟨⟨Z705,Z4109,Z705,Z705⟩,(R u114 Z1758 114),Z2412,Z3517⟩,⟨(R u114 Z929 114),(R u37 Z1910 37),Z2643,Z3827⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z1226,Z2112,Z2906⟩,⟨⟨Z506,(R Z4036 u26 26),Z506,Z506⟩,Z1582,Z2344,Z3231⟩,⟨⟨Z773,Z4129,Z773,Z773⟩,Z1799,Z2432,Z3651⟩,⟨(R Z1037 u92 92),(R u37 Z1960 37),(R u114 Z2686 114),Z3868⟩⟩⟩,⟨⟨⟨⟨Z61,Z3904,Z61,Z61⟩,(R u21 Z1086 21),Z2016,(R u114 Z2791 114)⟩,⟨⟨(R Z349 u69 69),Z3980,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 (R u27 Z1346 27) 28),Z2214,(R u121 Z2940 121)⟩,⟨⟨(R Z612 u92 92),(R Z4074 u32 32),(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1653 u92 92),Z2375,Z3299⟩,⟨⟨Z816,Z4164,Z816,Z816⟩,Z1843,(R Z2484 u108 108),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3923 u12 12) u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),Z2048,Z2832⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1500,(R u60 Z2235 60),(R u57 Z3111 57)⟩,⟨⟨(R Z665 u69 69),Z4094,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1723,Z2392,Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R (R u114 Z2593 114) u122 122),Z3773⟩⟩,⟨⟨⟨Z174,Z3942,Z174,Z174⟩,(R (R Z1203 u20 20) u32 32),Z2064,Z2871⟩,⟨⟨Z491,(R Z4021 u20 20),Z491,Z491⟩,Z1543,Z2325,(R Z3184 u64 64)⟩,⟨⟨Z718,Z4114,Z718,Z718⟩,Z1771,Z2416,Z3525⟩,⟨(R u27 Z956 27),(R u101 Z1933 101),Z2647,Z3833⟩⟩,⟨⟨⟨Z284,Z3961,Z284,Z284⟩,Z1232,Z2140,Z2910⟩,⟨⟨(R u27 Z528 27),(R Z4040 u26 26),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1589,Z2348,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1809,Z2444,Z3656⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),Z2700,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
