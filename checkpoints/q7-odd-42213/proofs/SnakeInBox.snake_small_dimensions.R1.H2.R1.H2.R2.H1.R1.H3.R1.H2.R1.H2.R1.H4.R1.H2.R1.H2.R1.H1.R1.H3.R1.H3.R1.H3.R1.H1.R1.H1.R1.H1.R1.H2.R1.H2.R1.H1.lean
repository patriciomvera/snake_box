import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16913358972) (lf 155653) (lf 155653)) (lf 103366241058964) (lf 1585320401457250336) (lf 3375457)) (node (lf 1543675923) (lf 141300197744801) (lf 876643) (lf 13087408144)) (node (lf 86441664369572614550798358) (lf 1695939) (lf 1876149) (lf 14362632278)) (node (lf 1532077) (lf 186922681532436) (lf 3293467) (lf 138551351017536))) (node (node (lf 10000343173) (lf 4228358203) (lf 59930430971973) (lf 3424615)) (node (lf 99516339626131) (lf 55530505183301) (lf 132507057627309) (lf 13422362648)) (node (lf 53328528744465) (lf 14832738445) (lf 2089087) (lf 14362673238)) (node (lf 15906218149) (lf 136904298930389) (lf 3424565) (lf 16912449603))) (node (node (lf 13745036271623) (lf 106115557187741) (lf 130857454854342) (lf 3506547)) (node (lf 118208171532435) (lf 98531217785703672605851654) (lf 140203773452495) (lf 10469531676)) (node (lf 1351717) (lf 62128917192783) (lf 141304358904033) (lf 15772057652)) (node (lf 12819226767) (lf 53332690034775) (lf 3342663) (lf 14227955796))) (node (node (lf 95117487743109) (lf 69823216672799) (lf 13282196226605860044872) (lf 3506557)) (node (lf 102815008792731) (lf 12101532530700077023240) (lf 8892402629997261095088) (lf 123155906297886)) (node (lf 96218610196615) (lf 132506252353741) (lf 3326211) (lf 16107044918)) (node (lf 106114751733905) (lf 140202833862875) (lf 3391829) (lf 139653010145376)))) (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 34638307680279) (lf 123710025179345) (lf 3490145)) (node (lf 1220629) (lf 1153027620231151792) (lf 1941613) (lf 126453501706256)) (node (lf 18144022470681) (lf 1925339) (lf 140754200363224) (lf 1335403)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3522847) (lf 14228676692))) (node (node (lf 13221798021) (lf 1548349) (lf 13134550210374361710628) (lf 3178861)) (node (lf 1237015) (lf 55531042021381) (lf 62129856897103) (lf 15301640216)) (node (lf 106113677910161) (lf 7449747535) (lf 14093884496544365527102) (lf 17047027838)) (node (lf 1433647) (lf 1117015867454570708) (lf 3506487) (lf 117661166649416))) (node (node (lf 40133852274697) (lf 139101174472885) (lf 1071984270166769830) (lf 3424633)) (node (lf 18143619751945) (lf 118210990497927) (lf 9372022478413690945710) (lf 123155772080156)) (node (lf 99517413531813) (lf 53331750395921) (lf 141303956250849) (lf 139650057355316)) (node (lf 1450033) (lf 69825498701911) (lf 3457353) (lf 126458199326806))) (node (node (lf 918828891648401540) (lf 140200686117051) (lf 136904835915977) (lf 3408255)) (node (lf 1286173) (lf 8560262142083443769540) (lf 1007715) (lf 136350046027806)) (node (lf 1035923583015338118) (lf 132506252353681) (lf 3482023) (lf 12885450816)) (node (lf 8855301943827497320592) (lf 140202833862815) (lf 3539285) (lf 136354743648356)))) (node (node (node (lf 1335443) (lf 8120623157) (lf 9445746397716005191840) (lf 3342691)) (node (lf 29139004497941) (lf 565315) (lf 68727060930637) (lf 286744)) (node (lf 53328528793617) (lf 7315529805) (lf 8523833435) (lf 16912769148)) (node (lf 3020201997) (lf 122060287959238) (lf 3309863) (lf 15302418532))) (node (node (lf 2617434119) (lf 68723839311925) (lf 1892455) (lf 3342703)) (node (lf 47830836387863) (lf 47834058006599) (lf 69826438291535) (lf 16107044888)) (node (lf 123708011454609) (lf 14966989007) (lf 140754602934462) (lf 13087703092)) (node (lf 4228243495) (lf 8255168603) (lf 3309887) (lf 13422649416))) (node (node (lf 110512261111941) (lf 9298023808194401632412) (lf 57731273498697) (lf 3539321)) (node (lf 10330320810210796666888) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 136349911810076)) (node (lf 125905424130181) (lf 62127843385361) (lf 9482770506747171700960) (lf 13422362678)) (node (lf 132503030849705) (lf 69825498701855) (lf 3244363) (lf 138552827412566))) (node (node (lf 43432789811215) (lf 140200551866527) (lf 132506789388457) (lf 3539327)) (node (lf 85835946946058649289785356) (lf 8560262142083443753096) (lf 811059) (lf 12080021539)) (node (lf 1044931881915957412) (lf 5704933395) (lf 3178765) (lf 117660629778496)) (node (lf 92484965266054652776169490) (lf 140202699579599) (lf 3473751) (lf 131956831289446)))) (node (node (node (lf 2483134469) (lf 4362510361) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 46731190509573) (lf 1614019) (lf 110016382146554406048989228) (lf 442392)) (node (lf 53328528777241) (lf 15906513101) (lf 1711436586065690684) (lf 12886278208)) (node (lf 12685025453) (lf 136903762043093) (lf 3326251) (lf 16107044931))) (node (node (lf 13355786375) (lf 68723570810909) (lf 13208337187768711561254) (lf 3457393)) (node (lf 47832446984211) (lf 56629748359175) (lf 140203907735783) (lf 86871887822876)) (node (lf 417827) (lf 16040845519) (lf 141304359002305) (lf 123157382692916)) (node (lf 11879702695) (lf 123709890977949) (lf 3227973) (lf 139651399532616))) (node (node (lf 24740957921293) (lf 69823350956079) (lf 66528037642341) (lf 3391869)) (node (lf 50029859676187) (lf 57729259986953) (lf 132507192107217) (lf 98966650126366)) (node (lf 30239724199943) (lf 132505178595529) (lf 3195139) (lf 15301640246)) (node (lf 97318390276241) (lf 52232641437727) (lf 3440973) (lf 15772418144))) (node (node (lf 7674638247921714299016) (lf 4362592317) (lf 132506789159081) (lf 11275468816)) (node (lf 6936696433977169445004) (lf 1695949) (lf 2040037) (lf 12886237248)) (node (lf 483375) (lf 186922681647172) (lf 3211543) (lf 12885778496)) (node (lf 3557072917) (lf 8265145767599913156766) (lf 3440987) (lf 16107044971))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136355548954736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228309031) (lf 193520556818464) (lf 3408225)) (node (lf 1812111379) (lf 141300197728433) (lf 1007723) (lf 117657408552976)) (node (lf 86441664369572614550765582) (lf 1794255) (lf 1745077) (lf 15033720928)) (node (lf 1433763) (lf 1761367) (lf 3440925) (lf 139650862661696))) (node (node (lf 11074084997) (lf 8254890043) (lf 59930430971941) (lf 3457383)) (node (lf 99516339626117) (lf 55531042054213) (lf 9298226494919463764140) (lf 14227767320)) (node (lf 53330676293657) (lf 15906480269) (lf 1720444884832075870) (lf 15302197348)) (node (lf 15906349229) (lf 136903762026697) (lf 3506485) (lf 16913031292))) (node (node (lf 40133852209159) (lf 103916399665309) (lf 130857454854310) (lf 3252619)) (node (lf 118208171532423) (lf 118211393167559) (lf 140203773452463) (lf 109961632350236)) (node (lf 55528894275589) (lf 53331750412305) (lf 141304358904001) (lf 131953475846196)) (node (lf 16040583343) (lf 69825498701915) (lf 3375433) (lf 136353669906516))) (node (node (lf 95118293082253) (lf 69823216607263) (lf 136905372803303) (lf 3539325)) (node (lf 102814874558611) (lf 12101532530700077006856) (lf 9445818464107209818288) (lf 125354929586206)) (node (lf 127005338443943) (lf 132505178579089) (lf 3350935) (lf 16643981366)) (node (lf 132504104607913) (lf 123710025162959) (lf 3424597) (lf 126459138850916)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 11437260579116744491030) (lf 123709890961617) (lf 3514795)) (node (lf 46730922074131) (lf 1153027620231151776) (lf 68727060930661) (lf 136349106503696)) (node (lf 18144022470673) (lf 1053962173398220994) (lf 8523849851) (lf 16107462768)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3227941) (lf 14362894422))) (node (node (lf 1105927) (lf 68723839311931) (lf 13134568224772871192612) (lf 3309933)) (node (lf 30238247673875) (lf 97926681079912863791333380) (lf 62129856897071) (lf 15435874328)) (node (lf 123708011454623) (lf 5436465167) (lf 141304358887647) (lf 12080037940)) (node (lf 3288719399) (lf 1117012018962530504) (lf 3522871) (lf 123158724870216))) (node (node (lf 110512261111943) (lf 106115557073053) (lf 1908841) (lf 3449251)) (node (lf 2214797333) (lf 127008023109831) (lf 1974385) (lf 125354795368476)) (node (lf 125905692598437) (lf 62127843418129) (lf 141303956250817) (lf 12885426230)) (node (lf 62125695688721) (lf 53332690001951) (lf 3490121) (lf 15772336214))) (node (node (lf 918828892453707908) (lf 106115691307167) (lf 136904835915945) (lf 3441023)) (node (lf 33537319477275) (lf 7969930299079227113608) (lf 1007699) (lf 138549069316126)) (node (lf 97318121824421) (lf 8265082710607389065360) (lf 3514795) (lf 13087801408)) (node (lf 3691421747) (lf 140202699612375) (lf 3359063) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 4362526745) (lf 9445746397715736690848) (lf 3375461)) (node (lf 46731190542357) (lf 581699) (lf 68727060930605) (lf 1335320)) (node (lf 53330676293663) (lf 7315497029) (lf 8523833403) (lf 17046986878)) (node (lf 7315234853) (lf 999917878962077846) (lf 3162411) (lf 15435874371))) (node (node (lf 4764917767) (lf 68723839311917) (lf 61029942616103) (lf 3375473)) (node (lf 30238247673863) (lf 56630151028807) (lf 69826438291503) (lf 16643981336)) (node (lf 1008894837821505680) (lf 16040730831) (lf 1153061708313116862) (lf 109963242962996)) (node (lf 7449468967) (lf 12765696389844703002650) (lf 3350935) (lf 131954818023496))) (node (node (lf 110512261177481) (lf 1564735) (lf 66528037642343) (lf 3187075)) (node (lf 1269787) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 138548935098396)) (node (lf 99517413499013) (lf 62128917192721) (lf 9482770506746634698944) (lf 14227767350)) (node (lf 106114751783057) (lf 69825364451415) (lf 3260747) (lf 139652339056726))) (node (node (lf 96217938927759) (lf 140200551768223) (lf 136904835899561) (lf 9663873040)) (node (lf 10478020867438799962132) (lf 745551) (lf 679987) (lf 12080930868)) (node (lf 1044928033423917192) (lf 6107619411) (lf 3326221) (lf 123158187999296)) (node (lf 1482805) (lf 122609976598687) (lf 3490135) (lf 136354877866086)))) (node (node (node (lf 4630618117) (lf 8120705077) (lf 1876069) (lf 3506533)) (node (lf 46732801187861) (lf 1630403) (lf 110016824868412175078228012) (lf 12885426200)) (node (lf 53328528777233) (lf 15906480325) (lf 208915598884924) (lf 1597608)) (node (lf 15906250925) (lf 123709622509769) (lf 3440943) (lf 16107724912))) (node (node (lf 13355901063) (lf 68723570745373) (lf 13208364209916567142438) (lf 3482023)) (node (lf 47832447049751) (lf 56630687948871) (lf 132507192058031) (lf 98966515908636)) (node (lf 811043) (lf 16040714383) (lf 141304358969585) (lf 125356405981236)) (node (lf 12819243183) (lf 123709890863261) (lf 3211591) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 69823216705591) (lf 62129454227529) (lf 3416479)) (node (lf 10404224882845128286226) (lf 12101532530700077023300) (lf 141303419347177) (lf 10603642910)) (node (lf 56628540203047) (lf 132506252353743) (lf 3227907) (lf 15435874358)) (node (lf 132503030833321) (lf 69825364418591) (lf 3178833) (lf 131956428636256))) (node (node (lf 7674638256168252850316) (lf 35738356260913) (lf 136904835670185) (lf 98965710602256)) (node (lf 8117414157133615939732) (lf 1679555) (lf 2040021) (lf 1335363)) (node (lf 10994736881380318609442) (lf 186922681647124) (lf 3408153) (lf 15772155968)) (node (lf 33538661720085) (lf 1843297) (lf 3490139) (lf 16643981419))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (lf 4228309015) (lf 1585320401457250336) (lf 3440993)) (node (lf 3422724115) (lf 141300197728417) (lf 1941739) (lf 123154966773776)) (node (lf 8191210140627843072142) (lf 1925327) (lf 2039929) (lf 15302156388)) (node (lf 1532079) (lf 1540282755446358086) (lf 3522845) (lf 13422362691))) (node (node (lf 13221568645) (lf 12819341499) (lf 13134568226422340206660) (lf 3506535)) (node (lf 117110136348821) (lf 46734143692805) (lf 1957999) (lf 14362001432)) (node (lf 53330676293649) (lf 5436465223) (lf 1720444884832075838) (lf 16107503728)) (node (lf 15906218125) (lf 136904298930377) (lf 3522869) (lf 17047249022))) (node (node (lf 13745036271621) (lf 106115557138605) (lf 1071984270166769830) (lf 3375481)) (node (lf 18143619768341) (lf 127007486189767) (lf 8855513644349823500462) (lf 116558702215196)) (node (lf 10773132750418740527108) (lf 53331750395977) (lf 141304358772929) (lf 136351522422836)) (node (lf 16040452239) (lf 53332690034719) (lf 3408201) (lf 139652204838996))) (node (node (lf 112710479126669) (lf 96111964126363120197550110) (lf 132506789404873) (lf 3359103)) (node (lf 102815008776339) (lf 119310502125705) (lf 9445818464106941382832) (lf 126454441230366)) (node (lf 127004935774343) (lf 132506252353737) (lf 3416479) (lf 16912449590)) (node (lf 132503030800529) (lf 140202833862871) (lf 3473749) (lf 15772450916)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 4362526773) (lf 123709622460577) (lf 3539297)) (node (lf 46731190509587) (lf 1153027620231053472) (lf 62129722662989) (lf 10469212184)) (node (lf 53328528793629) (lf 1679437) (lf 8389615707) (lf 16643981347)) (node (lf 7315267629) (lf 122610110881991) (lf 3309861) (lf 15033983072))) (node (node (lf 1543577607) (lf 68723570860085) (lf 13134568226422339960868) (lf 3211631)) (node (lf 47830433718291) (lf 8412670172895966150788) (lf 69826572574799) (lf 876568)) (node (lf 106113677893777) (lf 6375989319) (lf 140754603065566) (lf 105565196386356)) (node (lf 4228259887) (lf 1117015867454554312) (lf 3178813) (lf 125357748158536))) (node (node (lf 92918464454789) (lf 139101174472861) (lf 62129454243941) (lf 3473785)) (node (lf 1677893641) (lf 118211393151111) (lf 62129856946257) (lf 126454307012636)) (node (lf 99517145063557) (lf 62128917192777) (lf 141303956119745) (lf 548918)) (node (lf 11215908654132681342992) (lf 69825498701903) (lf 3162443) (lf 131955757547606))) (node (node (lf 17043571204103) (lf 140200686117039) (lf 128108608430249) (lf 3473791)) (node (lf 33537051025429) (lf 8560226109437932765320) (lf 1007667) (lf 139648580960286)) (node (lf 97318121824393) (lf 5839167571) (lf 3547567) (lf 109964048269376)) (node (lf 3959873587) (lf 122610245099679) (lf 3408215) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 8120705079) (lf 9445746396616225063072) (lf 3391845)) (node (lf 46730922074117) (lf 680003) (lf 68726792429645) (lf 1376280)) (node (lf 18143888220177) (lf 12249124497688531337228) (lf 2072701) (lf 12080971828)) (node (lf 7315365933) (lf 122060287959190) (lf 3244331) (lf 15436636262))) (node (node (lf 4765048839) (lf 68723839311901) (lf 13208364209916567371846) (lf 3408241)) (node (lf 47830433718279) (lf 56630687899719) (lf 110620845065368920025317422) (lf 16912449560)) (node (lf 303139) (lf 14966972615) (lf 140203706269886) (lf 116560312827956)) (node (lf 7449600047) (lf 14967070875) (lf 3547567) (lf 136352864600136))) (node (node (lf 900799099506311300) (lf 69823350956091) (lf 62129454243913) (lf 3219847)) (node (lf 17044376608787) (lf 1646665) (lf 13577312605488242360368) (lf 139648446742556)) (node (lf 8412526040113556504708) (lf 101553901283135817486237712) (lf 3162371) (lf 14362001462)) (node (lf 132504104607919) (lf 52232909938719) (lf 3293515) (lf 125359358771296))) (node (node (lf 113810124972175) (lf 1144019321196232862) (lf 136905372803273) (lf 86871082516496)) (node (lf 10478020865789331144716) (lf 745539) (lf 1666398938913718322) (lf 442403)) (node (lf 1044931881915957384) (lf 5839151123) (lf 3178773) (lf 125357211287616)) (node (lf 33538661834773) (lf 140202699579551) (lf 3539287) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 8120606745) (lf 59930162520133) (lf 3359079)) (node (lf 46732801122309) (lf 1613893) (lf 132507057823949) (lf 548888)) (node (lf 53330676293661) (lf 13758931085) (lf 1711436586065690684) (lf 13423149128)) (node (lf 12684992677) (lf 136904298930391) (lf 3326257) (lf 16643981379))) (node (node (lf 13356032135) (lf 95507501207548606221221916) (lf 128108608413863) (lf 3359091)) (node (lf 47832446984199) (lf 56630687883271) (lf 140203907735759) (lf 10469425180)) (node (lf 1351843) (lf 1712209) (lf 141304358969569) (lf 126455917625396)) (node (lf 12819226791) (lf 9298154428528259072156) (lf 3227975) (lf 125358553464916))) (node (node (lf 9887797121270329483268) (lf 34638307647519) (lf 66527500738633) (lf 3441021)) (node (lf 10404369013426501148690) (lf 12101424440460528091144) (lf 9445818464107210014928) (lf 109961766567966)) (node (lf 56628540137479) (lf 123709085556937) (lf 3252619) (lf 876598)) (node (lf 106114751766673) (lf 105785658228184424664121374) (lf 3211601) (lf 136354475212896))) (node (node (lf 7674638256168252850312) (lf 4362592305) (lf 893035) (lf 9664118800)) (node (lf 1302559) (lf 1794253) (lf 2039989) (lf 13423108168)) (node (lf 1433773) (lf 1531270608053633044) (lf 3522841) (lf 131954281152576)) (node (lf 11363464594523139899412) (lf 53332689952801) (lf 3211615) (lf 16644923512))))) (node (node (node (node (node (lf 1335429) (lf 139654083887216) (lf 1335429) (lf 1335429)) (lf 34638307680295) (lf 193520556703776) (lf 3473761)) (node (lf 84672462880915) (lf 869299194305052832) (lf 1958123) (lf 125353990062096)) (node (lf 1318945) (lf 1794243) (lf 25233924200) (lf 15436374118)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 3440927) (lf 13423370312))) (node (node (lf 13221601413) (lf 104466222637210) (lf 13134568226422340206628) (lf 3228009)) (node (lf 954848892909928580) (lf 55531042086981) (lf 69826572574823) (lf 15033171992)) (node (lf 106113677910173) (lf 6376005711) (lf 1720444884831944766) (lf 16644374648)) (node (lf 8707709976289488437388) (lf 1008925627905638600) (lf 3408183) (lf 116561655005256))) (node (node (lf 40133852209157) (lf 106115557138589) (lf 127558852591782) (lf 3408249)) (node (lf 1677910037) (lf 127008023060679) (lf 9372026984762365821102) (lf 117658213859356)) (node (lf 10773348923200854310916) (lf 62128917192781) (lf 141304224751841) (lf 138550545711156)) (node (lf 8781505959783715618958) (lf 53332690001999) (lf 3424585) (lf 125358687682646))) (node (node (lf 112711552966797) (lf 106115691405471) (lf 132506789404841) (lf 3383707)) (node (lf 981886983952629915) (lf 119311039013001) (lf 9445818463007429755056) (lf 15771877406)) (node (lf 783718705347707014) (lf 132505178546321) (lf 3449251) (lf 17046683702)) (node (lf 132504104607889) (lf 123710025162911) (lf 3490133) (lf 131956697071716)))) (node (node (node (lf 1597575) (lf 3691421721) (lf 9445746397716005191888) (lf 3228003)) (node (lf 46732801122323) (lf 1153027620096835744) (lf 62129722662957) (lf 10603446296)) (node (lf 53328528793625) (lf 5436448837) (lf 8389615675) (lf 16644333688)) (node (lf 4094009381) (lf 122609976533143) (lf 3227943) (lf 15301640259))) (node (node (lf 4764803079) (lf 68723570860061) (lf 1062977070777794724) (lf 3285391)) (node (lf 30238650343447) (lf 1630279) (lf 69826572574767) (lf 1925144)) (node (lf 123708011454621) (lf 14027448519) (lf 140754603065534) (lf 12080144436)) (node (lf 7449485359) (lf 1794139) (lf 3244351) (lf 126457259802696))) (node (node (lf 110510650499205) (lf 103915996946589) (lf 66527500755045) (lf 3506553)) (node (lf 2214797321) (lf 7896134315035445444742) (lf 62129856913489) (lf 131951865233436)) (node (lf 125906229469349) (lf 53331750363153) (lf 141303419248833) (lf 1597494)) (node (lf 106114751783081) (lf 53332689936415) (lf 3195211) (lf 136353804124246))) (node (node (lf 25840603766799) (lf 140200686117023) (lf 132506789388489) (lf 3506559)) (node (lf 33537319477269) (lf 8560262142083443769480) (lf 811091) (lf 1376419)) (node (lf 792726454291169416) (lf 6107603027) (lf 3383707) (lf 116561118134336)) (node (lf 3691405331) (lf 140202699612319) (lf 3424599) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 8120623129) (lf 6913040483) (lf 3424613)) (node (lf 46732801155093) (lf 811075) (lf 68726792429613) (lf 12080021528)) (node (lf 35736342732825) (lf 14027432133) (lf 208915598884972) (lf 1376310)) (node (lf 11879686309) (lf 122060220711062) (lf 3309867) (lf 1597547))) (node (node (lf 11208302727) (lf 68723570810925) (lf 13208364209916567371814) (lf 3441009)) (node (lf 47832447000599) (lf 47833655336967) (lf 110621361578709332567638062) (lf 17046683672)) (node (lf 319523) (lf 16040714439) (lf 141304359002361) (lf 117659824472116)) (node (lf 91277957943850287122137102) (lf 122060556427418) (lf 3178821) (lf 138551887888456))) (node (node (lf 15944059559941) (lf 69823350956087) (lf 66527500755017) (lf 3375485)) (node (lf 32437673631771) (lf 44535120453701) (lf 13577312604388730732592) (lf 10940039198)) (node (lf 1368103) (lf 123709085573321) (lf 3187075) (lf 15033172022)) (node (lf 106114751766697) (lf 69825364418639) (lf 3342667) (lf 126458870415456))) (node (node (lf 927837191354310790) (lf 1581121) (lf 136905372803241) (lf 10939924496)) (node (lf 10478020867438799912972) (lf 12175328519692063703106) (lf 2072825) (lf 1335350)) (node (lf 1044931881915941000) (lf 1744981) (lf 3227925) (lf 126456722931776)) (node (lf 4094074901) (lf 140202699514015) (lf 3391835) (lf 139653412798566)))) (node (node (node (lf 4630814725) (lf 8120705049) (lf 59930162520101) (lf 3408231)) (node (lf 83417800140907063963435012) (lf 46734412161093) (lf 132507057823917) (lf 1597464)) (node (lf 35736342700049) (lf 15906611405) (lf 208915598770236) (lf 14228455508)) (node (lf 11611185293) (lf 136903762043081) (lf 3309875) (lf 16644595832))) (node (node (lf 1122313) (lf 106115557187765) (lf 131407143297191) (lf 3391859)) (node (lf 84022336846697872777953286) (lf 98530627489893313900199942) (lf 140203907735727) (lf 105563585773596)) (node (lf 1368227) (lf 53331750412361) (lf 141304358969537) (lf 12080472116)) (node (lf 16040452263) (lf 1826911) (lf 3293511) (lf 126458065109076))) (node (node (lf 86321394720901) (lf 69823216672815) (lf 66528037642313) (lf 3473789)) (node (lf 87421711769747) (lf 12101532526851584983048) (lf 9445818464107210014896) (lf 117658348077086)) (node (lf 10846928735012479320070) (lf 132505178579145) (lf 3293443) (lf 1925174)) (node (lf 132504104607917) (lf 123710025195735) (lf 3375445) (lf 138553498501216))) (node (node (lf 7674638256168252833928) (lf 4362575921) (lf 909419) (lf 105562780467216)) (node (lf 34636831121435) (lf 1925325) (lf 2072757) (lf 14228414548)) (node (lf 1417379) (lf 1531270608053633044) (lf 3277083) (lf 136352327729216)) (node (lf 103915996881045) (lf 193520556818512) (lf 3318163) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe12407c2b50709 0x1d82408c2bb078e 0xa409c75b08a6 0x80240ac0b9017a) (w 0x54e0518153049e 0x205e051814d0401 0x98440cc50b0a4d 0x20761b683869037)) (q (w 0x207e28b84eb06f1 0x159c2b4865d0bca 0x116c21686170c32 0x61a410c48b0546) (w 0x1852411c26904da 0xf2c1c548258cb6 0x20a61f88390904f 0x170c415c6670bd5))) (q (q (w 0x20be1e8881a905b 0x180c418c65b0cb1 0x100c41ac5171067 0x20e62538524906f) (w 0x199241dc36d06f5 0x20fe32b883d8cce 0x145c420c8310c69 0x2c4413484389a2)) (q (w 0x211627f8808904f 0x4ac375484789fa 0x61a424c7df0f02 0x10d2425c26704d6) (w 0xe8c351484d882e 0x1a9a427c6b30d42 0x214635986a1074a 0x214e33286670c89)))) (q (q (q (w 0x21562f586670bbd 0x1f74374812b0efd 0x15bc31e84f490af 0x216632a85ce8c7b) (w 0x199442dc6670c01 0x217e137853090bb 0x18ec2f8486187ea 0x11ec28448638c46)) (q (w 0x219e277842890cb 0x180c434c65b0bc1 0x216e42d85ea90d7 0x17842b28603080d) (w 0x1826305860890db 0x178a437c50b0a45 0x13ac29148718c96 0x21d6285852490e7))) (q (q (w 0x95e28582570a4d 0x2fa43bc6670cad 0x11d428440bf8af2 0x21e60eb81868af3) (w 0x18ca43dc1e3051d 0x13dc3a3487d8cce 0x137a440c4fd10ff 0x17fc2ea488383c6)) (q (w 0x22160bd82f70b2e 0x221e27f84f70e89 0x1ed4444c4fd0e65 0x223627e87149117) (w 0x802447c1e30511 0x158c2cc48918292 0x9bc082459982f6 0x1c3c3cf8014820b))))) (q (q (q (q (w 0x186431d85e48f3f 0x1aa244ac37d1127 0x210a44bc6b108b2 0x142c24584a7089a) (w 0x226e43683809133 0x5da44ec60b0bcd 0x4fc0b9489f83c6 0x192c32448a1827a)) (q (w 0x229643486469147 0x5ea453c6670c39 0x21f433245978b2e 0x1322454c52510fb) (w 0x153c27248ab866e 0x22be4528506915b 0x22c60eb814902ed 0x41609583e90209))) (q (q (w 0x11e40bb81a109bd 0x11e40f181749167 0x22de325865c916b 0x22e635b853b0d61) (w 0x22ee3b7853f0f89 0x18b2089c1130d1d 0x216625a82f710b2 0x19ac2f7c64b0bdd)) (q (w 0x171a45fc385117b 0x230630285c78c96 0x190c2ad48c385c2 0x231e0018595118b) (w 0xc462c8c50ba1 0x20d41ff48c985ee 0x1a4440a8698906b 0x196428d48158d3a)))) (q (q (q (w 0x20cc28d48cb8aca 0x1742467c407119b 0x231417b48d18c86 0xe141c483c1102a) (w 0x22e240ac69d0d5a 0x146c28f850b0916 0x23161e483849173 0x234e2f0865b0b89)) (q (w 0x217429348d585b6 0x15862b1856091af 0x152c2b1c20d0d35 0x236422d86b091b3) (w 0x13f427c86970d52 0x13bc21248db8d32 0x178430a837911bb 0x122c2e286158aca))) (q (q (w 0x236415186b105b6 0x13f427c86970d52 0x1a8c35a82af11b6 0x13f434b48db8d32) (w 0xd3435888d911bf 0x236627d869911b6 0x236e337860907fd 0x2362470c82f07a2)) (q (w 0x20ac32b48d989ee 0xf2445c838511c7 0x14ec34d86b70462 0xf1c40a48e58a96) (w 0xde415382a9070a 0x15bc2b385eb0bc6 0x8c445c86570cba 0x1a5c27c86a90d36)))))) (q (q (q (q (q (w 0xdb427b86b509fa 0xe144718516902b 0x14fc35b83c90a16 0x2394358848b102a) (w 0x13e435a86970d52 0x20561b684f709fa 0x16a445cc60b0be5 0xb1c40a86a491c7)) (q (w 0x13ec35188d90d42 0x142c28b4815855e 0x239604d837a91b3 0xde40fa841d09e9) (w 0x142c28d851706f6 0x13dc27c86b50d52 0x17ac2b786570bbe 0xe142f685650c7e))) (q (q (w 0x1a8c1b682af0792 0x101a46fc8df09f6 0x83434c48e79066 0x1ac4244888291d3) (w 0x7e415188210856 0xe041bc84ef0d2a 0x19742b385e30c2e 0x1a6c40a843f087a)) (q (w 0xb1c35082a311d2 0x13e435488df0d4a 0x13dc35a84fd0d2e 0x10ae27d86a30d6e) (w 0x137c0dc81e302cd 0x145c244848b0d62 0x10f401e842b027e 0x1a6c2858815087e)))) (q (q (q (w 0x1a5c27c86a911d2 0x1adc27b86b509fa 0xe361c6850882cf 0x237e352842b8a5a) (w 0x9bc34748eb86da 0x834105869b0176 0xe142f9856b0b52 0x1a6446f81eb04a6)) (q (w 0x1a8c4758157055e 0xefc27e869709f6 0x20540b3852d0a5e 0x100a0b3c43d087e) (w 0x177c300837b0196 0xdb41c285eb0ade 0xe341df82af0e6e 0x1db240ac43d09fa))) (q (q (w 0xe3246fc7750546 0x48c201438d887a 0x209c36d826f0e96 0x17ac301820f0eaa) (w 0x177c2f0856f0aca 0x23ae1078754904f 0xabc413837b06da 0x20541c68097077e)) (q (w 0x1d642458760871b 0x10fc1c6852e902b 0xd34203438d82ce 0x10fc1c6852c904f) (w 0x23364668402871b 0x66e272819b09b9 0x1d4a476c85b0805 0x13ec39a88ef841e))))) (q (q (q (q (w 0x66c25148f189fa 0xe34478419b89ba 0x182c2e5438d82ce 0x15f62b6857c8b97) (w 0xa3c146824b1095 0x90414548f3824e 0x23cc0eb81871096 0x23c40b348f5824e)) (q (w 0x23de163875091e3 0xe041b682a30eaa 0x220c40a48f986f6 0x159c32e85170912) (w 0x1d2c28588f90bc6 0x83c10c87670eb2 0x220c3a148fb812e 0x222a441c4890916))) (q (q (w 0xdb41518737058e 0x1aea445c37b0702 0x1b64445809311ea 0x159c33285e3105e) (w 0x145c32b865d0ade 0x84c285872d1106 0x1cac3a087490e76 0x141427e84f911f6)) (q (w 0x58c21f843d027e 0x220e15183788ccb 0x1972445c0930d75 0x13ac1bd48f590e2) (w 0x19742f388fb8a36 0x16842d185670ad6 0x168e47c87588b43 0x156e2ae855b0005)))) (q (q (q (w 0x59c1c686650e51 0x2154462455d91e2 0x1372394c36d06f6 0x1c9416d88f9867a) (w 0x145c244848b0846 0x15942b385c50cba 0xa8c1c085e10bc6 0x101a211c4f90e46)) (q (w 0x79c19e86790242 0x122438c84df09ba 0x197428d85170462 0x178c2b285670c06) (w 0x20841c087250bc2 0x1c8a26ec0970546 0x1c7421184dd09f2 0x142c3948721058e))) (q (q (w 0x10f415780970aba 0xe344788665087e 0xc64251442382ce 0x139226ec4df09ca) (w 0x1994446455d867a 0x108c0b3838d11e2 0x1ccc151873a871b 0x1d6415187508847)) (q (w 0xc4e18985168ccb 0x19ea33cc0970e55 0x15b42d54719869e 0x1c86109872a8b57) (w 0x1c9627e87238432 0x59a410c163030d 0x152c3a1488d8e4a 0x23c639d872d0916))))))) (q (q (q (q (q (q (w 0x169247ec2530a49 0x197428b456d8ada 0x152c2f188150ace 0x5ea2b3c74b0b46) (w 0x83c2b345a3918e 0xb6a2b3c50b012e 0x116c1a685650b8a 0x152c28b87430cb2)) (q (w 0x1cec39688f10846 0xabc27c85670e66 0xe340b382c70a16 0x23042034567911a) (w 0x178e29d87828b4b 0x1d9a446c7210e59 0x23541c048c7841e 0x1fb422d834d0546))) (q (q (w 0xb6a46ac7b9100e 0x17243b6845b069a 0x1df41c085e50ad2 0x235429f877511be) (w 0x15a42a585e28ad3 0x7cc04b82190ace 0xe341638167055e 0x16540bd456989f2)) (q (w 0x178e10987608b2b 0x145c46ac8f506f5 0xdec275851691ff 0x240e2ef86571203) (w 0x1092482c2130ea1 0x174417b490789d2 0x242611f81868ba3 0x61a2b3c4fd0acd)))) (q (q (q (w 0x146a121c24f0486 0x178432c837909d6 0x18ec31c424f8aca 0xb6a32cc6070c73) (w 0x116c485c4071182 0x243e1a682a3121b 0x1d0c091834d1219 0x108c29f853b0e5a)) (q (w 0x13f439987490e76 0xe3427c85690ace 0x159e1638167055e 0x15a6151845b05b5) (w 0x24363a8820f0e65 0x1c8c3a5820f0e59 0x172631d85c88e47 0xe02445c0971115))) (q (q (w 0x15ea2b2c5650bc2 0x1554001457b90d2 0x83c3b245558aae 0x13dc2f0c8810aaf) (w 0xa1a2b3c1670ace 0x100a488c1c90452 0x17840b349138232 0x245e2bd837a922b)) (q (w 0x1d5410784fd0e6d 0x159e0b385671233 0x1ca446280cb11d9 0x1d22394c36d0792) (w 0x23b63b3820f09fa 0x13f4391491b8a7e 0xe2248dc91b123b 0xdec2ef856f0bd6))))) (q (q (q (q (w 0x159c394891a8adf 0x59c1578915071a 0x159e1b688c4871b 0xe32394c0b10db5) (w 0x15ac330438d89ee 0x1cd447781668ad7 0x1ea0b3c38d09fa 0x2dc395407b80c6)) (q (w 0x59e27d8166871b 0x2316305861b0859 0x239248ac20d0ecd 0xde2436c36d10da) (w 0x246e2f586670bbe 0xffa48fc48b0a2d 0x8343a8492190b6 0x249610687609247))) (q (q (w 0x238e10588e30711 0x1d4a493c4fb0edd 0x8343a9492989f6 0x24b627d87349257) (w 0x2422497c661123d 0x24543a44909848a 0x148c43e84d2922b 0x24ce10787569263)) (q (w 0xb541d288510e72 0x13f42968335059e 0xa6c28285090856 0x59c21f843d007a) (w 0xf447686b6807b 0x1e0c27e8914807b 0xf40b387e10a9a 0x83427e87388857)))) (q (q (q (w 0x59c29f87730eae 0xf601e842b0a7a 0x238a215c6670c25 0x137a21ec2610176) (w 0x134a18cc4e50632 0x74c484443f9152 0x1af2309c28d0516 0x24c41d46678126)) (q (w 0xa3c0ee88228fc3 0x23b612388a98516 0x1f2063c0c70711 0x129c291491580e6) (w 0x35c06c8884926b 0x3662bd80d081af 0xb8a2bdc64b0cd5 0x3641be493791a6))) (q (q (w 0x185a49cc1090126 0x21541bd493b916e 0x242249fc81d127b 0x24f2400c2491002) (w 0x1cd41b6881d1116 0x92c0c3493d89f6 0xfa429849418482 0x245e48b80d09287)) (q (w 0x10dc28c88770c39 0x146a30ec4170916 0x2356285887791aa 0x23524a2c8630711) (w 0x4bc14749478126 0x252e0a082009293 0x131a1dec3bd081d 0x12cc442494d866e)))))) (q (q (q (q (q (w 0x20b416f494f8962 0x134c325863685bf 0x15ba416c4370c42 0x20b22b7c36d056a) (w 0x20b620b84a70916 0xa3240dc3db1035 0x189421c495183aa 0x238c2f984f10c16)) (q (w 0x23d428e45f38712 0x185a4a9c37f11c7 0x224c21246178c96 0x15ee2bd862092ab) (w 0xa2c14781df1095 0x188e31d862292af 0x10421f3c3e70825 0x14621efc3df0772))) (q (q (w 0x23142f344118916 0x18ec30c48c58916 0x18ee23185088c33 0x6e414649598a92) (w 0x914484884b12b7 0xa3c0ee884a92bb 0x1cc0e3495f8516 0x24244ae884b03a6)) (q (w 0x1922039c95f048a 0x71e283851b116e 0x20ac32246498a16 0x214e4298506916f) (w 0xdb428388b7070d 0x25760708226916f 0x206245ec8bd1039 0x2244a5496190a6)))) (q (q (q (w 0x141c452837a92c7 0x10a421585ea914b 0x105c15a82a30712 0xf6c45e881a8857) (w 0x2241bd45eb8176 0x22f601c84469037 0x259628b884109ad 0x24524b3c6690a49)) (q (w 0x23d428b42838506 0x25a61a882e2922b 0x11be237836509c9 0xa191c32300d5) (w 0x16406b45618ac2 0x25ae08580f301ee 0x25aa4b2c50b12c9 0x1c403780d70476))) (q (q (w 0x160c2c381030202 0x94c14540718216 0x187c21b40d78452 0x42e20b84368203) (w 0x141a2c1c36d1149 0x8a44a545878c8e 0x25ae25285349297 0xad44b6c4170871)) (q (w 0x25c6114864892df 0xa3206cc0d90701 0x29a4b9c12b1096 0xdf2005c00b000a) (w 0x192c31040a7918a 0x192e1b6893e8c43 0x15ae2f3856b0a3d 0x15e22c4c5b50b11))))) (q (q (q (q (w 0x23442dc45e7874a 0x12442dcc2ab05ee 0x77c14748c58916 0x9c429848d1848a) (w 0x9b4298493f830e 0x132624384c892eb 0x1312169c29b05a5 0xa6c16844c5890e)) (q (w 0xb3e14d82ce85a3 0x5a2156c2990559 0x121c2634169827e 0x121624284a2898f) (w 0x22aa0aac13d02a9 0x121c4a644a3890e 0x179e2a485e6890f 0x126224dc47d0935))) (q (q (w 0x4dc0af449988fa 0x4e609c81f0826f 0xafa0afc2910555 0xa4c16041f18526) (w 0x51609a81448557 0x12d215fc47f096d 0x120420c42c188fe 0x4d609a81468833)) (q (w 0x22ca0a3c45112dd 0x4a44af44b583b6 0x20b6226882c896f 0x253a455c47d1189) (w 0x4a403948b388fe 0x1876226861c80e7 0xa462c4fd1279 0x1564001455f8abe)))) (q (q (q (w 0x5ee2c9817a8007 0x4e20dbc59b036d 0x173417b41398b3e 0x164e2e782f68ab3) (w 0xbda2cdc5d305ed 0x175c17b459f8baa 0xc562ec831485ef 0xeca2e6c5f70765)) (q (w 0x17e41d945cf8bf6 0x174e30784188767 0x13d220cc6110831 0x190427a45d58c7e) (w 0x173632d85cc89eb 0x173a2eac65b0ba9 0x16d42c245cf8c16 0x5ee329817a8b0b))) (q (q (w 0xa2acc6530ab1 0x19542c940038caa 0x15de32185768b27 0x163a2c5c6430b15) (w 0x190c2de458f8c86 0x16f632186268b6b 0x166a2e9c6430ba5 0x17fc2c0459b8c5e)) (q (w 0x16fe2ff85be8b03 0x167a2afc5ff0abd 0x16cc2b9459f8bfe 0x16762d9859c8ae7) (w 0x52180c3010029 0x1e5c00a42998532 0xa6e14d80148b67 0x5217dc2fb0029)))))))) (q (q (q (q (q (q (q (w 0x1c6c00a4307860e 0x17663c880148baf 0x522fbc7870029 0x1dac00a45f98f12) (w 0x17fe3d180148bf7 0x52305c7a50029 0x1e2c00a460f8f36 0x189e3a780148c23)) (q (w 0x52317c7950029 0x1e3400a463f8d3e 0x190e39880148c83 0xc2a00ac6810029) (w 0x2418540138026 0x3e007830a8013 0x1062185c7090b65 0x4ec2e944198276))) (q (q (w 0x16ce37785d68277 0x17da2e9c7050bb1 0x1bfc2fc45d78dfa 0x17de37c85fa8bb3) (w 0x182a2fcc7110bfd 0x1c2c30745fb8e26 0x182e38086108bff 0x18ba307c6f70c4d)) (q (w 0x1a4c31f46118e0e 0x18be38186408c4f 0x5231fc6f30c85 0xa4445540158cee) (w 0x10ae228842a8c83 0x2400780130f3d 0xad439e46438ffa 0xf542cf46538e66)))) (q (q (q (w 0x11643b0465587b2 0x117c3d6465b8eb2 0x11743a8467788b2 0x13a428b46818eb2) (w 0x1a7e4128831084e 0x1c6e1b8836f1191 0xb8a398c0930701 0x24c44d474f869a)) (q (w 0x16962d282e28ed7 0x13bc10081410851 0x20941c083790112 0xefc1cb478790d2) (w 0x7740e981868f13 0x2ae055855a83a7 0x7761a0834705ed 0x21a1e2c3c50805))) (q (q (w 0x28406f878b8182 0x167c315849a81bf 0x1e3642e84028937 0x1b6a3c8c3c30805) (w 0x21823cac76704de 0xc7403545398a72 0xb0e161882880d7 0xc7620b84a70869)) (q (w 0x2400780130bed 0x17c027807e8f2f 0x17e1a38406809f 0x19d2055c0b30155) (w 0x1092059c12d024e 0xa5c3c787a10916 0x142c208479b8522 0x8f62d6823c8f43))))) (q (q (q (q (w 0x1a7a111c22302f6 0x120c11145ad8916 0x145a111c51f0a2e 0x143c28d47a38906) (w 0x1e7a414c22f0f4b 0x1492455c0c10186 0xde20d6c1ad035e 0x138a464c2950522)) (q (w 0x15642ed493d894a 0xb1c1c845db86aa 0x1e8e23e87a2929b 0x18524a7c18b0a3d) (w 0x1e924afc495054e 0xcc21c422b8456 0xe04153871a92df 0x1b4a4bbc8c906f6))) (q (q (w 0x25ba369c249048e 0x12e427240318062 0x25e620b842492df 0x25ee241847f0a45) (w 0x25f612a85130a4d 0x11023ffc4ff0ffd 0xd9c176497f858e 0x241e48385189303)) (q (w 0xb8a014c0290531 0x3c2e94299869e 0x253a4c1c0090026 0x1c44400494f831a) (w 0x4f401448018492 0x1dee3bd87968053 0x1e5e18783110c29 0x1da4c2c5130a49)))) (q (q (q (w 0x23f24c3c07905f2 0xc4440f48fd894a 0x150c42f4989861e 0x167c31584989317) (w 0x263e31882c0931b 0x182a2d1c2330b45 0x1f2c0098009001e 0x230646082e28f97)) (q (w 0x101a4c8c4b90881 0xdbc1bc48c39186 0x150c41185309327 0x77c411852e932b) (w 0x122449e49978a86 0x266649d8424927b 0x266e24a830f0a2e 0xa224cec25f0b2d))) (q (q (w 0x145a4cfc22904a6 0x1e3440c49a18842 0x268e25c852c8f1b 0xf444d2c50b1199) (w 0x26a61398530934f 0x26ae1e683c30b3d 0x26b61e683c30ba1 0x1cc30981c31211)) (q (w 0x101a039c129096e 0x7540c343498692 0xd4c4b249af83be 0x230646083fe92cb) (w 0x26c63c38229049d 0x8024d9c48b0c29 0x209421249b5848e 0x1ae44768674936f)))))) (q (q (q (q (q (w 0x1b5e37386d70dda 0x101a373c1e7051d 0x143428b46ed83ba 0xbbc01282e891db) (w 0xbbe15682e8804b 0x26e6201886b06f5 0x14c429681c30989 0x100c42e85229377)) (q (w 0x26fe25f852e937b 0xa624e0c2891212 0x24c1bd42998092 0xa8424a84249387) (w 0xd601a81f0938b 0x7c630d889d06f1 0x12544cd842509d6 0xa9c40f499b861e))) (q (q (w 0x271e4188869092a 0xc9619483250869 0x1e12316c62d057d 0x2726149829105b6) (w 0xe424e5c3cf0809 0x64c0a249cd87d6 0xaa404a83808327 0x14d42528436939f)) (q (w 0x20c4453851b09d2 0x274628386470c8a 0x141a0e3c4eb038d 0x100c302c6051146) (w 0x110401e84429147 0x8c428c403d8a42 0x275619b82d093a7 0x14224ebc34d07fd)))) (q (q (q (w 0x15e24ecc4750a96 0xd5c20945798746 0x129c285884286af 0x129c285893093b7) (w 0x19a441884109263 0xb4e19a82d293bb 0xcd6245850b087d 0x141a21fc3db0c95)) (q (w 0x26c42c349df88ae 0x13bc4a949e18546 0x13ac28e495389d2 0x186444e865f06fe) (w 0x22521bfc4250c36 0x254c28e842509d6 0x278e4128586912b 0x14724cbc4b9132d))) (q (q (w 0x18f433081fd083e 0x17a42ef889d0ada 0xabc1c849e586fa 0x22f601b88bc93cf) (w 0x100c300882b070d 0x27ae465866893d3 0x217a4f6c45f0a0d 0x814293485f8a7e)) (q (w 0x27be415883d070e 0x177c28d81f706f5 0xdb428589ef0cae 0x27c62b9805c93df) (w 0x27ce25482b30869 0x196626a8659080d 0x27d646888230515 0x20724fbc3cb1039))))) (q (q (q (q (w 0x181420349f98176 0x15542db815e93f7 0x16de473851e82bf 0x203a302c60507fd) (w 0x14c2473c2a31236 0x117c302491b8a7e 0x59c2214605869a 0x11744f041678882)) (q (w 0x27f619c84c493c3 0x138e244833d09c5 0x1c5a4ffc2a30e61 0x83c38b4a01842e) (w 0x280e34a84fd0e2a 0x1a545018a010e4d 0x9040e988f29403 0x235e46b840283a7))) (q (q (w 0xe9a460c0cd1181 0x10d2501c50909f6 0xe2e1c58a0590c6 0x1342503c2c705d1) (w 0x129c49a887d90fa 0x74e0e984b69413 0x226a069c0d301e5 0x139a079c5a5019a)) (q (w 0x15ec29244b786ca 0xef609783bc8b4b 0xe02505c95506f9 0x11342134a0d8546) (w 0x2dc1c44a0f882e 0x11644f1879a9423 0x13f4397479b8f1e 0x285608c84069427)))) (q (q (q (w 0x27a250bc4bf0a65 0x286605d83cb021a 0x103e1b2839b081d 0x17250dc2170f39) (w 0x53c10045718ae2 0xbbe01282ee943b 0x100a50fc58b0269 0xec1ca4a21821e)) (q (w 0xb341c9403b8722 0x91c50e40c38186 0x5c40de828c859b 0x112616384488727) (w 0x1524511c4770a11 0x18942e589c8944b 0x1d324e4c455086a 0x129c4e44a27841e))) (q (q (w 0x27263c282970526 0x1fa514c3a70a11 0x1a72032c36300ca 0x17b21b1ca13144e) (w 0xd642724a13936e 0x28ae0ab8170944f 0xd8e3a683631435 0xe423a6c3cb0805)) (q (w 0xd8c34e4a1b85a2 0x1a76457837886c7 0x14b2457c36505e1 0x38c1134a2d87ca) (w 0x1b0612386c081c7 0xba4012831b0559 0x28be138895c804b 0x5d243cc1cf10f1))))))) (q (q (q (q (q (q (w 0x22120e8c16303a2 0x20da518c25b04be 0x6cc09b4a338a16 0x109251ac4350872) (w 0x145a4f1c48b13c6 0x142c4de4a378922 0x27ce22a89f29473 0x44a51dc21911d1)) (q (w 0x2742b041138246 0x4c3134a3d811e 0x1abe3578009001e 0x28fe22b845f0fe1) (w 0x290628582390a35 0x13160e2833b0989 0x16a62d488b91039 0x10e2215c36d0855))) (q (q (w 0xd344614439928a 0x2516044883a9187 0x10a24e0c5431381 0x21cc1c34a438546) (w 0x29161df893490e7 0x291e2ea85ed1421 0x292628583c91269 0x292e28583c90a45)) (q (w 0x1a42526c0a9072d 0x13f438686f5042e 0x242441189508e1b 0xb3a4a8c9f511a2) (w 0x1d324fac443066e 0x12f45134a4f821e 0x1c3410786f0944f 0x1c3625c803c8de3)))) (q (q (q (w 0x1a4637a86f10d21 0x1c32378c3a10a11 0xccc26446f588c6 0x104a386c4df09ce) (w 0x8a4147441386d2 0x4ee14b813a94a3 0x25b220cc2970831 0x119c0e8496d889e)) (q (w 0xc76226831c83a3 0x254224dc47d0935 0xf244f749518a86 0xe4e0e7839293df) (w 0x1daa4f1c45913c5 0x14c345476b8232 0x22cc09d47278e4e 0x6540da82210b2a))) (q (q (w 0x1e8c28b88190a46 0x20c42ea85cd0cde 0x20c40e85ed1172 0xdb41b181ef0172) (w 0x8842ca40838d22 0x20642918195036a 0x20c433787a30a2e 0x2f41c485ed1172)) (q (w 0x15d42bb8555056e 0x267209dc69106c6 0x145c40c81950442 0x22e4418866f0f46) (w 0x16522bbc6910bda 0x195c4bd8517032a 0x97c2ea863d0cd2 0x267634882090442))))) (q (q (q (q (w 0xbdc04f80ed0b9d 0x20c42ea87a303ea 0x267429386690cde 0xe1415882b50832) (w 0x156c2af85610aee 0x4ec1b180bd016e 0x3b406d413b8d22 0x1264256859f0766)) (q (w 0x88412f817b0c52 0x145c40c8523032a 0x20c433785810f46 0x17b445c85ef0aee) (w 0xd8c041813b103a 0xa9415185eb06da 0x18f2041c691053e 0x2e410485610832))) (q (q (w 0xe1c40c82b7056a 0xd8c415883d070a 0x20c1bd40db8d22 0x36c32b85df0a36) (w 0x20e1b682a3054a 0x18c420c848b0581 0x97c0ca84f50b32 0xac415a82090442)) (q (w 0x148c4bd85170a36 0x19841c283871032 0x177c44e882b107a 0x1a441b6808306f2) (w 0x36e348815e8107 0xe22076c4a50ab9 0x4ee15a8375015a 0x57e1a6848b0b6d)))) (q (q (q (w 0x105c104c2b50869 0xece3f289828583 0xf7220cc4ef1149 0xe221eec5930bfa) (w 0x123421244f5856a 0xa8627782a1091b 0xde206dc0db06f1 0xc4e41888690626)) (q (w 0xde428d801d0b45 0x1a44418886906f6 0x15542ba809e8abb 0x13bc1c3409f8d22) (w 0x1f9c22e87b28aab 0x216c40e45758cee 0x9bc4a1457787fe 0x13540c6849a8b03))) (q (q (w 0x8cc28d449b89a2 0x17062e082aa8b47 0x22ca038c69100e1 0x1a4400145cf8d22) (w 0x17f6348871a8007 0x156a2b0c6910ac1 0x1a442af455b8d22 0x165e34885968abf)) (q (w 0x16522ccc6910b31 0x1a440bd45958d22 0x19de348897682f7 0x2212111c6910445) (w 0x1a44055471b8d22 0x1f963488a308157 0x139a348c6911479 0xe64352485b867a)))))) (q (q (q (q (q (w 0x1d6a442c6a30d66 0x165a459c759089e 0x141444249438abe 0x25de27b8764910b) (w 0x26e2264c4c909c1 0x3c31749838782 0x18be3ec80130012 0xcc2ea81f5013d)) (q (w 0x74077841d0102 0x146c28b8385103a 0x20c42f7837b06f2 0x292c334866b10d2) (w 0xdb41b1850b1472 0x158417b41f58792 0x25264a089488fb3 0x13c40fe841f12a5))) (q (q (w 0x223e447869489e3 0x5c24a9c34d0b71 0x1b12011c1750046 0x2082048c0970122) (w 0x1342222c445027e 0x20f42568523064e 0x208632686390c8a 0x27a001c003017d)) (q (w 0xf042e8409f8102 0xa7c3ec40bf878e 0xe601c82ce933b 0xaae2e885b50555) (w 0x20a167c0bb116d 0xdfa041c50b0792 0x20e21bfc2390916 0x85c3af4a318a16)))) (q (q (q (w 0xbfc18283090d5e 0xcd62538334947b 0x1ff427e820f0e81 0xc24357875f147a) (w 0xe0217fc2ff060a 0x1c6a182c42f053a 0x14fc29743098926 0x1d7e285891e8e83)) (q (w 0x17023fec2b505b5 0x2e41c345c18ac2 0x63c0ca8426947b 0xcd6226833494a7) (w 0x165250dc03b1435 0x1c6a52ac1450b16 0x142c28c4a578956 0x296e0a0817694b3))) (q (q (w 0x297651a855f0b21 0x297e245834d13b5 0x129c28589dd0a49 0x134c13d883893bb) (w 0x20c4319866d0822 0x122c30f88a70c46 0x220a13dc50b094e 0x24d2319c51711ea)) (q (w 0x1884104466d917e 0x24d4336866b09de 0xdf241cc2b5094e 0xfc52d48bf8546) (w 0x109252dc2e30852 0x148a0c9c4290326 0x264a530c3cd0962 0x5ec3144a638546))))) (q (q (q (q (w 0x25b615e896c8c53 0x299645b80c50b05 0x2b605680b50ac1 0x278a05ac50b1269) (w 0x1342533c4170546 0x28da0c6c4d5031a 0xb6a51bc6471062 0x165a534c327065a)) (q (w 0xc4a12ac25904aa 0x13a421b431386da 0x29b605e855a94d7 0x6c60d881b5086d) (w 0x29be14e833d05d5 0x156a433c2a310cd 0xcc04f4a71813a 0x158415e8388813f))) (q (q (w 0x124426b4a73815a 0x1b0410049899312 0x10a404480930282 0xa4414b876906fa) (w 0x1fe214bc82510d2 0x4bc37046c189a2 0x13fc3b246e1824e 0x8840da82648ed3)) (q (w 0x29d6324886f12c2 0x1aba53bc55f0271 0xac43ec46af87c2 0x13fc35a42b1854a) (w 0xa53dc69714f3 0xd8c2018099021a 0x88429340038102 0x8bc28e45138a26)))) (q (q (q (w 0x1ffc39f451d8a1e 0xe1400e809e8fff 0x1914434882b06f2 0xdb428388b70c8e) (w 0xcc001409f86c6 0x193c4158609070a 0xdb428388b70c8a 0xadc1584003813e)) (q (w 0x1da439542b1853e 0x208e17f882294fb 0x212a0c3c2ff030d 0xbfc479484b85fe) (w 0x137617f84dc91e7 0x2422121c2ff0485 0xbfc4a0490985fe 0x66e17f819a9283))) (q (q (w 0x25ca4abc2ff12ad 0xbfc49f497385fe 0x184e17f8612927f 0x22a2004c2ff0011) (w 0xbfc00748a985fe 0x4e17f8012801f 0x27024cac2ff1329 0xbfc03949c185fe)) (q (w 0x26be17f89ae80e7 0x265a4a8c2ff12a1 0xbfc0e9499785fe 0x21e617f887883a7) (w 0x11124a4c2ff1291 0x130c40042ff85fe 0x151413785330516 0x1a9c095868e888b))))))))) (q (q (q (q (q (q (q (q (w 0x29fe004863e9003 0x8ac2d183130e35 0x252c28f4a819062 0x1d82541c69f1297) (w 0x5ec11e4a858972 0x203422287f482f7 0x183a11ec7df0dd6 0xbda222c0090026)) (q (w 0x232404582a714e6 0xdb44e7837b06f2 0x1d842338990901b 0x14c17549918eb6) (w 0xba2175c7af0d12 0xd4c175875108da 0x32c4c88407067a 0x147c0c7814485d3))) (q (q (w 0x63e418848b0b5a 0x2b41c482af05d1 0x203414e82a705ee 0x273c1bd888306f2) (w 0x21a414b882b0c12 0x141c32386450c9e 0x1a641e083c706da 0xe0c1fd83a91402)) (q (w 0x2b63b383770a0a 0x223c174c4bf1211 0x63c35885430a66 0xa9c32385d10b16) (w 0x9bc34e85070552 0x1a6c35b86b50d1e 0xd8c10b81f30d26 0xdb41e383c1015a)))) (q (q (q (w 0x2a1429940ad877e 0x212411e418f8f2a 0xf7419680c6847b 0x20ac1bd8379054e) (w 0x191c3228869052e 0x4da063c36d0a0e 0x157c53b859102f2 0x105c4268437057a)) (q (w 0x6cc4b68a76826f 0x18c409b82bf02f2 0x273c1bd808514e6 0x191443485d5114e) (w 0xa5e20b836d0c8e 0x105c45381370c79 0x19144158296826f 0x1f7a14bc1f30a0e))) (q (q (w 0x1e542998545123e 0xaa448f87808553 0xdec0428137094a 0x21a441885d5139e) (w 0x105c1b686470c8a 0x4de0f982970a0e 0x1d6c3a58545031d 0x8f43c0418f8eae)) (q (w 0x191c418818f123e 0xbd41d881370a0e 0x31e1df80c705e6 0x1d9a09bc1411369) (w 0x31e0568699018e 0xa34145823f10f1 0x1a9c400826f0a8a 0x1a4c34d86b70d1e))))) (q (q (q (q (w 0x15142a187da831f 0x31c10b818e847b 0x156a056ca01015a 0xe2404c808d057a) (w 0x257c415837b0ba2 0xdb4323864510d2 0x31e1b180bb0a0e 0x1a3406389a30d55)) (q (w 0x1a6435a8951025e 0x2a0a063c6930a8a 0x191c04482979062 0x1ac424585070b06) (w 0x1a6c35a86a7018e 0x22c418d8484818f 0xd9423c84e705da 0x4bc43d42a983c6))) (q (q (w 0x4c420942bf848e 0x1d441d580490cfa 0x20ac1c482af0552 0xdec48b85df007e) (w 0xafc35e80930212 0xddc3ab823d0ec2 0x2c4282836d0706 0x1a7c09b86bc847b)) (q (w 0x160c32380890126 0x132c3b288150a0e 0x2804063841b047a 0xefc06382170e96) (w 0x2b41ea83d90796 0x31e10b8766815b 0x2b605681378d6e 0x1a5a11ec1fb0a3d)))) (q (q (q (w 0x160a175c2170422 0xbac179c6990cf2 0x84434c40ad815a 0x141c14b864685d7) (w 0x8443a542978916 0x25ca1d5c72d05eb 0xec62a781e311a2 0x208a174c2e90511)) (q (w 0xa3414783dd848a 0x2424411828a8827 0x104e20981cf03ae 0x8f6418823d0d3d) (w 0x18fa2c8c85509e9 0x91c36746318422 0x1f9c3588a1d0126 0x17c4a946898112))) (q (q (w 0x193c304829113f6 0x3bc111469f8a0e 0x147c268894f035e 0xa442dc86411312) (w 0xac41704223803a 0x1f6e148808b0192 0x1f6c3efc5010d51 0x7cc34f83fd0446)) (q (w 0x1a7400e83c1078e 0x191c418886906da 0x193431c864f0b96 0x49c36542238a0e) (w 0x1c1437180930826 0x1a242a185010d52 0x88e1e58a010446 0x1ad450e80930da5)))))) (q (q (q (q (q (w 0x22411183fd8fd6 0x88e1b688a51402 0x2b411185010fd9 0x1b2409586b88447) (w 0xb34364469d8dc2 0x140438242cd8faa 0x1a7416685450826 0x1a7e044818f0126)) (q (w 0x22435380930599 0x6bc287817a859b 0xc4c28f84d1129e 0x16e4320830f1312) (w 0x24c04583890562 0x232400e87df0162 0x20c4415863906f2 0x191c322864d10d2))) (q (q (w 0xac60f9836d0a0e 0x1f7c04985010d95 0x15141588689057e 0xb3434f83d907aa) (w 0x91c36a42b19402 0x1adc3f68093143a 0xac41fe42cd8112 0x28040568089059a)) (q (w 0xbca111c5830446 0xac611186970422 0xb36009800f14fd 0xa2c14781d71045) (w 0xac410b867885e7 0x147a111c5830446 0x84430742b183ee 0x1c006860e861f)))) (q (q (q (w 0x85c3a543fd8022 0xeaa33cc69b0c83 0x2b411187750a02 0x88e10e82ea815b) (w 0x145453d821714f9 0xa1a056c0ad0446 0x1caa344c84b10f2 0x13fc395469f842e)) (q (w 0xa3235cc21d042e 0xeaa369c82310f2 0x9cc0c343ab89fe 0x1cac04b869884e7) (w 0x85410f86988dc3 0x20360188a348fb7 0x2b2424c2310a3d 0x25c39c40ad8fb6))) (q (q (w 0xadc1c4487b8d4e 0x223e20b8428856f 0x222c346809b0d2d 0xade05e82b69163) (w 0x1ad2464c479096d 0x1a6a4a7c765042e 0x1f6c33c4953842e 0x253e27f894e92db)) (q (w 0x26262a2812f0825 0x1d2a4c8c7db0d35 0x122c2164a358fb6 0x104e2a28412885b) (w 0xbcc120824b0da5 0x87434c46d38a8a 0x29de09786d294e7 0x1d2a53fc12b0db5))))) (q (q (q (q (w 0x1bdc38b86bd0da6 0x228c53280028da7 0xe53980ad0b06 0x254435882970fbd) (w 0x160c4518089020e 0x1a5c349869b14f6 0xc10a82170422 0xcdc2964003815a)) (q (w 0x1d2c09786d28fbf 0x1a62369c0e90eae 0x2b445b46678cce 0x104c0588a7e94cb) (w 0x1bdc34c874b0e56 0x28040018a650eae 0x1a5c167818e94cb 0x2b45008a65042e))) (q (q (w 0x1732001c7db0006 0x11e427240ad8a1a 0x1b4c35e418f86ca 0x8445398002859f) (w 0x3c22240038006 0xe0018136888b 0x17361e480c50805 0x228c04f80ef0c91)) (q (w 0x173434b8a790792 0x193c30483c9116e 0x27e2c180030a0e 0x28743b0891f0eb1) (w 0x1d5c36d82470762 0x1a7404486f70cce 0x142c41886990fc2 0x141c32388691402)))) (q (q (q (w 0x1d2c00183db013e 0x287448f86a88b9b 0xec435889710112 0x1a9c349868f1002) (w 0x141c32388310a16 0x27c50082170d3b 0x254c00185cd07b6 0x38434445cd8b9a)) (q (w 0xdb42e6837a81c3 0x1736283864710d2 0x1a5a07dc0e101f5 0x17362e686898d3e) (w 0xa1c19081e100d1 0x38442580fb01f2 0x85c2e6876880d3 0x38634485cd14f2))) (q (q (w 0x2542ad85af14e9 0xcc14980810d3a 0x20ac1c2883d116e 0xdb400185070c8a) (w 0x3e4058869881f3 0x27e434e40f9916e 0x191441580f9042e 0x27c4a780030a0e)) (q (w 0x19e42c18a0101c2 0x153c15f409f8d12 0x3e60eb884a81c3 0x55207dc87912e5) (w 0xafe0b7817508e2 0x1582190c2a51339 0x4e22d7c08b012a 0x236420e863d010a))))))) (q (q (q (q (q (q (w 0x142c00e85b90456 0x12bc29240858b3e 0x236415182550932 0xdb404285a31502) (w 0x167c315883d1062 0xdb41bc850b0626 0xf5c1e988690c8a 0x27c283864706c6)) (q (w 0x8543b485830006 0x9642ae4085813e 0x25f4323850b12c2 0xe140198293107a) (w 0x141c322882b06da 0x2043b48003116e 0x160c04f8085116e 0x854395809f042a))) (q (q (w 0x78c4794003813e 0x163c2e840818a9e 0x27e5398002810b 0xe04f82110005) (w 0x191c41887a30ffd 0x1d7204fc0030a0e 0x141c32385d503d6 0x27c240836d0906)) (q (w 0x73c4a040038006 0x239411c88e2813f 0x13d443181468273 0x11ac4fa84468457) (w 0x1b4404986b284b3 0xf4e1d288648627 0x122c20b8a1309e9 0x5ee0ca817a883b)))) (q (q (q (w 0x146c28b8221036a 0x1206285881910de 0x10ea257c3bf12d5 0x10ee2538a310af6) (w 0x11dc14488fd09bd 0x146c3a1822903c6 0x198424488f10916 0x177c44e88ff107a)) (q (w 0x220439d837b0a16 0x10422aec72d09f2 0x84c35944119082 0xc2c1c7630af7) (w 0x173618988fe8b47 0x146c12b80ef0901 0x17b445c88310cde 0xf24325881d13d2))) (q (q (w 0x1a2077c50b06da 0x1a612388171122 0x190a12bc4bb0885 0xc2bd43b98772) (w 0x120605b86b28887 0x23fa2bdc7dd01de 0x1f7407088030916 0x22435980b701de)) (q (w 0x1c3c1b6812700d2 0x1d8c2f586e90a16 0x1a600185a30efe 0xec4401848b0b99) (w 0x1a42bd870f0256 0x17ac37485a30efe 0xc3b1836d0a16 0x15ee517818680d3))))) (q (q (q (q (w 0x202c4c485a30efd 0x1736001870f00d2 0x15ea315c0bb13ed 0x49c14381d7039e) (w 0x1aca34ec24704de 0x2ec1e589e9021e 0x168c3bf869d0dd2 0x1d8c1b685cd0fba)) (q (w 0xc034880b0e1e 0xa9c32a858c8b9b 0x294c2138425028a 0x122c48f851f09d2) (w 0xe2415782a91006 0x20ac30c86610f6a 0x179444e803f0092 0x192c48b80450bbe))) (q (q (w 0xc4c359868b06f6 0x41c42b81310176 0x110c3bf85450826 0x1d8c1b1836d07f6) (w 0x202c28a841b0e1e 0xaa600185cd00d2 0xc209c1190d65 0x200c0f189c08887)) (q (w 0x180c2218407069a 0x1c3c3da82a31362 0x110e13780030fba 0x14ca209c4130da1) (w 0xba62a181e305d2 0x109420382af14dd 0xfc30c86030712 0x179443484e91056)))) (q (q (q (w 0xdec47f8903122e 0x122c18986b30752 0x27a41df82e91006 0xe0c1bb84430826) (w 0x1f74368870f06da 0xc240826f0006 0xba450c86e885d3 0xaa43ee85a30efe)) (q (w 0x1a440585cd0da2 0x1a6001876306da 0xaa61b685911105 0x1a600180691089) (w 0xc03485010fd1 0xba6096828680d3 0xf2209c5490a11 0x28c2221c46b0986))) (q (q (w 0x10a2240c657107a 0x13f403441f183e2 0x42c1038a3080d3 0x81e453883d0c7a) (w 0x2014358850b148d 0x142c50886b48853 0x187c31285d51172 0x10a620b8429063a)) (q (w 0x23e22c8c15702e5 0xad416082db094a 0x16be2d782f68b47 0x1a822e6c18909a5) (w 0x18963b687510426 0x17ca32ac1411455 0x27a22f9c2bd02ba 0x84c3ab469d821e)))))) (q (q (q (q (q (w 0x12ac0ad84368d3f 0xc2624883088da7 0x1cf23b4c0690d2d 0x11dc2358743083a) (w 0x9044a386ba883b 0x21e4425828b0452 0x1cb42a6812b03ae 0x1bcc1b681770426)) (q (w 0xa3a3d1c5eb0db2 0x1ffe0958973033a 0x65c12c800502a9 0x1cb42a687ff02d6) (w 0x504215873d0e42 0x1ccc37983830f46 0x17ac36c80b70e76 0x13d20b5c72b0e92))) (q (q (w 0x1ccc39e865305be 0xb7e445855c832f 0x22f412c816d11e5 0x1cb42a6819705be) (w 0x1b640b5803f0e42 0x1bcc1c187490bd6 0x1cac3b480b7083a 0x1d14399873b0846)) (q (w 0x5ae1b680690006 0x10ac11581410b21 0x1a4390422b86da 0x1242e3896885bf) (w 0x784269867b0c6e 0x222c053442b8392 0x10ac0bb89490282 0x129424582df0e5a)))) (q (q (q (w 0x1bd4221803d0e86 0x1074379822b0e7a 0x108c3958769016e 0x14f41b687330e76) (w 0x1a43a2873902d6 0x24e435d40a78006 0x1cb42c089490db2 0x22f412c816d05be)) (q (w 0x29c01f81970886 0x1bcc1c1816b0a7a 0x1cac3b480b7083a 0x1d14399873b0846) (w 0x1a439c836d0006 0x5ae2a68722814f 0x29e03480a70e8d 0x142429f82130e59))) (q (q (w 0xfec04183a70e92 0x1da405b841d014e 0xe0c1bb873b0846 0x1cac001874506da) (w 0x13e403487330e8e 0x29e03480030e8a 0x24ba0b6c95506f1 0xde40b6889d09d2)) (q (w 0x5ac1e941978916 0x1a5c05380030e8a 0x217c36c40a780d2 0x207452783bf02d7) (w 0x177c434882b0c06 0xb7e1e5869c8457 0x23cc093809f0515 0x8ac1bd88b104de))))) (q (q (q (q (w 0xb7c36c86f30a7e 0x1d24391836d0d2e 0x2dc053873901de 0xc3a287470d2e) (w 0x1d1427b80690e56 0xada034c0690006 0x29e1b6888310aa 0x5b2077c9a9127d)) (q (w 0xa8c20b85a30912 0x17942e485df114e 0xee2115c36d1106 0xa8c0b642b78776) (w 0xa340de825682db 0x92c25f84dc8773 0xf2c0b543bb9282 0x83c3b0416b877e))) (q (q (w 0x190a215c6b1083b 0x86434c435d86ba 0x11ac23d87ae8abb 0x16462e285688b03) (w 0x1a22d2c5a50215 0xdb447345c79476 0x1a7610787628c6f 0xc03487218d66)) (q (w 0x1d1e04b843e8e5b 0x1a6c3b4c1f30e45 0x1534391869a8f47 0x171c03481f30e5a) (w 0x206649986a6902f 0x251a40bc069102e 0x2c43a348458472 0x65e15181968e8f)))) (q (q (q (w 0x197430b81f9084d 0x12620fcc48b0562 0x248440744998c52 0x171c34d4629869a) (w 0x23fa2e3c0690ed2 0xdb42858a4b099a 0x1a644f786b690ab 0x205c39685c70a7e)) (q (w 0x21541ff486380d2 0x177c434883d0c06 0x281242ac36d06f6 0x20e415a880f09d2) (w 0x218e43186b4901f 0xf2432580b70ec1 0x2152448c097100e 0xd4c20348558792))) (q (q (w 0x215446348b78242 0x218c2ab80971122 0x1a42e3853f0a96 0x1ba240bc72d102e) (w 0xffa431c7630bd6 0x15da448c37b10d6 0x138a2bbc3cb0176 0x292c28b83ff094a)) (q (w 0x139a271c50b0792 0x158c34c48bd86be 0x238e01284b68ac7 0x105c2d184891415) (w 0x239e23585088b47 0xf0440689c50109 0x13e43ac4085878e 0x23e627c86a891e3)))))))) (q (q (q (q (q (q (q (w 0x156a47ec4f90f59 0x7c405c80bf0286 0x105c1548637138a 0x179430c80a70546) (w 0x23ca053c36d1106 0x8e44f2409f813e 0x50e0f988b10d1a 0x21e4425824112b9)) (q (w 0x17ac34788f303ae 0xa8c1b6850b0286 0xdfa0f8c1eb0d26 0x22c4346814309d2) (w 0x1adc37a86b114ee 0x1a4c34c81eb03e2 0x50e15181f306da 0x1a9a0f8c1c309b9))) (q (q (w 0x14220a1c6ab0286 0xc0a188510b02 0x282c53b88b08287 0x1ac4214848b0d6e) (w 0xad4151841706da 0x11dc11544298d26 0x7cc34c81eb0852 0x1a820a1c6a70286)) (q (w 0xc0a1885110ca 0x1cb42e3881700d2 0x11dc23587f08287 0x1d6c37a87668457) (w 0x1fc6244885a8853 0x21431b485b94b6 0x105c05382b50552 0x18642ef88a700d2)))) (q (q (q (w 0x2161b688830bca 0x65c042822b1451 0xdb41c1837705aa 0xfec1b1872d102e) (w 0x8e42b540858286 0xd4c2bb40a791ca 0x4b409386730d1e 0x29c346894105e6)) (q (w 0x110c34c86b10916 0x12940fa86b70dea 0x160434986ab02ce 0x129c0fa419786da) (w 0x137417384b48457 0x143417b456b89ca 0x17b4348895f0baa 0x207432585f30576))) (q (q (w 0xf2c05d82530716 0x23cc1dd868f0512 0x105c1b1841b06da 0x7ac0fa86b70d26) (w 0x7f432a810a83eb 0x17a42ef856d114e 0x22c4346837b0472 0x129434c81eb03ea)) (q (w 0x7cc1b681e30ad6 0x219423d81970836 0x21403481430d42 0x7d639688170b8e) (w 0x208c3a089fd1235 0x192a1c5c1d7039e 0x1a3c1e580bb03f2 0x1a3434c838b11e6))))) (q (q (q (q (w 0x122c11580a70d6e 0x105c34981f50d62 0x50c04281970862 0x171c40b806906da) (w 0x13c442d40858e5a 0x17a42b682390272 0xdf42f286190b92 0x5f40f841438546)) (q (w 0x65e0978949051a 0x5c20f8c20f0d79 0x7c20fac13d027e 0x25c1b6850b0286) (w 0x10a20a1c47703c6 0x65c2d18143041e 0x78c28483a703ea 0x106c1c1837708ee))) (q (q (w 0x17242ef88a705aa 0xdb4151837d0bca 0x83c3ad4143812e 0x11ac0348085032f) (w 0x284440a41f98e5a 0x106c20b82b51416 0xa8c1be85df1056 0x1b6a115c09706da)) (q (w 0xa2c133820f0e8e 0x8c0aa42418482 0xa340be81bd0726 0x4bc12088791292) (w 0x21140f8424183e6 0x4e2120c36d0482 0x2054167842509d2 0x186420d820f0ece)))) (q (q (q (w 0x25c1b6837d0bca 0x96438342cf80d2 0xb3c120800d027e 0x8ac0fc8509074e) (w 0xddc16a82a30286 0x171c13b88170706 0x1a4042841b0e5a 0x7e610787508287)) (q (w 0x205c0fc83d31265 0x50c03480850e5a 0xb9c0d084e68287 0x5c4011817502aa) (w 0x10a420b843702ae 0x83c1d3856b094a 0x11dc0f184e30a12 0x205c0f9838306ee))) (q (q (w 0xfec20d872d0b8e 0x180c2ef883d114e 0xdec44e866110d2 0xdb404280970286) (w 0x74c35e422b80d2 0x293c053867d0db6 0x205437b8761116e 0x21a4301822b041e)) (q (w 0x21404b814306f6 0x205c034836d0836 0x23e439640858b8e 0x83c3ac4143810a) (w 0x1cb4120c4f90457 0x2160348143010a 0x50e3ab83d30ea1 0x155a167c0850d69)))))) (q (q (q (q (q (w 0x21603482cf010a 0x192a167c5570d69 0x13dc396437d8792 0x129c4074085810a) (w 0xfbc1fb84448717 0x3e607c828a87ef 0xa3a271c12711e6 0x1b2a07cc12b01f2)) (q (w 0x1c1434386e303a6 0xc86148832083a7 0x1d42278c20f0e95 0x1aca1d2c757074a) (w 0x116c401456b89ee 0x133c29145778fd2 0x22e4300866f07fe 0xbac2b544cf9056))) (q (q (w 0xbac27f869685d7 0x148e30183fe85d7 0x160617584f70d39 0xed411345a3910e) (w 0x2400785d6844f 0x85c3b043b58026 0x17560f181f48b8f 0xbae17586b90b45)) (q (w 0x139a2d1c2170eb1 0x6e426f45f3804a 0x45c36441b9837e 0x9c61388272822f) (w 0x295a139c3430809 0x9c03543438952 0x1ae22d82a0804f 0x9ea14ac2950bf9)))) (q (q (q (w 0xa4c2e0427b889a 0x90e121857a8543 0x16e2202c13d0ffd 0xa4c15542918522) (w 0xaae23e83088527 0xdfa184c47f0685 0xdcc4c143438136 0xdfe22a883886e7)) (q (w 0xeea1c5c4550715 0xa5406d43bb8a86 0xb0622882c081b7 0xb7a1d8c12b0761) (w 0x9341dd42df8162 0xa5e22c82968777 0x212254c44d0109 0x129c150457b88b6))) (q (q (w 0x48c34642a1895a 0x84c3b144ad823a 0x1aa422786aa8b73 0x74401c82fe8b83) (w 0x1eba01cc1850976 0x5520e8c7b308a6 0x8e0b880230342 0x61a0ddc1bb030d)) (q (w 0x4ac36c42ff833a 0x195608a867a8bfb 0x28f2343c0b70e51 0x86c17a437586ea) (w 0xbd62cc898e8437 0x1a8234ec0190269 0x1243da46b985ae 0x60413a46c98d16))))) (q (q (q (q (w 0x2dc347427582fa 0x83c35b47058176 0x2192396c7670e53 0x1bd438347418746) (w 0xf861f089a28e8f 0x1aaa0e8ca3f03a1 0x101a3ffc6cd0232 0x46c339480f868a)) (q (w 0x13ac1c548178d1a 0x1294270437f86fe 0xe1c01982928717 0x2e45364385870a) (w 0x11fc16087ee8173 0x11f423f86c08fdf 0x164c0d9862c8d83 0x51e3f782c1028e))) (q (q (w 0x6ce3b0845f0ea1 0x85c35584530d61 0x1aac22b86a08c5b 0x1df422c87748fdf) (w 0x211610b87569073 0xd661ac835f0011 0x297242dc30d05ed 0x20ac45382b50276)) (q (w 0x10e02180470c02 0x4ee22d82a31365 0x21e63fc834d0d81 0xa8c45f889312f1) (w 0x1cfc4e98778910f 0x11c62388a008ef3 0xd0a23cc4791401 0x11a422043438546)))) (q (q (q (w 0x24be2458a329243 0x1692466c2391199 0x26ba2d2c25f02b6 0x23444ab8973047e) (w 0xbac43188089273 0x24fe0de895a90c7 0xb42344c2230d11 0x8543aa42d18076)) (q (w 0x253e10f8640928f 0xd5a4a9c2a312f1 0x189a1abc39b07c6 0x5bc5004955842e) (w 0x256e0258a0092af 0x183c27f820f0c7d 0x1ff622a87fc92bf 0x130626082cb0881))) (q (q (w 0x3ea03ec13100f9 0x280407c8245047e 0x8fe28185d881f7 0xa2a4b4c3c906fd) (w 0x28924b5c12f1282 0xc5c2644971873a 0x11dc44f44c985f2 0x25f6106860e913f)) (q (w 0xff24c1c4f70e21 0x16ca2fbc5f7041a 0x262600680070022 0x28024c7c2150c1d) (w 0xacc16d446d88da 0xcb6196871a933b 0xdea4d4c08f14e1 0x13ec2ec49b386e2))))))) (q (q (q (q (q (q (w 0xf3e1e783fe9383 0x148a429c85310dd 0x140431849c58276 0x181427c870e8c63) (w 0x27161a689c493a7 0x174c27b87111382 0x44302870f13a6 0x732302c00d000e)) (q (w 0x444aa41cd8b3a 0x16761fe800d000e 0x4427d870f8f3e 0x1e7a4aac00d000e) (w 0x96c4c249c1842e 0xfc0b786ee93a7 0x18d426b82e30392 0x4f409d848b0b8a))) (q (q (w 0xa8c22d834d027e 0x174c4c189550dfe 0x5be00680070022 0xdc403580170fb1) (w 0x1c2437d8883141a 0x191c4348993104a 0x15a4017860514d2 0x141c32785cb05c6)) (q (w 0xa8c22d816f0f3e 0x3400380110ba6 0x5be1a689550dfe 0x18c2155c25f0555) (w 0x135e00680070022 0x15a614f8491103d 0x1c00884d70f3d 0x13e40b783fd001a)))) (q (q (q (w 0x85c307416f82de 0x10dc01a843489af 0xff610b83fc806b 0x3400880070e1d) (w 0x7d402981e8886f 0x122c2e9417382e6 0x1c008871109f2 0x5ca0f4c437001a)) (q (w 0x60c09f813d02fe 0x5fe107860e82e7 0x1c0437f898900d2 0x1c008839f0746) (w 0x1c4a0fac709001a 0x78429f801512ca 0x219438881e90392 0x262423d84f702e2))) (q (q (w 0x4f400680070022 0x10dc34981f5027e 0x5ca00ac16f0dfa 0x10dc00a86ef08f6) (w 0x56265816f0dfa 0x9dc00a844b02e5 0x16cc265816f0dfa 0x4f600680070022)) (q (w 0x121c172853f0a11 0x1bbc0b384471142 0x13e42e9844d0e0e 0x54225813d0df2) (w 0x132c0b786fd086e 0x4fc00680070022 0x15341e940158306 0x1c00885b3027b))))) (q (q (q (q (w 0x5be00a8703001a 0x96404b88870c21 0x4fc1c1836d00d2 0x3400385d70e12) (w 0x22741c0413f8022 0x184404b89530c36 0x142427e846b0c7e 0x116c09f860b073a)) (q (w 0xa8c27b87110916 0x1c0c2a684fb0dfe 0x1c0b785d7002a 0x1bbc3498011001a) (w 0x3400380110ba6 0x4fe09583e6802b 0x134a00ac4f90029 0x1134253850b0822))) (q (q (w 0x542fb416f8916 0x18fc00680070022 0x34003801109fa 0x5ce0e388a4802b) (w 0x1c00a83fd0f3d 0x56349800d0022 0xe420c1c30f0c7d 0x13f431f41c7873a)) (q (w 0x263c321897d03d3 0x5418382fb0602 0x9661e286ec83eb 0x157a16bc2d70849) (w 0x183a045c08b012a 0x6fc26340959382 0x252172c4470882 0xd2187c62709fa)))) (q (q (q (w 0x5fc31f43e78b6a 0x7a2187c627061e 0x7a63078627041e 0x247c1d9c5010765) (w 0xece22c83b287fb 0xbec180830707f9 0x141c3238831002a 0xc042fc850b0766)) (q (w 0x1e7c00a82fb060e 0x1e7c0c184ff03d2 0x13e4321418383d2 0xbec183830109ae) (w 0x101a1fec627002a 0x1714301874f019e 0xa8c22d834d0276 0x10444af85f88823))) (q (q (w 0xff61fe85d30c4e 0x247a212c4fb0129 0x2194500443789d6 0x131e29f8487873e) (w 0xff41da84d70c86 0x17ec31384250bb2 0xc040fa877b0306 0x7d600a82fb060e)) (q (w 0xa6c1f281c70129 0x2540fa862e812b 0xbec18383010c4e 0x2560c185fb002a) (w 0x8fa0bfc17f0c4d 0x7a43cf83b300d2 0xc1c04a87cb0616 0x18fc00a82fb0602)))))) (q (q (q (q (q (w 0x164204ac5b302fe 0x268a0bfc34d0276 0x234c3fe41838a82 0x9420e3c36d06f2) (w 0x7a6112817d04da 0x7d619883610d5d 0x5b627584e902d9 0x8fe32388310ebd)) (q (w 0x6da128c16d0a2d 0xb1417741b78c42 0x13cc43b429b88d2 0xb162d081fd09da) (w 0x21a4412886706f1 0xbee1f6839485df 0xc0622083390721 0xc1e11d84930a3d))) (q (q (w 0x101c201832706a9 0x9e0cf80268617 0x22f20cfc54112dd 0xf244d243318942) (w 0xbe4199829a8673 0xcd214dc92105ca 0x146206bc16f01ae 0xa3411482530902)) (q (w 0x122c06b81c9051e 0x1a438a40d78a16 0x1de0e2807686ab 0x71632e861712a5) (w 0x1cd21d9c16d0c65 0x13a44db43b580d2 0x122c26888430c6a 0xff623b8a0087db)))) (q (q (q (w 0x24d2212c1c3030d 0x16d42c989ad0a22 0xf9c2ca44418b76 0x120609686e687cf) (w 0x12861ad83610599 0x1c52268c54d1459 0x275226bc53d11ce 0xf9426b83910076)) (q (w 0x1c5201dc39d09a2 0x1c5201dc03b027a 0xd444ed44d192e2 0x4f409887330cf6) (w 0x1d0c38a848b01ae 0x153439e844b09a2 0x142443f84f90e76 0x1cca268c54d073a))) (q (q (w 0x1cfc09e806908a2 0x13e439d84fb0e6a 0x13b623b871489af 0xdfc06b83db0bf9) (w 0x4f423987330e76 0x1cf427687430e2a 0x134439b854d10fe 0x7bc015832086ff)) (q (w 0x10f416e8055075e 0x12c419e83690942 0x14a4272803f0866 0xf6c0e18151057e) (w 0x5f41c9893f04c2 0x4bc4a486d9051a 0x78c3f086bb0102 0x1cec43485c90cde))))) (q (q (q (q (w 0x17b42f888b90e86 0x1a4508845508a2 0x1cac1d0873506da 0x4f439986530a12) (w 0x153439e873f0de6 0x1cdc34b887f0a16 0x1a638a837f09a2 0x139c27281a30849)) (q (w 0x4f45004081844a 0xe841da873682a3 0x21320d1c73f073a 0x1974453861705ae) (w 0x1cea15fc4170cae 0x1cda16bc45b09f2 0x239c39e803b09ae 0x1a43a4403b8a9a))) (q (q (w 0xee2a688e70076 0x1cdc37a84d70e79 0x252216ec03b073a 0x19521bfc12f0772) (w 0xb6404080d106d2 0x4ac07c8a11051a 0x177c36c857d1056 0x23143f083db0bd2)) (q (w 0x2dc1bf86bb1116 0xb743a480690e56 0xb5c1b6874303c6 0x68c39b87350896) (w 0x1a5c01d839d0742 0xee3798a010a9a 0x8a4129824f12cd 0x142c034c28f051a)))) (q (q (q (w 0x4a438c876a8347 0x26f41e886d90d2e 0xa8c25281a3020e 0x13ec39d81670e6a) (w 0x11dc0f1850b09f2 0x254a16cc87f0a96 0xcf430c84e70912 0x1cc408c80f30bca)) (q (w 0x1cd422882a30d2e 0x11dc27c84fb0e76 0x1ce416c873d05bb 0xb662a581e30076) (w 0x43c07980ed1471 0xa8c1e884510d2e 0x41c51c40ed90fe 0x1cf40b384a50346))) (q (q (w 0x1cec39a82a301da 0x1b641e884f909f6 0x78c16c86bb11e6 0x1ce4379854b08ee) (w 0x1a5a076c87f0076 0x13ec39d87350822 0x3b43a1887f09f2 0x3b63a2803b0e72)) (q (w 0xec39c89c51259 0x68e43f84f90e76 0x43c33d834f01e5 0x23cc1dd86d90902) (w 0x11dc37982dd0d76 0x108c01d873903c6 0x13ec39a869705aa 0x1cec37a873d08a2)))))))))) (q (q (q (w 0x402079c53f09f2 0x1224011861502ae 0x114427284e7094a 0x33c2004101882e) (w 0xb662e2860305c6 0xb6443488c11419 0x108c34b8101067a 0x13ec39e873508a2)) (q (w 0x1d0c23b81e30dea 0xec39c82d50346 0x40629f84f90e76 0x25d40d1c03702d1) (w 0x11dc0f1889f02e2 0x4ec17787430282 0x21fc39d84510862 0xb5429f84f90846))) (q (w 0x18640a08a4285b3 0x1d0c2f2889f05bb 0x33c0668827141a 0x171430182e3007e) (w 0x114408083bf05b2 0xec39c873b082e 0x1a5c16a84f90846 0x19b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(4,119860593524869),(5,116558702747783),(7,119860593524871),(9,119860593524883),(10,1335409),(17,71637415128336662732808358),(18,586853704731496090487578239174),(19,108312969576589),(20,108312969494662),(24,13208337187768711176199),(26,7261909808262209505806627541467208),(28,4888635188481643205678709427503273),(29,9187491964738467340340),(30,1148554810150944999),(33,58654294939653462651035739978771669001),(39,62871559003799854209179781),(47,1585329197751574560),(50,72845344589573134576918664),(52,42539210805974068252588101433188589636),(53,13134590742770001485897),(56,4683326650489069007793946632492502229574647825),(57,9445602259984048185489),(59,1076473571243581574),(61,62870636653085369849487502),(62,68009752068149049088393352),(64,633898146454972586095898132642),(65,38388006895679902000422967),(66,761166618121920597),(69,14942245541958624911366),(72,954848886466486293),(74,80273342496881),(79,77378373749821968246628509),(83,4612172453921891459101),(85,14647012062339038109700),(86,15385147559110341443610),(89,869283249304879120),(90,14093884498193834369118),(92,14647106643980540108804),(95,119687567288493311217205314),(97,8191327264457945768071),(99,139646433435673),(102,42374193163534765776247271745991024692),(105,10478448724796764299284),(107,633883636688441236072824627301),(108,25692182568133827909287944),(109,462801633311871894194208710472142482882564),(111,968373436358566035),(112,8892344059559182409885),(113,855787295844049043),(118,58337312385450557185794100),(119,9445881505701604638879),(121,631424684560014888088153694260),(124,77379554359467529997664415),(125,9445746381770468901023),(128,631424682789068904164533805108),(130,9408852893621573304462),(133,13208364209916567396390),(137,86867928686625),(139,8264843959344669401113),(154,1315106069726666756),(155,17046683769),(156,37783433354946641343717405),(157,15385147569556373020745),(158,1121520015763841193),(159,77379554463065167451660447),(161,9445854454961681268790),(162,1315079681447600132),(163,3992146471252161624255490651304732565120294978),(168,136904298799297),(169,99517413433477),(170,1026919682631049348),(175,37783101282034713646039072),(179,1121527164670107745),(180,126455515504774),(181,631424682789068864582182428724),(182,4538385488073689047113),(183,38388006967746293205008432),(185,4612231011162609123348),(189,269902967459890680502558244892),(191,37783101282034714451451974),(193,1148550411634614494),(195,102266259734690),(198,13577312605488242360365),(199,77380144857960215047700649),(201,881501563393400308432514744324),(203,126450682732569),(205,633901471333153050184327495884),(207,77077913376038260135559344),(209,126455515504777),(214,1720444884831576111),(216,13208337187768711503919),(217,1080973869852729398),(219,108505150873358752861700110),(220,9445818463007429484711),(221,860289795288826018),(226,115154169283444343027966025),(227,34155954825252360547803204),(230,15089724909611687182352),(232,1080990367828877417),(233,77379665039883584414122000),(238,123314603042287727034376258),(244,9408974489714014150812),(248,85765463965721),(250,9408924968812092727320),(252,109955995050009),(259,4605276767710631683385219411438206925400588343),(260,108202919607636519910301769),(269,12885893173),(273,991285),(275,1004423126179086523),(277,125351036887065),(286,126035128867289459990110229),(287,1697926886896574565),(288,136895908978713),(289,77075699505508196780597405),(295,1878069769795043388),(296,114852565035854140124340297),(298,14905541226988472623148),(299,1085495069048692902),(300,1010265461698437987234662842399),(312,1148522919883980959),(313,12986944728737727643665),(314,139650795937950),(317,108505778346419773397311553),(321,5213094309532466471032427897823368),(328,262473514794756239832910438404),(329,262474119257666047147497807878),(330,32039670540121858879045636),(331,6678387956155306352741),(332,99135754568056224505602065),(333,42208039780443733308574319003521589446),(336,314470926228392185669124931588),(340,3800484190580992712726),(341,21104030014093391368996621587340279863),(342,1026937276964839556),(344,1711436585125715989),(347,9150598491985956544632),(351,943343559380464322689574248521),(352,13208364209366677250121),(353,1148536666665377993),(354,4612068857384620294164),(358,981897982156111924),(359,16912449589),(360,69521425955105635424600263),(361,1035950524204638342),(363,9187289258769737392180),(366,128454456228028567125663817),(367,436896998113927193),(370,9372026980913873797318),(372,7121298999746992775313),(373,253),(375,126034354072502719557959716),(377,77380661164111952570761376),(378,277332120402588641210264829996),(379,15053020595190753755202),(381,986407080079646870),(383,851282595832701090),(384,8560329700476840435910),(386,102767402575407289396273172),(387,1711436585461194781),(388,279808000370424893023302664236),(389,871611341558262905840727228432),(391,9798992004),(393,1116978477548609557),(394,15495751454661412421644),(396,9445818464106941358256),(398,13208440776058035019846),(400,262470492295739760873408970758),(401,1067447680156934276),(402,13208337187768711651407),(406,2150170653798176453410861072367660),(408,77380144830927622167199917),(410,38388006967746293205024816),(412,4686035998007800332320),(417,2535581006341135292618279110483997),(420,1585320400316006417),(426,6641305305276383666228),(427,9445746393866841956512),(428,1085487370991116421),(430,74961702832839809687953528),(433,67),(441,3579078225700204052500),(442,1540282755446136851),(446,4685909891720541290516),(450,56826647007791321735487001621160362056),(453,8892393620597372223599),(454,810695765172363287),(466,1121515610669908022),(469,139101106806848),(472,72846082535908822301819039),(473,37782916828106975261376585),(477,5172611206156221633643797888123037),(478,348491018973000083529987739477332681302177),(482,1585320401255530527),(487,1585320400517718047),(489,1153058408905646249),(494,9408708777335999340706),(495,77379554476576516559077533),(496,9445881516150925041883),(499,3991983132392807325053002493891056829720805420),(502,37783101322570960462282820),(507,1148540514217484342),(510,16712081641),(514,9445746381770133381279),(519,77380144799411771899830473),(521,1121528813937500376),(524,544992736160948244),(526,131948911960089),(529,8412616116498780954676),(532,1121528806822953014),(533,16107044917),(534,107599010140684363212816420),(539,1711436585461653587),(540,257522661627167870579594543126),(541,314474553079782138635239276582),(543,4685864854621132079124),(544,63477269461141053071449788697713147970),(545,1148554809680715945),(546,119860593524790),(548,8781695141207319584934),(566,15638257865),(567,77380144857962415681773744),(568,16175145189),(572,16175145161),(576,9445818439364976550033),(578,1135037413527748780),(579,140754200223945),(582,107598567378292548068548676),(588,277331515939669825596911108140),(589,500916249433740747871160036878566971506754),(593,1144045712428294318),(596,51081285320316933118812245),(598,85768417058849),(599,140200484135007),(602,77380144857947019029061768),(603,77380144848956865694474416),(608,1148545463832207567),(610,131957436235919),(611,1148554808607187137),(612,5152328797761643523429053203087534),(615,103670075054450457950560350),(622,633901471333153050184327233708),(625,77378373745318368619258013),(632,105557411667993),(634,12618036865013211799574),(649,1720444882952626235),(654,1711436585125765149),(657,228704928907344),(668,1148557007630377119),(682,1540285504695230486),(683,138546787033113),(684,14352044320389790793794),(685,1787965337157812228),(686,4362518581),(687,1823994134176776196),(688,1842008532686258180),(689,12885336088),(690,229253879201812),(691,12618144956902162473030),(692,114860497212371975625351241),(693,16979525656),(694,3547445),(695,3800421139085892173844),(696,14315015698960621871108),(697,3350797),(698,1080989268317249641),(699,9150666049822886010953),(700,1153058409979486409),(701,51081285320315832667643977),(702,3547417),(704,16979525685),(705,16643981377),(706,3547421),(707,27918278760),(708,3547423),(709,3252517),(711,3252519),(713,14499618272979467206722),(714,1783483730447679532),(715,1819512527466643500),(716,1842030525603495980),(717,14794766178158820032578),(718,1335417),(719,14942340130748496445506),(721,125352446558233),(722,314473646274736963223181254703),(724,1400671166997897238),(725,3547447),(726,15385147569556574478372),(727,2150158272886700134584116373004294),(731,4612172460518827065376),(732,136347495440409),(734,3252585),(735,3318087),(736,1035953266741813272),(739,131949516423193),(740,3481929),(741,3514697),(742,111225344864161882049978405),(743,314470321470415540720478142508),(744,14610298737421724516418),(746,1085495066498506915),(749,2271892346101135253292025345753104),(752,138555176222745),(753,131948912058393),(755,136905372737737),(757,4686035992510107934751),(759,3449175),(761,42540184500304882955576795958911484080),(767,1080944183911415920),(772,3514721),(777,77378373754332164943773841),(779,3449189),(780,3481957),(782,309521886228302928163606331430),(784,3449191),(785,3481959),(786,13423345736),(788,34155954870293305093668937),(789,12618009843415648755743),(790,1080990362527146039),(795,3800484194429417726025),(796,3481969),(797,1153058409979633880),(798,1860053722890649650),(800,105561236963353),(804,572025880273813564),(805,423386199433068564),(812,34156213156237183216386080),(813,1080989263015518262),(818,1026930671908069430),(819,85767611662357),(822,314473646385412919117069566022),(827,841831266974903526344485814276),(828,12885893184),(832,1026930674324283446),(835,86867257270295),(836,1474681),(840,15089819494550180372486),(846,1315106069726666765),(847,123151745294361),(860,900764460460318744),(864,1657456611449176144),(868,9150485859658302169097),(873,108203030288100962167349295),(875,5192774758099788792620176973725712),(880,98961751195669),(888,1153058409375604949),(890,140204444623079),(898,86867257516055),(902,633902075796053850299794063534),(909,262470492037476332793191841836),(912,16643981365),(913,12886376473),(914,16710639641),(915,1117003217701371920),(916,139646432895029),(918,17046683701),(920,1531270607113789465),(928,1153058408100339881),(931,1148554810351706214),(934,1585320400987095071),(935,99136086640987943144554504),(943,1711437685778686053),(948,12885336089),(949,3579051200253008257049),(956,114855037223830736656498795),(963,126037453485805520191922244),(964,118210788769887),(965,968361341395042451),(966,4686035998008270110752),(968,1585336894333083680),(970,869299739899117598),(971,15385052987366054699085),(973,1135032458544029763),(976,14020097521898996146236),(977,12885426229),(978,208915598377019),(1005,991297),(1007,1153061707239252167),(1008,1531271707766267929),(1010,2576128490155799620174094440783916),(1015,1035937873579024408),(1016,9445818460804647592017),(1023,1035913683048079393),(1024,869283245211238424),(1030,886453928013460644046087569431),(1031,1585320400316342304),(1032,12618036870511105556559),(1033,1080990362527146038),(1034,1080989263283986486),(1035,702640713216827416),(1036,15033172021),(1037,186926976639058),(1038,1540282755446382614),(1040,113945944521174806136946767),(1041,1148524020670759074),(1042,3416421),(1043,1585329197751541792),(1044,208915598368797),(1045,3383639),(1046,38388006967746293204910118),(1047,14093884498192760234015),(1048,3416445),(1049,3121505),(1050,4612235516962065334352),(1051,4612235516962065334304),(1052,8855464081656862548032),(1053,186922815889428),(1054,3383679),(1055,3137917),(1056,3121521),(1057,37783433377478385121165392),(1058,123153423269913),(1059,12147720312),(1060,1711436585125814325),(1061,869299742987010207),(1062,13208364209916567396422),(1063,977347095474798616),(1064,977347096280104984),(1065,4686036011203483730014),(1066,38388006967742993730805780),(1067,9150310206077084893214),(1068,2271904730338006202848682145497134),(1069,15053466460350761779266),(1070,3137889),(1071,1148554809076883615),(1072,1153061706769375391),(1073,9150296699128104280149),(1074,1153058408301666473),(1076,3416405),(1077,2892117),(1078,29319661241973535297241117),(1079,1720444885033402462),(1080,3449173),(1081,115465033918161135642271766),(1082,1720444885033402430),(1084,13577884560991651110985),(1085,1008905279020638229),(1086,14130714927699797540944),(1087,136901278269492),(1088,16711122996),(1089,1531279404348096585),(1090,1121515609998917656),(1092,136902620020788),(1094,105565196288025),(1095,13134550211474074664996),(1096,3579091735399373602836),(1097,2924885),(1098,7707625167042290613441295746039828),(1099,1080989263015518232),(1100,4686036006804967432272),(1101,3579051200253008281620),(1102,3514709),(1103,9187564022331767816328),(1105,544992736026804256),(1107,3383655),(1108,77380661164111952100982929),(1109,9150553421901131186296),(1110,72846562326919316090921136),(1111,72846340934460285912645768),(1112,98966516178965),(1113,1035953266741813302),(1114,8892235973167320187016),(1115,1585329197751148561),(1116,3514711),(1117,9482747966750613733440),(1119,12544240880419607224340),(1121,34155991763769906499420168),(1122,75261388078547860724064278),(1123,139646432878617),(1124,77380144848953015792959657),(1125,229256563998780),(1126,37783433305411991298637853),(1127,4612235510913610252320),(1128,9445818439364506919072),(1129,2793801),(1130,4686035991410395021332),(1131,4686022487209387999264),(1132,208915733127276),(1133,210562987049040),(1134,13134568226422340083780),(1135,8412616123095850721344),(1136,4686035998007330529311),(1137,348489191426497603892315798599155198771376),(1138,1531270608053510173),(1139,1153058409308422313),(1140,4362510360),(1141,117653515968537),(1142,208915598770267),(1143,116553870123033),(1144,16710926390),(1145,9445602257235269116061),(1146,3121493),(1147,1040449724777824310),(1148,16710926360),(1149,14021056788617746677780),(1150,136902620250184),(1151,4612235516961259929620),(1152,14021056788619290386452),(1153,1855551773201834004),(1154,109955995148313),(1155,940942028867007175288410374204),(1156,869298644079460514),(1157,31435650338658765257605152),(1158,109963242962969),(1159,34155881083312061513515040),(1160,869299192425062449),(1161,1585320401456832537),(1162,187475122143340),(1163,25692699076967891776733192),(1164,136903559659545),(1165,1148554809076883646),(1166,16711680025),(1167,1711436586065731685),(1169,109955995148341),(1170,131948912058421),(1171,136902083248192),(1172,16710795318),(1173,116553870221365),(1174,136901277941812),(1175,38388006967745193425223712),(1176,314474553079800153585719427120),(1177,123151745196057),(1178,14093884496544566927454),(1179,12581147876616525348872),(1180,633898146196650609570183643295),(1181,3121509),(1182,9445818447610508075117),(1184,869298643609600157),(1185,262463237744553761983627837444),(1186,186926976655445),(1187,117655865049153),(1188,77379554359460933263442077),(1189,14020340728924063236133),(1190,1040453574210543817),(1191,12885893145),(1192,9408924951217087725728),(1193,107598382910852910686052425),(1195,96768164659336),(1196,1121528813870391512),(1197,13490004103),(1198,855787295844065437),(1200,4686036011203080994878),(1201,103366240018453),(1204,4685981958111478079561),(1205,77379554359468629844836509),(1206,1572985),(1207,77380661380308928101482672),(1208,1121528813467656361),(1209,77379554359460933129224351),(1211,16711122998),(1212,13134568226422474448964),(1213,210015244607582),(1215,1071984270166909129),(1216,72846340826363998915141768),(1218,1720444884026376251),(1219,4219248806174810695723536633364614),(1221,1148550411030372511),(1222,2271899778577775274351287710793772),(1224,12885893144),(1226,9408924967160811716770),(1227,9408924972108614082722),(1228,14056905430107817787460),(1229,37782769240641937435402317),(1230,99135754595081671299113028),(1231,1153027619290603581),(1232,14020088513049937092677),(1235,4686035998005988163615),(1236,14647097636781151133702),(1237,122408425186410819356295234),(1238,119688342092277903713206338),(1239,1085473625552068770),(1240,126037194979186909125451844),(1241,186922681139219),(1242,869294244891959444),(1244,3579091735399373209620),(1245,9445881515601102094542),(1246,4686022494356415168544),(1247,1153061708514181295),(1249,1531270608053313561),(1250,37783101282034715055530057),(1251,1878069770868924493),(1252,7379269648765816537155),(1253,12986944721041146249247),(1254,1148538315999994054),(1255,1531279404347629573),(1256,5172564151737207329654653904715814),(1257,1720444884026351671),(1259,1585329197751713865),(1260,1121528812863561921),(1261,38388006967749042185756752),(1262,38388006967746293205024828),(1263,206716307038281),(1264,6678284371163511169097),(1265,4612231016111485501508),(1267,122060287959111),(1268,3579091736498884837398),(1269,210564866326588),(1270,206716307120201),(1272,15089778950056423038980),(1273,13208377720165357969481),(1277,544992736026689568),(1279,12544240880419002884121),(1280,168),(1281,9445854489604888641736),(1283,70126220906306276918108356),(1284,314473646385435442613838397520),(1286,1531279404348022804),(1287,13134590746619634556964),(1288,12617964804669589348377),(1290,1585320400517308441),(1291,9445881516150320775343),(1293,8486502191785355886792),(1295,1787984030600568836),(1296,1585320401456848921),(1297,1153058409979510953),(1298,1121528813467664553),(1299,77380661380308926490812592),(1304,14093884498193834369086),(1305,4686036004055785652256),(1306,12885893174),(1307,1697925787183620173),(1308,4686036005155297280032),(1309,532533),(1312,1711437685778194461),(1313,107598235323386772274618404),(1314,14094316844858177626215),(1316,115457101809203891151839319),(1317,14093884498193632993367),(1318,122060220710935),(1319,1585320400987086873),(1320,1153027619291398205),(1321,13134550210374361653293),(1322,32038674276312695781498884),(1324,1711437685778645052),(1327,314474553079782138637319938121),(1328,14093884496543895789647),(1329,1531279404750774345),(1331,37783396483986388941447241),(1333,13208422760010325221414),(1337,8120614965),(1339,9408852893622244491421),(1341,8321925144),(1342,8321941556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c29684a507d9 0x33439e86f50e86 0x108c43f83bf0e76 0x13e408084fb0e6a) (w 0x1d0a066c2d50a7e 0x1d24066834d01e6 0x1d1401d873901da 0x33623181668077)) (q (w 0x25e201dc03b0e29 0x1d12067c48b089a 0x32c4f440ed925a 0x3b4079c36d06fa) (w 0x1ccc0a887390d2e 0x26e2076c7450076 0xe34076410186da 0x11a450340ed8d2e))) (q (q (w 0x2d41c0873d053a 0x197419e883d10e2 0x247c06588351206 0xe7c285892f0916) (w 0x32e43f84f90e76 0x1cd406589d90e85 0x3b439b839f09f6 0x1ccc0a887390d2e)) (q (w 0x1cf2065c7450076 0xe4415782c7063a 0x1d0c1cf8657114e 0x1d0c48f84f90e76) (w 0x13e41cf873b13b2 0x32c1df83c90e6e 0x54439c887f0a16 0x32e3a2803b0e66)))) (q (q (q (w 0x14fc1cf88650e29 0x11341aa40ed8e66 0x13e427d873b0e6a 0x3b439b873d0e7e) (w 0x1d1401d80cb0e92 0xb6608c810085af 0xd5634b86bb1162 0xdf609382df0db1)) (q (w 0x25041be82f31401 0x5ac01e84c306aa 0x11a439a836d0d2e 0x3b439b82d709f6) (w 0x1ccc0a887390de6 0x32c3a4853f0076 0x89c1fc403d8e8a 0xa2425e8127135e))) (q (q (w 0x3b629785310516 0xcac03682a70b5d 0x180408183790802 0x17b4415858910d2) (w 0x192c40e83af0bea 0xcc43438a27059a 0x9bc41189af0db2 0x484076825304d2)) (q (w 0x1cfc39784810cf6 0x1cdc1b687390de6 0x25040ea83ba80db 0x5ac1c688c500da) (w 0x1cd439d839f0e6e 0x11d427c89d90d2e 0x14fc01e87430af2 0x54439c80cb0e92))))) (q (q (q (q (w 0x1d14379803b0e66 0xf61b682de8077 0x209a036c39f10c9 0x26e2065c13b0c06) (w 0x18ea076c83709d6 0x110401a41038a96 0x288a0b5c8a7107a 0x71412842278a96)) (q (w 0x92c25d84dc838b 0x13bc4cc424b9282 0xb3616889cc84d3 0x223203bc33b00ed) (w 0x14c500403b8076 0xe44157843480a7 0xcfc1ff42d189de 0x85c01d42d7879a))) (q (q (w 0x295201dc6970e56 0x3943c542df94a6 0xcae1e88a2081cb 0x144c38d823304c9) (w 0x142c293886f036a 0x141a119c59f0b62 0x29340684265847e 0xcee19f89ca8663)) (q (w 0x241a1aac50b1199 0x22fa1bec8251062 0x21a4151848b11ba 0x6640dd437f904a) (w 0x10c40a34199844a 0x25604a85fe828f 0x25200ac0150e15 0x2b204ac0a10146)))) (q (q (q (w 0x8840bd40ad86de 0x6ee2ce882282f7 0x521c6c7470029 0x116428343938baa) (w 0xb2e1658300875f 0x5ea040c1990101 0x11fc17a417b88fa 0xbd62a789388333)) (q (w 0xbba180c31b0991 0x5f401c42ef8546 0xafe22882be8073 0x21ba119c97b0465) (w 0x122425288d9107e 0x1a841ed88c9031e 0x78c1d8845d0d1e 0xc44b86a90a9e))) (q (q (w 0x140417586b50d26 0x63e3ed8a010d36 0x199c36d8687087d 0xc32d80e10762) (w 0xc500844b0726 0x253c0c78501042e 0x7d40cf40e1831e 0x170444b89970306)) (q (w 0x280422583930a02 0x1f6c0708679026e 0xd940cf418f8006 0x1a0432d88b303c6) (w 0x4dc0c782170a02 0x112c3ed80e10cf2 0x3863448a010006 0x4de3a884570eb5)))))) (q (q (q (q (q (w 0xf820c7c47d0ef1 0xf941c8419f8a82 0x3142f7838683eb 0x129c49a89bd0cd6) (w 0x3843b843878792 0x1d421d8c77f0ede 0xca40cc43b5842e 0xffc2e781b5099a)) (q (w 0x1ad20ccc96110de 0xdb445f43298bc2 0xf8610786b48773 0x20241f6c2170ec9) (w 0x2f421c43f98d6a 0xfbc29840bd857a 0x1fd44b487b68803 0xb3c44083f88823))) (q (q (w 0xfe62a1896e859f 0xdec1b783710641 0x294c52c43218702 0x108e4188825092e) (w 0x10961a98111080d 0x18241ff84af09a9 0x10d632686390c9e 0x28021c2c50d0709)) (q (w 0xc24104443988ce 0x122c47681dc8413 0x66e19b819a8613 0x279a19bc8f50ebd) (w 0x10f64e2817f077e 0x110630184eb1195 0xace19f82b31215 0x2c605883db0aa9)))) (q (q (q (w 0x145a0f2c1e51401 0x2b2188c3ff0622 0x69419140eb81d6 0xc8e02382e2834b) (w 0x2422046c08d1285 0x254401d42838506 0x119e484803a88af 0xea250c5010075)) (q (w 0x85c3f442498492 0x12c610786a8895f 0x148a135c26b1281 0xdec47f8869099a) (w 0x239427588ce8993 0x101c30188690472 0x134627e803a899b 0x6f417f44d78856))) (q (q (w 0x20417388b5113e 0x2194146828f044a 0x11d42a581e30726 0xf2c1078794844b) (w 0x135c1128a0085ff 0x1a52276c4d103f2 0x135c27686a1044a 0x6f60de8168844b)) (q (w 0x1d4c1e480970201 0x41c475820f0286 0x136425a84848203 0x4021afc35f05ce) (w 0x4062a5806d0e82 0x140258155113d 0x28040808224896b 0x12c0b4410183f2))))) (q (q (q (q (w 0xb4c18d82ec8097 0x6844ca8485096a 0x13940df804b113e 0xe4c0f1835f0046) (w 0x152c432806d08ea 0x4ca011c6f509f2 0xa241ac89410802 0x12e1b3882302aa)) (q (w 0x83c0a182ff0c95 0x23ac4778687012e 0x12c0ce828904de 0x137c17384bf113e) (w 0x231c27c802309ce 0x1b4432810109ee 0x4f40f187410726 0x8940fc84751402))) (q (q (w 0x82a080c1f30a96 0x1a3c05d83cb0b52 0x1a64129826f03d6 0x55c025819d0512) (w 0xb9c25f88b5113e 0x13e401184e709be 0x78c23a869303e6 0x1a94351813d0d4e)) (q (w 0x21943a0806d05d6 0x267c46b40238a96 0x1adc1e4850b0672 0x1a9417582cf0046) (w 0x4f40f1806d0d4e 0x1a8434a854b020e 0x135c26882250202 0x200c10b86b08047)))) (q (q (q (w 0x1b63b080230097 0x1b12080c31f0909 0x1f20a1c6c701c2 0x23d4520407d83ce) (w 0x66407f80ac82ab 0x258428984030622 0x191441e850b07a2 0x23640ca864f0c12)) (q (w 0x2b628386471062 0x1a8207fc1d50511 0x234c1c0419583f2 0x67604b883a8333) (w 0x20720f3c83d1495 0xf242858085099e 0x1d843ae84fb0ea6 0x2163b387650eae))) (q (q (w 0x1d4437083371419 0x1d541cc839f0ea6 0x13e43ac8767010a 0x21627e87650ec2) (w 0x28340fcc8f504a1 0xe7c3a886e108b6 0x116c1d942258916 0xefc42f42d38916)) (q (w 0x1d2c01e864b0db6 0x1d5434c86e10432 0x1d64494803b044a 0x1d9427e808509f2) (w 0x1a62042c7610eae 0x1c9434c4225923a 0xbfe1b682d285cf 0x1d9c28583c91069))))))) (q (q (q (q (q (q (w 0x122c1c18a030a7e 0xb542358765044a 0x1d841a684f90eb2 0xabc3c4431b8eae) (w 0xe643a9817f138a 0x13e43ac831b0eaa 0x2a43b087570eca 0x217c3b3417f810a)) (q (w 0x23fa18dc3bf0792 0x3162858a33018a 0xc3441583410709 0xfdc481889111fe) (w 0x1d9c27e885f0dc2 0xdb4343831b018a 0xe8c1cf87530eaa 0x89434c817f0ea2))) (q (q (w 0x10c43b2848b010a 0x1d8427c87590eba 0x1af2042c4f70eae 0x1d52062c1391292) (w 0xe741d287530af6 0x1d7404283fb0742 0x2163b084f90eb2 0xb2c21e88f705c9)) (q (w 0x195c41e8a4b0eaa 0x59c3a984a50ebe 0x153427d87670eae 0x13dc47387650a7e) (w 0x1d8427c875908d6 0x2165008225010a 0x5fe24581f913fd 0x11a41cf82c70535)))) (q (q (q (w 0x59c1c885090a56 0x59e234839f058e 0x94416982a304d1 0x122c1bb81670d42) (w 0xcc15041f98d52 0xf242b38a4b103a 0x177c26481e68067 0xf241b6819d012e)) (q (w 0x179c04241e78a16 0x45433e42518eae 0x92c04086bd06d2 0x1bdc083828d051e) (w 0xedc06986bc8103 0x102401c84451292 0x1bdc1ad83610816 0x1224062403983c6))) (q (q (w 0x1bdc27284e70976 0x10345288038818b 0x1c8c0f18081018a 0xdb41dc85e90b0a) (w 0x25c419487550a16 0x1c5c27b89590852 0x1d64218803b0dc2 0x1d4c128875109f2)) (q (w 0x214231854909f6 0xe634c84fd0eae 0x1b6c35e822909c5 0x19841958a410a36) (w 0xe04434889d0c06 0x1d4c28582a3012e 0x13f427d84290076 0x1bdc04284310a96))))) (q (q (q (q (w 0x1a6438b84f90eb2 0x89201cc2250072 0x21426580390046 0x1ca4268403992ee) (w 0x153447340818072 0x83c01c4085873a 0xea062c4fd0076 0x13a428d40d3841a)) (q (w 0xec05289b4844b 0x1a3c083874c814b 0x1a344a084e305e6 0x94611c851e8497) (w 0x21a441882b11075 0x180c053824a8537 0xdb4354848b0536 0x13ec218838d0d46))) (q (q (w 0x110c27e803b09f2 0x29e37a86b10a7e 0xe4125c4fd01a5 0xa8624588f88537) (w 0xdd41bc801d0065 0x1974415883d10e2 0x215428b801d8cae 0xe427d86a306da)) (q (w 0xce040850b0792 0x20c158c4fb0d45 0x20401c82a10066 0x29c04080830046) (w 0x13dc16780390d4a 0xdb400e40338562 0x7604183c910aa 0x122c3af845b04d1)))) (q (q (q (w 0x7f2041c2d30546 0x177c2b6863d083e 0xee411c81390bd2 0xec1b688b10d1a) (w 0x1a3c0f580f9013e 0x13f42f586a90076 0x4f42a686a109f2 0x11ac1c982b10d4e)) (q (w 0xb3c040850b0072 0xe601986a509ee 0x116c245816d0271 0x1a9c53b868c813f) (w 0x27c35840a78726 0xec3548851014e 0x14fc27e84f911ce 0x1a941b680390dea))) (q (q (w 0x141427b82cf0066 0x1a6a019c2b108d6 0x7e2019c0330536 0x10f4350403988b6) (w 0x13e435886a902ce 0x1ad415883770206 0x1a6c04286a709ee 0x1aa204fc0330536)) (q (w 0x13dc35a82b10072 0xa6c34d80850d4e 0xcc04f839f0d42 0x133201cc4f90d62) (w 0x4a43468673069e 0x28e41e8868f11e6 0x142c0348693020e 0x1aa404084a50546)))))) (q (q (q (q (q (w 0x13e437a803b019a 0xe427e854b03c6 0x1a9c04f839f0d42 0x1a6c27b80850d6a) (w 0x280414d80330562 0x122c151837c8067 0x1a6281803a8073 0xf44130810d11ad)) (q (w 0x22a41ee86128103 0x7600e875e810b 0x122c418894b0b59 0x29e04988fe813f) (w 0xdfc216822912c5 0x116c15188250072 0x1dcc1ce87708073 0x3e622d817e819b))) (q (q (w 0x19bc28b82ab0a49 0x274c28583630cc2 0x40e2ef883d113a 0xa52019c0c50065) (w 0x65401d406b80d6 0x31629e83d309fa 0xf941c887df1435 0x1ecc3af87ac8273)) (q (w 0x24d4334883109f2 0x1ebc3d987b90a16 0x59e1df80c50066 0x1d2c3ac82350f41) (w 0x2d43ad416d8ece 0x5b432b883d0ece 0xca40b384f9027a 0x1d8401980c5077e)))) (q (q (q (w 0x2d441f87a082db 0x5b60b686bc82ff 0x1afc05a823913d5 0xcc01d80d30eee) (w 0x13f4194850b027a 0x5b41948167077e 0x34c125878281a7 0xca40b3813d018a)) (q (w 0x92c3be40d382da 0x59c09e816d01a6 0x178c35840d38652 0x1d2a0b3c0230efa) (w 0x5b61738751027a 0x5b4107813d0d35 0x7e60b6824b09a2 0x23f20b6c21302d9))) (q (q (w 0x1db42a6812f01ae 0xcc3d780d302da 0xca406281f90f72 0x13dc0fc86a102ce) (w 0x59e47586a481a7 0x1db20b6c5e701a5 0x5b431241f9920a 0x34e06984cb0046)) (q (w 0x141442884fd1219 0x12a43d9416d87f6 0xcc3d787b1144a 0x9520fec7a702da) (w 0x283c26985bf0312 0x185c31c80351462 0x197432f8325107a 0x105c3af88430cae))))) (q (q (q (q (w 0x113424584a704f6 0x1db43d983290a16 0x1ec42a685490a8e 0x222201ac0330f5e) (w 0xcbc1de41898432 0x286c06b82f90606 0x1db427b83290722 0x1ebc06987b30312)) (q (w 0xd43d4816d0066 0x62606287b903fa 0x286c17c835b0335 0x62423b84f70722) (w 0xcc0fe87a9006a 0x5b406287b901a6 0x7e201ac6a10836 0x11cc0b685090a9a))) (q (q (w 0x13ec01a87ad0d42 0x3161258698806b 0x34e019820d0eb5 0xd409e80c50d35) (w 0x195c1a3816a818b 0x122c226891f1086 0x4f62858417094e 0x4f20b5c0330eb5)) (q (w 0x215209ec50b14c2 0x5b6285836d070e 0x26ea0c4c2470075 0x2d20cdc2c307ca) (w 0x99c4ae41f991b6 0x20fc3af41fd848e 0x13ac4de413d827a 0x2b60568648846b)))) (q (q (q (w 0x109a123c4650891 0x3ba125c48f0b9a 0xfac16640ef87ea 0x20fc52042558606) (w 0x13fc01d40b5816a 0x17a433188fa84cf 0x9a42c280f684d3 0x5260a4803a84f7)) (q (w 0xea0a9c1530075 0x80401d4245848a 0x28e051803a8403 0xea050c0a10075) (w 0x53c01d414d829a 0x7fe0ff803a829f 0xea14ac8470075 0x37c01d429b91a2))) (q (q (w 0xa863c3803a81bf 0xea039c0730075 0x278401d42ab8dae 0xa5e14b803a8587) (w 0x22c2165c1f310f5 0x90c01d42cd83e6 0x3ee07d803a8487 0x63a169c2f50075)) (q (w 0x25401d418f83e6 0x7ce141803a812b 0xea042c0850075 0x26c401d409f813e) (w 0xe601c803a8507 0x202a01dc1fd0075 0x1d520fec7cf10c6 0x1a92173c6a5042e)))))))) (q (q (q (q (q (q (q (w 0xc5c21742f3842e 0xca217ac49d09ce 0xb1c0fa42f989ee 0x16e43bf41f58736) (w 0xf7c1ae84148607 0xade1ab839b056e 0xc5e4bc893b1129 0x1a218dc2170d55)) (q (w 0x1a427d87210446 0xc7e10b86a880d3 0x1df2195c2150ee9 0x153c09f432f80da) (w 0x1a8a09fc39b06ca 0x1d4a19bc753042e 0xa0429a4357842e 0xfac29642818a5a))) (q (q (w 0x1424107888486b3 0xe0c2a5847709a2 0xbac3b2435d8e3e 0xd8617582ce86bf) (w 0xcc1bac6410efd 0x50e0a186d086f3 0xd0a07fc54301fd 0x7121a1c455082e)) (q (w 0xab20e2c4550916 0xae403543018602 0xa8c48788830566 0xace30c888e80d7) (w 0xb9c3e789190d49 0x4ae09582d286fb 0xb4e35e82390ec9 0x26fa0a7c14f1401)))) (q (q (q (w 0x69403c437f8a86 0x6960f18a0080f3 0x78e415883d10e5 0x2802028c0511401) (w 0x129c0f141e183c2 0xbc2b041e38792 0xa7c1a282da805f 0x6b40d58a6a870b)) (q (w 0xae01583208357 0xb420d6c9a90641 0xb4625384eb148a 0xa221c3c6211099) (w 0x73c500427584ea 0x83c108856a839f 0xd601a871c871b 0x1a8a1c8c20f0d41))) (q (q (w 0x99a048c091059a 0xb9c3e7438d871a 0x5360a68a008727 0xa8c22882b30bc9) (w 0x52c50042b3941a 0x1174350414b834e 0x143428d43a38d52 0x60e1f28182874b)) (q (w 0xba1d9c45112a5 0x5e17182db002e 0xbe1a9811b080d 0x1d5c3a980e10ea9) (w 0xb6e1c687548237 0x149211ac2351371 0x5dc50043b790fa 0x5260a48a0082ef))))) (q (q (q (q (w 0x28021dcc4731401 0x754147416582ca 0xb742f241d58a9e 0xef6334882e85bb) (w 0xf4e151834f1135 0x2320b1c1631401 0x6ea046c3071052 0x7f43e143dd8292)) (q (w 0x1ba404086d083fb 0x2802040c50b0ec6 0xefc48d4227844e 0x3160628a0087bf) (w 0x28021f5c47b1401 0x85c35343f7916a 0x1d5c01987dd0803 0x88611089848813))) (q (q (w 0x69a123c4bb048d 0x24c0b941a783be 0x77e08c88ce8127 0x276a205c45514bd) (w 0xcc3e4440d8922 0x107e07086a2882b 0x45e25681170d4d 0x1a12214c21f1321)) (q (w 0x1a9a091c6730246 0xb8a08fc11f024a 0x25c06484a10cca 0x87425040c985aa) (w 0x172c0648a0d0eb2 0x141c323864f10d2 0x117c1a6875313f6 0x4961118a7c8193)))) (q (q (q (w 0x30a064c0c90ec5 0x47c09140c387e6 0x48e2f58360823f 0x1f20c7c483031d) (w 0x9b407f407d86d2 0x9b6136837e81ff 0xd820f3c1e706c1 0x11f424c401d803a)) (q (w 0xdfe25985a486d3 0x216205ec15d0179 0x11f44c643f388fe 0x6ae0d781aa885b) (w 0x28020d7c28503e5 0x76450041d783ae 0x76e0ed8a0083b3 0x2802026c04d1401))) (q (q (w 0x5c4500416182c2 0x5d60ba8a0082e3 0x7ce23c80531301 0xbbc12781fb1419) (w 0x51a0fdc2a310d2 0x1fc41714147870a 0x5dc30c803f0766 0xa161fe8508849f)) (q (w 0x11e40bb42e38a92 0x13403f4385834a 0x157a026c06103b2 0x1aaa030c08b1366) (w 0x85c08d408b8066 0x20f4168863c8237 0x76c0bb42d1914e 0x10c622a843a885f)))))) (q (q (q (q (q (w 0xcb221dc69f0d4d 0x1494426886f0362 0x6c628584170b9e 0x5da196c8450d4d) (w 0x58401b81870292 0x12f41f88280806f 0xf74100428188ae 0x58c12b43f18512)) (q (w 0x4c18742578872 0x139a004c009001e 0x3e238849f03b6 0x212009c02100a9) (w 0x78414640218262 0xde01b817080ab 0xfe418c835b0011 0x12e40cf8439034a))) (q (q (w 0x67e17a8008810b 0x694147825708cd 0x1d84064869883b7 0x32628287570ea2) (w 0x1d5217ac8790f61 0x1dd21adc7530006 0xeaa221c2c30942 0xcfc1e743ab8852)) (q (w 0x1dbc10d8442879f 0x10a41d587810eda 0xeae20c89f28437 0x44003800d061d) (w 0x75c0dd828a800f 0xa1c0e48434801b 0x1ad429c868e8023 0x110e10b8a7a886b)))) (q (q (q (w 0x73c12144458446 0x9bc093828703ae 0x112622280c88487 0x804044802b0129) (w 0x27ec086868d0312 0x1ac4354834d029e 0x18241e7864710d2 0xb0c10b85070c9e)) (q (w 0x141c326863905ea 0x85c350402b8802 0xae111802b079f 0x6a404c815d0119) (w 0x119c0b989d10d1a 0x41c00882290312 0xd3413783f513f6 0xd8c00a86b10d1e))) (q (q (w 0x85c28386471062 0x141c326863905ea 0x88c1e7802b0802 0x74422480c90636) (w 0x111409240118436 0x6ec00787588057 0x101c1df833d0a62 0xaaa007c5430806)) (q (w 0x41c090810f0232 0x193c3048699001e 0x29cc29089df0586 0x3e3ad854310c2) (w 0x86c008802b0422 0x11c40a7819e811b 0x69434986a90502 0xb0c10b82550a86))))) (q (q (q (q (w 0xeb4015800f011a 0x3e10d80110a0a 0x3c008c3b50d41 0x34147400f865a) (w 0x362a2812f0312 0xeac20c80310641 0x199c024811501a2 0x15f43b0867d0d7a)) (q (w 0x229c32388690ca2 0x1d6c34c89df0c8a 0x1d745398021001a 0xc62a281d1000e) (w 0x1aac53384a10d51 0xc422282110d62 0xc410b821b001e 0x46008821b001e))) (q (q (w 0x2c0de801312ad 0x524010828907e2 0x6942a2800d048a 0x444ca82230436) (w 0x86c00783e5000e 0x85c09b400b866e 0x2c1be80030fde 0x524217400b866e)) (q (w 0x7c36982de801f 0x191c412841713c6 0x462838645114e 0x42009c2a70919) (w 0x122c48f851f0a1e 0x124428f40118b5a 0x23ea00fc3a50ba2 0x1ad2018c8691062)))) (q (q (q (w 0xba2024c6eb021e 0x384173408d83c2 0x78402981768133 0x4de11184a0824b) (w 0x1aac35680110d51 0x191c4188a7b0d32 0x62412140118a0e 0x27c275881a829f)) (q (w 0x21a440a87590a2e 0xfb410b81739062 0x2c16a806d0022 0x141c323896d0446) (w 0x46111813704ce 0x46008862d1025 0x4bc14681cf12d5 0x460088336826f))) (q (q (w 0x5dc0b8895b02d1 0xf740d2847901fe 0x5a62a181a50512 0x241b383ef0265) (w 0x137418c84e508de 0x119c0f484bf142e 0x9242a18a2708ae 0x5a40cfc2450312)) (q (w 0x441118479034a 0x2e003800b12da 0x1aa2008c1b306b5 0x5a635086b1087a) (w 0x150c1ac84c10011 0x253c53d41a98972 0xeb40b441b38446 0x6f632d835a8377))))))) (q (q (q (q (q (q (w 0x6ea0e8c68106b5 0x32422484a1042e 0xeba064c2230a0a 0x196c3ac81730c8e) (w 0x21a4418890082e7 0xa5c1d780890c8e 0x5cc18f81bb8916 0xb54036802b0942)) (q (w 0xae111896d0192 0x12e421c83190351 0xcb2064c1a50a86 0x2c4b680c90056) (w 0x1f1c16184428057 0x12842ba80030f52 0x4601582230022 0x6ec250831f0379))) (q (q (w 0x4416a806d06c2 0x46015822312da 0x8a4434894507e1 0x122420385b70c06) (w 0x137c08382cf067a 0x115c133837d07f2 0x150c25c84390812 0x25b40158011034a)) (q (w 0x46111800b000e 0x1df2015c0390c8d 0x141c3238039042a 0xe410a876c8073) (w 0x12840fa85750656 0x88c00581b3146a 0x251c1d840398022 0x38401c850502e7)))) (q (q (q (w 0x60c0b940398022 0x38400585050072 0xfb453d40398022 0x1af407c875882e7) (w 0x3e63b086990ea2 0x1ac4354802b0d41 0x5cc07c82170a0e 0x7d413384a10aea)) (q (w 0x15140068099010a 0x2c11180110072 0xdc431e400b866e 0xcec2cf400d83de) (w 0x1e92008c3c5101e 0x76403d402b845a 0x14b403a833304e2 0x5600a89bb0a62))) (q (q (w 0x1d9440a82d30b6d 0x72401f89568073 0x1ad40af86a880eb 0x1ee35386a10d62) (w 0x1a8204cc9c90f25 0xb8a07cc6ab08aa 0x13ec495415f873a 0x60e25383b682e7)) (q (w 0x1d8a0d4c4c50a65 0xa9419141b3871a 0x6f636983e68377 0x3da060c0c1072d) (w 0xd141a785590ae2 0x233c1e183cd0b0a 0x290428583550cc6 0xa7c21641c98472))))) (q (q (q (q (w 0xdec1c0851706de 0x6ea0ecc8691062 0x52a0ccc2a50332 0x1c411414b80c6) (w 0x61e00381868377 0x23ca0f4c0071095 0x1c23341ef800e 0x88e00389408437)) (q (w 0x22a2121c00712e5 0x1c22b4249800e 0x99e003894884ab 0x3ea138c0070775) (w 0x1c0d740fb800e 0x9ae003826a835f 0x1ca077c00701dd 0x1c0954073800e))) (q (q (w 0x53e003814e8257 0x67a09bc007026d 0x1c0ed419f800e 0xde003803683b7) (w 0x22ba003c0070041 0xc3c02881770052 0x4bc15b402188f2 0x64400c81c88053)) (q (w 0x26720e4c27b058a 0x7a41454281867e 0x298442e82d68517 0xac2b4871a8557) (w 0x1d215bc8691062 0x1d3c26a814102ae 0x18e425382b30216 0x17943ff88a70b92)))) (q (q (q (w 0xa8c506889b0bbe 0x75c1454075869a 0x8d2085c1ef024e 0x77a0abc3d1021e) (w 0x23bc351428b8472 0x1b3426687f4859f 0xadc24d42d38ffe 0x18e40d586c1031a)) (q (w 0xa8c14f88a7107a 0x180430383cd0786 0x8d444d86590c06 0x1154253834d104e) (w 0x63408c81f0831b 0x6ae019834d05a6 0xee40a088710609 0x1aa416284890cba))) (q (q (w 0x1d411c89db1482 0x11540d5868d0d6a 0xcc1a6809905a6 0xa4439840758e42) (w 0xf0c1a388710032 0x1974162827b064e 0x46411c89bd0516 0x129c09e850b1482)) (q (w 0x1ec43d787b70d86 0xe0c03a86a10f0a 0x72203ac7210066 0x1b3c40281190472) (w 0x1df43cc87f900da 0xb3c04880750d62 0x65a03ac7210732 0x52c0f441ab8066)))))) (q (q (q (q (q (w 0x205433e81e1011a 0x83c36d84890e96 0x163409a82c50452 0x276c23e84931356) (w 0x155c0e281f9081a 0x6340ab81990242 0x25c0d584a708aa 0x574218414b869a)) (q (w 0x40c3f281ad0572 0xf0c4d684930d32 0x7e420689db0556 0x3e435a84a70a16) (w 0x2640a586ad0d56 0xcc1cc82cf069a 0x8dc0ec4099832a 0x226c46786030546))) (q (q (w 0x2642154103880e 0x23e203ac72100ea 0x86435586b50816 0x1d449289230066) (w 0xe7440c85810e42 0xe0203ac72d0e42 0x7143724099926e 0x218427c81d30092)) (q (w 0x1d92024c0330a7e 0x83c27c87590196 0x1243b440cb8e42 0x32c08781190242) (w 0x1c841cc807511de 0x23e2024c41d0b02 0xd34390889b0546 0x71447c40cb8d62)))) (q (q (q (w 0x93412441218d6a 0x44408686730d1a 0x14dc28a8107086a 0x47c1fa80148297) (w 0x52c34d81170226 0x48408380330a6e 0xcc35580cb002b 0x1c82065c6b10e42)) (q (w 0x2094035811391f2 0x1ab4203860310d2 0x1c8401986ab08aa 0x27400a86b1069a) (w 0x1aac35888850196 0xe7401983830092 0x560ca80750e42 0x33a024c39d1031))) (q (q (w 0x1ae15183811126 0x5639080150091 0x8aa024c4fb059d 0x12420e8557087a) (w 0x1c8400a84f909ee 0x1d627c87208093 0x1ad403a81690561 0x5439080490b02)) (q (w 0xb2c5064049832a 0xafc4ed40cb8f76 0x45e253848b0ebe 0x1efa08fc4fb0e41) (w 0x4863fb87e30106 0x1f143f6809700d5 0x1d4c04188f08297 0x13e4090814b041e))))) (q (q (q (q (w 0x23e20a5c3290066 0x1aac35b80f9022e 0x160419480330296 0x3e6215811f0e42) (w 0x1eec3ea82cb00d5 0x14f409c406b8fae 0x10ac01984f900d6 0x1604194811f01f2)) (q (w 0x5602480150e42 0x1c8400a80350f55 0x83c04540158092 0x1d7c16886568093) (w 0x12c4285844d082e 0xe7c27c872d03d6 0x1ae27b83e10092 0x1d741b1813d0eb1))) (q (q (w 0x5ac3b287670706 0x1ac27b82d509f2 0x4f62a9848681f3 0x1ae03580f90ead) (w 0x1ac3d1854d090d 0x9dc2c0813c80d7 0x3e6390801500d6 0x3e410c82d50189)) (q (w 0x1ae00a872100d6 0x1ac3588219065d 0x1a6a035c01505aa 0x1ac26380f9841e) (w 0x4f61068721002a 0x4f42ae84c70e95 0x56390801500d6 0x1842ad800d0bbd)))) (q (q (q (w 0xd141b4400d86c6 0x18611682370966 0x2832035c4f707c1 0x2214346813d82aa) (w 0x7bc3968091041e 0x69411380230a96 0xe0c27d80f90996 0x5427c806b0962)) (q (w 0x7ec1de414b8e42 0x114410788850d1e 0x3e426582270046 0x1ac258814b0e52) (w 0x5427c83830092 0x4f435e406b8e42 0x1d9c3ac87530122 0x18407640f983de))) (q (q (w 0x55c1558103134e 0x142c04b810f07a2 0x1e3c3f687bd0dc6 0x267c3c640618d52) (w 0x1b6c08783d1134e 0x172412740ed8d32 0x283415985e50282 0x1adc3e280970546)) (q (w 0x3e4030845101da 0x694011854b09f6 0x5ac3a583fd0996 0x5427c806b12ee) (w 0x6e438640618e42 0xecc0a0848902e2 0xa8c2f28619111e 0x1f5c3dd80cb08a2))))))))) (q (q (q (q (q (q (q (q (w 0x152c27d839d0faa 0xcc0d282270046 0x1dca035c3fd0996 0x18403580cd0826) (w 0x541fe838309f2 0x68c0bb40618e42 0x216c1b5406b82e2 0x137c2738017097a)) (q (w 0x6ec33981a1069e 0xa04144848114c6 0x17143568271113a 0x25c166808f0c36) (w 0x5041598a4305de 0x11441ae82a300d6 0xd8c02484b1082e 0x13ec1fd853b0066))) (q (q (w 0x13e42658023034a 0xaca00bc3fd04da 0x1d4c03580970282 0x5c34c875b0eb2) (w 0x69401184f904da 0xff427d84cb0066 0xcf401f8098802f 0x12240f284e702ee)) (q (w 0x186414c83b30cfe 0xacc2f281410b92 0x1dd446f8451141a 0x1ddc3b7809709f2) (w 0xcc00b876d0d36 0x5e29d83fd09f6 0x105c22882dd00d5 0x1f5c3dd826d0196)))) (q (q (q (w 0x8c27c839d0faa 0x132c01981a5044e 0x1dca024c3fd09f6 0x5c02480cd0272) (w 0xcc1c180610a76 0x5e51d80150e42 0x5426580230ed1 0x12600b82d50e42)) (q (w 0xb54030c0230ac5 0x5400b80490996 0x9ac09b40158e42 0x45406840178216) (w 0x19b2024c68b0d92 0x287a065c2bb07ae 0xb1400f80190916 0x46407b8251060e))) (q (q (w 0x17a42c283610472 0x25c1bd889d0cc2 0x20cc4eb40cd86da 0x73c11140ed9482) (w 0x61a07bc1ef0216 0x110431440f983ae 0x1ba2081c34d07fe 0x4e61df83cb1316)) (q (w 0x202209ec1d70375 0x8e446741418366 0xcc0cb808a8297 0x1b544b486c282ab) (w 0x1ea20abc6cf0d9a 0x1f343e986c701da 0x57621d877281db 0x1fdc40381030f71))))) (q (q (q (q (w 0x3b40ab823906aa 0x5a63908033002a 0x1b1c3d4834d0295 0x3b41e4850b0f9a) (w 0x2012076c7d30fa2 0xcc1e481690822 0x1cb400a80ed0e42 0x1a9408c80ec8297)) (q (w 0x13a402140ed8d8e 0x16040a540439186 0x1a844b486b68297 0x52c08c87ff0d62) (w 0xcc00a80ed02ae 0x3b640c85810e42 0x1ea0a5c01502cd 0x83c35a823909f2))) (q (q (w 0xf7c081407b8e42 0x1a6c347823904de 0x474086808b0d6a 0x52c076807b0232) (w 0x1ac203dc7210b02 0xa2a03dc07b041e 0xd3408c8a150086 0x1d9434c8455056a)) (q (w 0x52c03d87610eb6 0x1604390803306c6 0x1ee0f8868c8087 0x1d441c880438086) (w 0x24a2021c8190086 0x1c82076c721041e 0xce43b3410385f2 0x2d20abc239041e)))) (q (q (q (w 0x22c35b80b58792 0xd04066415782ae 0x13e427d80390ea6 0x1454107875d06c6) (w 0x142201cc2d5065e 0x27c2066c84f1176 0xd1c0ee80190322 0xdcc13d82c506a6)) (q (w 0x6611c809b10da 0xb541f584fb0199 0xe43568019019b 0x1c8419781570a42) (w 0x1c8201cc36305aa 0x8343ae415782e6 0x24941b181570032 0x52c08180430072))) (q (q (w 0x42bf80dc8033 0x1a7409a859b01ea 0x20a42c5848b0922 0x7c1d28251060e) (w 0x22742f686611022 0x20ec01882c50b0a 0x3341b6809b04d2 0x22c05a86ad0472)) (q (w 0x474086832f0e42 0xb541b180190232 0x1ec081814b0086 0x5447540019032) (w 0x1d4c1a188f08033 0x1d443ad84fb003f 0x40c20e8033041e 0x9bc0d440398e42)))))) (q (q (q (q (q (w 0x2a4382810507d2 0x10c46a872c8087 0x1a8c048856f06da 0x15343508699023e) (w 0x1a94390808b0066 0xe40818239002a 0xd0c47c40438002 0x10c3b6811f0ede)) (q (w 0xe408187210116 0x7a021c0390d62 0x40c06984fb041a 0x1c8406280430e42) (w 0x10a00fc0390002 0x7e00f8761041a 0x1c840a887690189 0x1ec000801f05aa))) (q (q (w 0x1b7429f80f68003 0x256c187401f8f72 0x210417a403980a2 0x5443b44043831e) (w 0x1eac0b687a680a3 0x246120872080f7 0x187a04dc1210f5d 0x25a416087bb0276)) (q (w 0x148404d84a700f6 0xbfc3d7407b8836 0x224c45f409b8f7e 0x1d4c1b680970766) (w 0x24404d848b041e 0xcc081811f0032 0xf400f409b8e42 0x26c3d587a70eda)))) (q (q (q (w 0xcc00c809100f6 0x47c08180010e42 0x20c40fb8224803f 0xe244d485ed017a) (w 0xdb415a80b90ade 0x1a8c17f88f880f7 0x5400f86a50d42 0x7e08f81030e42)) (q (w 0x34c39040918432 0x124c424409b803e 0xb1444e81350cc2 0x822054c2311076) (w 0x146c015849309d2 0x17c441886231092 0xa7c22a82310bda 0x18a41e0834d038e))) (q (q (w 0x13a4406402b86da 0x170c41888a70a36 0x13d401682e10b8a 0x1ec05486910056) (w 0x2fc17b858b0b1e 0xa7c15283c1078e 0x24ac1b681c70c52 0x115415a834d0086)) (q (w 0x248c1b1823104ee 0x1a9c081801f023e 0x26c00a80910d4a 0x47c0e2892a8057) (w 0x26c01586a10206 0x19d200fc091003e 0x14fc07b828d03c2 0x1d2c3ca80b30ece))))) (q (q (q (q (w 0xf44348603116e 0x23bc10781e7033a 0x6408f80010e42 0x1d7c06d402b9266) (w 0xd1c15e88691062 0x2740fc866d0cd2 0xf240658a4b011e 0xdb428584a710aa)) (q (w 0x192c11e85ec805b 0x1a641e587050c56 0x1aa4347848b089a 0x22c29f84f901ee) (w 0xb435b80010d36 0x47c35186ad0116 0xb541b180150d4a 0xac35387210206))) (q (q (w 0x8342ae801f803e 0x1a8a00fc42b003e 0x23c2015c11f01da 0x153407b86870552) (w 0x7c0aa820f0e96 0xac0a587210002 0x1a6c2a68016805b 0xaa447c40178d1e)) (q (w 0x55400b86990176 0x400f802b0296 0x1c8401a802d0e42 0x7c0288001803e) (w 0x40a8869b0e42 0x864000c01f0e42 0x1aa000c00111d2 0x5e202824302fa)))) (q (q (q (w 0x13ec3b783a7044d 0x1c84000801505aa 0x7c0118926803f 0x7e00084cb0e42) (w 0x1c8411383a111dd 0x1bc43b7402d8002 0xff400f8549005a 0x1d6a00fc7210002)) (q (w 0x1a1c04b820f0ade 0xb541d38033002e 0x540118227034a 0x1c8400083fd0996) (w 0x7c278801906ee 0x642a584f08033 0x6610c80010e42 0xf1c45385c9028d))) (q (q (w 0x18dc2ef85e50782 0x1aa415a84511106 0x7e1b683630116 0x7a016c0190225) (w 0xb420d86370792 0x426587210116 0xac00a80190d4a 0x1a6400b8704803f)) (q (w 0x69403a86a90552 0x152401586a50d36 0x7c35386ab07fa 0x1c840198001002a) (w 0x6434c820d0032 0x400c84cb00c2 0x5610880018e42 0x5434c821d0001))))))) (q (q (q (q (q (q (w 0x5616d87d08003 0x1ad200bc1cf01f1 0x1f1200cc699071a 0x694456401f8016) (w 0xb61bc87768057 0x128201ac2c711c5 0x426840438002 0x18600080a480a3)) (q (w 0x1e0008545000d 0xea03ac7db0d65 0x394187403b8002 0x23e10a87c280f7) (w 0x912048c00102a5 0x410040978002 0x27600081448137 0xa52052c00103fd))) (q (q (w 0x410d40a98002 0x2d6000829a8167 0xa8205cc00101bd 0x412a40bb8002) (w 0x2fe00082c2817b 0x3ea062c001052d 0x40bd40cb8002 0x34e0008192819b)) (q (w 0x27a06dc001035d 0x4050409f8002 0x37600082828143 0x622039c00100e5) (w 0x404a40df8002 0x28e00080a2812b 0x532072c0010255 0x40a440ed8002)))) (q (q (q (w 0x3e6000814e81eb 0x3a07dc001033d 0x40ed400f8002 0x600080368207) (w 0x5c201bc0a3061d 0x694015806b037e 0x41619488088147 0x1fca089c0510f85)) (q (w 0x10543e7411d80a2 0x7e00f87c2823f 0x4bc09b813d051d 0x1aca090c54501be) (w 0x1f6c2dc412b9322 0x4de1e68272826b 0x6209ec7db0b05 0xdd40954145817e))) (q (q (w 0x7a41434147827a 0x26a093c0df024e 0xfda0a4c30f01da 0x1a8a0a5c95b02c2) (w 0x694093414d80d2 0x42e08580f50aa2 0x42a04ac0950291 0xd5a030c06101be)) (q (w 0x5260a6810b80d2 0x14c0f980650559 0x6941638673009e 0x17040838111067a) (w 0x2b43c688e1112e 0xddc34682eb0d6a 0x10c13083d106c6 0x4343c68018809f))))) (q (q (q (q (w 0x13e13083d1009e 0x13c1d180ad0031 0x49a027c04306c6 0x15440d28479001e) (w 0x19605c80f70072 0x3ae3c883c301d5 0x1f9419e838b10e9 0x19cc40b813713f6)) (q (w 0x6c435582c703e6 0x69423c848901d6 0x18243588517053a 0x271c06e88a7107a) (w 0x8fc11d822f1062 0x192432386450c9e 0x1ab435483630a0e 0x376021868d0a16))) (q (q (w 0x3ae4ad816507ed 0x3b412b807b030d 0x91a03dc09b01ea 0x10842b2410d82c6) (w 0x44620188370c06 0x21a441889a10701 0x8ec02c827a826f 0x19cc1a487e5029f)) (q (w 0xd8c12982870252 0x25fc25288750d5a 0x1a3408883c3079a 0x19a430185c10896) (w 0x1aa42858089026e 0x3c0f441538086 0x41c40b828700a6 0x434059807b02a6)))) (q (q (q (w 0x225c2e081a501d6 0x1ad403280dd0896 0x1a3c17580430a42 0x3e0a38149009e) (w 0x1aa400781450d41 0x3e10b80430292 0x269c41b82630199 0x142c08783d111ae)) (q (w 0x9dc07487650db6 0x43c1e88110809f 0x1d9436d850b015a 0x10c1b187590cce) (w 0xda027c699009e 0xbac02740378142 0xb1c0208330809f 0x6c44e7875b0cee))) (q (q (w 0x15f443488a7107a 0x8ec11787970bb6 0x19141df83c3079a 0x24c4fd86510c8e) (w 0x1d641b185071146 0x1ee02181190ea2 0xe418780ed02ed 0xb1c07583bf0182)) (q (w 0x11e403d88b30222 0x1d4428584cb034a 0x1a6408c8759017e 0x8fc1d7407b8086) (w 0x199c35e807b0ec2 0x1d9405f875100ca 0xbac02187590a42 0x524007875d009e)))))) (q (q (q (q (q (w 0x1d5c200800f828e 0x1d54179800f801e 0x9843c6400f801e 0x13e359810f07a2) (w 0x136c0048067034d 0x445580c305f6 0x60407a8091061e 0x49c07b80b9075a)) (q (w 0x13c374806500c2 0x20243ee852101be 0x8bc2cc4001834a 0x10406840098476) (w 0xd9c00680ab0d16 0x13842cb8595139e 0x96c12f857d10d2 0x122424b84a509de))) (q (q (w 0x26e43c6860d0c06 0x1e744898a331472 0x4643f4850b0ff6 0xc04176400d8086) (w 0x256c16480eb0296 0x10c23c81a5000a 0x266c27780a6800b 0x25fc3f94061892a)) (q (w 0x1c6c43a84b3094a 0x11e43fd879d0fca 0x122404e842680cb 0x138420b80570c2e) (w 0x12941f9827b0cba 0x21d40bc822f1052 0x162c0a787e500ca 0xcf403089ad0bb6)))) (q (q (q (w 0x1fa428587fb0f3a 0xf341e182d50232 0x1f0c1898479001a 0x1acc40181a50da2) (w 0x8bc03240618086 0x1dac0ef82a70476 0xf0c3f4850b00c2 0xc4c23c800d079a)) (q (w 0x200c0d286d10f86 0x82a030c0430d66 0x13cc38d87e502b2 0x20a44d6823b0156) (w 0xc44e789c30cee 0x16ac4348831138e 0xf341e186710cd2 0x125448a87308063))) (q (q (w 0x15c0554067854e 0x8bc219827b0416 0x1f94032887503da 0x169c301830b029e) (w 0x464030813708c2 0x26b42de803105aa 0x142c03385930bba 0x341e683c30fd2)) (q (w 0x1b443e1831308f2 0x1fec3598803034a 0xe52006c0430f3a 0xa1c0f4804d1156) (w 0x244c28d83bf0452 0xcf409486030cc2 0x1dac3458869113a 0xeb415183d313fe))))) (q (q (q (q (w 0x1f0c189800d0f6a 0x1b44040811900d2 0x1acc40181a50002 0x1f7440487e90a16) (w 0x3dc37440018086 0x182445b400d809e 0x1cc48f868b0cc2 0x132c2a8800d0102)) (q (w 0x1acc3f485210002 0x10c3ee88090a16 0x51c00787cf0ec6 0x1dc03c400185d6) (w 0x139400284e701da 0x11e40298367024a 0x10c3ac400d834a 0x60288000801f))) (q (q (w 0xc6021832b0fd1 0xf243c6820513d1 0x13e0288146809b 0xdc09380f50135) (w 0x9c178403781be 0x14c1b3812500fe 0x1a3c0838037102e 0x3ac34c8123009a)) (q (w 0x112c2e083a3034a 0x1ac4351836d0006 0x1f0a026c0430d66 0xf2405b821701e6) (w 0x1af433382d880a7 0x1b6c0d280eb006e 0x1d4c1ad803d1166 0x10c1c182d500da)))) (q (q (q (w 0x10c1e4838303a2 0xd8402680530ec6 0x41c180690752 0x1dba01bc051009e) (w 0x2c4211404d811e 0x144c188871b0466 0x6d423f87a111da 0x20c4415883d0c12)) (q (w 0x193c410896110a6 0xebc22c86470c8a 0x142c28a83c90f36 0x13e3b180430916) (w 0xc6026801d0061 0x1d8c1c1845906b5 0x40348031001e 0x1d4a018c051006e))) (q (q (w 0x13c007404d82da 0xc240c581cc801f 0x2824498865706a6 0x5fc226837f03c6) (w 0x1acc524808a809f 0x22432b80c5107a 0x1aa435188550ebe 0x10c25740538086)) (q (w 0x7410b87c280af 0xd84029800f00ae 0x3e000803700d2 0x10c3de816d0fc5) (w 0x1f0402787be80af 0xf2405b8363003a 0x7602b848b0a16 0x14c0078033009a)))))))) (q (q (q (q (q (q (w 0xc413b806906c2 0x743ad8001006e 0xd84029800f0066 0xdc018827700d2) (w 0x76200800f8002 0x1f5c154802302b9 0x2dc00e87dd0066 0x1a43dd87d50d4e)) (q (w 0x1d5c0218001001e 0x1164001401d801e 0x142c1b682068007 0x1134253841706c2) (w 0xc3ee80330fae 0x1f5400080690f76 0x6021801d001e 0xd8400086570ebd))) (q (q (w 0x10c00e800f0faa 0x1d62000c00f0eae 0xe02187eb071a 0x85c007c0430d51) (w 0x740af87e8803b 0x10c3e387e70002 0x3a00ec0430eb2 0x1372007c0430b46)) (q (w 0x1b2c252812f016a 0xf6c13087e10a52 0x22e437188690cde 0x13d407281a50bda) (w 0x84c05b836d0eea 0x1aa41d087590f7a 0x179c1fe82850f5a 0x1fa401985490fc6)))) (q (q (q (w 0x1454285801d001e 0x10c00087e70006 0xd9423c802a8007 0x8e04b8274803b) (w 0x4bc06f81d504cd 0x1c2015c1a50a9e 0xb1c1df87f3070e 0x94207830d055e)) (q (w 0x12943458101090a 0x740068023096e 0x145429081a508f2 0xd941cd87fb06c6) (w 0x1a42a780290da2 0x409f86e904c2 0x24f428b400d8086 0x16e2014c50b0a4a))) (q (q (w 0x4015812b0852 0x4015812b06ea 0xde03487528063 0x1224292883f11b1) (w 0x7423c84e7094a 0x1a8c05f86a106ca 0x153c0d2826100d2 0x6428589910d1e)) (q (w 0xc35986990002 0x7610b835e8033 0x20f414482530051 0x191411483651062) (w 0x141c04987510c8e 0x69400e810b017e 0x44a786bd0a9e 0x2ca00ec2170006))))) (q (q (q (q (w 0xfc147807d0382 0x124068813100aa 0x1ed44ff85e90afa 0x1a40898313001a) (w 0x6cc2a781a51012 0x1d8c10980af0efe 0xc436881090002 0xc400c801d0dd2)) (q (w 0x3944b6400d8006 0xc0c35940198002 0x400680e50032 0x17ca006c0510726) (w 0xd942a781a5058e 0x26442e080690736 0x4021844b0d42 0xd4459401988ba))) (q (q (w 0xd94016854f034a 0x85c3a880690736 0x113c22e8019043e 0x3422580010006) (w 0xac18140198086 0x294043401d8002 0x6140e180e70512 0xb1c251838f0146)) (q (w 0x1214012840f05fa 0x1401084b70202 0x1374034839b06ca 0x694290854f0046) (w 0x362002c0430002 0x863e183130546 0x40c09886c900d2 0x143da8451023a)))) (q (q (q (w 0x2bc3bf81b30a9e 0x112c00087630426 0x7436886e90212 0x140728302800b) (w 0x400180190d66 0x16000815f001a 0x179c3e484510f51 0x3400283930066)) (q (w 0x1ac2001c0010006 0x200a002c0030b8e 0xe001800500a2 0x532002c0510279) (w 0x3600086b301c2 0x1f0c3748313087d 0xac07286870236 0xfec00680690762))) (q (q (w 0x1400080030706 0x3620f86b28007 0x12c001c0510005 0xe02880030ec2) (w 0xc19a827f13b9 0x7602880748033 0x87c08284f70269 0x9f40b74023803a)) (q (w 0x1d643ad801904f2 0x4d401980430006 0x6600e80230426 0xb1c4a683e305c9) (w 0xc265852108da 0xda00ec0010736 0x1443f440238276 0x274c0de40258086)))))) (q (q (q (q (q (w 0x20f431c80298496 0x19344108825114e 0x122c28586470c8a 0xc2268417094e) (w 0x18e419280288057 0x197c453883d0c2e 0x1d7c44c86570cba 0x129c02887fb05aa)) (q (w 0xc012844d082e 0xa408b87b48053 0x1440018025089a 0x60c13087548053) (w 0x9941b0402d86a2 0x132c00c88390eea 0x2442018c0430006 0x98430e882d1002))) (q (q (w 0x41fd82530406 0xce00184a70a16 0x114c16a802b0a0d 0xc1b082170d5a) (w 0x1884067831d0d72 0x28c4334866b104a 0x142c10b80330306 0x114c1b0848b0062)) (q (w 0x8840d8402b8006 0x229c41e87a111da 0x191451b88310846 0x122c28585070c8e) (w 0x105c0018453094e 0xd8c1b0802b0eba 0x4ec2c3402b801e 0x7435080690d46)))) (q (q (q (w 0xac1b082170d56 0xc6001800f08b2 0xac018801d0eb5 0x27b401186468057) (w 0x3c018802b0ea2 0x44a007c00306c2 0x743da80690106 0x1443b18029023a)) (q (w 0xc1b0800f004a 0x1a0a00ec2e7001f 0x1ea436f8131005a 0x54422680cb01ae) (w 0x743e7811f0a9a 0x543b8848b0a16 0x400c800f0f8e 0x32007c0430006))) (q (q (w 0x41fd80690236 0x36282800f0706 0x22447f40158152 0x142c09380f50136) (w 0xdb400187e90916 0x37c007800d0f86 0xec00b401d8086 0x7f40538143003a)) (q (w 0x122c03487c306da 0x1484359877f0fd2 0x3400783830002 0xc00c80150a16) (w 0x7a000c0510086 0x271c301400380d2 0xe41c2400d80be 0x1adc063880a801f))))) (q (q (q (w 0x400140158002 0xe06d82868003 0x784094807304de 0xcf434587270dd2) (w 0x5450a802f149e 0x5e00286b30efe 0x9bc07780970511 0xc5200cc1a50a86)) (q (w 0x76248805b0696 0x1642b080d501e1 0x7e38d82f70476 0x72c12e806f036d) (w 0x8e369815b0956 0x41bb800b0151 0x3d40dd4025802a 0x3fc144806b0053))) (q (q (w 0x150c064847901f6 0xddc005877f034a 0xae00280150002 0x5940c380e30129) (w 0xb1c4bf84470986 0x113407a87f30376 0x22404f809b0896 0x20c448f84eb06f6)) (w 0x9440187e910d2 0xddc005877f01be 0x10c00280150002 0x5b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031700),(1,5213094309532503369024174944297096),(2,65),(3,140202833617041),(4,15089999660526044823581),(5,17114497145),(6,37783101282034714451484704),(7,1085478024068235410),(8,1002837821204430742962548506655),(9,107598567378292548068614221),(10,2081016),(11,871584748473855432253256687645),(12,1148550410560610463),(14,126941823254503584386228241),(15,14262341469895810317629361798252398915848293569728537524486148),(16,41210368126441929972346063585722679304),(17,279805884750276584673118511121),(18,2031740),(19,108312969576589),(20,140200686117029),(21,136355616841929),(22,15385701582137179316381),(23,1585329197751181329),(30,436896998315253785),(33,229),(40,249),(66,9445881516150925041857),(70,869299194304897169),(76,31435207616800996093755400),(77,12617810068),(80,10537312403),(81,72846340956983232321560740),(84,1015928),(93,15385431291385095036996),(94,140203907358880),(100,1148550411634532545),(101,140752589430943),(105,107605171312670936087953412),(111,12953559197),(118,1351813),(122,1417381),(124,140200685854877),(125,77077913376021765313503408),(144,140202833617053),(146,1044945627421900945),(156,631424382328559951440679526487),(160,16644014200),(177,15503581351),(178,15503515783),(186,127555161342088),(205,633902377990588240362674512073),(210,16174817457),(221,140200686117036),(240,12953460881),(250,1148544913673740489),(300,1010265461698437987234662842399),(317,37782068079683264107937804),(329,262474119257666047147497807878),(332,99135754568056224505602065),(342,1026937276964839556),(383,4612194980716457140297),(393,1116978477548609557),(395,2535568626940816239302623504072724),(432,124),(530,1585329197751197713),(539,1711436585461653587),(542,534855081346283545791690350665),(566,15638257865),(572,16175145161),(576,9445818439364976550033),(654,1711436585125765149),(697,3350797),(699,9150666049822886010953),(706,3547421),(779,3449189),(780,3481957),(805,423386199433068564),(868,9150485859658302169097),(873,108203030288100962167349295),(915,1117003217701371920),(1008,1531271707766267929),(1038,1540282755446382614),(1045,3383639),(1048,3416445),(1053,186922815889428),(1067,9150310206077084893214),(1072,1153061706769375391),(1076,3416405),(1077,2892117),(1080,3449173),(1089,1531279404348096585),(1102,3514709),(1107,3383655),(1153,1855551773201834004),(1163,25692699076967891776733192),(1219,4219248806174810695723536633364614),(1286,1531279404348022804),(1287,13134590746619634556964),(1288,12617964804669589348377),(1290,1585320400517308441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x23403f80630375 0x1c9c19e81e1025a 0x180c21284070d16 0x37c374810f005a) (w 0x14359877f01f2 0xddc00587dd1006 0xdea016c0150002 0xc64348831086e)) (q (w 0x185c02e8191141d 0x9ec18b865d0036 0x105c36980090a3e 0x15cc2458903114e) (w 0x58c4c382ac8013 0xbb4076802702ca 0xb1c236812502ea 0xddc005877f03c2))) (q (q (w 0x10c00280150002 0x1fcc22680088037 0x1fec07e82590036 0xcf408c800d0f3a) (w 0xbc393868b142a 0x1fa418980310c06 0x1b443ee80250d66 0x5400083770016)) (q (w 0x4a400140098086 0x24374826f10c2 0xcf4345872703c2 0xc43018a15005e) (w 0x200c01683130da2 0x1dfc3f480250056 0x2c35987dd0ec6 0x4002801506ee)))) (q (q (q (w 0x171414c40038086 0x37c24080bb0d16 0x10c3f482a30fba 0x34c008858c8013) (w 0x179443486190c06 0xc4c0108a0d008e 0x105c22880af0012 0x6408387f30dd2)) (q (w 0x1fec05e85430192 0x1acc3ee877f0f3a 0x2c3f482a3000a 0x10c000801506ee) (w 0x200c21e80a88013 0xc3da83ad0012 0x2c3ee87630fd2 0x10c000801506ee))) (q (q (w 0x26c05081328007 0x9bc07a800f024a 0x11e407d82890376 0x1dfc2a181a5017a) (w 0x1400083770016 0x4e440e4009802a 0x1ed444185df1056 0x143bf87e90012)) (q (w 0xddc00587dd06da 0x260218001002a 0x1b4441d886b002d 0xf437480f90626) (w 0x2440182ff0f6a 0xc3e78361016e 0x1acc3bf87e90fba 0xddc0058763000a))))) (q (q (q (q (w 0xe02180150002 0x3ec05180290511 0x2140d2847906ca 0x2c3bf80030a8a) (w 0x54002800106ee 0x1ed436480208013 0x2f442b80af0012 0x4541fd87630fd2)) (q (w 0x1b4435980070d16 0x143bf80030242 0x5400083770016 0x7d40cd40098086) (w 0x243bf85450736 0x41bb800b0006 0x7a006c005002a 0x105c22680230026))) (q (q (w 0xa4c153801c801f 0xf64508851d001e 0x20ac30c866107aa 0x11402086e90b0a) (w 0x177c2f2889d10e2 0x245c32580cb0bd2 0x1f3c1b680b70fc2 0x1e743fd82d5001a)) (q (w 0x45418985450ec6 0x1b4435980070d16 0x200c245877f0242 0xc0a087e90012) (w 0x5400083770016 0x262006c043000a 0x1b24151857706a2 0x24401800d0f6a)))) (q (w 0x1c090868b0626 0x1dfc35987e90006 0x5400083770016 0x288043000a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h58 h59 h64 h76 h91 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4159,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1335 u89 89) u92 92),(R (R Z2457 u44 44) u46 46),Z3758⟩,⟨(R u1 Z408 1),Z1642,(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨Z747,(R u101 Z1894 101),(R u122 (R u121 Z2981 121) 122),Z3998⟩,⟨(R u85 Z1062 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3447,Z4077⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2553,Z3787⟩,⟨Z491,Z1724,Z2795,(R Z3928 u76 76)⟩,⟨Z795,(R u101 Z1940 101),Z3211,(R Z4024 u20 20)⟩,⟨(R u85 Z1109 85),Z2261,Z3566,Z4099⟩⟩,⟨⟨Z146,Z1529,(R (R Z2641 u113 113) u123 123),Z3840⟩,⟨Z551,Z1788,Z2849,Z3947⟩,⟨Z883,Z2019,Z3298,Z4045⟩,⟨(R u85 Z1169 85),Z2383,Z3651,Z4118⟩⟩,⟨⟨Z285,Z1572,(R Z2672 u20 20),Z3878⟩,⟨Z647,(R Z1843 u44 44),Z2908,Z3972⟩,⟨Z968,Z2051,Z3327,(R Z4061 u91 91)⟩,⟨Z1225,Z2411,Z3708,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1353,Z2466,Z3762⟩,⟨Z459,(R Z1654 u92 92),Z2753,Z3911⟩,⟨Z778,(R u101 Z1901 101),(R (R Z3103 u92 92) u123 123),Z4007⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3467,Z4082⟩⟩,⟨⟨(R u65 Z71 65),Z1500,(R Z2565 u58 58),Z3810⟩,⟨Z512,Z1732,Z2812,(R Z3932 u76 76)⟩,⟨Z811,(R u37 Z1961 37),(R Z3237 u59 59),(R Z4033 u20 20)⟩,⟨Z1129,(R Z2272 u76 76),Z3578,Z4104⟩⟩,⟨⟨Z159,Z1539,(R Z2645 u123 123),Z3860⟩,⟨Z576,Z1800,Z2858,Z3952⟩,⟨Z920,Z2026,Z3307,Z4049⟩,⟨Z1182,Z2388,Z3656,Z4126⟩⟩,⟨⟨(R Z296 u69 69),Z1583,Z2681,Z3882⟩,⟨Z671,Z1865,(R u57 Z2923 57),Z3978⟩,⟨(R Z988 u91 91),Z2057,Z3335,Z4065⟩,⟨Z1232,Z2418,Z3715,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1398 28),Z2484,Z3774⟩,⟨Z471,(R u37 (R u1 Z1666 1) 37),Z2767,(R Z3920 u76 76)⟩,⟨Z786,(R u37 Z1908 37),(R u57 Z3117 57),Z4014⟩,⟨(R u21 Z1082 21),(R (R Z2217 u105 105) u123 123),Z3505,Z4088⟩⟩,⟨⟨(R u1 Z102 1),Z1513,Z2594,Z3825⟩,⟨Z519,Z1770,Z2823,(R Z3936 u76 76)⟩,⟨Z823,(R u101 Z1986 101),(R (R Z3260 u123 123) u125 125),Z4037⟩,⟨(R u21 Z1140 21),(R u37 Z2290 37),Z3611,Z4108⟩⟩,⟨⟨Z183,Z1550,Z2650,Z3864⟩,⟨(R Z587 u44 44),Z1814,(R Z2880 u64 64),Z3958⟩,⟨Z925,Z2030,Z3311,(R Z4053 u91 91)⟩,⟨Z1215,Z2392,Z3665,Z4131⟩⟩,⟨⟨Z309,Z1595,Z2686,Z3886⟩,⟨Z692,Z1870,(R u57 Z2927 57),Z3983⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),Z3372,Z4069⟩,⟨Z1256,Z2425,Z3721,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u28 Z1406 28),Z2511,Z3780⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z2776,(R (R Z3924 u76 76) u91 91)⟩,⟨Z790,(R u101 Z1934 101),(R (R Z3180 u58 58) u64 64),(R Z4019 u20 20)⟩,⟨(R u85 Z1104 85),Z2252,Z3525,Z4095⟩⟩,⟨⟨(R u65 Z118 65),Z1519,(R Z2618 u59 59),Z3829⟩,⟨Z528,Z1775,Z2837,Z3940⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),Z3294,Z4041⟩,⟨(R u85 Z1156 85),Z2359,Z3635,Z4113⟩⟩,⟨⟨Z261,Z1562,Z2658,Z3874⟩,⟨Z622,Z1828,Z2888,Z3964⟩,⟨Z953,Z2043,Z3319,(R Z4057 u91 91)⟩,⟨Z1220,Z2400,Z3674,Z4136⟩⟩,⟨⟨Z402,(R u28 Z1607 28),Z2692,(R Z3900 u20 20)⟩,⟨Z718,(R u101 Z1889 101),(R u122 (R u121 Z2974 121) 122),Z3988⟩,⟨(R u21 Z1050 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3424,Z4073⟩,⟨(R u28 Z1302 28),Z2430,Z3737,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4162,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1346 28),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3759⟩,⟨(R u1 Z411 1),Z1647,(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z749,(R u101 Z1895 101),(R u122 (R u121 Z2982 121) 122),Z4000⟩,⟨(R u85 Z1065 85),Z2170,Z3454,Z4078⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1456 21),Z2554,Z3789⟩,⟨Z502,Z1726,Z2804,(R Z3929 u76 76)⟩,⟨Z796,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64),(R Z4026 u20 20)⟩,⟨(R u85 Z1111 85),Z2263,Z3569,Z4100⟩⟩,⟨⟨Z150,Z1532,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨Z556,Z1796,Z2850,Z3949⟩,⟨Z903,Z2020,Z3299,Z4046⟩,⟨(R u85 Z1170 85),Z2385,Z3652,Z4121⟩⟩,⟨⟨Z287,Z1573,Z2678,Z3879⟩,⟨Z650,(R Z1844 u44 44),Z2909,Z3973⟩,⟨Z969,Z2053,Z3328,(R Z4062 u91 91)⟩,⟨Z1226,Z2413,Z3710,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1367 u59 59),Z2472,Z3763⟩,⟨Z463,(R Z1655 u92 92),Z2764,Z3915⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4010⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3491,Z4084⟩⟩,⟨⟨Z88,Z1504,(R Z2566 u58 58),Z3816⟩,⟨Z515,Z1735,Z2813,(R Z3933 u76 76)⟩,⟨Z813,(R u37 Z1962 37),Z3245,(R Z4034 u91 91)⟩,⟨(R u21 Z1130 21),(R Z2273 u76 76),Z3579,Z4105⟩⟩,⟨⟨Z177,Z1540,Z2647,Z3861⟩,⟨(R u28 Z577 28),Z1808,Z2859,Z3953⟩,⟨Z922,Z2027,Z3308,(R Z4050 u91 91)⟩,⟨Z1192,Z2389,Z3658,Z4128⟩⟩,⟨⟨(R Z298 u69 69),Z1587,Z2682,Z3883⟩,⟨Z674,Z1866,(R u57 Z2924 57),Z3979⟩,⟨Z1016,Z2059,Z3337,Z4066⟩,⟨(R u57 Z1239 57),Z2420,Z3716,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1400 28),Z2486,Z3775⟩,⟨Z472,(R u37 (R u1 Z1672 1) 37),Z2768,(R Z3921 u76 76)⟩,⟨Z787,(R u37 Z1911 37),(R u57 Z3118 57),Z4016⟩,⟨(R u21 Z1083 21),(R Z2218 u105 105),Z3517,Z4089⟩⟩,⟨⟨(R u1 Z103 1),Z1515,Z2601,Z3826⟩,⟨Z520,Z1771,Z2824,(R Z3937 u76 76)⟩,⟨(R Z825 u76 76),(R u101 Z1987 101),(R Z3261 u125 125),Z4038⟩,⟨(R u21 Z1142 21),(R Z2299 u46 46),Z3613,Z4110⟩⟩,⟨⟨Z186,Z1553,Z2652,Z3866⟩,⟨Z618,Z1817,(R Z2881 u64 64),Z3959⟩,⟨Z926,Z2031,Z3314,(R Z4054 u91 91)⟩,⟨Z1216,Z2394,Z3666,Z4132⟩⟩,⟨⟨Z334,Z1599,Z2688,(R Z3895 u76 76)⟩,⟨(R Z694 u46 46),(R u37 Z1879 37),(R u57 Z2928 57),Z3984⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),Z3380,Z4070⟩,⟨Z1288,Z2426,Z3722,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u28 Z1407 28),Z2541,Z3782⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z2778,(R Z3925 u76 76)⟩,⟨Z792,(R u101 Z1937 101),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4021 u20 20)⟩,⟨(R u85 Z1106 85),Z2254,Z3539,Z4096⟩⟩,⟨⟨(R u65 Z129 65),Z1520,(R Z2619 u59 59),Z3830⟩,⟨Z531,Z1782,Z2839,Z3944⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),Z3295,Z4042⟩,⟨(R u85 Z1157 85),Z2370,Z3644,Z4115⟩⟩,⟨⟨Z262,Z1566,Z2659,Z3875⟩,⟨(R Z639 u5 5),(R Z1839 u44 44),Z2896,(R Z3965 u91 91)⟩,⟨Z954,Z2045,Z3321,(R Z4058 u91 91)⟩,⟨Z1221,Z2401,Z3689,Z4137⟩⟩,⟨⟨Z403,Z1608,Z2693,Z3901⟩,⟨Z720,(R u101 Z1890 101),(R u122 (R u121 Z2975 121) 122),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3433,Z4074⟩,⟨Z1305,Z2435,Z3739,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4163,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1347 28),(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨(R u1 Z414 1),Z1648,(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨Z775,(R u101 Z1896 101),Z3052,Z4002⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3458,Z4079⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1475 85),(R Z2562 u58 58),Z3791⟩,⟨Z504,Z1727,Z2806,(R Z3930 u76 76)⟩,⟨Z797,(R u37 Z1959 37),(R (R Z3233 u59 59) u64 64),(R Z4030 u20 20)⟩,⟨(R u85 Z1112 85),Z2266,Z3570,Z4102⟩⟩,⟨⟨Z152,Z1537,(R Z2643 u113 113),Z3858⟩,⟨Z566,Z1797,Z2855,Z3950⟩,⟨(R Z904 u20 20),Z2022,Z3300,Z4047⟩,⟨(R u85 Z1171 85),Z2386,Z3653,Z4123⟩⟩,⟨⟨Z288,Z1574,Z2679,Z3880⟩,⟨Z656,Z1853,Z2910,Z3974⟩,⟨Z972,Z2054,Z3331,(R Z4063 u91 91)⟩,⟨Z1227,Z2414,Z3712,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1395 28),Z2479,Z3764⟩,⟨Z466,(R Z1657 u92 92),Z2765,(R Z3918 u76 76)⟩,⟨Z781,Z1905,(R u57 Z3111 57),Z4011⟩,⟨(R u21 Z1080 21),Z2201,Z3495,Z4086⟩⟩,⟨⟨(R u1 Z90 1),Z1507,(R Z2567 u58 58),Z3820⟩,⟨Z516,Z1763,Z2814,(R Z3934 u76 76)⟩,⟨Z817,(R u37 Z1969 37),(R (R Z3258 u123 123) u125 125),Z4035⟩,⟨(R u21 Z1131 21),(R Z2275 u76 76),Z3598,Z4106⟩⟩,⟨⟨Z179,Z1542,Z2648,Z3862⟩,⟨(R u28 Z579 28),Z1809,Z2862,Z3954⟩,⟨Z923,Z2028,Z3309,(R Z4051 u91 91)⟩,⟨(R Z1203 u20 20),Z2390,Z3661,Z4129⟩⟩,⟨⟨Z305,Z1588,Z2683,Z3884⟩,⟨Z677,Z1867,(R u57 Z2925 57),Z3980⟩,⟨Z1021,(R u57 Z2067 57),Z3339,Z4067⟩,⟨(R u57 Z1248 57),Z2421,Z3718,Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1401 28),Z2487,Z3776⟩,⟨Z474,(R u37 (R u1 Z1677 1) 37),Z2770,(R (R Z3922 u20 20) u76 76)⟩,⟨Z788,(R Z1931 u46 46),Z3158,(R Z4017 u20 20)⟩,⟨(R u21 Z1085 21),(R (R Z2219 u105 105) u123 123),Z3521,Z4090⟩⟩,⟨⟨(R u1 Z104 1),Z1516,(R Z2615 u59 59),Z3827⟩,⟨Z521,Z1773,Z2829,(R Z3938 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),(R (R Z3263 u123 123) u125 125),Z4039⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),Z3620,Z4111⟩⟩,⟨⟨(R Z189 u76 76),Z1557,Z2653,Z3868⟩,⟨Z619,Z1818,(R Z2884 u64 64),Z3960⟩,⟨Z934,Z2034,Z3317,(R Z4055 u91 91)⟩,⟨Z1217,Z2395,Z3668,Z4133⟩⟩,⟨⟨Z335,(R Z1605 u91 91),Z2690,Z3897⟩,⟨(R Z696 u46 46),(R u37 Z1882 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3985 u91 91)⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),Z3412,Z4071⟩,⟨Z1294,Z2427,Z3724,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u28 Z1410 28),Z2547,Z3784⟩,⟨Z479,Z1712,Z2791,(R Z3926 u76 76)⟩,⟨Z793,(R u101 Z1938 101),(R (R Z3183 u46 46) u58 58),(R Z4022 u20 20)⟩,⟨(R u85 Z1107 85),Z2255,Z3551,Z4097⟩⟩,⟨⟨(R u65 Z130 65),Z1521,Z2630,Z3833⟩,⟨Z532,Z1785,Z2840,(R Z3945 u91 91)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3296,Z4043⟩,⟨(R u85 Z1166 85),Z2380,Z3645,Z4116⟩⟩,⟨⟨(R Z270 u5 5),Z1570,Z2661,Z3876⟩,⟨(R Z644 u5 5),(R Z1840 u44 44),Z2906,Z3969⟩,⟨Z956,Z2048,Z3322,(R Z4059 u91 91)⟩,⟨Z1222,Z2406,Z3690,Z4138⟩⟩,⟨⟨Z404,(R u28 Z1611 28),(R u37 (R u21 Z2710 21) 37),(R Z3902 u91 91)⟩,⟨Z724,(R u101 Z1891 101),(R u122 (R u121 Z2976 121) 122),Z3994⟩,⟨(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),Z3439,Z4075⟩,⟨(R Z1313 u58 58),Z2444,Z3752,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1352,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3761⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1653 u92 92),(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨Z777,(R u101 Z1898 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4004⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3463,Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1496 u89 89) u125 125),(R Z2563 u58 58),Z3795⟩,⟨(R Z507 u76 76),Z1729,Z2811,(R Z3931 u76 76)⟩,⟨Z806,(R u37 Z1960 37),(R (R Z3234 u59 59) u64 64),(R Z4031 u20 20)⟩,⟨Z1128,(R Z2271 u76 76),Z3574,Z4103⟩⟩,⟨⟨Z156,Z1538,(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨(R u28 Z568 28),Z1799,Z2856,Z3951⟩,⟨(R Z906 u20 20),Z2025,Z3302,Z4048⟩,⟨Z1180,Z2387,Z3654,Z4125⟩⟩,⟨⟨Z293,Z1582,Z2680,Z3881⟩,⟨(R Z668 u69 69),Z1862,Z2911,Z3976⟩,⟨(R Z983 u91 91),Z2056,Z3333,(R Z4064 u91 91)⟩,⟨Z1228,Z2415,Z3713,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 Z1397 28),Z2482,Z3769⟩,⟨Z469,(R Z1658 u92 92),Z2766,(R Z3919 u76 76)⟩,⟨Z784,(R u37 Z1906 37),(R u57 Z3112 57),Z4012⟩,⟨(R u21 Z1081 21),Z2214,Z3501,Z4087⟩⟩,⟨⟨(R u1 Z92 1),Z1510,(R Z2590 u113 113),Z3823⟩,⟨Z518,Z1765,Z2815,(R Z3935 u76 76)⟩,⟨Z819,(R u101 Z1985 101),(R (R Z3259 u123 123) u125 125),Z4036⟩,⟨(R u21 Z1133 21),Z2276,Z3609,Z4107⟩⟩,⟨⟨Z180,Z1543,Z2649,Z3863⟩,⟨(R u28 Z582 28),Z1813,Z2865,Z3957⟩,⟨Z924,Z2029,Z3310,(R Z4052 u91 91)⟩,⟨Z1213,Z2391,Z3663,Z4130⟩⟩,⟨⟨Z308,Z1589,Z2685,Z3885⟩,⟨Z683,Z1869,(R u57 Z2926 57),(R Z3982 u20 20)⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),Z3341,Z4068⟩,⟨(R u57 Z1251 57),Z2424,Z3719,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u28 Z1404 28),(R u57 Z2490 57),Z3778⟩,⟨Z475,(R u37 (R u1 Z1678 1) 37),Z2771,(R Z3923 u76 76)⟩,⟨Z789,(R u101 Z1932 101),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4018 u20 20) u91 91)⟩,⟨(R u85 Z1103 85),(R (R Z2222 u105 105) u123 123),Z3524,Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1518,(R Z2616 u59 59),Z3828⟩,⟨Z522,Z1774,Z2830,(R Z3939 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),Z3291,Z4040⟩,⟨Z1154,(R (R Z2325 u105 105) u125 125),Z3632,Z4112⟩⟩,⟨⟨Z258,Z1560,Z2655,Z3873⟩,⟨Z621,Z1819,(R Z2885 u64 64),Z3962⟩,⟨Z936,Z2042,Z3318,(R Z4056 u91 91)⟩,⟨Z1219,Z2399,Z3670,Z4134⟩⟩,⟨⟨(R Z352 u69 69),Z1606,Z2691,Z3899⟩,⟨(R Z697 u46 46),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2973 121) 122),(R Z3986 u91 91)⟩,⟨(R Z1041 u92 92),Z2117,Z3415,Z4072⟩,⟨(R u28 Z1300 28),Z2428,Z3735,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u28 Z1413 28),Z2548,Z3786⟩,⟨Z480,Z1723,Z2792,(R Z3927 u76 76)⟩,⟨Z794,(R u101 Z1939 101),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4023 u20 20)⟩,⟨(R u85 Z1108 85),Z2257,Z3560,Z4098⟩⟩,⟨⟨Z141,Z1527,Z2639,Z3835⟩,⟨Z533,Z1787,Z2841,Z3946⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,Z3297,Z4044⟩,⟨(R u85 Z1168 85),Z2382,Z3649,Z4117⟩⟩,⟨⟨Z284,Z1571,Z2664,Z3877⟩,⟨Z645,(R Z1842 u44 44),Z2907,Z3971⟩,⟨(R Z957 u20 20),Z2049,Z3325,(R Z4060 u91 91)⟩,⟨Z1223,Z2409,Z3707,Z4139⟩⟩,⟨⟨Z405,(R u28 Z1617 28),(R u37 (R u21 Z2716 21) 37),Z3903⟩,⟨Z727,(R u101 Z1892 101),(R u122 (R u121 Z2979 121) 122),Z3996⟩,⟨(R u85 Z1061 85),(R (R Z2142 u46 46) u58 58),Z3446,Z4076⟩,⟨Z1331,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3756,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
