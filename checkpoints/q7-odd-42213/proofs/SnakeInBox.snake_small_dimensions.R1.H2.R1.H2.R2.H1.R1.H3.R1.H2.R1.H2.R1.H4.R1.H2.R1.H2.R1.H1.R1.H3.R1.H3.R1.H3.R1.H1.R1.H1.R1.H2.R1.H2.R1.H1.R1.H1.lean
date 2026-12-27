import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2717947 : Store4 := (node (node (node (node (node (lf 57349) (lf 53328528777241) (lf 1026937276964839556) (lf 13503584176538181550126)) (node (lf 13490069641) (lf 385069) (lf 14027448463) (lf 141304224555201)) (node (lf 117108257235091) (lf 12953460881) (lf 119311307448473) (lf 3424565)) (node (lf 972861642219094152) (lf 7084401006900703232156) (lf 9445746397715736690848) (lf 3441009))) (node (node (lf 9463472261) (lf 123705863954577) (lf 1035941177416278150) (lf 13577312605488242360368)) (node (lf 9961593105864873598982) (lf 12684992677) (lf 62127843385361) (lf 3514795)) (node (lf 7822230220957683957892) (lf 1396149973103861782) (lf 53332555767837) (lf 3473729)) (node (lf 981886983818403986) (lf 140200686117051) (lf 1612345848116068390) (lf 3506559))) (node (node (lf 9597689991) (lf 29140078338053) (lf 8560262142083443769540) (lf 696373)) (node (lf 114910844690577) (lf 11879702695) (lf 132505178546321) (lf 3424537)) (node (lf 87421443301523) (lf 12685107355) (lf 69825498701903) (lf 3359055)) (node (lf 720662262378037388) (lf 35738356228145) (lf 16175145189) (lf 138548935098396))) (node (node (lf 40133852274697) (lf 1324087980348203014) (lf 7315628109) (lf 140754468831420)) (node (lf 1220629) (lf 62125695672337) (lf 52232641372183) (lf 3309863)) (node (lf 7896026202252887867526) (lf 106115557187765) (lf 140202699612319) (lf 3473761)) (node (lf 8191210140627843104910) (lf 46734412161093) (lf 139104127590605) (lf 139650862661696)))) (node (node (node (lf 1204357) (lf 35736342700049) (lf 47833655336967) (lf 132507191861423)) (node (lf 95117487743109) (lf 1532079) (lf 14966972559) (lf 1157564759124213952)) (node (lf 86321931657349) (lf 11363464596172608667668) (lf 1008925627905540248) (lf 3424567)) (node (lf 17044376608787) (lf 35738356211759) (lf 130307497435301) (lf 3539313))) (node (node (lf 11074117765) (lf 123705863938201) (lf 57729259970569) (lf 141303419347121)) (node (lf 96217938927759) (lf 15906349229) (lf 114912858284177) (lf 3211535)) (node (lf 47830433718291) (lf 12819292327) (lf 68725718491165) (lf 3227973)) (node (lf 51129237020685) (lf 106115691307167) (lf 1908841) (lf 86871082516496))) (node (node (lf 10134610055) (lf 11611185285) (lf 8560262142083443769480) (lf 1892567)) (node (lf 7674638256168252850316) (lf 12819226791) (lf 8855446076609906966672) (lf 3293467)) (node (lf 100615985504407) (lf 35738222026805) (lf 69825364418591) (lf 3473751)) (node (lf 1302559) (lf 11806208975238511067168) (lf 1941613) (lf 117658348077086))) (node (node (lf 110510650499207) (lf 15503581351) (lf 14027432077) (lf 210015244632126)) (node (lf 29139004465171) (lf 12953460911) (lf 1540282755446259734) (lf 3244331)) (node (lf 84626873552489231146975240) (lf 139100906021045) (lf 9371954918371161129118) (lf 3359079)) (node (lf 18144022470681) (lf 55530236715013) (lf 1135039063399170220) (lf 1736788)))) (node (node (node (lf 872488965) (lf 88521357631641) (lf 118211393167559) (lf 1080995317645164718)) (node (lf 112711552966797) (lf 4094042157) (lf 53331750412361) (lf 3195139)) (node (lf 117108257235077) (lf 12148048020) (lf 6241869851) (lf 3326265)) (node (lf 10404369013426501148690) (lf 69823350956063) (lf 129757741613220) (lf 3219847))) (node (node (lf 13221798021) (lf 106113677861009) (lf 12101532526851584983048) (lf 9445818464107209818288)) (node (lf 113810124955783) (lf 3288719399) (lf 123709085556937) (lf 3522833)) (node (lf 30238247673863) (lf 35737953558553) (lf 105181121531399715324264476) (lf 3490121)) (node (lf 85837127663781805736230924) (lf 140200551866527) (lf 62129454227529) (lf 85772107743256))) (node (node (lf 13356032135) (lf 15369281669) (lf 1695949) (lf 2072701)) (node (lf 1543675923) (lf 16040583343) (lf 1531274456545656852) (lf 3440925)) (node (lf 118209782161559) (lf 35738221977629) (lf 123710025195679) (lf 3277149)) (node (lf 88521357615255) (lf 141300197728417) (lf 68727060930605) (lf 105565196386356))) (node (node (lf 84122371432581) (lf 1035927981531652230) (lf 1062963875027648652) (lf 141304359002353)) (node (lf 29138736029701) (lf 132504104607919) (lf 123709622509781) (lf 3391789)) (node (lf 10330428900450345598984) (lf 139101174472885) (lf 1585320401457348688) (lf 3539303)) (node (lf 18144022437905) (lf 125908377215173) (lf 62129856897071) (lf 1835104)))) (node (node (node (lf 1409392645) (lf 88521357598865) (lf 127007083520135) (lf 62129856716849)) (node (lf 1171471) (lf 11879686309) (lf 62127843418185) (lf 3293443)) (node (lf 117110136348821) (lf 34638441930791) (lf 68725987057755) (lf 3350935)) (node (lf 102815008776339) (lf 69823216607263) (lf 57731273252903) (lf 3359103))) (node (node (lf 2617319431) (lf 7084274890716363292816) (lf 114912455614601) (lf 1024085)) (node (lf 44533509398537) (lf 3154436111) (lf 123709085556881) (lf 3277077)) (node (lf 47832447049751) (lf 1531963) (lf 53332690034719) (lf 3244363)) (node (lf 88521223348365) (lf 9371810785588751548590) (lf 15638257893) (lf 105563585773596))) (node (node (lf 40133315338247) (lf 1026919682631049348) (lf 1679437) (lf 17181941996)) (node (lf 10134659219) (lf 35737416622097) (lf 118761551593620) (lf 3522847)) (node (lf 118208171532423) (lf 68723839311901) (lf 140202833862863) (lf 3318163)) (node (lf 122606218043535) (lf 9445602264933595480224) (lf 132507057823949) (lf 105565330604086))) (node (node (lf 110511187370117) (lf 1044931881714614408) (lf 100949364644900102929432590) (lf 141304358904001)) (node (lf 83418980732527781374738436) (lf 16174686381) (lf 123709622509721) (lf 3244337)) (node (lf 88520954912905) (lf 103915996946589) (lf 1153045214564909264) (lf 3211631)) (node (lf 53328528793617) (lf 117111747289221) (lf 69826438291503) (lf 2064508))))) (node (node (node (node (lf 155653) (lf 35736342732817) (lf 1630279) (lf 132507192058031)) (node (lf 13490135177) (lf 163831125229612) (lf 14966972615) (lf 141303419248833)) (node (lf 99516339626131) (lf 16174817457) (lf 123709622395033) (lf 3506485)) (node (lf 972865490711134344) (lf 1564735) (lf 1153045214162190496) (lf 3457393))) (node (node (lf 10000343173) (lf 123708011454623) (lf 1035945575462789254) (lf 13577312604388730732592)) (node (lf 87420906365063) (lf 11611185293) (lf 62128917192721) (lf 3547567)) (node (lf 1237015) (lf 1396146674501730326) (lf 68725987057741) (lf 3506497)) (node (lf 981886983952621714) (lf 106115691372719) (lf 13208364209916567142438) (lf 3539327))) (node (node (lf 10134560903) (lf 1315106069726666756) (lf 7969930299079227113608) (lf 2089191)) (node (lf 6493974569610265067656) (lf 12819243183) (lf 132506252353681) (lf 3473689)) (node (lf 100615582834835) (lf 12819325083) (lf 69825498701855) (lf 3391829)) (node (lf 846764701413228692) (lf 11806208975238779568176) (lf 15638241481) (lf 98966650126366))) (node (node (lf 9740205138888510980100) (lf 1324114368627269638) (lf 6241755149) (lf 2089087)) (node (lf 15944596496403) (lf 62126769446929) (lf 188022797295686) (lf 3326247)) (node (lf 7896026205551489900678) (lf 106115557187741) (lf 122609976598687) (lf 3490145)) (node (lf 8191210140627843072142) (lf 42336097181701) (lf 139104127590573) (lf 1638472)))) (node (node (node (lf 1204359) (lf 53328528744465) (lf 56629748359175) (lf 131407143362735)) (node (lf 95118293082253) (lf 12483674284) (lf 16040714383) (lf 1157564758318907584)) (node (lf 99516339658901) (lf 103915996881045) (lf 1008925627771322520) (lf 3506487)) (node (lf 32437673631771) (lf 35738356211743) (lf 129757943210180) (lf 3252619))) (node (node (lf 13221601413) (lf 106113677893777) (lf 57729796874249) (lf 141303419314353)) (node (lf 113810124972175) (lf 15906218125) (lf 132506252353743) (lf 3293455)) (node (lf 17044108140551) (lf 104465886920854) (lf 105180088500219139439820828) (lf 3375433)) (node (lf 51131384569877) (lf 140200686117039) (lf 62129454243941) (lf 123154966773776))) (node (node (lf 13355835527) (lf 15369347237) (lf 8560262142083443753096) (lf 1892535)) (node (lf 7674638256168252850312) (lf 11745419407) (lf 8855446076609906933904) (lf 3326235)) (node (lf 118208171548823) (lf 35738222026781) (lf 105784551419033653416149022) (lf 3490135)) (node (lf 86441664234464075638292494) (lf 11806208974138999439392) (lf 62129722662989) (lf 123155906297886))) (node (node (lf 10268778631) (lf 12282290311) (lf 15906480325) (lf 210015244501054)) (node (lf 15944596496389) (lf 11879702673) (lf 1540282755446259734) (lf 3260715)) (node (lf 10330320810210796666888) (lf 139100906021021) (lf 9371950412022486253726) (lf 3424615)) (node (lf 18144022470673) (lf 11953940565911115702276) (lf 1957999) (lf 138552693194836)))) (node (node (node (lf 1409359877) (lf 88521357631633) (lf 127007486189767) (lf 1144046262788145326)) (node (lf 918828891648401540) (lf 7315267629) (lf 62127843434569) (lf 3227907)) (node (lf 117110136316053) (lf 103366241058964) (lf 14967070875) (lf 3244349)) (node (lf 87421711769747) (lf 69823216705591) (lf 1062977070777794724) (lf 3375485))) (node (node (lf 7231862348606289805445) (lf 123705863905425) (lf 12101532530700077023240) (lf 9445818464106941382832)) (node (lf 113811198828687) (lf 4228259887) (lf 132505178579145) (lf 3391763)) (node (lf 47830433718279) (lf 35737953542169) (lf 1826911) (lf 3539273)) (node (lf 88521223397525) (lf 105015642808479) (lf 1621357445551800420) (lf 86871619387416))) (node (node (lf 7305658333200028598407) (lf 99517413499013) (lf 1794253) (lf 8389369917)) (node (lf 1812111379) (lf 16040452239) (lf 119311307415701) (lf 3490077)) (node (lf 100615985488019) (lf 68723839311925) (lf 123710025162959) (lf 3293533)) (node (lf 105014166282395) (lf 869299194305052832) (lf 13429734148748914294828) (lf 123157382692916))) (node (node (lf 9731907717) (lf 11208532105) (lf 1695823) (lf 141304359002337)) (node (lf 46730922074117) (lf 132503030849681) (lf 119311441764553) (lf 3457327)) (node (lf 10330428900450345582600) (lf 106115557073053) (lf 1585320401457348640) (lf 3228009)) (node (lf 35736342749209) (lf 117111478853765) (lf 69826572574799) (lf 1867876)))) (node (node (node (lf 2483134469) (lf 106113677910169) (lf 118211393151111) (lf 13577312605488510992464)) (node (lf 17043571204103) (lf 12685025453) (lf 62128917192781) (lf 3326211)) (node (lf 117110136283269) (lf 34638441930775) (lf 53332555816989) (lf 3375425)) (node (lf 120407194820755) (lf 96114251527134608856825886) (lf 61029808136231) (lf 3383707))) (node (node (lf 2617368583) (lf 8265006124671624773784) (lf 128107668906183) (lf 1024053)) (node (lf 82209907356971112272592904) (lf 7449468967) (lf 132505178579089) (lf 3277079)) (node (lf 47832446984199) (lf 4228358203) (lf 53332690001999) (lf 3260747)) (node (lf 103914654638229) (lf 9371810785588751483038) (lf 16175145191) (lf 116558702215196))) (node (node (lf 40133852209159) (lf 1368103) (lf 6241787981) (lf 140754468831420)) (node (lf 10403094675) (lf 62126769446959) (lf 14295793812) (lf 3227941)) (node (lf 118209782210711) (lf 33538661785629) (lf 123710025097375) (lf 3375457)) (node (lf 7010483411371519295630) (lf 1153027620231053472) (lf 132507057823917) (lf 117659958689846))) (node (node (lf 13490004101) (lf 127554490237064) (lf 14027448519) (lf 141304358772929)) (node (lf 83418980840616371454885892) (lf 106114751766673) (lf 119311441666201) (lf 3326257)) (node (lf 720660063086346376) (lf 139100905971885) (lf 1013431976446263456) (lf 3285391)) (node (lf 53330676293663) (lf 125908377182341) (lf 69826438094895) (lf 2080894))))) (node (node (node (node (lf 141838207991812) (lf 53328528777233) (lf 47834058006599) (lf 140203907735759)) (node (lf 7379382255801213173892) (lf 1433773) (lf 13893165199) (lf 1157564759124345056)) (node (lf 117108525670547) (lf 16174686353) (lf 1008925627905638600) (lf 3522869)) (node (lf 972865490711117960) (lf 35738356244535) (lf 1876069) (lf 3482023))) (node (node (lf 11074084997) (lf 88521223381137) (lf 1035945575865442438) (lf 141303419363565)) (node (lf 96216999387271) (lf 15906218149) (lf 123709085573321) (lf 3383707)) (node (lf 17044108140563) (lf 11437260579666835849238) (lf 53332555702301) (lf 3522881)) (node (lf 1286173) (lf 106115691372703) (lf 1612349146650951718) (lf 83572547584016))) (node (node (lf 11208302727) (lf 1315106070263537668) (lf 8560226109437932765320) (lf 2089175)) (node (lf 7674566190327676371080) (lf 11879702671) (lf 8855446076609906966728) (lf 3490073)) (node (lf 118207768879251) (lf 104466222637210) (lf 69825364451415) (lf 3359063)) (node (lf 846764701413228684) (lf 11806208975238779568160) (lf 16175145161) (lf 100066161770526))) (node (node (lf 84122371432583) (lf 12282355879) (lf 14027432133) (lf 69826438225983)) (node (lf 29138736029715) (lf 11215908654132681342992) (lf 188022797295638) (lf 3162411)) (node (lf 7896026205551422750854) (lf 139101174472891) (lf 140202699514015) (lf 3514795)) (node (lf 8191210140077751713934) (lf 55531042054213) (lf 139104127393965) (lf 123159530176596)))) (node (node (node (lf 9798992004) (lf 53330676293657) (lf 56630687948871) (lf 140203773255855)) (node (lf 112710479126669) (lf 1417261) (lf 8781650092566125265038) (lf 3162371)) (node (lf 117108525703317) (lf 12617949348) (lf 1794139) (lf 3522871)) (node (lf 50029859676187) (lf 69823350956087) (lf 129757943210148) (lf 3449251))) (node (node (lf 11074183301) (lf 123705863938193) (lf 12101532530700077023300) (lf 9445818464107210014896)) (node (lf 113811198713999) (lf 8707709976289488437388) (lf 123709085573265) (lf 3326223)) (node (lf 30238650343447) (lf 35737953558581) (lf 105181121531399715726983196) (lf 3424585)) (node (lf 85835946946058649289785356) (lf 140200686117023) (lf 57731273498697) (lf 125353990062096))) (node (node (lf 11208417415) (lf 12148056197) (lf 745549) (lf 1761463)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 8855446076609772716176) (lf 3375389)) (node (lf 100615582834823) (lf 68723839311931) (lf 123710025195735) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 106115691421857) (lf 62129722662957) (lf 1294366))) (node (node (lf 110511187370119) (lf 15503646887) (lf 13758931085) (lf 1720444884026638398)) (node (lf 29139004497941) (lf 16174686383) (lf 14967038103) (lf 3309867)) (node (lf 10330428900450345598996) (lf 106115557138605) (lf 1843297) (lf 3457383)) (node (lf 35736342749213) (lf 117111747322053) (lf 69826572574823) (lf 123159664394326)))) (node (node (node (lf 2483101701) (lf 106113677910173) (lf 113812943986823) (lf 1144045712428351662)) (node (lf 918828892453732493) (lf 7315365933) (lf 62128917192783) (lf 3252619)) (node (lf 99516339626117) (lf 103366241058964) (lf 14899962010) (lf 3277117)) (node (lf 102815008792731) (lf 69823216672815) (lf 1892455) (lf 3391869))) (node (node (lf 1105927) (lf 123708011454617) (lf 12101532530700077006856) (lf 9445818463007429755056)) (node (lf 927837191354318991) (lf 7449485359) (lf 114912724066449) (lf 3490067)) (node (lf 47832447000599) (lf 1405158271937331252) (lf 53332690034775) (lf 3162443)) (node (lf 103914654638235) (lf 140200551833759) (lf 1621353597059760200) (lf 1245208))) (node (node (lf 1122313) (lf 125906229502117) (lf 1794255) (lf 1711436585126035516)) (node (lf 1812127763) (lf 8781505959783715618958) (lf 14497259716) (lf 3522845)) (node (lf 118208171532435) (lf 35738221912093) (lf 140202833862871) (lf 3342685)) (node (lf 122608365609119) (lf 1153027620231151792) (lf 13429788191944442740780) (lf 1474612))) (node (node (lf 110510650499205) (lf 96768164659336) (lf 7449747535) (lf 141304359002305)) (node (lf 46732801155093) (lf 12953460909) (lf 119311441764505) (lf 3178801)) (node (lf 88520954929301) (lf 139101174472877) (lf 1585320401457250336) (lf 3342697)) (node (lf 53328528793625) (lf 125907571875973) (lf 69826572574767) (lf 1884262)))) (node (node (node (lf 4630683653) (lf 123705863954585) (lf 1035945575865450695) (lf 13577312605488510992432)) (node (lf 25840603766799) (lf 11879686285) (lf 62128917192777) (lf 3350935)) (node (lf 6641530511650192507012) (lf 34638307581975) (lf 53332555767885) (lf 3408193)) (node (lf 120409073901723) (lf 106115691405495) (lf 1612349146718330950) (lf 3441023))) (node (node (lf 2617434119) (lf 8265006124671624773776) (lf 119310502109321) (lf 827477)) (node (lf 82209907429036952849072140) (lf 4228243471) (lf 132506252353737) (lf 3375385)) (node (lf 84023517438318590189256710) (lf 4228341787) (lf 69825498701911) (lf 3293515)) (node (lf 103914386137229) (lf 9371806279240076607646) (lf 15638257865) (lf 123155772080156))) (node (node (lf 13745036271621) (lf 56628540203047) (lf 6241755205) (lf 17181941948)) (node (lf 10403111059) (lf 35737416605713) (lf 118761551593620) (lf 3309861)) (node (lf 7895918115861830975622) (lf 68723570745373) (lf 140202833862815) (lf 3408225)) (node (lf 8191075032088930599054) (lf 1153027620096835744) (lf 139104396091597) (lf 1490998))) (node (node (lf 10268844169) (lf 127555161342088) (lf 14966989007) (lf 141304224686305)) (node (lf 86321931657363) (lf 132504104607917) (lf 123709622493385) (lf 3375413)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 1153045214564909216) (lf 3342703)) (node (lf 18143888220177) (lf 954875284611965060) (lf 13503521126143398363182) (lf 18143888220177))))) (node (node (node (node (lf 1106053) (lf 53330676293661) (lf 56630687899719) (lf 140203907735727)) (node (lf 86321394720901) (lf 1532077) (lf 16040845519) (lf 1157564759124345024)) (node (lf 117110136283283) (lf 1482805) (lf 1008925627905638552) (lf 3359031)) (node (lf 1269787) (lf 69823350956091) (lf 130307766132933) (lf 3506545))) (node (node (lf 13221568645) (lf 106113677893785) (lf 1646665) (lf 141303419363561)) (node (lf 113809185431687) (lf 12684992653) (lf 132505178595529) (lf 3178761)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 68725987057693) (lf 3547567)) (node (lf 51129505521685) (lf 140200686117047) (lf 1071984270166769830) (lf 85771570872336))) (node (node (lf 13355786375) (lf 12148121765) (lf 8560262138234951729288) (lf 2089143)) (node (lf 7674638247921714299016) (lf 16040468655) (lf 8855378520966094717072) (lf 3522841)) (node (lf 87421443301511) (lf 1548349) (lf 69825364418639) (lf 3424599)) (node (lf 846764701413179532) (lf 11806208975238779502624) (lf 1080992019110461640) (lf 105563719991326))) (node (node (lf 9731907719) (lf 11745419399) (lf 15906513101) (lf 210015244632158)) (node (lf 46730922074131) (lf 11216124826914795126800) (lf 188022327394326) (lf 3195179)) (node (lf 1253401) (lf 103916399665309) (lf 9371954918371161194702) (lf 3539297)) (node (lf 1318945) (lf 46734143692805) (lf 1080994217999302828) (lf 125358553464916)))) (node (node (node (lf 1089541) (lf 53330676293649) (lf 56630687883271) (lf 1144046262788341934)) (node (lf 112711552868493) (lf 3288703013) (lf 1712209) (lf 3187075)) (node (lf 99516071190661) (lf 12617949332) (lf 6376104027) (lf 3309881)) (node (lf 10404369013426501156891) (lf 69823350956079) (lf 127558718357668) (lf 3187075))) (node (node (lf 13221666949) (lf 123708011454621) (lf 12101424440460528091144) (lf 8892402629997261095088)) (node (lf 96217938911367) (lf 1433647) (lf 132505178595473) (lf 3457297)) (node (lf 47830836387863) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3457353)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 62129454243913) (lf 1179664))) (node (node (lf 13355901063) (lf 15369412773) (lf 181425459019852) (lf 139653413519542)) (node (lf 1204243) (lf 12819226767) (lf 1744981) (lf 3391773)) (node (lf 118207768879239) (lf 35738221977645) (lf 140202833862875) (lf 3178845)) (node (lf 86441664369572614550765582) (lf 106115557105825) (lf 68727060930637) (lf 100067638165556))) (node (node (lf 13490004103) (lf 15503515783) (lf 15906480269) (lf 1153061708313116862)) (node (lf 46731190542357) (lf 106114751783057) (lf 999917878962077846) (lf 3326251)) (node (lf 10330428896601853558792) (lf 106115557138589) (lf 53332690051153) (lf 3506535)) (node (lf 53328528793629) (lf 125907840344261) (lf 62129856897103) (lf 1753174)))) (node (node (node (lf 4630585349) (lf 123705863954589) (lf 118210990497927) (lf 1974385)) (node (lf 918828892453707908) (lf 90673421238059478307602444) (lf 53331750395977) (lf 3260675)) (node (lf 117108525670533) (lf 1499191) (lf 53332555817045) (lf 3277119)) (node (lf 120407194837147) (lf 69823216672799) (lf 61029942616135) (lf 3416479))) (node (node (lf 1543577607) (lf 123708011454609) (lf 128107132035271) (lf 1024101)) (node (lf 927837191354310790) (lf 4228243495) (lf 132506252353741) (lf 3178773)) (node (lf 47832446984211) (lf 1405154423445291032) (lf 69825498701915) (lf 3195211)) (node (lf 86322065875085) (lf 140200551768223) (lf 132506789404901) (lf 86871887822876))) (node (node (lf 13745036271623) (lf 125906229436549) (lf 14631420108) (lf 141304224653501)) (node (lf 1234000593027235859) (lf 1450033) (lf 14497259668) (lf 3490079)) (node (lf 100615985488007) (lf 68723839311917) (lf 123710025162911) (lf 3211615)) (node (lf 87421577519247) (lf 1153027620231151776) (lf 139104396091621) (lf 139650057355316))) (node (node (lf 10268778629) (lf 127555161342116) (lf 5302181903) (lf 141304358904033)) (node (lf 29139004465157) (lf 11879686289) (lf 123709622509769) (lf 3211569)) (node (lf 84122774184073) (lf 139101174472861) (lf 1585320401323032608) (lf 3309933)) (node (lf 35736342749201) (lf 125908377247941) (lf 69826438291535) (lf 1966192)))) (node (node (node (lf 4630814725) (lf 106113677910161) (lf 963883583378350214) (lf 13577312605488510795824)) (node (lf 9961593105863934074886) (lf 15906250925) (lf 53331750363153) (lf 3449251)) (node (lf 7822122132367603810436) (lf 1396149973103861798) (lf 68725987057749) (lf 3440961)) (node (lf 837756402579759250) (lf 106115691405471) (lf 1612349146718330918) (lf 3473791))) (node (node (lf 4764917767) (lf 1351717) (lf 128107668906121) (lf 827445)) (node (lf 82209907429036952849055752) (lf 91277957943850287122137102) (lf 123709085524113) (lf 3408153)) (node (lf 84023517546408279781031942) (lf 12819341499) (lf 53332690001951) (lf 3342667)) (node (lf 6936696433977169445004) (lf 1581121) (lf 132506789388489) (lf 1277980))) (node (node (lf 40133852209157) (lf 56628540137479) (lf 7315497029) (lf 16980476092)) (node (lf 84672462880915) (lf 62126769446957) (lf 1761367) (lf 3211559)) (node (lf 7896026205551489900690) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3440993)) (node (lf 8191210140627843104918) (lf 1613893) (lf 139104396091565) (lf 1572928))) (node (node (lf 110511187435657) (lf 127555161325704) (lf 16040730831) (lf 141304224686273)) (node (lf 99516071190675) (lf 132503030833297) (lf 123709622493337) (lf 3391797)) (node (lf 972865490711134356) (lf 139100905906333) (lf 1153045214564843680) (lf 3375473)) (node (lf 35736342732825) (lf 1026932878649892996) (lf 13503584177088541343790) (lf 35736342732825))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff60f6838b0789 0x138a3ffc40709c5 0x197a400c40d0a76 0x1e343af4803868e) (w 0xde418a48058d82 0x19aa129c11504a6 0xeac1454807872e 0x13c24643a18742)) (q (w 0xb1c0d1855b03c6 0x13a2027c2890586 0x5c435e86a50e8a 0x13a2405c53f1013) (w 0x1e6c3a2480d8a7e 0x20463cd8706901f 0x5b4409c3210d7a 0x1e5240bc0f5102b))) (q (q (w 0x4d40b647958f2e 0x206e2f686689033 0x115c04b80a7018d 0x175c01783fe903b) (w 0x207e32c84d509ae 0x20860d980db033d 0x1394411c80f0d79 0x1a7c3ce866a904b)) (q (w 0x4e419048278e8e 0x20ae3cd87989053 0x1524416c82709c9 0x1044277482f8272) (w 0xfcc26c48318aa6 0x2036097880c9067 0xa2a41ac21d0305 0x60a41bc39f0752)))) (q (q (q (w 0x14043f448398436 0x20f63da883b8fc6 0x1ed43f885030fc5 0x1b3e3cb86ce907f) (w 0x135a420c6750cb9 0x88c3ef48438226 0x1c72422c7f10f9a 0x175c32c48478f2e)) (q (w 0x212e3c887369093 0x1d6a426c44f0d52 0x21463cc884f8f36 0x1e3438048538aea) (w 0x21563ad85748e03 0x215e35087630ae9 0x105c02948598e46 0x1fec33a87de90b7))) (q (q (w 0x1e143a4485d8ff2 0xed4195485f8eda 0x21863cb8742876b 0xfc4431c5d70b15) (w 0x213e427874490cb 0x219e352874509c5 0x1d8a434c84f09c5 0x21ae39187638eca)) (q (w 0x19aa436c859078d 0xfb426a486f90a6 0x21ce20b84ee90e3 0x1c6a43ac38d0cd5) (w 0x19cc32e48778f36 0x21ee408871a90f3 0xc7a43ec2f50515 0x137215cc2bd0572))))) (q (q (q (q (w 0x8440ee487f87da 0x220e25e85829103 0xc22442c5c90cbd 0x1e6c3bf4887865a) (w 0x1f5408987e89113 0x22362eb86609117 0x1b4a447c87b0791 0x93c18646d38d42)) (q (w 0x1bb43ac873c9123 0xc3a449c283089e 0x11dc2714895820e 0x225e18183d488ef) (w 0x197244cc4170019 0xeb41ed489b86e2 0x1a74377489d8436 0x9ac19546ef8506))) (q (q (w 0x14a450c3a5113f 0xdf432e48a384d6 0x229e14c828a914b 0x198237fc7970dfd) (w 0x13ec3f748a98bba 0x64c00648ab8fc6 0x22be1be830e915b 0x99419548b18232)) (q (w 0x21de43b87989167 0x1f4245ac24f0625 0x21ca45bc7d3046a 0x8a40be48b98a9a) (w 0x22ee2ab84ee82fb 0xa0a3b4c79b0ed1 0x22243cc46ed8dda 0xbd4123827e8f33)))) (q (q (q (w 0x22f643b881a9113 0x1d16352874509c9 0x23062ba88bf8eb6 0xddc1ee48c38a7a) (w 0x21ec1e248c5844e 0x23261c6831e918f 0xc7a465c71b0789 0x612466c38d118e)) (q (w 0x144c2b348cf8212 0x78c0ed848311a3 0x23561f8858e91a7 0x1c2c350874b09c5) (w 0x23663c6874691af 0x237627188db8f3a 0x237e0fd83910791 0x1d7c470c78d0e59))) (q (q (w 0x15d4472c43311c7 0x1c263c6870891cf 0x19ac18f88e98f3a 0x1ba43c5869291d7) (w 0xa9413f48ed800a 0xa2a477c5e9053e 0x138a478c36906f6 0x138a34fc69f0e8e)) (q (w 0x65c28a47478a7a 0x23d62f0858c91e7 0xa2a47bc32d063d 0x19aa1b5c36b06fe) (w 0x150c43748f990a2 0xd0c1dc486f8722 0x1a6a47dc1e303ba 0x1d943a5469b8d3a)))))) (q (q (q (q (q (w 0xc3a47ec70b0d3b 0xe3447b48ff8206 0x240643583c491ef 0x21a42b949038ae6) (w 0x241624e857690d3 0xc8a483c84f0ae5 0x1a863a586a10e16 0x1cc23a5c12f1015)) (q (w 0x1a8c36347318eca 0x202e25185748d8f 0x12484c48f0aed 0x77a349c6950d26) (w 0x1a8c3864695832a 0x242e134828a8e1b 0x712464c3311191 0x1a8c382490d832a))) (q (q (w 0x23b647682828e0b 0x15da487c2550619 0x1ba4141491191c6 0x1ce639c844e8dd3) (w 0xa2a489c3610515 0x1e0a48ac37906ce 0x245e3b087838f0a 0x23ca48cc5770c46)) (q (w 0x1a8c3c4491b8ac2 0xc3a351c7250c46 0xa84187491d805a 0xccc19887ce8543) (w 0x1f6419787d0923f 0xe5c40b47d1923e 0x223c46447d9825a 0x1e143974817871a)))) (q (q (q (w 0x5cc447c6c30e5f 0x247e04381c69193 0x15da490c71f0791 0x24960b98923900a) (w 0x1ee2493c5e30b19 0x1afa3dcc20d0402 0x1a34002492990c2 0x208c273468d8d1e)) (q (w 0x15ca347c1351032 0x87c1e9492b8a42 0x1d2e0fa874a925b 0x1c7c360c78d0d81) (w 0xf24498c16d125f 0x24d61c583249267 0x241e29e89070e8d 0x1f123a1c8470e85))) (q (q (w 0x17c0b947c5825e 0x24de07084d6908f 0x163a30cc6190ae9 0x18dc3f3493987f6) (w 0x1a9438383228fcf 0x1c1e0c981c28d4b 0x71c0e180871159 0x213c2ba44d389a6)) (q (w 0x223c0b848ad89d2 0x24f61fd84dc9277 0x41449fc19301bd 0x250e43585769283) (w 0x3124a2c49d1159 0x11a4262494780e2 0x20ba4a4c0cb0186 0x65c0e1482f872e))))) (q (q (q (q (w 0x113c42587569297 0x212e04389468eaf 0x244a4a6c2e3078d 0x155c2bd491386da) (w 0x25462e4858c929f 0x19aa498c9310795 0x244a4a9c5490722 0x25561ed83d705de)) (q (w 0xf5c1ee82fb0741 0x2566250843292af 0x199a4adc0a90195 0x1e343ce495d8bda) (w 0xa1414383ba92bf 0x24003815c8777 0x258e04581c692c3 0xa2a48ec91d0619))) (q (q (w 0x139a1b1c36306e6 0x5aa1b9c5a310be 0x224a447c433111e 0x1e024b2c5f70bf2) (w 0x1140c147818f1a 0x201e2a4880692cf 0x1daa4b4c4b10b05 0xbf441b495f92be)) (q (w 0x1db217ec3d707ba 0x154c2c0476d8f0a 0x1e4467496b8956 0x26c04e88ec919f) (w 0x7340e7818b0312 0x42c18a409b83d6 0x62e3c0872c813b 0x20dc0f5c2c107b5)))) (q (q (q (w 0x20da396c36d1226 0x1e061eb83dd05f6 0x20dc17780a905a9 0x1e041b689130e5a) (w 0x23b61ce828a8e5b 0x13924b6c1950689 0x9418a48db91b6 0x6540e1496f8046)) (q (w 0x229e16188a692e3 0x160a403c8db100d 0x11bc04b497388ce 0x1a6e34d800492eb) (w 0x168a4bbc54d09dd 0x2a40f14979880e 0x25f605180ca92f7 0x19b24bfc2570621))) (q (q (w 0x17b41e3898190ee 0x18840c584329307 0xc420c5c4a10bda 0x1c0b242a18542) (w 0xe444c141658012 0x1c9c39249838a92 0x26163d183c70e4b 0x78a4c3c391078d)) (q (w 0x26261d9832b0596 0x254a4c5c4070b41 0xdca4c6c54911b6 0x57a1b9c5ed080e) (w 0xf6a0afc1630016 0x1daa0b1c223106e 0xd94145476b8f1a 0xe94195478d86ea))))))) (q (q (q (q (q (q (w 0x1e742a4869e931f 0xe444c289528d3f 0x1b6639386d8930b 0xc3a4c8c4ff1085) (w 0x13dc418499386e2 0x22860ab88a09063 0x262a425c2251095 0xcbc3ec498b8b5a)) (q (w 0x1e0610f87808fb3 0x205a23bc54708ed 0x16bc1b948178662 0x1cb610f872c86e7) (w 0x62a027c2c5009d 0x1a64002418b8b5e 0x1a463488004858b 0x35a002c6970009))) (q (q (w 0x1ad406b46978d66 0x1a66372828281af 0xa0a359c6e70505 0x1bc414b42838dd6) (w 0xafe37982be852f 0x113a35ac735089d 0x1cec22746e58e6e 0x1bae39e844e8dcf)) (q (w 0x11e2227c73f089d 0x1a5a23cc79b0e82 0x1e5c14b46978f2e 0x1abe3c286ae852f) (w 0x1b1215fc785057d 0x1d9436b46c58eca 0x35e3b280d68daf 0x1ac236ac7270da9)))) (q (q (q (w 0x1e3c34c46b18e4e 0x1ad63c786b48d33 0x1aca348c7910d21 0x1e4437246b38f22) (w 0x1b6e3c586da8dcb 0x1dca378c78b0e51 0x1dec00246f38f16 0xa0e3bd8282800b)) (q (w 0x1aaa373c77b0dcd 0x1d6436446ab8eb2 0x1c9e3ac87528d93 0x1baa162c7590589) (w 0x1c6435646eb8eb2 0x1b2e38c86ca8d5b 0x1bea371c7190dc5 0x1c6438846fb8e32))) (q (q (w 0x1c66229881e8e23 0x13a394c1fb10dd 0x84c269404f8016 0x1cd6003881c89a7) (w 0x1cde0a681430019 0xc8239dc38b1051 0x1cfe3d1873d8e1a 0x115a3a0c24f0621)) (q (w 0x19723a9c54f0ab2 0x1d962f387598552 0xc423b9c5c50891 0x1d9432c477b849a) (w 0x1e1625585788ecb 0x11ac3b2478b8ab2 0x23b23c7c65909aa 0xf741eb82ef05f6))))) (q (q (q (q (w 0x1e5e1d183da8f23 0x1e6e3c8878d05de 0x241240ec3df09b5 0xb3c061481f841a) (w 0x127421a486f8586 0x24a649484d0932b 0x265e29080ef02e6 0xa2a488c9110869)) (q (w 0x1a4a17dc2fb05de 0x14dc3354999824e 0x125424d844e9337 0x267e2e5861a933b) (w 0x23ca29cc5390ae5 0x55406f49a18abe 0x1eba06fc1030326 0x1435d49a385f6))) (q (q (w 0x175209fc13f0d77 0x15ca2eac6eb0eee 0x14dc4cd89a590a2 0x49c19045178a2e) (w 0x26a632687dc934f 0x1c524d5c5370ae5 0x78a38ac35f0506 0x1435c49ad8146)) (q (w 0x1ae628d89aa800b 0x19b24d5c46d012d 0x135a4d7c3970a86 0x157c22b49b18232) (w 0x38c16249b38ac6 0x26de3cf8666936b 0x3324dcc5ed0b39 0x25f24ddc08700ea)))) (q (q (q (w 0x172430d497d80d2 0x26fe04580c2937b 0x126c2bb49c18146 0x266609889989387) (w 0x19aa439c15910e5 0xa0c38b49c59056 0xffa141c33b0736 0x71c26d846d0056)) (q (w 0x25f4006439b8232 0x56400647179376 0xad4334415582aa 0x3840b9497d8566) (w 0xb3616688f0938f 0xc9237dc6fb089d 0x3ea4e4c2b30562 0x1a4c37c4005800a))) (q (q (w 0x272e248873881f7 0xf524e6c3710619 0x38c29743a7874e 0x1b9c349875101ce) (w 0xe1c1e240e78e72 0x3460688004939f 0x136a4e8c49f0869 0x12bc06449d38232)) (q (w 0x19c432e49d58156 0x1bac3bb85d293af 0x17f63be85fc8ba7 0xf523bbc34d139d) (w 0x238c21a477d8746 0x84c38b48e38aea 0x273e1ac87be8e2f 0x15da4ecc7250789)))))) (q (q (q (q (q (w 0x271c26d48e591ca 0x271e3b383df0d8e 0xf124edc57511c6 0x5ca4eec6c10e3e) (w 0x26041e4492f925e 0x5544d984ee9303 0x2786408832093bf 0x10d6361872f0869)) (q (w 0x10c2397c3ad0cdd 0x1ab404f43e987d2 0x41c26b4431839e 0x26964d2866a8d5b) (w 0x278e2a085370dd5 0x27962a085370e71 0x5a24f3c7a30cd9 0x244a0b4c70b0d8a))) (q (q (w 0x1e04396895505a2 0x20142ba472d843e 0x104422b478182e6 0x27ae4f0871a93d3) (w 0x27824f6c1070019 0x1b0449049ef871a 0x1a426084489243 0x112401384408983)) (q (w 0x27ce200844093e3 0xe344f7871b0791 0x27de45e83c893eb 0x27e62b988510ccd) (w 0x19624fdc08d038d 0x245418749fd8bba 0x28c06149ff8232 0x1f2609687c89403)))) (q (q (q (w 0x2742501c47f0c25 0x16c0b849d180c2 0x281e08c8312940b 0x2826096838b0641) (w 0xc7a505c46b07fd 0xc8a506c38904ba 0xb144cc8a0f84be 0x17fa508c6ed0dd2)) (q (w 0x119422b45ff8ef2 0x285616e83ca9427 0x68a49ac12d1269 0x140426c41a381ba) (w 0x24ae103892a942f 0x156c2c0c4a50b01 0x122402480b69433 0x287624184249437))) (q (q (w 0x287e03c810f0309 0x1962510c82b1035 0x15242724a238cfa 0x1d243b6859c944b) (w 0x62e203818a944f 0x15ca514c49d1181 0x1dac2cf48bf917e 0x612515c66d0f3a)) (q (w 0x203c3ff4a2d80e2 0x28c62518622945f 0x246617184a31231 0x127429f84071159) (w 0x28d60a381829467 0x19b251bc0650432 0x245c2bb4a398bda 0x10c0c249178c42))))) (q (q (q (q (w 0x121405b4a3b82fe 0x28fe2f1865e947b 0x29062ed82550b19 0x15d2521c1ef117d) (w 0x13a2522c1fb0a7e 0xddc4204a47880e 0x292e1bb865c9493 0x17cc202847708f1)) (q (w 0x289c2744477901e 0x289e42f85a088f3 0x25743ccc7990c35 0x293e1c98668949b) (w 0x13f4528c3f109a9 0x62e030818a94a7 0x139a52ac4f109ad 0x101c2734a57901e))) (q (q (w 0x296e163866e94b3 0x10ca52ec5490e89 0x18d252fca570e56 0x257c3344a61897a) (w 0x1e6e11b879a94c7 0x299628c8535117d 0x229a533c13509cd 0x229e1ee83d70686)) (q (w 0x29a626a802f09ad 0x5b24cbc201132d 0x3bc10085211252 0x29ae10085769253) (w 0x5b2536c0ed02d9 0xf22537c331041a 0x29ce1c58a718662 0x29d6077852109a1)))) (q (q (q (w 0x29de29e838d104d 0x1d32495c53d1255 0x181c337473d8e7a 0x19bc16981e28c0f) (w 0x29ee0fc880a94f3 0x290e09c853f1485 0x15fa419c1171065 0x29fe33e8a7d8986)) (q (w 0x15ea540c2f30185 0x19ba541c553094a 0x2a1e3028a858ab2 0xc52544c0830301) (w 0xfc426c48a7914e 0x2a2e2ae866e89b3 0x181630285650cdd 0x13dc2ee89f113e5))) (q (q (w 0x196a4f8ca61097a 0x27ce2f1865b86ea 0x1632530c22b0195 0x208c0b64a8d8bae) (w 0x8341c589a49047 0x2a46077868e951f 0xc82275c82309d5 0x2a4e0968823865e)) (q (w 0x86454ac07d02f5 0x27ae4f583c4952f 0x20a254cc1fb0ae5 0xe5c54948d791ae) (w 0x2a6e1c6881a9527 0x13ba54ec46b0bcd 0x1c2a20dc1590836 0x28241c581cd0dae)))))))) (q (q (q (q (q (q (q (w 0x196236bc331025a 0xffa504c3ff08d6 0x5c254fc5d70bba 0x14f44ae4aa180c2) (w 0xfc427984d49547 0x2a9e2798870954b 0x135a405c20b1015 0x2aae27a8aa9821a)) (q (w 0xf4a556c4f51085 0x140426b4aaf906e 0x2aa627f8aa89563 0x1972559c6811495) (w 0x7cc36b4ab5836a 0x25ce4b986608daf 0x2ade34082350af9 0x21ca55cc1ff0789))) (q (q (w 0xfbc22148738aae 0x7cc1e24abb8962 0x226a55fc38b157b 0x22e422b4ac18d02) (w 0xb241ed48b99062 0x2aec45c4ac384ee 0x22e6036814f082e 0x163a55dc2ab0bd1)) (q (w 0x153428a4ac584ae 0x2b262a78514958f 0x2b2e23e847f0cdd 0x15aa566c46509a9) (w 0xe34190456b843a 0xb8c2508620959f 0x235e1cb88d695a3 0x1c7a569c2a90bd1)))) (q (q (q (w 0x1e0c30f4ad591c2 0x279e38689e695af 0x19b256cc38d0cd1 0x48c1904adb90a6) (w 0x12ec04680cc95bb 0x104e209844895bf 0x110a570c2070789 0x53c277806d08fa)) (q (w 0x2b9629f857295c7 0x2b9e113810b0385 0x112a574c0ff0e81 0x1b40c14aeb897a) (w 0x1962577c14d15db 0x1962578c5d70ce2 0x44c1884af38ce6 0x9c017818095eb))) (q (q (w 0x15a6229856895ef 0xd1257cc22902f5 0xec44b64afb8332 0x3fc087800c95fb) (w 0x2c06163861295ff 0x18b243ec2e910f9 0x19841b5860305da 0x1184287844e9607)) (q (w 0xe4c1ca889288c3 0x168415d8260960b 0x7ec3d44b078b3a 0xdac32f47a9841e) (w 0x2c2e1a181a09613 0x2044586c1350641 0x2c4619f828a961f 0x2c4e32e86590552))))) (q (q (q (q (w 0x9d20f4c1e914d9 0x9d2010c0290042 0x77258ac02d0046 0x7e42ba4b0b9616) (w 0x1fc2824b17893e 0x184258cc17b02fe 0x1392308c2d30916 0x1e8c40d4b1b8a7a)) (q (w 0x20ac4a94b1d8e1a 0x262c42f84e8963f 0x27740b6485f880e 0x2c8624e88e493bb) (w 0x6e606581b9018d 0x2c8e126802304f5 0x249a592c12f1319 0x86c1eb425584aa))) (q (q (w 0x2ca60878314964f 0xff2474c8e90cd1 0x14f43334b2b88d6 0x2cbe2938576965b) (w 0x2aba598c49f0aed 0xd844484b338436 0x2cde0fe8172966b 0x2b9259cc3f109b5)) (q (w 0x140c4414ae583ea 0x11bc15585e69107 0x147628e89c29677 0x4d44e1ca771635) (w 0x2cfe23e8582967b 0x6125a0c45b0a5d 0x11fc30a4b4380ee 0x18d25a2c62d0c6a)))) (q (q (q (w 0x25725a3c5dd096e 0x76450d495f92be 0x286e2378aba83b3 0x27ca439c4f710e5) (w 0x19dc3c549f38cea 0x24d619889348f17 0x2b9a541c4f71505 0x13f426b4abb86de)) (q (w 0x26e62d589b895cf 0x22e255fc331157d 0x115402748b989f6 0x2d26339878e809f) (w 0x1e6a561c2e91585 0x151c23b479b8d02 0x27c633e89f088ef 0x132a581c5bb1605))) (q (q (w 0x11da265c4cd08a2 0x2043d744778926 0x1336037800c8927 0x26d25a5c2471399) (w 0x2cec0e349b581d6 0x29f633b8a7c9677 0x2d36203812909cd 0xb9a412c82502d9)) (q (w 0xad42cf4b4f81f6 0x2d4e203859c96a3 0x15e2501c2c71405 0x13925aac4bd09fa) (w 0x1c0904b578252 0x295c3ad41218016 0x27b608d89ec96b3 0x28b25adc2bb0c01)))))) (q (q (q (q (q (w 0x3fc0bf4a2d821e 0x8d40c24b5d828a 0x18dc3f94b5f89fe 0xdc45b1c7f916c3) (w 0x13a25b2c1130e82 0x2d941874b67909e 0x4e45124b658226 0x2da631b87f8944b)) (q (w 0x15f25b5c113061d 0x12dc2bf4b3f967e 0x2dbe27884d496db 0x186c31082930ba9) (w 0x214e429895c8bab 0x2c4250ac2091429 0x7040e182cf054e 0x4f2440c1df1102))) (q (q (w 0xf6190831f007a 0x4f6026805109dd 0x2c46021804709dd 0x7725b8c5450ccd) (w 0x12b422b41dd8442 0x178c32c4b738972 0x116c2b94b758eca 0xe4455e4b778aea)) (q (w 0x1ed427a87ee957b 0x2dee135827c96f3 0x4240064b7d80d6 0x6040c1823d01fa) (w 0x22ae3f788ab02a2 0x2dfe1c885430cd5 0x2e0616286e104c5 0x2d04373c6e70ea1)))) (q (q (q (w 0xb1437082608ea3 0xa8c04b403b8076 0x31c01681b908da 0x13ec45581810896) (w 0x54621384df02a2 0x109422486411079 0x1ed42b680b702a2 0x2c243df40b7884e)) (q (w 0x147c29085890ff2 0x140441e80310802 0x20c2138449088a 0x1d1c3f740318f6a) (w 0x114401884030822 0x9f41368265016e 0x1ed45be808304fe 0x25c24580c68063))) (q (q (w 0x11442eb8b090c5e 0x54631d87f8816f 0x18ba05bc0b704b1 0x9442eb80b70c2a) (w 0x54431f87f30496 0x9fc13e826d04ca 0x12743d787f700fa 0x123c01887e3162e)) (q (w 0xc1c1df85730aea 0x23642a181c90cc6 0xb5c3d087630f3a 0x1ed419687dd078e) (w 0x1e8c39283c50666 0xc60fd839116fe 0x17043f1849d0fed 0x18fc3f940b78b86))))) (q (q (q (q (w 0xc42ba80b70373 0x150c5bf87a10ec6 0x16ac515403183f6 0x1a3435340b78bda) (w 0x1274310406380c6 0x3bc09a88248d4f 0x22ae34d844e8e8f 0x28ae13e802504ed)) (q (w 0x2d0611a84f90b05 0xaa615582a9038d 0x14ae35a874f0a55 0x1ad6324842109dd) (w 0x7cc3a7c12f1049 0x14ec29a873896fb 0x2e0e087897e96ff 0xe2c190887b0ff9))) (q (q (w 0xf861f088aa8ffb 0x21ee1f98111142d 0x107a455c32f1619 0x3640c24a17808e) (w 0x4445af4b0d8306 0x2e1636281e896bf 0x10b25c3c1110309 0x100c2d34b89880e)) (q (w 0x2e3609b84e49717 0x259a271c40309c5 0x4040c0404d809a 0x36c0064967828a) (w 0x4d44fa4b8f805e 0x29dc27449f5841a 0x271438d4b918a7a 0x2e4e386831e938b)))) (q (q (q (w 0x1bba5cac1491069 0x224a5cbc349069e 0x22aa5ccc34d06ae 0x236c59648c7918e) (w 0x17b429e813511b7 0xe3439f866c9737 0x29625cec53d026a 0xb143704b9f901e)) (q (w 0x1da45a94ba1960e 0x2e442cd88ea9747 0xe341988b9d0a7a 0x127442a459b826a) (w 0x1e7446c87fe9723 0x224a596c53d165a 0x25722e6c5cd0b96 0x60a46ec40711ba))) (q (q (w 0x12c2104ba580ca 0x15042fb8666974f 0x155c278857a8ccf 0x25060a989409753) (w 0xb9c02f805b01f5 0x2eae1c3866881f7 0x15ea4a7c4f7129d 0x4cc34d4bad897e)) (q (w 0x20ac4ae4baf8252 0x4d401c83229763 0x98c35986de9767 0xe3c1c386ec8dbf) (w 0x2ede1d283da976b 0x24f25dcc5ed16a5 0xac0e34bbb822e 0x2efe09d8692977b))))))) (q (q (q (q (q (q (w 0xf25e0c1110301 0x9c1fe403d8d76 0x2a2627d8a888d77 0x109214ac2950c45) (w 0x111406584850146 0x2f16340865c9787 0x188a5e3c19503b5 0x16fc31a4bc985c6)) (q (w 0x42c4574bcb8bae 0x2f360518052915f 0x35a5e7c2bd0141 0x4dc19040d7826e) (w 0x6ac0d383c497a3 0x6ae0ab832a834f 0x179a5e9c3890dd9 0x275c32f846f0552))) (q (q (w 0xe825eac37d038e 0xd9443e4bd786da 0x2f6e22f861a97b3 0xf741eb839d10f9) (w 0x1e3443e879697bb 0x181a3cbcbdd06ca 0x2f7e4788607876e 0xedc1454be1861e)) (q (w 0x2c458581e297c7 0x21c0194b0b828e 0x2f9e2dc858e97cb 0x2fa61a4834f0dd9) (w 0x29e25f0c67117c1 0x1f40c24a79876e 0x19c45ef89d697d7 0x2f9e1278be697bf)))) (q (q (q (w 0x75c1b582eb0185 0x2fb604381c1038e 0x19725f7c0a90185 0x15c0b84bf186d6) (w 0x227e0a6889e80af 0xa2a5f9c12f03d1 0x70c0458bf5832a 0xa2a5fbc36b038e)) (q (w 0x2eda5fcc3b3075e 0x2bc0294bb797b2 0x64c4404bfb84ce 0x40c08a800c9103) (w 0x323d8c7b117fb 0x1f403b87ad15d2 0x140c41a47ad80d6 0x110c2e284c897ff))) (q (q (w 0xe2418f4443888e 0xa2a300c60116b6 0x6aa4b8c36b12e2 0x2edc5ee4b5b84d6) (w 0x23c45fc88b2976f 0x88c5db4bdd86f6 0x21f413f4bb78d02 0x30061278b350b86)) (q (w 0x300e035814702f5 0x20da440c1411101 0x2c9c1ee8c0585ea 0x58e43e8162964f) (w 0x23b2603c37506ca 0x1ac13a48ed8746 0x170412c4c0984ce 0x2bba605c27504fa))))) (q (q (q (q (w 0xf9c1f04aef8a06 0x30361d988b287c3 0x303e47882c304e9 0x9bc608c5b904f5) (w 0x2ffe0418bfe9827 0x19f460ac4ab0afd 0x2fe434a828a982f 0x28ac12c82768d2b)) (q (w 0x306e22d842c9833 0x30760a4821d02fd 0x307e0ab81530019 0x3be3df80ef0f69) (w 0x48c0a4898d0f99 0x308e0f787cc9843 0x254a185c30b181d 0x62c3d7469f8d3e))) (q (q (w 0xb5c17587f50fee 0x2c8c58a864b0b82 0x308406c87b5023e 0x1a7a607c2650e82) (w 0x2f743fa87cd080e 0x23c41be8c0f0c96 0x93c4e687df1122 0x133406c832a8d3f)) (q (w 0x2c8c13b827b0586 0x99412787410b86 0x2f7632387fa9647 0x23c459187e30d3e) (w 0x1a7e3fc87f31122 0x17b43a4876d16a5 0x133c34f4c0f94b2 0x23c234fc63d0c72)))) (q (q (q (w 0x1fcc3f188911646 0x92c4934b238ff2 0x1a7e34f87d49843 0x30960a081470019) (w 0x2cc257ecafd0515 0x289c5334b31841e 0x87450f8c24944f 0x1f8c2b687b5107e)) (q (w 0x290e52187cc984f 0x30c01084b9012d 0x2a417582690196 0x2ffa010c8f106f6) (w 0x115a613c7e3184e 0x156c60b4c298ab6 0x1964233857e982f 0x30ae339855d0eca))) (q (q (w 0x32613c167184d 0x158422b4c2d80d6 0x29de53b84e48ac3 0x1eba617c20b0f5d) (w 0x1140064c318196 0x1eb417582749867 0x1eb63f9824f0f5e 0x5ec61ac0770019)) (q (w 0x19c4e04c039806 0x30de33e88489383 0xdce12d83730fe9 0x23c43d787ad0042) (w 0x1632010cc27043a 0x296a3d6c5d70b82 0x99c3a982750616 0x21e432c88f10bc2)))))) (q (q (q (q (q (w 0x27252dc673049e 0x120c0f1409d86fa 0x2bc5fd830b083a 0x78a185c8f104ce) (w 0xc2c1864bfb8586 0x43c006806b1826 0x2ba45ff821d1806 0x30443fa430b849e)) (q (w 0x203c1938a5904b6 0xb8c1e3871b1022 0x1eb43fb80210406 0x43c03b8315068e) (w 0x137c1858123184a 0x1fcc127809d0f7e 0x8656087df071a 0x1f34185c1391319))) (q (q (w 0x8656087df0042 0x43c006806b14b5 0x1f8c01087fb0e82 0x863f98ae90fba) (w 0x9fc16088f11121 0x20c2e1832784f6 0x4dc1f04a5b849e 0x218440784d109ce)) (q (w 0x14d429d875d0eb6 0x101c24f88690aee 0x1fd43d780e103ce 0x304c51b81810306) (w 0x34612803500d6 0x296c3f18ae91706 0x93c04e87bf0a42 0x1fc428285211486)))) (q (q (q (w 0x2743df8a5b0042 0x93c26f87dd099e 0xe344ee40218fe6 0x1efc077833103fe) (w 0xd1c1b8837d0fbe 0x141618683e18f6a 0x1fcc12786390ff2 0x290e3da81350c7a)) (q (w 0xedc33782d303c9 0x36406d830d11e2 0x15744528311023e 0x133c52187fb0ce6) (w 0x1fcc12786390ff2 0x303c3fa411f8c7a 0x1eb42c787f70b72 0x93c1f08315005e))) (q (q (w 0x1a3a5c1c7b5026a 0x79c1988bff880e 0x190c53c87df0fea 0x3bc18688f106e2) (w 0x1fec339855d114a 0x2400381611706 0x1fe426f87dd023e 0x18f43f9824f0c72)) (q (w 0x1ff2004c7e30f6a 0xd1c1b887df0662 0x19cc45287bf061a 0x243e68a430ff6) (w 0x1fcc12786390ff2 0x1f743da81350c7a 0x14cc166866e8013 0x24c416b82770706))))) (q (q (q (q (w 0x7fc4ee86730e8e 0x1efc07787fb0662 0xdc41be83e10fbe 0x242e18891068e) (w 0x1fcc12786390ff2 0x1f743da81350c7a 0x47e11583d28013 0x1ed409a824f0a09)) (q (w 0xb3632187f482c3 0x1efc1988a91080e 0xdc41be87df0f72 0x1d1e4278a588a0b) (w 0x5843fd85050619 0x11020b0c7b5049e 0xf7c20187671212 0x14844948a910d8e))) (q (q (w 0x1efc077833114de 0xdc41be87df0f72 0x5843f185c31122 0x4d400487f10a0e) (w 0x1f7426780210f6a 0x1fcc31c87f909be 0x20d2004c69f0c7a 0xc52010c06b028e)) (q (w 0x15e20b0c10b122a 0x114c23385830ad6 0xc563b2865908a2 0x23e2220c7250f11) (w 0x93c1934505871a 0x141e2f68b2c864f 0x163c2c6802f1655 0x27022b5c311005f)))) (q (q (q (w 0x1034456469f85ee 0x167a3dcc53b092a 0xf222f8c5f104ba 0x243ea484f8882) (w 0x242631e87f28013 0x184171892102e1 0x24a616d83c89243 0x248221ac43502e1)) (q (w 0x2e7c35e49218412 0x270612787ac9263 0x101c3fa85b9005d 0xfbc2c949dd8fc6) (w 0x15942b04a438bb2 0x1cf639e8a588ac3 0x5ba53cc6410011 0x11ec2124a9180b6))) (q (q (w 0x2a62212c4470896 0x83c48c44478a7e 0x15dc43583ca9233 0x2a66160827090d7) (w 0x71a52fc40714bd 0xadc1414a1b9436 0x82c25185768507 0x2cae2558456856f)) (q (w 0x285a596c82f0f99 0xb3c1ed4a178956 0x2e7e25b85829707 0xf12601c54f08ad) (w 0x7cc0b6492f925e 0x7060cb81c0981f 0xf22608c4a30c41 0x115a609c20f05c6))))))))) (q (q (q (q (q (q (q (q (w 0xbac1454c278bc2 0x21646094c3985ee 0x1f7261dc4a3041e 0x11fc22b4c3d8c96) (w 0x310641f857c987f 0x25a2621c32d159d 0x31163f887e3107e 0x286650c855108ad)) (q (w 0x2f4a518c2e31461 0x8746204bd3870a 0x2862620c7f10f6a 0x1f8c41f8c41188a) (w 0x28663f887b5043a 0xc22620c5e10cb1 0x15245ee4c47802a 0x312e040827e9893))) (q (q (w 0xf5a607c12f181d 0x301c602c3dd180a 0x88c6024c078446 0x1a8635084e4980b) (w 0xe82025c04b083d 0xd9417d43a193e6 0xe9410f879107b6 0x2be057828a8f23)) (q (w 0x1fda4f9c5210f7d 0x2b12626c7f30b62 0x21f413e43f587ea 0x21f44858276958b) (w 0x313e59a824f1842 0xdc4628c6410fa9 0x315628387f098a7 0x19043ea88911211)))) (q (q (q (w 0x2d2c4764c5398a6 0x2f2e25e8bca9697 0x306262bc0430109 0x314c3ef4c1984ca) (w 0xbce179895a98a7 0x21d21d8c3b117c5 0x2fe40f14be39056 0x16de2db858c98b3)) (q (w 0x224a62dc55b0af1 0x119c3b24c5d855e 0x318619f838098bf 0x2fa262fcc5f0cb1) (w 0x2c3c35e4c6385b6 0x12d4046847098cb 0x15f21f7c5e107de 0x21641e544719806))) (q (q (w 0x42448f4c03841e 0x247e01589aa8213 0x290a4d5c4f114d1 0x19f45a34a438b7e) (w 0x259e27a8966968f 0x2bf25e5c67d1795 0x150c53d4afd922a 0x27d619889f494f7)) (q (w 0x2c9a585c00b1615 0x16e46274b278436 0x27c65e589f0989f 0x231a5a8c25d16a1) (w 0xcc45ce48c7865e 0x18061968600973b 0x2d4a5e5c37d11fd 0x84c34f4b538b5a))))) (q (q (q (q (w 0x2c2e22a8b0a8d3f 0x301a440c0fd1101 0x84c5f64c078d02 0x319e20a844497db) (w 0x31a6104806102e5 0x30a2635c60d08ad 0x181c5f84c298aa2 0x1fdc2df886298db)) (q (w 0x1fd43ff85ed0fc6 0x203c26883df0c96 0x1d743ad87f310c2 0x81c495863d13f2) (w 0x314445787bf0a42 0x218e62987fb0a7a 0x1944213863d1645 0x27cc483492b98a2))) (q (q (w 0x1d0444889dd06fa 0x133c31e87f3049e 0x218c3da820d0ff6 0x1fc44958c5118a6) (w 0x30dc3f948638fba 0x218e43189078c7a 0x1a52004c5b10011 0x2c8a34acbf912f6)) (q (w 0x1f746288651084e 0x192c3fa492b8c7a 0x1f7453c85af12f7 0x24ac3f188630fee) (w 0xf8444887f290c7 0x31443da81350c7a 0x1fca1f0c7fb10c6 0xf84431c63d14b6)))) (q (q (q (w 0x27043f943e198a2 0x2706628892b8c7a 0x2f9c19388f50d75 0x1fda47ac24f0d77) (w 0xc1c00449c19382 0x1aec3fa40098fc6 0x29e412785a90b5e 0x133c4e080090fe6)) (q (w 0x261f087e318a2 0x5b21f0c55d17bd 0x218c3da46bb83fe 0x1f743f1813513bb) (w 0x27ce62880090c8e 0x1664352c6a50d79 0x1fd41068a6f0d1e 0x1fcc52d86430f6a))) (q (q (w 0x191c3ee87e30c7a 0x31440048c5314f2 0x166416649f993e6 0x1a3c35e88110646) (w 0x1f7450c81ff0d76 0x27cc6298a790c8e 0x1fc433988a50f7e 0x1a3e628800913f2)) (q (w 0x218c3da8813181d 0x27cc34787cd0716 0x314c3f186470fba 0xb32347c00918a2) (w 0x1a3c53c88638b5e 0x1fda347c0091382 0xcc44ee492b9256 0x31443f186470fba)))))) (q (q (q (q (q (w 0x26629868f0012 0x16bc3f988f50fe9 0x24ac21385a90b62 0x133c6288a790012) (w 0x1a3e0fb87ae8013 0x19cc6228b3f08e1 0x250c60944718fe2 0x15fa47ac20f0946)) (q (w 0x2fec47d492b895a 0x85c614857e91f7 0x1b045d981709287 0x270638d871f1022) (w 0xe342fc89e71419 0x3843a0890893bb 0x1bba004cc510012 0x15f24f3c2df05b6))) (q (q (w 0x67428a49f38aa2 0x19f42eb8b0293f3 0x296e15d8b809433 0x215a53cc8f10cb9) (w 0x4a44124857933a 0x2ece08284d69647 0x15d45efc80502d9 0x15f25f3c53f025e)) (q (w 0x21143e689691852 0x2fee3ef87f10d02 0x160c0f884bf0f5d 0x1fc434084fd17f6) (w 0x1962609c1e70fbe 0x318c1e447598eb2 0x314e5da8c45878a 0x318e0438117038d)))) (q (q (q (w 0x65c0eb8b730189 0x31c605581e298df 0x11f40654c738ab6 0x164263ac0ab03c6) (w 0x96263bc5e107ee 0x28ae13b8a2b054a 0x22fa63ccb1b0ff5 0xb0c1454c7b8a7a)) (q (w 0x31f62dc81b88587 0x1fea55ecabd0ff5 0x126430d4c7f92a6 0x320e16f8bb49903) (w 0x24e25f6c07317d9 0x85c6374c8584a2 0xd543764c6f810e 0x320c1e543558696))) (q (q (w 0x172c6404c83878a 0x2c6a2e5cb71089e 0x11941ff4c81901e 0x320c1408be8990f) (w 0x1e3432e428198a6 0x1c1e082870698a7 0x25c4644c1050019 0x32142d3826904de)) (q (w 0x1fcc2f584031842 0x79c31f866909ce 0x1e8c63e87bf0f9a 0xe34385870d0d3a) (w 0x5b46218c0f0d76 0x1f7c61e8135065e 0x1f7a63ec0090fd2 0x31f435e88111886))))) (q (q (q (q (w 0x1d1263ecc3d026a 0x190c3fd4c8b826a 0xc2414783ca991b 0x31f4646428f869e) (w 0x323e22c85e698fb 0x9e2648c53d1915 0x18fc11f87f30b72 0xd94184890b1927)) (q (w 0x19aa64ac34706ea 0x35a64bc70d0f46 0x2a45c081e1030e 0x1f341918533106e) (w 0x1c0c5f988111916 0x32543df82af0dfa 0x2f141bb83750f1a 0x1542ca87af0602))) (q (q (w 0xcbc0b681e702de 0x16c02f8061026a 0x35e197813502de 0x28940c3cc070f99) (w 0x35e06b86bd101e 0x2fec35e8397161d 0x1f8c60984fd02da 0x4d42b687e901ae)) (q (w 0x35e1df832f0012 0x11f416a8bf503c1 0x1bcc37c4bf588fe 0xabc14882e50b6a) (w 0x184c30f861b0612 0x1bf43bf823f0bd6 0x324413c85a70b0a 0x16f420c85c90bce)))) (q (q (q (w 0x2fd4262865f084e 0x234247867f0fee 0x20dc06180cb0cba 0x34137869f0146) (w 0xddc63187070602 0x7d43df87af0f9a 0x1540f382010416 0x4d42ca816f02da)) (q (w 0x1fa433183bf065e 0x5be06b87f10012 0x1fc40b78c910d79 0x30f463e8c8d01ae) (w 0xe2c0f988c681af 0x1ed406b87d482df 0x16d61108a7e81af 0x115a309c22d14fd))) (q (q (w 0xccc3ef46f387ee 0x231e1768a2a8df3 0x29fe02d84091011 0x29fa3e7c64b0f9d) (w 0x2e2c5334a7f8266 0x32404684570c16 0x30844b882eb0152 0x2dcc10b81b90b72)) (q (w 0x254c3e6853311e6 0x1c343d1870b0d3a 0x24843d787bf1886 0xe343fb87e3026a) (w 0x85c5fb82690fe2 0x1f8c49087af0fe2 0x254c3e6838d0fee 0x4d4621870d0f46))))))) (q (q (q (q (q (q (w 0x1fc457384e50f7e 0x1c2c34e80090fd2 0x1a7458d81351886 0x4d43ef8c430e16) (w 0x3b407083170fa2 0x2c0c13488c68fa3 0x16ec33e8a1917e2 0x286609a8b1a918f)) (q (w 0x1fc2581cb2b1285 0x1c2c34e8a19118e 0x1f443df87df1886 0x35c3ea813501da) (w 0x209c63c47d1987a 0x231e29e81350cc6 0x340b88c63185d 0x1a845c080350072))) (q (q (w 0xe5c3e682150e0e 0x324435e88c7072a 0x1fc429e832f026a 0x1fa41bb85951566) (w 0x30f43e887bf0012 0x35c07280f101da 0x82455040398faa 0x190c01c87fa81af)) (q (w 0x1a8609a87c48073 0x9e01580270189 0x13923e2c5cd0c39 0x1adc07c47d18a8a) (w 0x2fda07cc0130d1a 0x1ae44e5468d8426 0x1ed235bcb770aea 0x13fc26b48c78072)))) (q (q (q (w 0x1f842a487c69397 0x3123e3c533156e 0xb5c64947e18146 0x1c9438283c3110e) (w 0x2a8603b8c2c9433 0x28643e6874d1449 0xe34137806b106a 0x1f7400687bf06a2)) (q (w 0x404088810d0ff6 0x192c26b84ff01c2 0x30a41ac8c709fe 0x4e441640a5814a) (w 0x14cc61487cd072e 0x1a0455b8583159a 0x1fec3ef87dd046a 0x20d446384ff0c96))) (q (q (w 0xd443fe482d8faa 0x51c3ee87bf0f9a 0x404088810d001a 0x231c27f84d70246) (w 0x1f323fec82d0c96 0x1f1c3fd87dd100e 0x404088800d028e 0x1ff44e5812309fe)) (q (w 0x1f5441688c70c96 0x162456147c78fe2 0xc5432c84d50b72 0x8d43408bc50f1a) (w 0x13fc3ee832d0fbe 0x192c3e387d50fe2 0x115a18ac8c709be 0x160c59f8719096e))))) (q (q (q (q (w 0x1f1e33e84ff1106 0x1c6c40888291879 0x1efc1c88351078a 0x79c3fd87df0f9a) (w 0x1f1c114821d046a 0x1f723fec8c7062a 0x1ff43ef864b065a 0xc5446387c7046a)) (q (w 0x17f637785fc8ffb 0x1f3a377c7fd0fe1 0x1f1c10e87c30616 0x1f4c3e388b7118e) (w 0x231c18a86ef0fae 0x1e32185c0090fd2 0xc561ed83dd0592 0xa0e191835b0505))) (q (q (w 0x2df2121c01b0485 0x145422b435b81da 0x80407688248ddf 0x28aa3e1c135065e) (w 0x16ec485862d0bae 0xcbc5c2870a8f9f 0x78a3e9c1391156 0x2a463a81db11a2)) (q (w 0x1ff6408873a8faf 0x201e3d780610fc5 0xef614282870779 0x1f4a069c0d30dad) (w 0x24ec219482d872e 0x22de11a87c6906b 0x2a12468c3ad0c09 0x315c60543ab8756)))) (q (q (q (w 0x99445985c512c2 0x2edc3cd88ed1832 0x235a3cdc2850606 0x108c24648d78a92) (w 0x24ee28088708847 0x2924b0c6f309a9 0x2cfa052c00d00ca 0x289627f8a19846a)) (q (w 0x15e21d5c60d0755 0x36408e4a2b894a 0x2ace27e8870950b 0x303a55bc4ab18b5) (w 0x1e32561c38b18ca 0x8d444142f185e2 0x2df629285769107 0x4345584b81892e))) (q (q (w 0x206610088189563 0x1fe280807f0895 0x2e161f8850109a9 0xf2c1e282df17a5) (w 0x2df624d8b7c9717 0x14ba5dbc11917a9 0x1940bd46e78dce 0x2fd659d865e97ab)) (q (w 0x17be2f7840d0b39 0x26725fbc08707fd 0x2fee2ba85730a36 0x1e321ccc3990cd9) (w 0x32c1ee83db059e 0x303e180807d0462 0x2e2c1aa83891251 0x602609c6eb1253)))))) (q (q (q (q (q (w 0x52454b4c198e6e 0x2efa3d3c7a70f6e 0xaec2ff4bbf826e 0x17fe5a9898b0dca) (w 0x1cba617c3551715 0x5c1f5472f8cea 0x2dfa219c433085a 0x104a219c4330de2)) (q (w 0x2fa45c544138952 0x2df46094c578dd6 0x319609a8a5898b7 0x1a6a536c13514d9) (w 0x31b263cc0f101ca 0xfc42224c6d8ce2 0x170c1934c7d8b86 0x138e2718c7c864f))) (q (q (w 0xdc45a5867f112d 0x2d2e5d8875a912f 0x162a645c5c311a9 0x8842bf458b8de6) (w 0x324e0978a56991b 0x283a64ac9b506a9 0x2f4c37482c5177e 0x17c1f44a0f870a)) (q (w 0x4cc20784e887d3 0x1aec4da8c2e9933 0x2d345d04c9b83fe 0x8b45d64ba1880e) (w 0x2e8e2f68ba2975b 0xd12632c80f18c9 0xc044964345873a 0x26d442382c4993b)))) (q (q (q (w 0x327e1448a78908f 0x2e82650c67f0fbd 0x17c3ad880f0ed2 0x101c473857500b6) (w 0xb9c34c86f49743 0x1bd651786bc8d33 0xf12651c7231825 0x14142ba4ca586aa)) (q (w 0xe4e1c9866a8a0b 0x25fa03cc0791781 0x28bc42a497f8236 0x329e107857490ab) (w 0x67a0f5c2c903d5 0x74406e8341036a 0x32654c65d03a3 0x21cc21b8c5f07ea))) (q (q (w 0x1c6426343f5897a 0x317a21bc45308aa 0x10de21b84bd14a6 0x19745ba83f50701) (w 0x32a40cd819d09de 0x88c10b8453158e 0xe062bc84bd0afa 0x131a1fac4370fd1)) (q (w 0x243f78381120e 0x15e4229845507ea 0x1d921c0c57d0442 0x20840c043f588a6) (w 0x13bc21c865d0682 0x15e41c08ac71952 0x2c21044378afa 0xd040e8819f09de))))) (q (q (q (q (w 0x2ad456341d18cba 0x19240e844398afa 0x742483cac703a3 0x2b1c1c0857d08aa) (w 0x74600487ef0872 0x6d411c889b18a1 0x12fc3f78ac70cba 0xe042bc857d03a2)) (q (w 0x10dc3f741b58012 0x1fba0e8c1b50012 0x6d411481d1120e 0xe042be84550012) (w 0x14541a08820836b 0x15f432e87e909ae 0xee20dac1b50702 0x177c32d41d185a2))) (q (q (w 0xee632687ee8703 0x314a21bc6810f2d 0x10e634088970f36 0x10e43fb88dd12f5) (w 0x177e3fd87e309be 0x231c32dc8dd0fe9 0x1a0461b889b0fee 0x1f8c3fd85df0f2f)) (q (w 0x211462484fd0c8e 0x1f8a2efc56d077e 0x191c3fd8a530f2e 0x201c37a816a8f2f) (w 0x21c43b2479b8fc6 0x1e6c34084390ecb 0x231c3ea87f501da 0x1e5c11787bf09be)))) (q (q (q (w 0x21140978c490bbe 0x8dc3da856d077e 0x1fa4560843703ce 0x177e2a98a2a8873) (w 0x1e321dcc4390771 0x1fba21cc3cd1166 0x19341dc87978012 0x13dc2a985808773)) (q (w 0xee411a84368b03 0x12e458a80968773 0x1e34607831510de 0xf6c462818506ea) (w 0x1a04180807d07ba 0x25dc22b4437846a 0x4840bb84210f37 0x13e445b8c0b0f9e))) (q (q (w 0x7ac14482851582 0xba41ed82d1118a 0x2d02090c2350d02 0x13e421b8121098e) (w 0x19043f441218d02 0x2d04233865882ef 0x32090c6810242 0x4840bf8a3b028a)) (q (w 0x2d0a090c23509f2 0xba40f58121162a 0x48627c82350d02 0x25ca210c54d0369) (w 0x8d434084f90f1a 0x1a04210812108ae 0x1a0427c8a1909f2 0x10de17482748243)))))))) (q (q (q (q (q (q (q (w 0x13e4210896908ad 0x1a0411a81210b02 0x10842ef84568243 0x1fa22c0c68109ee) (w 0x16045608aa718a2 0x5cc00b84d08b03 0x21843b386c701e6 0x16bc5c440f38eba)) (q (w 0x5c4009816c8bbf 0x97c2078a268027 0x1f3e1c689ea881f 0x1b044d380130d35) (w 0x208638d871f1022 0x20da05ac4890169 0xd9457d448986ea 0x225e12b893890e3))) (q (q (w 0x30141b6836102c5 0xd8608c8a5482c7 0xf121b6c49b133d 0xd4401848b3938a) (w 0x239e24f88e6916f 0x2512483ca2f0eb5 0x24c435d4945880e 0x171a4b4c33301da)) (q (w 0x9ec181887d166a 0x175c2db497384ea 0x25de22e8c1a8b6f 0x22322a5c7570a95) (w 0x178459d47578ce2 0x168a4cfc9d70cbe 0x2352205c25f0816 0x127459745a38b7e)))) (q (q (q (w 0x26de3b689b6938b 0x2ed2353c84f0d4d 0xdbc503484f93c6 0x1acc37b82e4940f) (w 0x28662a6857c85cb 0x28ae17182090795 0x1a5225fc4bf129d 0x52c45d415b82b6)) (q (w 0xd4c4f548bb89f2 0x1c26384832086a7 0x18a4a7c08b037d 0x13fc26e4a3b8252) (w 0x156c10e8b0a956b 0x2bee31c87f8958f 0x2cbe3f48b158012 0x2be20dac6730369))) (q (q (w 0x3943484af98216 0x2f4445580048d23 0x2cee03487e09157 0x30ba07ac0f50e9d) (w 0x15da3a7c127108e 0x2d125a0c4970a46 0xa661428299054a 0xa9606684810185)) (q (w 0x2d1629d84911159 0x16c12f86a502e1 0xd742e8865496eb 0x4cc02b82e686bb) (w 0x1bb435982c50dee 0x15e1e583c50566 0x2202151c2a3123d 0x43455a46f78422))))) (q (q (q (q (w 0x2ad61b88ad29103 0x20a235ac5570d69 0x164a414c38b065a 0x11be04b891f08de) (w 0x2b92264c47d0991 0x1872572cb0f0eb6 0xe3453144418882 0x15dc510875a8c3b)) (q (w 0x2c3e4ea861494c7 0x248e24f892318d1 0x19aa5c4c2e30315 0x6540df4c058e7e) (w 0x17c02d8692981f 0x30be1288c8a9837 0x17405d801902e5 0x2ee0a588388033))) (q (q (w 0x31262a181f50ae9 0x314a2b4c4510ad1 0x1943f04c518cfe 0x56e109815a98a7) (w 0x15c62a084910ae1 0x2b6a153c2a7012d 0x247c26d4ca9872e 0xfc408284da9957)) (q (w 0x5f6086817c995b 0x2e3e26a8b8f0a29 0x2432657c9e50d6d 0x243617782fb06c6) (w 0x27f2658c3fb09b5 0x8b42bd49fd8ce2 0x32d65bc84d69967 0xff2538c38d14e1)))) (q (q (q (w 0x1a421fec02b08da 0x21dc1e2446d81e2 0xcfc14d82c28d23 0xb0e25a8b3a8537) (w 0x84c17d839f178d 0x14c4226852c867f 0x14b631c87e8889b 0x32298c9390019)) (q (w 0x772298c53104ae 0x243a0eec1970aa2 0x164243bc8ed1226 0x7dc3e543fd87fa) (w 0x2c543f745918f56 0x1e5c3f448ed8fd2 0x1e628080788f2f 0x243e08081110019))) (q (q (w 0x112e1f684b30895 0x159a259c0ed166d 0x2f5249cc45108a6 0x8b453e4147828e) (w 0x19e633c88d094fb 0x6d21d5c67b0755 0x89408441b58a9e 0x153e1108c728213)) (q (w 0x21c2441c6831105 0x88425f4871873e 0x5f627f817c897f 0x292a1d1c3a310ed) (w 0x16bc5dc48778cfe 0x1a56109869491a3 0x2b0a238c83f08e1 0x16bc5d1483f8662)))))) (q (q (q (q (q (w 0x29b61978a6c9587 0x2432202c4051689 0x16bc52f490d8456 0x2cde0fa8be694bf) (w 0x1d421adc33306b5 0x82c491475188b6 0x2cee0988b749247 0x315a2e5c5b10b95)) (q (w 0x81c62d4b45865a 0x2e8e1988c9a96eb 0x123250ac3571429 0x150c6544bb98956) (w 0xcee19d8320978f 0x1982161c08d0585 0x1a4456c46618cfa 0x1ad25eac1ff071a))) (q (q (w 0x13e410e8183008e 0x1ba235ac14b1176 0xc0462548bb9836 0xe34198873c97cf) (w 0x2fae1198bea8e7b 0x312e10482e314e1 0x93c59a887d04ed 0x316e128827e98af)) (q (w 0x2fea506ca0d141d 0x14349869b16fe 0x51e10c8146941f 0x2bb60a784fb15d9) (w 0x27021a6c34d13d5 0xfe426e49c1826a 0x326e10b858298e7 0x21aa654c7250eed)))) (q (q (q (w 0x21ae10383590a4e 0x2d9e29f8b67088d 0x29aa434c53510d1 0x12442ba4a6b8a4e) (w 0x316e03d8c5a996f 0x2ea65cc12f09d1 0xaac4ba4cbb89f6 0x9c602282708557)) (q (w 0xb924bac1311521 0xb9630d86210526 0x2c2a310c485174d 0x30c23484c508fa) (w 0x2a4605180650196 0x21bc0658469012d 0x3052177c28505de 0x244c3ea44698ab2))) (q (q (w 0x244e59a87d490df 0x28621b8c3710fa9 0x14843f54a1989e2 0x2c2e33e85788fd7) (w 0xd8e1b1890d17dd 0x2436198820d13d5 0x13e256804f0195 0xcc41068901103d)) (q (w 0x2cd6080800c895b 0x28d25d3c4d71356 0x5040064a3580da 0x322608b8c88982b) (w 0x23ca65ec99913c9 0x2d4415f45518aa2 0xe5415c85f904ba 0x2d74576800c8573))))) (q (q (q (q (w 0xd8a15fc4fb143e 0x123203ac075010e 0xcaa1b1c4110aa6 0xe02246c0450086) (w 0x149c3dd43818cfe 0x243f647bb8a3e 0x223e0fe888e8fdb 0x322d8c5b11641)) (q (w 0x237a576cc630e0e 0x6aa46fc54310b2 0x18e43f341ab874a 0x32fe08383128fcf) (w 0x1f52660c53509c9 0xcc435d4a07940e 0xa4c1e54cc3826a 0x1b143ca87230caa))) (q (q (w 0xd32662c3570d7e 0x1d6c522434d870a 0x30540bf4cc78ffa 0x300e1718c02982b) (w 0x102609d840909d1 0x27aa274c49d0a09 0x78a282c1390716 0x53c006421f843e)) (q (w 0x1fb63f687e49993 0x1f5262fcc5f0b05 0x7bc4d2430f861e 0x25524d2c543072e) (w 0x314a4aac95717ae 0x28b460a49578432 0x331a5ebc219146e 0x7ec46f4c15893a)))) (q (q (q (w 0x186647c861891bf 0x314e05483b703c1 0x314c57e8915129d 0x1f22081c1030326) (w 0x14f441247c9826a 0x31414e8096929f 0x27bc35e40978196 0xa762208a70818b)) (q (w 0x2b6a050c6a90141 0x279439c84418be6 0x1afc5028ba2998f 0x28160ff83310e3a) (w 0x22fa665c13104c5 0x5b2666c5350a36 0x23e46244ccf834e 0x334e2a1839719a3))) (q (q (w 0x160a40ac32f1029 0x2a4a66ac23716e6 0x115a66bc7a30e1a 0xe2c1a944b18962) (w 0x2f561988bd486a7 0x1d9255cc3311571 0xb8c4c3476594a6 0x33660838310930f)) (q (w 0x2c7654983971639 0x1092582c5cf1609 0x2e3c26b442587e6 0x157e2af89f899b7) (w 0x1f524fcc36f0fa9 0xe7c4b6495592aa 0x2dac3ea436f86de 0x26be66b89ae873f))))))) (q (q (q (q (q (q (w 0x15da5b5c5ed178d 0x43443f4bc797be 0x2f7e1fc84da90ff 0x31c248ec91d0fa9) (w 0xbc41eb45658aca 0x104457142f187b6 0xfe40e0845695c7 0x335e109808709b6)) (q (w 0x1f5266ec82b15b1 0x4643ea436186c2 0x2c2e25b8b0a8233 0x1f5266fc53b196d) (w 0x28bc465410b8216 0x78414d80c29197 0x13fc0888c7283c3 0x7fc076828e98e7))) (q (q (w 0xde61bc87d499c3 0x1f52123c2470fa9 0xc443ea430d861a 0x94e12987d48623) (w 0x1f52089c1130fa9 0xc1c08e43138626 0x45608a87d4823b 0x1f5207fc0ff0fa9)) (q (w 0x43c3ea4107820e 0x46e08d87d4821f 0x1f52126c24d0fa9 0xda43ea436786ce) (w 0x93e12787d486d3 0x96212bc2570fa9 0xdf43ea4259860e 0xdee1bd87d486fb)))) (q (q (q (w 0x1f52421c8430fa9 0x22243ea48a5914a 0x245648a87d49113 0x1f524b7c96f0fa9) (w 0x23c43ea42a18542 0x26c64d887d491e3 0x1f5206fc0df0fa9 0x1d043ea477b8ef6)) (q (w 0x264e4c987d48e83 0x1f524e6c9cd0fa9 0x1ab43ea439b8736 0x27fe4ff87d48d5b) (w 0x1f52396c72d0fa9 0x22d43ea4a1f943e 0x229e45387d4916b 0x1f5244dc89b0fa9))) (q (q (w 0x26443ea4ac19582 0x2ab655687d49323 0x1f5257fcaff0fa9 0x2ba43ea4abb9576) (w 0x2bd657a87d495d3 0x1f525b2cb650fa9 0x28b43ea4b5d96ba 0x27b64f687d4945b)) (q (w 0x1f52457c8af0fa9 0x30043ea4be197c2 0x1ec63d887d49803 0x1f52605c3071815) (w 0x23fc3ea4afd95fa 0x224644887d491ff 0x1f520b0c1610fa9 0x2743ea456b8ad6))))) (q (q (q (q (w 0x22c645887d4813b 0x1f521f0c3e10fa9 0x9543ea4c4f989e 0x2f2e5e587d484ab) (w 0x1f5201cc3070071 0xc1c6304a7994f2 0xc2e183830a98c3 0x1f52193c3270fa9)) (q (w 0x327c3ea4bb7976e 0x225e44b87d4993f 0x1f520b1c1630fa9 0xc1c463497392e6) (w 0xc1e1838a84918f 0x1f52542caf90fa9 0x22543ea4ab5956a 0xe8e1d187d4912b))) (q (q (w 0x1f52298c5310fa9 0x2ff43ea4a419482 0x25fe4bf87d495f3 0x1f525fecc570fa9) (w 0x2ca43ea49d393a6 0xafe15f87d49653 0x1f5262bccbf0fa9 0x40c3ea4bd797ae)) (q (w 0x32fe66c87d48207 0xd4a1b7c36f0fa9 0x18425943538272 0x1f5646489948967) (w 0x205e12e82db102d 0x3c402f83e30fa9 0x269c5278a111126 0x15042d788111056)))) (q (q (q (w 0x17b424e8adb0a6e 0x186c5cb846087c7 0x1d6c3bf83c5103e 0xb7c2a083e30e36) (w 0x83440b86a715b6 0x12741c685ed0b5e 0x129425843e3865a 0x24544b18afc88c3)) (q (w 0xd9e1b38312894b 0x8b416082cb0195 0x13c44b042c1922a 0x123c2518c308963) (w 0x1a9c19f87ae8d4f 0x2a4a19fc2150946 0x2b2a0b4c32f02d2 0x1d642f0845718c2))) (q (q (w 0x21e457981b50af2 0x44449e47d58ce6 0x23260718b22902f 0x20ac60f89530f99) (w 0x265632487f492c7 0xc1c4188b8f08ad 0x2a4e55984f714d2 0x31c15382a30619)) (q (w 0x13bc26080490c56 0x12f427b84171622 0x13dc418879a8547 0xa8c11c462b882e) (w 0x12f45aa857b0d06 0x13dc26a8a691566 0x2a7432f8b628547 0x67e0cf82870682)))))) (q (q (q (q (q (w 0x1cd411c858116c5 0xd8c3078285058e 0x145422b84611506 0x10c02482a3033e) (w 0x474006862b09da 0x13dc3228a6909aa 0x2acc4ca8595154a 0x115c2a68a92833f)) (q (w 0x2c35680d91062 0x3206ccab309ee 0x67c43984f714d2 0x53c31540d981b2) (w 0x2acc43d8101001a 0x1fec58e87cc833f 0x21cc3da87dd0fee 0x67c06c83610c8a))) (q (q (w 0x115a11cc64d132a 0x6cc31385151772 0x12f45aa857b0892 0x13b402180490472) (w 0x2acc27b84170c56 0x20cc006819f01b2 0x67c06c810509ee 0x152a06cc4f709ae)) (q (w 0x2db20cfc5290a1e 0x14fc42f41b3842e 0x2a7c5b742398272 0xa8e06c86611356) (w 0x28b2163c0090ff1 0xe5c05b43638466 0x268c4df44618a86 0xbc2143c2870f5e)))) (q (q (q (w 0xd444f544bd8cfe 0x143e19887ce89db 0x14a62e1824f0b25 0x19fc178848905f9) (w 0x1a843e487da85e3 0x122629e878085fb 0x152e006806f18cd 0x1d022dfc5bf10c9)) (q (w 0x93c2d1460f93da 0x168c2df81508b47 0x342668b7a8b47 0x5b412d86a48b7f) (w 0x18ae52987f08c4f 0x2e143da87df041a 0x41608284d88cc3 0xf6434280390c9d))) (q (q (w 0x55c18080c3037a 0x2ce441b81db0232 0x115c143891b032e 0x168c05182c300d2) (w 0x1ebc2b6866103ce 0x1efc0fa87cd0416 0x2e143da862b0402 0x6f652884f30fde)) (q (w 0x1d6006807515d9 0x6f4254841518f9 0x19840f3807500d2 0x7d43e6820b0f5e) (w 0x1ed431582010f7e 0x8043df8cad170a 0x1d65c287b50c56 0x13320dec4a3166d))))) (q (q (q (q (w 0x1332082c1051776 0x10fc46a8025195a 0x6f42494105820a 0xe8430881e4837b) (w 0x122429987fb0e5e 0x1f3424984a31016 0x47418380db037a 0xe436387670046)) (q (w 0x1d40b9863b0ff2 0x4143df80ed00aa 0x2e143da85a30fee 0x28ac24940239672) (w 0x1c8c01187df06a2 0x1d407681730d8a 0x1ed408287bf00aa 0x8e2d187f7170a))) (q (q (w 0x8e011806f0c1d 0x8c0decaa50fdd 0xc1c59c40238c56 0x7965c2810500f6) (w 0xa1e4c782731915 0x14fc0b588051015 0x79414387cd025e 0x3b419784930fba)) (q (w 0x1d45c287b50df2 0x8c08287bf00aa 0x13f43f884f30fde 0x8e2d187f714a2) (w 0x133401181070e81 0x1d9c5ba402380f6 0x93c2c741058e46 0xfc426a843b03cb)))) (q (q (q (w 0xc9c23388ee850f 0x11142d183f10a52 0xa1c01183f10b86 0x16fa161c151050f) (w 0x128c3ee87af0602 0x13ac45686f9065e 0x23021d0c0f1001e 0xe842018c7d091e)) (q (w 0x1fdc315802300ea 0x2e143da82870b46 0x2fc21d0c5c3195a 0x303445083b50d16) (w 0x4bc3ee87cd04d6 0x168c1d08123026a 0x18ac2b68b850f6a 0x3c1618cad001a))) (q (q (w 0x15d424784e28743 0x1af4363880f0ece 0xed6315802300ea 0x1f7c18083a51259) (w 0xe9a21dc34706a2 0x21745e187df0872 0x257461c8ae10ff6 0x123c0c88339067a)) (q (w 0x2fec2ba85110d96 0x1d8c38e81ad0362 0x1c0c37f882b0da6 0x1ebc21d83090dfa) (w 0x1f7400a801100ba 0x29b40b987cd0246 0xfc41da8bf302da 0x3c400186510046)))))))))) (q (q (q (q (q (q (w 0xe843df85c309be 0x1ed416180390fea 0x1fdc03a82870c56 0x2b12001cb850b46) (w 0x461b2878d04ca 0x9fc132824b0515 0x28f202ec87d158a 0x31f413e80c704d6)) (q (w 0x1ebc2478301193a 0xaac5a5880b0aea 0x3c420865f0ff6 0x4402e839d0512) (w 0xe842e1832f0fba 0x1d431580390fea 0x8c16185a30fee 0x1ed414380030df2))) (q (q (w 0x21c40064003970a 0x20441418308818f 0x1afc35e823f0dfe 0x4d440c88150b1e) (w 0xefc32387dd065e 0x1b1c08242838ff6 0xc22082c8190d8a 0x1b3c37f81ad0036)) (q (w 0xe7632387dc835b 0x3c43ef86f9020a 0x170c14143a18fee 0x168c1f883a10507) (w 0x1ed414380f100ea 0x14fc29a853b170a 0x18ac001853d0ff6 0x12a405e87ae8743)))) (q (q (q (w 0x9f42a5846305ae 0x2f3c22b85770b86 0x96c35584590936 0xe241918bd3168a) (w 0xfc43ee8135102a 0x14ec000800f0046 0x14cc4798cad0a6a 0x1af4408853f0f9a)) (q (w 0x1b1c3b386c30d5e 0x1d435f86ff051e 0x1f7c36287230df2 0x1fec1d087bf1492) (w 0x18ac16180030a7a 0x1ed407885a30fee 0x29ba05ec287170a 0x191c3ee80bd026a))) (q (q (w 0xe843df8a490fbe 0x18ac001853d0ff6 0x2e143da80f10586 0x16fa001c1bd050e) (w 0x1ebc5f3830104a2 0x14f43a2875b1016 0x191c1a287fb01ba 0x170c3ee801100ba)) (q (w 0x18ac01186f9065e 0x2a943f785a30fee 0x2e143da82c3050e 0x72414140bd8246) (w 0x191c524815f0f7e 0x1fbc161828707e2 0x2e143da862b154a 0x63a0afc7fb00ea))))) (q (q (q (q (w 0x28345e986970d92 0x2054082873b070a 0x203c66088110f72 0x1b14391828f0d7a) (w 0x4160b686bf0dfe 0x4140c7cbdd0fb9 0x48c05e815f0fbe 0x1fbc16180390fea)) (q (w 0xa1c3158003154a 0x1fdc5c287b500ea 0x1af44078b1b0b46 0x1fbc315807502da) (w 0x48c5c287b5154a 0x2dc437340bd817a 0x1d6c34e8b770f42 0x17b43a284e5117e))) (q (q (w 0x152a0afc7b90a7a 0x115c1f885c3185e 0x15d43d7848f07de 0x1fdc31580751016) (w 0x2e143da82c30b46 0x38459c41bd8eb6 0x5b205ec0bd0647 0x1be435e80750646)) (q (w 0xe865c287b5050e 0xe841d3c1350739 0x2e143da8aa50fde 0xa1434a87ae8743) (w 0x166c5f8880b0fba 0xe843fd868b0a7a 0x168c3fb862b0ada 0x2a943f780390fea)))) (q (q (q (w 0x2f45c287b5050e 0xe8616187df0eb6 0x1ee43a8850d0379 0x4bc29f8447148a) (w 0x69465683a10f9a 0x18ac3288075099e 0xe43fa85a30fee 0x1d6c55287ef0586)) (q (w 0x2e143da82870fbe 0x28ac0998a3a837b 0x3b41a8816d02e6 0x1f7c37c81bd0f7e) (w 0xc1438075084e 0x2a943f78b850f6a 0x1af438d85a30fee 0xd1406d8b38837b))) (q (q (w 0x4402e8c5b0b7e 0x202c3d785c30602 0x1f7432387fb0a7a 0xa1c011807514da) (w 0x1fbc5c287b50586 0x168c3fb862b154a 0x460de875b0d7a 0x4bc053833f0f99)) (q (w 0x115c631815f001a 0x1d441f7822b0a1a 0x202c2ba87af092a 0xddc3fd853d0ae6) (w 0x443df8cad1492 0x1d4267875b037a 0x1fdc31586510046 0xa1c01c87f50b46)))))) (q (q (q (q (q (w 0x1fbc5c287b50586 0x1fea008c0bd154a 0x1fdc524805d9546 0x191c02e40bd9056) (w 0xa0a02ec1350fba 0x191c3ee87c30a7e 0x3b402e8c810ff6 0x1d41f880bd0f7e)) (q (w 0x1fd42d187f70c56 0x1ed416182870072 0x20ac55287ef170a 0x32045ee405d8022) (w 0x18ac55287ef0022 0x36e1918104817b 0x1d406d80bd0fb9 0x168c3fb862b0006))) (q (q (w 0x1fbc16180390fea 0x17437c87df154a 0x2f65c287b5050e 0x1ed455287ef074e) (w 0x215c39140db970a 0x4162f6828116e2 0xb1406d87fb0a7a 0x2f40998129175e)) (q (w 0x20ac02e87df0df2 0x18ac00180750022 0xe43fa85a30fee 0xb0c1438aa50fde) (w 0x113a008cb850f6a 0x1f342b084591002 0xc5ab869b025e 0xa1c01c87f51932)))) (q (q (q (w 0x1fbc5c287b50586 0x44299862b154a 0x1fbc008853309ca 0xe9c660405d954a) (w 0x1be408287fb00ba 0x168c3fb80750fbe 0x2d5c162869b1056 0x1fd44078c990006)) (q (w 0x14cc16182870072 0x18ac55287ef0022 0x1fea02ecb850f6a 0x20ac29987f712ba) (w 0x1b1c536839c817b 0x29243df8bfb0ece 0x2d5c34d805d017a 0xc03a880f1932))) (q (q (w 0x1fd42d187f70c56 0x1ed416182870072 0x14cc55287ef170a 0x143422b40038022) (w 0x133c0d283ef0dce 0x47459c405d8ca2 0x120c005800700ba 0x125463e8b85143a)) (q (w 0x202c2ba87af091e 0xc3ad857316ee 0x1fbc01c80110a66 0xa1c31582c3154a) (w 0x1fdc3da80750046 0x2eb2001c5a3170a 0x19dc543400b89fa 0x8e50886de8023))))) (q (q (w 0x2b6a02ec49f194d 0x1a4440d4075893a 0xe2c09c84ec817b 0x254c1c8869081b7) (w 0x4762618c8c820b 0x57e0438115038d 0x2b820dec63b058d 0x2c4029422b871a)) (q (w 0x2c632287fa80a7 0x1e5a141c9090fd1 0x6e456042c38b02 0x1fba161c2c314a6) (w 0xbf40f3832f104a 0x14cc2a98223062e 0x191c681167e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15369674953),(2,25389360799403214108672004),(4,16979255381),(5,8302034749398053003409),(8,1148550411231813822),(9,10330428900450345598981),(12,5679748152584421537332547559735301),(16,1013428674085724295),(17,421959773020884260447748416088717110853636),(19,7674732831760427630725),(23,8560320691077555454101),(24,4685909879624235917343),(28,9335092916379678318617),(29,1992455546985175441412),(30,51509329277412895980817711237630574596),(37,963883583378350223),(38,972869339471618183),(39,4564054720894298257203219592708231),(41,62569216823395208158838919),(43,29233155003406809704853298820156925308857395331076),(46,12986944728737325260817),(49,2656412220204165152772),(58,314470926191611300160465256480),(60,959377231817392261),(63,70125556787483128968192145),(75,515044717463179285298995593348),(77,5801001898111737049873366395265028),(78,1139500876215558196),(80,14462598659850004193286),(82,435807790236709231395010084996),(87,837764099362381959),(88,1761406),(90,1004398385019617423),(91,38387564200851427920691238),(93,7969961819875954598024),(94,314470925933212750347397169184),(98,10367642162315330510870),(99,9334921798840124227716),(104,25389360799404313821626372),(105,28412155085388391460806675),(107,84627500890423567606530065),(108,123709488275657),(109,215421213946507968930717622301),(111,968361341596360756),(115,2515249074903823188992562502352900),(119,85772108210197),(121,106691098164737344025075717),(122,232759024658426833114547609625),(124,25388475337673277540737030),(125,2271810629665761341908344792809481),(127,84122639949876),(129,631416521322206814367086944308),(130,38386604799000266645176351),(131,117107988783156),(132,846763051877277829),(133,86321931657268),(135,84122639835188),(137,117108257234996),(138,86321663090740),(140,117108525670452),(141,117107988668468),(142,9445818456959444312209),(143,7121298999746992775313),(144,1139534415212847257),(158,999917878961823879),(159,25993897505195122300600324),(163,716156463324733575),(168,2064437),(170,118208171532420),(173,67103315912816914783772817),(175,6936696433976565342260),(176,783716505653289012),(177,1153045212618285108),(178,963870386419851397),(180,2576002209087531376811427613540360),(183,26296534923593984560586777),(187,1736757),(190,8301994186211859808392),(195,139103321989150),(197,314470925933311835585707712529),(199,1032246),(207,309514027546316075879368998941),(209,981886983952621719),(211,96717496956336108350971925),(213,869295344537821319),(214,8457913374454377786026746078986245),(217,77380144799411770892738717),(218,1148557008301678808),(220,1867829),(222,5839167541),(224,8080394567646874599564),(232,9372022455321329352886),(236,122607224676495),(238,68010157743385838343037070),(240,4503162921708420250694875018789000),(242,127558718357556),(244,84626873647068122326442006),(245,1153027619224346784),(271,67102504287595721525436558),(277,792320012116377257676275900445),(284,255046177048793809618980880415),(289,1315106069726666765),(291,11611185204),(294,11074052148),(295,15369281588),(297,95118292983860),(298,1139538264442904628),(299,125905155432500),(300,1026915284114505781),(312,1035927981531652233),(320,1000352270494138369670474276896),(321,1867988),(323,125908377215028),(327,792374714829082662683344633876),(330,111225344837124888237309997),(331,126034501461787381667758092),(332,77380624486820780614983845),(333,12819341489),(334,21103786617750205598234630134027255833),(336,11611045940),(337,9335137992516717682876),(338,7637744768020833730696),(339,918838238302544004),(340,1067448230181314708),(341,130302598029444),(347,12987016787981905371153),(348,8620910540316525224013882689249327),(351,968384431541919796),(352,557135888794662531743066685492),(353,139103322054849),(354,222652312633348),(355,8322211925),(358,2089062),(370,7464206541841990534447508020903952),(375,3914977999496187675971710406951044),(376,1139543209829204127),(377,72845455265533977341075592),(381,106115355779217),(382,963870386418819095),(387,5756068781163868618805),(389,9372085527150213128245),(390,12617809972),(391,12617678900),(392,11007066164),(393,103365100077108),(394,9445872482559699771552),(401,42041399461045333259788350477312401428),(403,1139536613296111668),(413,11437256077716543168534),(422,37781330205429911982964758),(425,309511306356250648310832168991),(426,1819489987679600669),(429,28412966787175725985407001),(430,14020088508101261893661),(432,1013428127953821748),(433,8302007694811181654068),(435,842263300809064500),(436,139100906020916),(437,139100905914525),(438,111225344864159682825822285),(439,869297543091298356),(440,139101174472756),(441,69519396412381077457936406),(444,103915459944500),(445,139100905906228),(446,139100905775156),(448,139104395731117),(457,1720444882952609847),(460,14093884489946221633567),(461,68916630931832553533055028),(462,2089014),(463,117110606078004),(465,1031430430359216180),(469,1148541613930717359),(472,140200551743647),(476,139103321989303),(477,1144019871287582878),(478,1144019320927789214),(496,9408979020803848003636),(497,2576145825246059492008939634466841),(500,99135754586070623149301765),(506,1153060608935755995),(510,8707894643667231867021),(514,3579060206902842753046),(516,12617996332615961337863),(517,108202919607636518232317959),(519,3837386685925652897799),(521,70126220906301878401376392),(525,8191327264457945768071),(528,9445872500154771898583),(529,4827783005190447967763901656973446),(530,4706088545755149238312969694134405),(536,556749474090244277097970156648469169831942),(537,446467747392697617418281968272941722968134),(538,2109568691251464602314677927723016),(539,869290946491351176),(544,314470925711982435748956061728),(545,4543794603582152346310806611296392),(549,72846340893926240267346056),(550,12839492374438441811996),(551,224306412503116),(560,314470925933374899175100301343),(564,9445881516150522241184),(566,1769943792292634630),(567,70126146921143557438939268),(568,9408978976264969322520),(571,15237582624165011775561),(572,33249297426092078395867158),(582,104465886683271),(585,13490003984),(594,631402014212371438817057579060),(598,2292152473388247490218667104722969),(600,8449622215536330580174),(601,84627500849889521961213969),(606,1139543209829449888),(607,1013428127148531857),(608,72846340893919642727358599),(612,8855446084306689687696),(613,1080987069898621072),(614,110510717608068),(617,537330359618613447502993694854),(628,314470925711982431899725783072),(629,232759024105024499357919133716),(642,26296534923594534450626591),(643,4685981958111478079561),(647,38385793119740274898313238),(651,4685909893919564873760),(654,12987016787981436035104),(661,29017651170518961356374044),(662,1736829),(664,8560320691623687143476),(668,12986944727639021322271),(679,8301967182756440096913),(680,123709756268701),(687,120410953179295),(688,140202699489439),(690,77076658808251026444042385),(692,1144037465621373086),(693,8560320691077555454004),(696,12987079838376689000521),(709,8707908163813171175630),(712,8264852992934283845665),(717,38387195238940657437827097),(721,132506520821961),(728,279804977834523933116106801160),(730,9335137992517187002513),(731,1139543212379906212),(741,67798376576661560934468366874886914121),(742,34156176249234388490338350),(745,33853944789827131569438764),(746,61147003104704681136616215439278194764),(751,99136086636478846428848196),(759,13208377720715449393231),(760,13208377720715449131055),(766,33854018585804027250196524),(767,59485508672314747789346716269643661385),(768,7424129475846127265390361259204661),(770,9445881516149314142367),(771,9445881516150320652447),(777,9335137992517186986129),(780,314470926228504788307146055712),(782,1616862092596879415),(784,126457260597391),(787,50474719251962596883087380),(813,8486074293187785711689),(819,1720444883556900943),(828,1148550410023739551),(838,9334836215053907296401),(839,79169199546399),(841,218254266122244),(842,67102135271649454511538321),(844,4132331908230449299472),(846,3514711),(847,779210157246783623),(849,11843318661460032880688),(851,53198639660733192204984401),(854,118761551192116),(855,3481873),(856,3547409),(857,216057927548972),(858,8302003220352303620249),(859,980554901272057160655507292189),(860,12987079838376621506589),(861,84627205701971148200394772),(864,3449113),(866,3514649),(867,3547417),(868,3318043),(871,3416349),(874,3547421),(875,3468280650071825137689),(876,3547423),(877,3252517),(879,3763397025106856566790),(881,3350823),(882,216060075294796),(883,37480131907821365579317276),(884,217707194990636),(885,222657145061452),(886,222105241501740),(887,122059616780442),(888,3252549),(889,1031444175731146949),(890,1265568126448885833),(891,999886538988003475),(892,105556941905945),(893,167681563672652),(895,3416373),(896,3449141),(898,3547445),(899,7859159740101816459411),(900,1896049531741986838),(902,3547447),(904,3350841),(906,37478951172067865758367772),(907,62871559003799304453374097),(908,77380587593325485431103688),(914,3547457),(915,3318109),(916,572010484359241759),(918,1153027618150424628),(920,3514697),(923,100615582834820),(924,217709342736460),(925,11437373174605389684767),(926,314467903028403933861705359382),(927,1724912745901907990),(928,15369142324),(929,2793793),(930,227055460081686),(931,1589827299149684758),(933,29319661174406345270697992),(935,29233155004765613023534524643855205396738916671494),(936,37480131907821365780660252),(937,140202833862860),(939,1148557009375502524),(940,17181941933),(945,3514721),(946,77380587588825184338616521),(948,3383655),(949,3449191),(950,3481959),(953,8892303535410215698568),(955,96718751605150747711701024),(957,9933201460),(958,9445602263833748308143),(960,240188780329855988082560630792),(961,3481969),(962,9445818456959444779215),(965,1148550411231887567),(966,139101174472878),(967,9445872508401713086677),(968,9445872482560169468049),(970,3416445),(971,16980295892),(972,14130714927699797540944),(979,55314112320652390984548368),(980,711647912471830561),(982,139104396026020),(984,5608481308422950846488),(988,34155954870289456265691158),(989,954848891298914397),(993,29319919505384022590332953),(994,61146779990769587233074341389279821870),(995,9335137992516583030937),(999,38385793119740826197688342),(1000,1540300897656692758),(1001,26296424220610443178385433),(1002,5172640915810359568214215003177013),(1003,345764107516461582118808967110381446242440),(1004,38386530966984125631946777),(1008,62870046294216368882516103),(1011,15302557821),(1013,9298113844446847803421),(1014,1139533865390080096),(1022,15237402453789557317663),(1023,1540287703718486089),(1025,16980475965),(1026,2892057),(1027,109960826658825),(1028,232759024105024499357919133704),(1030,12618009843414641926169),(1031,3383639),(1032,3383607),(1033,1265545583910117398),(1034,18740379584583234373206036),(1035,1031443076219084933),(1036,693275741660924309344107044884),(1037,1720444884228038718),(1038,14295400517),(1039,106389641527147772022104089),(1040,8296300304139170904609492060782598),(1041,11437260579116945711126),(1042,28412966746631784064270356),(1043,188574767759422),(1044,11437373174605322559519),(1045,3383679),(1046,38386604753960420403027993),(1047,69824827285535),(1049,972894630990553221),(1050,2109568691251538389290972765929480),(1051,106115691282591),(1052,7969862721992052097160),(1053,119307279958088),(1054,119302649348120),(1055,3210026233039891406868),(1057,118761551241268),(1058,88517129011230),(1059,8215069157965888722086950860898310),(1060,140754468872421),(1061,7674552683927042113669),(1062,148989866000460),(1063,38386973868998526354579500),(1064,3137889),(1065,38387564200849228897583136),(1066,31133418946813199999639584),(1068,1445708813008764960),(1069,64987179143083960426365063),(1070,141295700901952),(1071,31133566520765789206003734),(1072,3416405),(1073,140195316703305),(1075,227055460081734),(1076,3579082731498989207584),(1077,37782510891631169438613533),(1078,240188780329896536974230421536),(1079,106115557081140),(1080,1139516821147476115),(1082,1720444882952658999),(1083,139104395731101),(1084,140204712927420),(1085,117111478493317),(1086,12953534641),(1087,7969952819276588228761),(1088,1013427027301343385),(1089,1085491218744877209),(1090,16980082797),(1091,93089686457302246463143956),(1092,1044941228032983092),(1093,84122639433780),(1094,1153060609002873020),(1095,17281586718732601488915942071385333768),(1096,15369470004),(1097,3320765255823988736044),(1098,117110606028852),(1099,1044961021926613044),(1100,968384434159108228),(1101,140754468479028),(1102,9445881489758954447001),(1103,104465886814343),(1105,7305734894393693896839),(1106,140754468184116),(1107,77378373745313420347080756),(1108,1153060609002676412),(1109,421964592040293783853304787450281098002436),(1110,29319919505397767626555414),(1111,139098758258740),(1112,139102516387892),(1113,38386863053418398359158816),(1114,125906699059252),(1115,4685909879623765975069),(1116,8449622213886123122823),(1117,22065036237469306539098121),(1118,1445725306958438462),(1121,4685909891720205828118),(1122,9445872482559699689625),(1123,1139537709519003701),(1124,28412966746631784332730387),(1125,2089320948200337799179258728742944),(1126,38385793119740826197737504),(1127,7969898751339095335045),(1128,13208440776058034905161),(1129,5152286701149998147341654684778638),(1131,4685864846376472862751),(1132,3449175),(1133,4685968444013859758102),(1134,4685981958111276752969),(1135,38386973801438484025966623),(1136,3449161),(1137,257520848090832965900827885576),(1138,257520848017045989606123896840),(1139,257520848090801439051752808456),(1140,170982581846078),(1141,4685896367175817945126),(1142,1753300),(1144,139100905914420),(1145,122060488827037),(1146,34155733486830477845659665),(1147,11437553318590417379366),(1148,194072325898302),(1149,5152281742740121750094793346826382),(1150,2810167),(1151,103364630306868),(1152,13023694084103609974816),(1153,240188780772618394743259725856),(1154,12987016787981905764384),(1155,1589827299619561545),(1156,1867861),(1157,127006076666023),(1158,29318849481640505665331222),(1159,117108257235078),(1160,257520848017045989605989679112),(1161,125907034923060),(1162,103915527053364),(1163,279807698175895011507852148768),(1164,34156139369260889183625233),(1165,140202430685341),(1166,12617556020),(1167,108313439338637),(1168,279796514173059892656782622737),(1169,240188175608732309326825422865),(1170,240188175866946180767973277704),(1171,1139538264442904740),(1172,1000352269977413357876623441949),(1173,9445746397715132317841),(1175,160950945671164970507236966408),(1176,1265568125979009046),(1177,160950945523554989120541605908),(1178,11437274089914821238809),(1179,14497259541),(1180,1144037465621446861),(1181,117111747322009),(1182,1031443076219043973),(1183,716158662482231443),(1184,959367336615452819),(1185,9445746390018349588637),(1186,279805582297442755326731616278),(1187,62870046267194771252543621),(1188,4868332964281059952614886513688712),(1189,8080520668986331078804),(1190,96718234826099057001496593),(1191,314466089639597932580322852884),(1192,127558718095469),(1193,1720444882482896927),(1194,9445881489757880590388),(1195,7674561691126296838279),(1196,99136086640974748803276808),(1197,62870636662092569238446216),(1199,1616862092798517342),(1200,1031444175932530894),(1201,124828343063657560008220737),(1202,38387490413869084560539692),(1203,968391028141875336),(1204,255041944922882352690147565590),(1205,77380144799408473029337248),(1206,855787295844065437),(1207,103363288014900),(1208,76470978332270053733671060),(1209,69520614194756659920830516),(1210,84627500849890621204365319),(1211,12101532537847171063878),(1212,108202919607636519171989542),(1213,1499238),(1214,210015244132399),(1215,125908376657972),(1216,314470018906806646048475709472),(1217,2576145825245690521095919175467039),(1218,38386604799000266108305439),(1219,792320012706673068033370742801),(1220,8191178623676855869590),(1221,13208332683068834390054),(1222,572004985794191382),(1224,123709353566260),(1225,139101174136884),(1226,1761382),(1227,29319587378422851043532808),(1228,1787959290313760772),(1229,1720444883154198590),(1230,1837530776884428881),(1231,77078355976275195363303572),(1232,120410952949917),(1234,4685909894467307167773),(1235,11437260579666835742739),(1236,1761334),(1237,123709488275589),(1238,67102393472023290447011975),(1239,38387453493340096380002329),(1240,118761551274036),(1241,122609976574111),(1242,1823973793681547270),(1243,197370860912734),(1244,13208440776058035019846),(1245,62871559003799854209179781),(1246,13577871053491706593360),(1248,97019507009774634582351879),(1249,4685909891719199383574),(1250,106390084321065883868069917),(1251,106695562204745587698638856),(1252,11437233557518913232918),(1253,123709353566356),(1254,139101174267956),(1255,85770296107069),(1256,99135754568056224505602065),(1257,117111142981684),(1258,72845418376549429549342860),(1259,140204713058492),(1260,15975173135897138233376),(1261,35392804998560945219720515964933185544),(1262,38387195225417763323830319),(1263,7969961825925885845636),(1264,1860020734723022870),(1265,1824027674583752780),(1266,1783495277937418316),(1267,1842034374364053553),(1268,981902929958609095),(1269,19647332235249631732432918),(1270,117107988676660),(1271,15237582597774652137494),(1272,5132046386948807711423298992128176),(1273,9445746396066468855967),(1274,38386973832963681350451225),(1275,314470925933212750347128668192),(1276,106115556941876),(1277,7564011834922329342097),(1278,140204713058509),(1279,117109666586676),(1280,53198639737299335484866695),(1281,1144046262788169905),(1282,8437762191633267924724018636333078),(1283,959372834509135924),(1284,9445872501802764116100),(1285,1067478469435760772),(1287,3925084978689892163620292624716289338366803972),(1289,119860794867909),(1290,96718677547953526489161745),(1291,72846082630499809720066185),(1292,9445746396066402181280),(1293,76171182140333495109787796),(1295,7969898751338826735668),(1296,1860056472676524094),(1297,139104396083425),(1298,9445746392767330263193),(1299,31435871731111196889497625),(1300,34155733495849772466307094),(1301,96718234826097957221376017),(1303,1860043277261791305),(1304,111225344855152483302383633),(1305,279805582297411222430007156758),(1306,7969898751339229552775),(1307,972864940955279495),(1308,14093884491596093440062),(1311,139103590383789),(1312,1085495068914458676),(1313,1085493418036633764),(1315,12618036868861838041110),(1316,140204712665245),(1317,140754468479133),(1318,314470926191660845255937998928),(1319,1720444884026351671),(1322,123709488275604),(1323,227054990180374),(1324,1540287703248609302),(1325,4095636572967196999684),(1326,1860056470931103766),(1327,34155954825249611298553864),(1328,62871263855893024783581320),(1329,314470925933356882029489668128),(1330,4612122917624860639254),(1331,1540278906014588953),(1332,14497259653),(1333,12987070831176628543513),(1334,84628017354219986402648089),(1335,84628386334138555909193748),(1336,96718751334929271772938265),(1337,96716463893624286150385689),(1338,12544222866020157857817),(1339,38386973864500974041096214),(1340,140754468323380),(1341,12987079847173117173777),(1342,9408924968812025192593),(1343,28412966823206172338888711),(1344,72844237712862870622011528),(1346,8301741982433502363700),(1348,968384431072133268),(1349,9445881514501254660255),(1350,1139543212447015076),(1351,314466089898014497342797111321),(1352,39881383628527908515178591336019402887),(1354,720660063086346385),(1355,716156463458975889),(1356,1035927981732978822),(1357,14093884491596093202487),(1358,1080994217999245484),(1360,10268852361),(1362,125908511531209),(1363,118211795853513),(1364,123709353599129),(1365,118211795460249),(1366,118211795427380),(1367,7121289985950399856799),(1368,117111478526105),(1370,8855504620655411175476),(1371,9445818456959042052255),(1372,96716463925156082155233305),(1373,869281050081304628),(1374,96723436807926743314980889),(1375,11806208974138932191257),(1376,139103321989172),(1377,15237582624166085582921),(1378,1044941228905644168),(1379,8301967165713808564359),(1380,140202833830042),(1381,1153061706366836926),(1382,118761551700173),(1383,11437553318590484504598),(1384,111225344864159680946511889),(1385,1135039063399170237),(1386,2695489),(1387,15680241429891399680048),(1388,1720444884026400823),(1389,38387453493361538668937248),(1390,1396198901773959223),(1391,72845344589573134576918664),(1392,96717644530288698296041501),(1393,65289927291497307480203399),(1394,240188176125227632593824112665),(1395,123709353959572),(1396,125904350240820),(1397,72846340934460285912645768),(1399,8301940157310452310151),(1400,140204713058533),(1401,140204713017569),(1402,117108995465268),(1403,972885831676248197),(1404,86321663098932),(1405,2064469),(1407,84122639843380),(1408,1144046262788145329),(1409,77380144799409571802374301),(1410,2576175538829759688598220207218732),(1411,108209708009455643145977862),(1412,139104060031133),(1413,9335137992517187469517),(1414,972865490711109768),(1415,42207877518690417524345286283314208908),(1416,999917878961578119),(1417,140754468462766),(1418,712789),(1419,12986944728737324982289),(1420,554661822953339893131590664337),(1423,1860056470931382303),(1424,279805884528888644087987830792),(1426,572004985794191385),(1427,1153027620096696473),(1428,846766900167876660),(1429,1085491219885859020),(1430,86869942132791),(1431,1736791),(1432,12986944727637813633041),(1433,7121289985950399848601),(1434,959350843269759108),(1437,31132533331943280693420039),(1438,4685909891719199383577),(1439,1153045214162182304),(1440,12987070831176427577376),(1441,972865490711117957),(1443,9335137996365679403184),(1444,77078356133923176916386005),(1446,12618036865012607426579),(1447,277313379838514083846355468292),(1448,13208337187765825708079),(1449,13208364209366677250121),(1452,194069641347094),(1453,104465886863495),(1454,7969961801733610037300),(1455,8301994206003068993669),(1456,1867901),(1457,2064612),(1458,117110941622324),(1459,29319845718415974894657558),(1460,2064485),(1461,314470925933356875430741934111),(1463,123709488275652),(1465,123709689569425),(1467,1585320401457225760),(1468,119311306506264),(1470,12987016787980898795549),(1471,1783478785128718412),(1472,12986944719391476154397),(1473,9445602257236141539471),(1474,125908377215129),(1475,7969952794534355206277),(1476,314470925933311835586848563217),(1477,1000352269977413360075713994784),(1478,1540282755446136851),(1480,15200626076827186176032),(1481,1950092727270432806),(1482,8302007711304795758728),(1483,1842007985816510510),(1484,37782252628212986168188974),(1485,38387564200849228427616281),(1486,38387453493357689371549721),(1487,9445818456959042035872),(1488,17282053273581863058021672398012809241),(1489,53174799185879753336284697128371142662),(1490,7969714099905612619911),(1491,8302007728900605681798),(1492,8302003224201131196575),(1493,1720444884026400827),(1496,1860056472676524126),(1497,118761551274131),(1498,1819524072808636460),(1499,77078356079871730688172084),(1501,1031443076219117701),(1502,7268863929742976516229),(1503,1787976884513071108),(1504,7969952790685863182469),(1506,139103321989308),(1507,240188175866946180767973294100),(1508,111225344855152482161532945),(1509,139098758209588),(1510,59847953106111429574983815),(1512,11437373172956122243091),(1513,1819489987813892140),(1514,38387453349227657217417241),(1515,7969709596305851031604),(1516,139101174472881),(1517,111225344864159681416372293),(1518,1499262),(1519,117111746887813),(1520,77078356138423473579130932),(1521,1860056471401144375),(1522,59243416400319521383055493),(1523,1044945627421900945),(1524,1819489987679658030),(1525,1013428673683030161),(1526,76470424862388899495944325),(1527,53199193144132843315757192),(1528,140754468323485),(1530,76473413554704755757129876),(1531,68916298890444174362026125),(1532,105015642783903),(1533,123323420617480157859676189),(1534,1044961020584706100),(1535,255041944922841821393214185492),(1536,1031434828539559988),(1537,279803768797969806450428936209),(1538,4685896367175817945110),(1539,139103321989279),(1540,792729752691744903),(1541,72844274660405758038933557),(1542,100617059295382),(1543,56826413324834500674486412),(1544,111225344864159682556985361),(1545,53171411966534631483958987171005988893),(1546,279803768539683864220835176479),(1547,9335137992516180377759),(1548,7969817682696907849860),(1549,1787969185918369801),(1550,8302007711304795758740),(1551,100615985488004),(1552,139103792046253),(1553,86867928424477),(1554,87421443301508),(1555,1139541013222342862),(1556,123710025072799),(1557,77078356133923176915927199),(1558,84122438541444),(1561,91819019935876),(1562,84122438541446),(1563,139104396026081),(1564,12483698833),(1565,34155733495837677100400657),(1566,1892406),(1567,131406270963916),(1568,140754468774093),(1569,11437553318590417379350),(1570,1000352269977413361175225606176),(1571,93089501971846009131704325),(1572,12987079838375883300889),(1573,96718751551107551914565649),(1574,131956697014345),(1575,1139537714687254580),(1576,139104395731118),(1577,77077212143019243320066193),(1578,8264713364303875072073),(1579,959370085729984564),(1580,67102135271650004401569934),(1582,6456765792650860642348),(1583,77380587588826834210062496),(1584,7084410015748688412725),(1586,15237474523479364001817),(1588,84627500890423567606513681),(1589,1148549311250399407),(1590,9408979020803646677149),(1591,557121078272726585324201902213),(1592,67103020796430335752716433),(1593,1013427027905290373),(1594,512564606734553706001419346056),(1595,1139536614101983396),(1596,1842001386330562566),(1597,4685909894469454659606),(1599,1720514701471260703),(1601,1000352270494138369670742736928),(1602,127558718496901),(1603,1026935627428962436),(1604,117108525670534),(1607,1080994217999040589),(1608,15237582615368918556697),(1609,1860034479557697561),(1610,19647295278696244109811718),(1611,170982581715006),(1612,12618036868861837647879),(1613,9445746394416664535197),(1615,140754468429876),(1616,141304224686144),(1617,71115989909630995768160382484790640669),(1618,1000352268206512416001020395549),(1620,130870906009264021897150496),(1621,959361289100099725),(1623,980554901272057150759902642205),(1624,125908376780933),(1625,8302034751047790207121),(1626,117107921174552),(1627,12986944728737727979552),(1628,12617996332615759814681),(1629,7933005281333752307848),(1630,314466089934835922396606816260),(1631,117108995416116),(1632,1540284404982276118),(1633,84628017399257081986621460),(1634,84931650928313030515466272),(1635,8032148673971773452304461754515488),(1636,968358042658816132),(1637,88859811125189551979700247),(1638,3579078225696647258134),(1639,53174799136362152023168940810149502998),(1640,38386973864497125548875801),(1641,4685909887870237401113),(1642,9445746395516713312401),(1643,64382900669196034236358789),(1645,999919528296751238),(1646,1860056472474886199),(1647,12986944724889437282336),(1648,792374714829082662683344609305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717947,get4 s2717947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c3c6862705a9 0xc5c17e8bc5079a 0xb5611181e7065e 0xb544d5830709dd) (w 0x15e4240847f08f6 0x2cfc1178a250646 0x1efa16ac0e10d02 0xb5426b430781da)) (q (w 0xeac3c6887885ab 0x205442283970ff6 0x8bc11182fd060e 0xc5c1df856d03ce) (w 0x15fa117c2d509e2 0x1fec1c185591596 0x223a17ec82d0fa6 0x2dcc2d787af100e))) (q (q (w 0x305c2bf87f7091e 0x101c17e87cd1852 0x1efc09a80390fea 0x114416187e30fde) (w 0x13c43408a2508aa 0x24aa117c22f05aa 0x201c52f42fd8ab6 0x250c3fb848f16e6)) (q (w 0x20bc3fa87cd10ee 0x1fbc3fd81350072 0xb0c1178a490fc6 0x1a04512845508a2) (w 0x1fba01cc2d509e2 0xc1a117c7e3148e 0x1ed434080391496 0x1e5a01cc681144a)))) (q (q (q (w 0xe43da82d58242 0xc8e01c8796860f 0x79c0f8892b0f5d 0x19143fd81870fb2) (w 0x1a0419185530fd2 0x6e201cc3070072 0x115a0c3c6811092 0x24c40f441f18a9a)) (q (w 0xcbc09a8c070f9a 0x1f8c3da87bf0fea 0x292c3f788c70586 0x4b40b441e98d02) (w 0x1fec3e687b5100e 0x2d240f3822301c2 0x258466a8c5f09ae 0x1a040f484f10842))) (q (q (w 0x5dc0c380390586 0x2920f4c2d502d3 0xa9c17d84d70202 0x160c40b8acd098e) (w 0x1e340f484ff18be 0x8d45e2836506ee 0x1a0401c818702d2 0xc4a01ccac10586)) (q (w 0x16c64a40a5849a 0x5c455c8a7112fa 0x1b1438d87a31986 0x4d438588110e1a) (w 0xc840ff838d0662 0x172c0098a5a82d3 0x1b043c1832517a2 0x204441584771586))))) (q (q (q (q (w 0x1c7c39089c11042 0xe3419881350e36 0x22c40b487be830f 0x1fec09a8331071a) (w 0xe7c3f787b50fbe 0xe432e86730f2e 0x7fc0c38ab882d3 0x1fec3fb87bf071a)) (q (w 0x61e3da87df0fe6 0xe343e683e10ff5 0x1f320f4cab9157e 0x88e40883e10e76) (w 0x4d411189ef0ff5 0x7a438d87f70662 0xb320f4c7f7068e 0x30aa111c71b18ca))) (q (q (w 0x28ac3e687af0442 0xe40c38223157e 0x1ed40f486170662 0x5a41be83470f7e) (w 0x5a63f780390fbe 0x5a60b489910f2d 0x61e4fe878b08ad 0x1efa0f4c21d0f8d)) (q (w 0x12dc64d813512d2 0x2adc0f484570f6a 0xc2c41787f50f9a 0x19f438c81870ff6) (w 0x5a20c3c4270ada 0x177431841698372 0x6d459f8c268447 0x1cf20dac67315e6)))) (q (q (q (w 0x1f544c842c3826a 0x6d42f082290ea6 0x2b0c3fa41b595e6 0xb8c5f587ae85ab) (w 0xa9c155865e860f 0xa9e06580c30972 0x36e19681ed01b5 0x28da155cbe30e35)) (q (w 0x1fc4191c7af09fe 0x40400682070406 0x2444580db0f9a 0x1e5c088810d0f7e) (w 0x2b0c3fb432589be 0xc2c27f81870fea 0x20ac43a853d0fe2 0x1fec1c683c50e36))) (q (q (w 0x1e5c08687bf06a2 0x24445832d09be 0x6d40b44187864a 0x10ba0dac79709fe) (w 0x6c00a81b10ade 0x2e045bf8bbf003e 0x23843b187ff110e 0x1c8c40786cf0dfe)) (q (w 0xf1438d871d0e3e 0x101c196835113d6 0x224c1208bbe802b 0x139c3ff853516fe) (w 0x1d8c4438b8119be 0x1c74391880f0dfe 0xe2420383510e36 0x19ba00dc015070a)))))) (q (q (q (q (q (w 0x16bc2f587f70ce2 0x139c18e85a10b4a 0x1da44078383080e 0x203c3ff80150a66) (w 0x224c28d88688483 0x1d6c1478b8119be 0xe1400d82410dfa 0xcb420380150712)) (q (w 0x6e10c8a90802b 0x222c07080150599 0x1e5c08687bf0012 0x61c0da87f1064a) (w 0x316200ac4df077e 0x255c04b808f1272 0x123c03282190146 0x1f3402e85750f5e))) (q (q (w 0x137c3fd80310a7a 0x1fc439b87bf06a2 0x1d6c517897a812f 0x1fec04b853d030f) (w 0x40400687f10c8e 0x1f74004888b021a 0x137c3cb8111002a 0xb5c1dd8c0a812f)) (q (w 0x1c6c1e3889f04d6 0x1f340bc8391163e 0x341df81e90f8e 0x4343df83510202) (w 0x1e5c08880150fba 0x222c04b87fb09be 0x843e641798012 0x5e43fb88dd0a92)))) (q (q (q (w 0x343fd830b0fea 0x2444581110202 0x1e5c04b84ff0ada 0x543ee864709be) (w 0x1fc419187cc802b 0x5410381ed0406 0x43408087bf001a 0x5626f87970222)) (q (w 0x8626f87971396 0x159c006847d1095 0x76c0f181970326 0x309400a8bec812f) (w 0x9c54084c482f3 0x136c22a8453123e 0x9e14482850342 0x48c62989c30ff5))) (q (q (w 0x65e10c81490fba 0x29dc3fd8bdf0ac1 0x109c01381970a66 0x50409180150f2e) (w 0x1c40a487dd09be 0x86401087f1184a 0x32aa013c0a902f2 0x12ec37741418112)) (q (w 0x3344ea81d703b2 0x65e18281410186 0x7820a0c1411849 0xbdc54e865f0682) (w 0x11f426d83fb1872 0x1e5c05589470186 0x686038821909be 0x251c0eb81d90a29))))) (q (q (q (q (w 0x136c1fc8457098a 0x65c0a081a10432 0x1c40108179004e 0x543cb84270432) (w 0x26e200ac4df184a 0xe5c40a402192be 0x32013c1f5025a 0x303448a88ff123a)) (q (w 0x4543bd407196b6 0x32038c071183e 0x30c0a0c07300ce 0x45c66b40c385ae) (w 0x52c00a87ee822f 0x1e5c55887e2802b 0x2c1a0a5c14b002a 0x242c5fe41798dc2))) (q (q (w 0x16e444485b91226 0x1eec3f587c0832f 0x128c10285768343 0x13e411a8b42836b) (w 0x1fbc32d87fa83af 0x13e44c687ee83b3 0x17c4cc8cae83c3 0x1d8c0b9816d1702)) (q (w 0x1e6433442058d8a 0x17b447483208483 0x17b466e871a863b 0xc962508bc88647) (w 0x1fc219fc21918e1 0x75e3f7810f03ae 0x13e411a8b5d0019 0xd964fc8312868b)))) (q (q (q (w 0x1fbc0eb83450fe1 0xd16035818283af 0xc9c2008ae30885 0x1b60368417000e) (w 0x1fc411a84f90689 0x75e3f781d7029e 0xc42193c10b06c9 0x3fc4c9434581fe)) (q (w 0x95e12b8b2886cb 0x27e411388a71575 0x15b434281a10216 0x9d413785c68343) (w 0x1ac59982471112 0x2946648a88844f 0x1b42b484ee8743 0x43c0ba800d1132))) (q (q (w 0x20c65d83a10462 0xdc45b284fb057e 0xff4156406d86ca 0x2ccc11382470bc6) (w 0x1b45b1417586e2 0x1b62b680831802 0x21ba113cb650fcd 0x1f3410d8b2703d6)) (q (w 0x1f740cb8973134a 0x1a143268aa10f7e 0x2ba412783270ff6 0x1b42b68651044e) (w 0x2daa0cbc7ef03ae 0x1efc0ba87cd03de 0x1fd443e8327001a 0x313c489824f04ae))))))) (q (q (q (q (q (q (w 0x12745b2836506e2 0x1f7448487f70fc6 0x1fe43f487fb0c9a 0x75c0368b65032e) (w 0x22bc3df406d8fde 0x6845b287e90a42 0x1b60eb8b6500da 0x93c2e08aa104fd)) (q (w 0xc0c3f4890915d2 0x3322036cb6500da 0x19140364145828a 0x8c45d2406d8fde) (w 0x3461289ac82eb 0x6861748c08832f 0x269204dc6d90135 0x1f743e687bf0a4e))) (q (q (w 0x7ae5b287e883af 0x1fca036cb1500d9 0x1b40f542278006 0xa1412c81a080db) (w 0x328438c41a180da 0x19641e8865e83d7 0x17b42d78a4c84af 0x95c2e485d70fee)) (q (w 0x1fec3f184d507fe 0x19142b4863b0ff2 0x19243fa806d0a66 0x1fc43f1849f0176) (w 0x5d43d78183046a 0x162413d4327829e 0x135412b8a0b0b0e 0xc9c09e863b0ff2)))) (q (q (q (w 0xc9e0a7818300da 0x1fdc42d825b08c1 0x5d40d08c51016a 0x18ec3fc8b850fe6) (w 0x8d43f880bb0f9a 0x1fec277806d0306 0x53c4b388990c8a 0x26a432483270fea)) (q (w 0x2a9c66d89e8816b 0x1d43fb40bb882e 0x325c41140758ff6 0x6862d787f482eb) (w 0x1eda193c4fd1065 0x1f321b2c20703f6 0x1eba1d0c7bf03da 0x19603287bf0406))) (q (q (w 0x80c3d780a31145 0x1ad420e80650f7e 0x79c563864b15de 0x1eba032c3a10292) (w 0x2bfc3df8203152e 0x1961d0814900ca 0xa8624682a117f1 0x34012c0250621)) (q (w 0x524542893f0542 0x1f321d0c0650216 0xe8403e87af03ee 0x1f340f087fa874f) (w 0xe9c0bd81850246 0x79c032810b0742 0x1ea42c840658c8e 0x34087877a83c3))))) (q (q (q (q (w 0x5ea1d0c14d0286 0xe840f3810f004a 0xa8449f800c804b 0xeae085817b074f) (w 0x1ef41018a970f55 0x79c1d080250756 0x1fb457d420380ca 0x80c089864d0fca)) (q (w 0x1efa101c0650f96 0x1e9a1d5c2070216 0x80c1d5820f040e 0xecc0548096876b) (w 0x27fc3e687af0542 0x5ec107806509ea 0x80c1d581e702fe 0x25e1da86470742))) (q (q (w 0x782150c64d1631 0xed404b82a1074e 0x79c10183ab02f6 0x9601283a100ca) (w 0x7843de810b1529 0x940e481ed03f6 0x960f380650742 0x115c0db84b90fc1)) (q (w 0xca4022854f03b6 0x2fe2032c0a30aa2 0x31bc0df40978d3e 0x1ed20dbc08712de) (w 0x6fe01287f1041a 0x6da0f0c3b300e1 0x78448a8c1f022a 0x1f340f987b4822b)))) (q (q (q (w 0x79c0df8115036f 0x1dec0064115804a 0x1ecc0ab81530f62 0x69401287a503ee) (w 0x8243d74153822a 0x45608a815303c3 0x54e01281e10f69 0x320f0c0250f69)) (q (w 0x2fe448a825311fe 0xc3a038c0710766 0xcac24680650582 0x28c0ee8b73012e) (w 0x7840f987cd00e2 0x79c0df811502a6 0x1efc0ff87b480cb 0x25e123830c80e3))) (q (q (w 0x96012806500e1 0x14aa032c67d1151 0x158c20d411588b6 0x6fe2d585ee82a7) (w 0xbf20eec67708d1 0x13fc5d341e18442 0x7ce0f98a728407 0x2432129c0d913e1)) (q (w 0x2b402742a1871a 0x2b616782ee809f 0x6b20fbc1f7130d 0x128c60141ad81ee) (w 0xb3e10984a48583 0x9f2177c5190a71 0x17042c742fd8606 0xca64be8698861f)))))) (q (q (q (q (q (w 0x3321d0c08304f5 0xe9e04482f700e6 0x2a3a1d5c5c10c5d 0xbb414543b38a86) (w 0x328444643b585f2 0x1c2808424879b 0xf460418772879f 0x1f8c3f784071971)) (q (w 0x7c62a981f087c3 0xfbe2ec83f70b25 0x1f8c3d7880712b1 0xfde2038c9287e3) (w 0x28aa192c5c90649 0xff63d783f115aa 0x1f7429981230d29 0x101c53387ff14b2))) (q (q (w 0x1fec4c187cc8803 0x9d43238c1f05ae 0x105e135848d0656 0x10606680410191) (w 0x5fa064c5b90b19 0x1dc5af441b8202 0x60c0a6800c883b 0x50c20d414d961a)) (q (w 0x1074616814c8837 0x2d603580b4883b 0x9e2212c07d0305 0x9bc2d3443985ae) (w 0x93457a443b8832 0x5fc03e823c887f 0x1dc5e044438302 0x111e2dc8c84888b)))) (q (q (q (w 0x114e277862103c5 0x53205ac0070169 0x93c57a445b970e 0x29608780a488c3) (w 0x9ea087c30515bd 0x9fa231c27f1532 0x2bc00642f985f2 0x77c0f18193032a)) (q (w 0x9b42dd827c815f 0x9b60338a00832b 0xe3e1c785f90cd1 0x2312234cb4d1835) (w 0x9ac17e44778606 0x9fa17ec06f0b8a 0x99c022828b048e 0xf5410d83bc808b))) (q (q (w 0x1e121bac37507ba 0x8dc4aa43bd8aa6 0x1206133808488ff 0x115a241c04504ed) (w 0x106c20e4489973e 0x122211ac4ff046a 0x106e278896b1432 0x92c04582f70559)) (q (w 0x9ac03382748497 0x12261628c44883b 0x113a04bc37b012d 0x2e5c227437b93ce) (w 0xa561488294894b 0x9fa244c9a70911 0xd9c1768483186a 0xd142e0810b02c2))))) (q (q (q (q (w 0x29c22b410b849e 0x29e02080cb011a 0x2ac22b416196e6 0x12e61718c108157) (w 0x8a404188cf0299 0x178c125414d8a06 0xbe612382f88497 0x195221cc25b0871)) (q (w 0x118a25dc7390b9e 0x47a028c27b00a2 0x119c262411f8602 0x22c06682a5055a) (w 0x22c17b80cc88cf 0x9a413e44d98426 0x2b4a271c5bb05da 0x178457944e588d6))) (q (q (w 0x13b633988a489cf 0x9b207dc06101f5 0x45c22b800d011a 0x93c2e08278822f) (w 0x124021894889eb 0x1263a78ba28087 0x112e2e280830895 0x32a23bc67f08ed)) (q (w 0x2ae1098adf0156 0x115a178c21b05e1 0xc1456f80ab095e 0xab62f282ac8157) (w 0x224a28cc2650f19 0x11021ccc9650732 0xec405744418a82 0xa3a294c0870116)))) (q (q (q (w 0x2aa147c7250e0a 0x14ae02a80ab8426 0x26043d182b11725 0xcb42a085fb0cda) (w 0x14ac3d74539871a 0x2b6a295cc6902e6 0x152e2a084910bee 0xdac3f985d70cbd)) (q (w 0x15460788b4e8a9f 0xf2402e852b069e 0x1b1c3b187cd078a 0x1e8436b81270e4a) (w 0x14444ee81750f46 0x185c28685371336 0xccc1068b3b071a 0x34c07d45598fc6))) (q (q (w 0x9c46f88e3069e 0xccc10685430062 0x1c9440183c4804f 0x12bc3d789d10e66) (w 0x268422b86090756 0xabc17680270f9a 0x18fc3f985d70a9e 0x1b9c3a8845908ba)) (q (w 0x19443fa854b0ab2 0x185c199820d034a 0xe3455587b50fc6 0x19043f486450ff6) (w 0x15d45cb8900804f 0x150424885390eaa 0xeae1c686e70a5e 0x1741a782b10aa1)))))))) (q (q (q (q (q (q (q (w 0x1f341e283c90a56 0x4c439286c70ec6 0x1e8c3d086d7024e 0x266c288817511d6) (w 0xccc106850d0a6e 0x5d61c687e30c2e 0x276a013c649004d 0x1f8c3d78807093e)) (q (w 0x9e01389a88a1b 0x199a297c0030371 0x15042ba875b1056 0x1f744bd84918922) (w 0x33421d5c3ab0dce 0x238421745398a86 0x23341e285990e3e 0x12bc4038803071a))) (q (q (w 0x175c17686090c5e 0x1fd42d687f30a9e 0x1fec55587b50666 0x16a429787e30c8a) (w 0x1f3432489a108ae 0x19143fd838d0a72 0x26a455587b5041a 0x1f8c22c845d092e)) (q (w 0x19043f4852f004e 0xeac0ba89a8804f 0x1fec29787e3004e 0x8340d286510c8a) (w 0x1fa455587b50666 0xf8c4d440278c82 0x1ed432487e30fea 0x1fdc32087e91556)))) (q (q (q (w 0x1e3a0bac0b1004e 0x1a2c0ba800309e6 0x1fa401380b10cc6 0x9e320856d077e) (w 0x81c11582050e45 0x3b419989a902eb 0x19143fd83510fc6 0xeae26f8b790f7e)) (q (w 0x17041f1c23f1519 0x18fc37f87f3110e 0x1f74196822b0e3a 0x12be07083510c9a) (w 0x135a29cc6f30371 0x19143fd83ab095e 0x2ec4ef43ab8f7e 0x13cc5538a691366))) (q (q (w 0x22dc3e683ab0177 0xeae3df86450ff6 0x1f7419683230455 0xc8e3fa83510c9a) (w 0xeac3fb80b10c92 0x1f8a1d5c7e90f7e 0x1fd40d085ab044e 0xeaa257c649044f)) (q (w 0x9e01387bf0a42 0x8aa1d5c35117a9 0xaae1a8832d0556 0x2882013c02702a1) (w 0xdfc12544f3871a 0x3401684668497 0x71413681930282 0xdfc14282130d1a))))) (q (q (q (q (w 0x106a0c9c08b05ee 0x2954151867d0376 0x2ea44d08b728377 0x7163f481e7036e) (w 0x1c6c62587af188a 0x19343ee84f3071a 0x1fdc39386490fea 0x19140dd844d0ff6)) (q (w 0x1ed419981a50ca2 0x54401387f10fd2 0x19dc0d984568377 0x6ea0eec21703ba) (w 0x1f408741bb8c82 0x6ec5558176821f 0x9b61dd8c608377 0x1f341c883331165))) (q (q (w 0x14cc2aa85570ff6 0x1efc3da807106a2 0x10841de84568547 0x5441bfc67d1616) (w 0x9c3f881bb0546 0xa8c27881768547 0xeaa151c0270fe2 0x19243ee87f50bda)) (q (w 0xeae3df87b50c9a 0x2c415187f70376 0x7c42ee8a228547 0x2dba0f8c4f906fe) (w 0x8cc21243bd8a72 0x154c1de8176884b 0xa9c3d743bd8a9a 0xf0c56881e705ae)))) (q (q (q (w 0x17b438d877f078a 0xcb41c684f30c42 0x1f7427787f5044e 0x1f8c0a78b110c92) (w 0x364101864d1356 0x1fdc27c83510fd2 0x7c63df81f1077a 0xa8c0dd82038c82)) (q (w 0x2c40a880270fe2 0x6ee1758bee804f 0x1df2120c5ed0481 0xea41ec42a385d2) (w 0x334c3e642a7842a 0xa8c3ee82a7077b 0x1f8c17487f7093a 0xddc0018bf1079a))) (q (q (w 0xa9e01381b90fbe 0xf0e6448cb10019 0xf3641b8c75022d 0x178441b89b3015d) (w 0x1c0ac865f147e 0xddc10a87070786 0x1f7c32687dd077a 0x1fdc00187e3093a)) (q (w 0x1fc401382a71942 0x5040c983cc854f 0xddc38389a10602 0x2ef426d43c3842a) (w 0x6e21e6cc89001a 0x328442442a7854e 0x7e00f83ea87b3 0x199418f8ccb1045)))))) (q (q (q (q (q (w 0x278c2ea86e10bda 0x17d42ea431f8a82 0xb9218fc541063e 0x331c39c83950be6) (w 0x184363816d1332 0x1e041c9876700be 0xc7e24e831f0aea 0xe5605488710515)) (q (w 0x1e1c3d084af063d 0x80432882050e16 0x1f8c3fb858501da 0x1f7419787f10006) (w 0x1efc28d85250c9a 0x9c1ec87f1054e 0x5dc05887b50372 0x1a9c26c83948007))) (q (q (w 0x1ebc24983010e2e 0x123c24e84a30fc6 0x18f43f442a7842a 0xe0018150863f) (w 0xe5660d899902e1 0x1f8c3d7880711cd 0xe41dc87dc87d7 0x15342a984b08773)) (q (w 0x12be1dc8150889b 0xc01384b18fbe 0x29a405a8b348007 0x137c3f48b79196a) (w 0x1f7c32080b582ce 0xb92001c003004e 0x2d443638a4f0966 0x1d9c3c387a10ede)))) (q (q (q (w 0x17b44828205122e 0x127419780ed0402 0x19143fd852f0fc6 0x89c3fa83bf0006) (w 0x5dc3df89a90fee 0x9e32487f10f6a 0x82c15b89c71221 0x5641e187af100e)) (q (w 0x2ec38387e3079a 0x26bc3e68215054e 0xc3fa82270bda 0x29243fd83770fee) (w 0x26a4324832f0fe2 0x5443da802702ee 0xefc1ec81b8804f 0xf0e1df83d885cb))) (q (q (w 0xf361f3805f132d 0xf521f3c2e502a1 0x9a1eac32b0a32 0x127c492402787ce) (w 0xf9e3f187af100e 0x17c1628bd31889 0xa3c0b98975024e 0x1c9424e820d178e)) (q (w 0xa3e40f87670d8e 0xe3462181310911 0x1c9438680f10162 0xa3c106881f0ece) (w 0x1f7c37c87f70fc6 0x5da147c0030fe2 0x1ed414784898a5e 0x35445d428f804e))))) (q (q (q (q (w 0x2f1c0b982b3067a 0x2b8467081af0796 0xace106835101da 0x158c08b82eb17e1) (w 0x84c4d0819302b6 0x33c09287cd02a2 0x198c140868b058a 0x1d9c392820d0df2)) (q (w 0x1fc43fb87e3103e 0x17c5ee80030fbe 0xf9c5e38173006e 0x1b5415987bf041a) (w 0x1d9c39286c70e0a 0x1f8c3fb849d103e 0xc3f887df0df2 0x89c223800c822f))) (q (q (w 0x16c459089410fe6 0x5c4095803f0f9a 0x63a01fc03500b6 0x39401f82c50502) (w 0x1f74106811701e2 0x1c1436a82b30f7e 0x207c3b387250d8e 0x1be43f187f7093a)) (q (w 0x5dc00187f10fbe 0x1ed4013828f0912 0x1be40ba80b0807f 0x1efc07687df06a2) (w 0x2e0442741178f6a 0x1d9c6708ae10ae6 0x1b1436386ff0e46 0x4961a8820d0d7e)))) (q (q (q (w 0x2b841e583870651 0x20ac380871d19c2 0x6bc36686d10d9e 0xdc02f813f01aa) (w 0x22dc09286bb02e6 0x3b44918351041a 0x185c00184df0162 0x1efc08b86f90fbe)) (q (w 0xfc3f887b5004e 0x125c25240378fc6 0x29c42bb85710562 0x1d9c47b899b078a) (w 0x1b1c408882b0e46 0xe3410686bd0d8a 0x1d8c24b857681ab 0x240c4cc872313ca))) (q (q (w 0xe3410689eb078a 0x125c62e868c822f 0x15dc2b887af0a6e 0x8a092cb310ae6) (w 0x310c47b897d0262 0x1c94386882b14e2 0xd2409287670eb6 0x3c40728117069e)) (q (w 0x1fe44d0852b01c2 0xecc3e680d50c76 0x1be4058820d0006 0x26a43f187f10fbe) (w 0x1ed4013803f006e 0x8e2d181b88007 0xfc001802782ee 0xde3ef84af0007))))))) (q (q (q (q (q (q (w 0xfe3fb80b10756 0xf1424789bd1005 0x312c3d781c51966 0x17b4279871b0efe) (w 0x19241c687f50342 0x11343fd864d0fba 0xccc3f484f10c8a 0xc3fb87b5006e)) (q (w 0x6e43f1803f0c82 0x11341bf403782a2 0xc0bb803f89e2 0xde0dc8151006e) (w 0x10845a389e904a5 0x5da06ac4f70cfa 0xe001803701b2 0x190400180b50fbd))) (q (q (w 0x2d60808aa0806f 0x1fdc3f883230161 0xde32480370f7e 0x3c6001812102a1) (w 0x1fa2090c30104e9 0x1f7a092c641046a 0x80c3fc40f181e2 0x2c400180370c76)) (q (w 0xb9401bc03701e2 0x2b2078c1510fbe 0x5ec13a878d005a 0x1f418a84bd07ba) (w 0xc22016c3030462 0x8ac38e86ff07c6 0xf2056c32d06a2 0x2b201ec0e901ee)))) (q (q (q (w 0xf431f87f30b82 0x233438d825f1022 0x1fec45b838d0456 0xc0b384df0c8a) (w 0x81c1968351006e 0x3c431d87f90f7e 0x19140f887fa806f 0x5dc0a884cf0006)) (q (w 0x1fd401b87f101e2 0x2a8201bc6491352 0xf60c1817f01fa 0xdc0018aab0fd1) (w 0x10441e840038c82 0xa2a01bc4fb094e 0x2b60dd836b181e 0xdac17b824908cd))) (q (q (w 0x3c604381bb015a 0x8aa07ec1530019 0x9c413f412b86a2 0x231c0a8413f84ee) (w 0xee462a87f482b7 0x63e00187ef118e 0x8629e840d0041 0x1f8a0d7c52f0f2d)) (q (w 0x1fe43cb81c58a5e 0x1fe43ef818f0006 0x1c20c7c7fb0fee 0x1c9434e82810802) (w 0x2ed43b8876f051a 0xc3f7881b11a2 0x2f920f8c7b50666 0x307c64483fb04a2))))) (q (q (q (q (w 0x55e4a0814102ae 0x55e0ab824b0d29 0xdec0c581f10f5d 0x1f340c785ed1756) (w 0x23742a386eb0a92 0x1fd43fb87b50fc6 0xc3f787f9118e 0x55c038418b8ff6)) (q (w 0x1c94470828107e2 0xccc0c587a30f3a 0xb0c3ee8533080e 0x1f340c78797044e) (w 0x23742a386eb0a92 0x1fd43fb87b50fc6 0xc3f787f9118e 0x177a0abc7f30ff6))) (q (q (w 0x1da4398877f17b6 0x55c2ce84990ede 0x1e5c11384070bda 0x1fe446387f50fc6) (w 0xc3f787f70ff6 0xc0d741578c7e 0x7120abc7f902ae 0x1fd40ab854511ba)) (q (w 0x1fdc3fc88c70f2e 0x18ec00187ef0ff6 0x1af4407846882af 0x1f0c40c883516fe) (w 0x804203832f026a 0x1fbc292839d01da 0x12740018a490f7e 0x62e3f183b90fe2)))) (q (q (q (w 0x20343ee87910f99 0x201c363880f14da 0x241447287670eb6 0x101c100849d0316) (w 0x1fd411387bf0fe2 0x231c3cb8a490772 0x1fdc3f787f910ba 0x1f8c3ef81570cc6)) (q (w 0xfaa0c5c7b50006 0x62a0c7c7af0416 0x56c3f7418b8c76 0x7163fa81af8006) (w 0x62a0f8c1bd0fd1 0x24dc537418b8912 0x1b9c4bb87330d8e 0x207a101c2c7026a))) (q (q (w 0x25a429a820316b2 0x1f8c2848945080e 0x4d43fa87b90ada 0x1ed40c5820d0fba) (w 0x1fe43cb82270fde 0x14bc0d787f70006 0x18ec00187f90f2e 0x113c63c88248407)) (q (w 0x80a115ca7f080a 0x31aa101c1570c8e 0x1efc5f884e71236 0x1fbc09a896902d2) (w 0x1d641d88a8b0006 0x13f43b242518ce6 0x5bc3e682510fc6 0x1fbc3398879068e)))))) (q (q (q (q (q (w 0x1ed40e281510006 0x1fc40ab818b0fba 0x55e0ab86470406 0x2cba0b7c6a30795) (w 0x55e00187ef02ae 0xcbc3d787910fb9 0x1f8c45684eb093e 0xee43f880030fde)) (q (w 0x19e44fe84568317 0x8040c5853d0ff6 0x14243df81eb01da 0x32841dc88770fe2) (w 0x55c3da80030fde 0x1fd420381510fbe 0x62e3f180030fde 0x71622884ab1285))) (q (q (w 0x62e0bb81af0315 0x5441818ca107a9 0x1f741d2812302ae 0x1f7c3da818b026a) (w 0x55c01180030fde 0x5e20c5c6410fd2 0x22b466686eb0856 0x16c2038b81080a)) (q (w 0x4bc0768a6d02d6 0x1f3429f87b503ea 0x5ae00187ef0316 0x235c3fd8a4902a1) (w 0x62c3e687b5065e 0x1f7c00187ef080e 0xddc1518bf082f3 0x5e43ee81511942)))) (q (q (q (w 0x1f7c0ab816b0f7e 0x203c363876d0eb6 0x1fd41f0874d0e92 0x62c3e6853f0f6a) (w 0x56c00187e30fde 0x55a0b5c0030fde 0x1fc2013c16b004e 0x9e013816b8962)) (q (w 0x18b431a8acd187d 0x241c35b41798e32 0x14f437a81731836 0x4a4076820d0666) (w 0x4d43ee8bdd12d2 0x1ed43f1802712d2 0x30320c5c0030fde 0x16145dd854f183e))) (q (q (w 0x2fdc26a41af8f2e 0x123c0a080cd15be 0x16b40c78ba10426 0x1f8c20381af0fe6) (w 0x1f743cb8bb30fde 0xdac1d7896c831f 0x1f740c782ed076a 0x8343f7859b0a7a)) (q (w 0x6be2b08c6c831f 0x1fe40c787fb13fa 0x1540558806831f 0x142431d818e83d7) (w 0x62c3df80270006 0x62e3da81570fe2 0x1fd20c7c1410155 0xaf404f418b8316))))) (q (q (q (q (w 0x1b9c28881cb039a 0x14fc2028b6716ee 0x29945bb822a8397 0x1b643ad86a90396) (w 0x1d34407806108da 0x1d2c53f80f509d6 0x4bc29f835b101a 0x1fd4203818b0f9a)) (q (w 0xc3f183330fde 0x1ed401387f1041a 0x3d600187ef02b6 0x1b2416281910359) (w 0x1fec5da8545070e 0x1bfc391864719c2 0x4a435f86c50fba 0x12cc49781350266))) (q (q (w 0xccc1a880ed12d2 0x1fbc46387f50fc6 0x1ebc10488070392 0x3d400185330b6a) (w 0x4a601387b502ae 0x1efc47981b31605 0x55c07a867d0252 0x5a43ee41298a66)) (q (w 0x15243fd8af10c8e 0x1f8c0ab81290f9a 0xc3f787f901ea 0x4ce43386bc8253) (w 0xbcc30a82231851 0x130c0f083050b6a 0x5cc3d780550442 0x1f7432381330966)))) (q (q (q (w 0x1c40768969026a 0x1ed401383330f7e 0x101c0ab80f50cfa 0x1fbc3fc88c70fea) (w 0x3b609487e30006 0x4ce61488f308ad 0x27f45a989b70ff5 0x18c42e085eb0fe6)) (q (w 0x4cc2ee8b47096e 0x3b45f881c505da 0x55c07a867d0fc6 0x1fbc3fc88c70fea) (w 0x2af2076c1290006 0xb14157875317d2 0x184c116830515be 0x17c0728bf10e4a))) (q (q (w 0x1efc3a68055100e 0xf8453f880909d6 0x1f340db812f06b6 0x1ed4013833301da) (w 0x101c0ab80f50cfa 0x1fbc3fc88c70fea 0x18ec09487e30006 0x17e48d81dc804f)) (q (w 0x55c00180230f2d 0x14a011c151004e 0x230c3fd4027882a 0xba43c683d680a7) (w 0x19d444e821b075a 0x9bc063828a81cb 0x111c2d3892704d2 0x9cc0bd40c78b72))))))))) (q (q (q (q (q (q (q (q (w 0x111c06385a7184a 0x14a063c21b0b72 0xc3f787f7093a 0x28cc16640538fc6) (w 0x8c02980e50f9a 0x1f8c00187ef0ff2 0x1f32029c7df0fee 0x14f429f87fb01ca)) (q (w 0x42439b817a81db 0x308c3df40f580fa 0x32094ca4901ca 0x31c2d3810104de) (w 0x236a063c4470b72 0x3b43cb80c70bd6 0x141c3fa80230ff2 0x4ce3fb80030fde))) (q (q (w 0x12e46984850095 0x309461088370266 0x79c2b685b9088e 0x4a43fd85070fea) (w 0x1fbc01187f90f2e 0x6e43f187f70006 0x10a094c7df00a6 0x3740d1800d08aa)) (q (w 0xc0408f817b0686 0xddc0e1807d0212 0x7e43df87af021a 0x8c09487cd03de) (w 0x1fe43cb87df0ada 0x10e02981e70006 0x20e40c281111849 0x14bc02140538436)))) (q (q (q (w 0x10e00187f90f2e 0x128c30d85c904ad 0x3763bf82310f5e 0x1f41188b830195) (w 0x15d462887af091e 0xc0c3a2875b162e 0x11dc3df81ef01da 0x32843f182f10f9a)) (q (w 0x59422241118fbe 0x96208fc37504b2 0x47c0ca83cf0532 0x140404185c504fe) (w 0x32843f786630222 0xf0c01182f10606 0x44600187970fbe 0x22b43b684970bfd))) (q (q (w 0x10142038ccd0e92 0x47e3f787e3045e 0x9fc1e7838104b1 0x1fd408f80830b8a) (w 0x7bc08887fb0c86 0x3b43e687f30f7e 0xc0c17883c308ee 0x1e5c3f787df0046)) (q (w 0x1fe402186170006 0x1fa441d80528087 0x10e31d804280a7 0x3943e681390739) (w 0x2f641ed40e58ff2 0x144c2c5411187ae 0xb4c30581e303b6 0x78a094c78d0cae))))) (q (q (q (q (w 0xf4c580848b090e 0x12c06381110252 0x1e5c2dc8c21106e 0x243c0bd404b8436) (w 0x44603e801b018f 0x4e43e6804b0371 0x1fdc3fd85070fea 0x48c3fc87ef01ca)) (q (w 0x1f8c00180230ada 0x4a6550817a8097 0x141c3fa804b1879 0x3943fd87e30fee) (w 0x12e00187ef0046 0x1ebc3ee8187162d 0x11dc3e6802d0272 0x3b40258ca105e2))) (q (q (w 0x10c09187df0ff2 0xc3f787e30046 0x20ac06e402d8c76 0x89c1c185ed1472) (w 0x192c19587f70fea 0x343ee826b05fa 0x60c3e681010272 0x14c3fd80790302)) (q (w 0x3943cb80ed1076 0xc3f787f9058e 0x8c04184270246 0x10c3ef802d0c76) (w 0x17842f18092805b 0x12e3eb868c8087 0x65a029c837015d 0x4aa049c6f70212)))) (q (q (q (w 0x2be196820710b2 0x11f45e686f70019 0x9a4065894908f6 0x86403e80f105d6) (w 0x1efc086868d0152 0x1f3409187af015e 0x30544e18c3b0fea 0x8c3f18507093a)) (q (w 0x1fec1c6832d0a7a 0xc3f787f90f2e 0x14bc2b6802d0fee 0x2be00187f90f2e) (w 0x17206ec53d0555 0x10ba072c20f1202 0x1bf4395888701f2 0x23aa076c407145e))) (q (q (w 0x1caa078c38d065a 0x1dd42d9842d10ce 0x100c07882630dc6 0x8fc07687f50b4e) (w 0xffc2c285c104f2 0x21c24784db07be 0x6ec17981d10592 0x1f40258289055e)) (q (w 0x1ebc182868d021e 0xc5c29e816701ca 0x2bc30b82c7071a 0x270c09d81370246) (w 0x8443fc8797021a 0x1f343f180dd0f7e 0xc3f7856d105e 0x1fec016832d077e)))))) (q (q (q (q (q (w 0xb6436f404b8046 0x1c3451783c911ee 0x1743b3875b0e4a 0x2a8405587af041e) (w 0xd3c1a487071296 0xe3429e804b068e 0x4344e1813b015e 0x1efc10887f90f2e)) (q (w 0x20bc3e687e301ba 0xb419680030fde 0x1e5c29780230ff6 0x12e31d80030ff2) (w 0x32c0bd80a3121d 0x1ebc247821900fa 0xf1c02e857505ae 0x14f4517871b0eb6))) (q (q (w 0x31a057c7e30ff6 0x1743d7821900fa 0xcac1358a2f0eb6 0x192c3fa80af0706) (w 0x2c543e687e90292 0xb41038351116e 0x1fbc3f187fb0a7a 0x8c02587dd0006)) (q (w 0x8444a08128815f 0x3d2063c10d0292 0x1d6c02e87af044a 0x1f340188b1f068e) (w 0x2c543f4810d018e 0x1f8c3fd853d005a 0x12c3ee80030fde 0xc605787bf0046)))) (q (q (q (w 0x7540e9893b0ddd 0x3413580270656 0x1e422d81810202 0x109c32087e91076) (w 0x8c0a480310106 0x3062013c04b0fba 0x1fa441d810d1066 0x1f3445b86410f7e)) (q (w 0xb40118083004e 0x109c02587dd0ff6 0x254430f40278062 0x177c3fa86010b72) (w 0x1fcc3788779003e 0x18fc11f8b7f0dca 0x1e0c3b183091702 0x1c8c40886ff11c2))) (q (q (w 0x1c6c38e871f0e42 0x9c33182e30796 0x1f741968351040e 0x1fbc29d8535005a) (w 0x7e3f1849f0006 0xa2c22b83410a29 0x275c58987590c0a 0xc6338860713fa)) (q (w 0x2dfc05f80590d25 0x1d8c0da8b810352 0x3dc39087230d5e 0xb8c00f83cb01d2) (w 0x1fbc01380310fee 0xcb41a882070006 0x14cc267802d0fba 0x7e0a887e3093e))))) (q (q (q (q (w 0x6c0f182f70761 0xa2a00dc2190146 0x115c262819d074e 0x77c05484db07f2) (w 0x12e10c833f03c6 0xa9401983f90989 0xbdc1d380890492 0x1641d8804a80b3)) (q (w 0x6c487807d0432 0x14cc00f87af002a 0x1fa42b68027034a 0x1fbc3f1802d037a) (w 0x332025c0230006 0x1bcc64382f7011e 0x66c26d828b08ae 0x78c0ef80a90332))) (q (q (w 0x16603e8219067e 0xf7c07b8c47085d 0x2e045bf84db0d26 0x1c8c37f88e10ec6) (w 0x4ec270871d0e3e 0x1641c189eb078a 0x243c025800d019e 0x9c3fb849d0036)) (q (w 0xd4410381a50ada 0x1ebc01180150a66 0xcb40de87e9003e 0x1fbc3f1802d0fba) (w 0x14cc01380310006 0x146c0d8401582a2 0x1b6c18482430322 0x1ba407b863f035a)))) (q (q (q (w 0xe241c282df058a 0xf2c5c684090d92 0x1b544078b8b15c2 0x1d743ad87250e0a) (w 0x81c24e85750ece 0xc200dc32d06a2 0x54400fc9fd0ac2 0x9c00a801b0fee)) (q (w 0x1f8c01687dd0392 0x9c32380030fde 0x1fdc43187e2802b 0x1f3406d839c8037) (w 0x1fbc0168027002a 0x191c01340158006 0x115c0a585648063 0x1bac17184590f5e))) (q (q (w 0x12e1088b8b0796 0x1b9c22e85df0599 0x1c8c47087630aee 0x14d43fb849d0e3e) (w 0x183421140598a76 0x25c400384470166 0xaa402184570996 0x71c5fa899f0126)) (q (w 0x16402583471006 0x14ec29a82110ada 0x14cc47980090ca2 0x1f8c1968c150f9a) (w 0x9c3f787f7005a 0x1efc0018797021a 0x2c22004c023002a 0x241d883b70552))))))) (q (q (q (q (q (q (w 0x8440138797021a 0x1f8c1968c150f9a 0xc3f787f7005a 0x54401180150f7e) (w 0x14a405640098fba 0x1e5c0a58193021a 0x544025c07d0422 0x1f8c1968c150f9a)) (q (w 0x543df87ef0fee 0xc011856d004e 0x2410787af005a 0x2601687dd0a66) (w 0x2fd4162800f0085 0xd3c4018bd3038e 0x1ebc1608c3b068e 0xcb460a87cd0422))) (q (q (w 0x10245c687f7005a 0x1e5c08687ef0fc6 0x8c00a87bf0006 0x158404680ac8087) (w 0x1f4025819300b3 0x15b43cb810d0086 0x30543e68211004e 0xb43f187dd065a)) (q (w 0x1efc00187ef0fee 0x5440048023002a 0x12742ba875b101e 0x2600487e30fee) (w 0x12c0c9810d00b1 0x54403e82110f2e 0x1f34004820f0f5e 0x8c3ee832d182a)))) (q (q (q (w 0x1fbc3f1802d004e 0x543df856d0006 0x2601386470fee 0xd1c0d785050f99) (w 0x10e3f789fd13ae 0x542025c07d0155 0x543df80270086 0x1f7419680030012)) (q (w 0x246c0254043805a 0x543df80270046 0x1f3410787af0012 0xc4016804303f6) (w 0x5ac004c1770a5e 0x9d42dc8372802b 0x280c13e402784fe 0x2dcc263402d8892))) (q (q (w 0x27cc2c18b3f159a 0xc606d87cd043a 0x13fc00187ef0f7e 0x10e01180090fe2) (w 0x177c30d845f0ba9 0x1cac3bf857b091e 0x2b0c29985450a8e 0x1fd40ec81a10bda)) (q (w 0x19440b4830b0b0a 0x1fa427f80430d0e 0x8743fb87e3037a 0x1fbc3df80db0f9a) (w 0x1fc40118003077e 0x2cba021c7fb0012 0xc3f780430a5e 0xc2021c7dd002a))))) (q (q (q (q (w 0x1fbc0de87e909fe 0x8c00487f10006 0x12e33981508063 0x1f7400a87bf0062) (w 0xc600487f10086 0xc4213847102a1 0x36c3e6821d0086 0x8c0b387ef0f7e)) (q (w 0x543ee80090fe2 0x2cfc50940318006 0x5f2021c9f30b06 0x2ecc5dd8aa1184a) (w 0xc021868702d2 0x8a400a83bf0fba 0x1fc4018888109fe 0x1fec59680230012))) (q (q (w 0x10e00187dd0fde 0x15f42c184650ea5 0x2204021804b00b3 0x1fc4018822909fe) (w 0x5dc3f180230012 0x2c34783528087 0x1fbc23887530ff2 0x8a419681670006)) (q (w 0x8c281887f084e 0x1e8c63f80090fe2 0x30943e688290e1a 0x1fbc3f4832702fa) (w 0xc00487f10046 0xc402180830c82 0x2e3ee80150046 0x1fc400581e902a1)))) (q (q (q (w 0x1f32018c0230012 0xc3f7803101b6 0x15ea018c7dd002a 0xac61481c11656) (w 0x220411484ff18e6 0x2ecc550402b821a 0x13fc0158c2502fa 0xae01180090fe2)) (q (w 0x254c3fd867700b1 0x1f34414870d0f46 0x1efc11488810056 0xc3f784ff0062) (w 0x1f7400487f10046 0x2e0bb800b002a 0x87460e80b508b5 0xc2c16a401589fe))) (q (q (w 0xc3f780090ff6 0x6c1928af28057 0x1c6c39087830056 0x8d43ef87e30fee) (w 0x8c00487f10016 0x6c0fb8bdc8037 0x1f343df83510fee 0x1fa411a87df002a)) (q (w 0x243f8800b0046 0x116c11987af02a2 0x2c01187e909fe 0x2f7200dc0090fe2) (w 0x2a840808307130a 0x1efc1a881ed0036 0x13fc3fb80030fde 0x543e682350fbe)))))) (q (q (q (q (q (w 0x243f8800b0fd2 0x50c550401b8046 0x6c114803d08b6 0x243f887e909fe) (w 0x6e32080230016 0x79c3e6898312f5 0x116c11987af05c6 0x140c5a4402b8a06)) (q (w 0xac3fd8b69170a 0x543f987df06a2 0xc3f78b85046a 0x5343df80830fee) (w 0x2c00487f10036 0x8a00dc1770046 0x2c00487f1024a 0x170403283fe8057))) (q (q (w 0xcac13e84d504da 0x11140c0890f04d6 0x13fc22d8229002a 0x3c04d874c8063) (w 0xc40918737045e 0x1c6c1e382d705ba 0xe442a487f5145e 0x1fbc32387fb0616)) (q (w 0x543e6801b0006 0xd4411987af03ce 0x13fc22d82290f7e 0x8c00487f10016) (w 0x5443f1802b0fbe 0x2a8408084d6802b 0x243f884ff002a 0xc3f781f10046)))) (q (q (q (w 0xcac1dd8258802b 0x168c487826b0742 0xc3f78b150fd2 0x2bdc0c08883172a) (w 0x20c2818aeb0016 0x171400487f10046 0x2c323801b002a 0x1cdc1f98b2e8057)) (q (w 0x20c2e28aeb0056 0x2c00d80150a06 0x1fc401180030fde 0x7b408240038012) (w 0x1fe41dc87de8013 0x25e418c881a8017 0x562f687691056 0x215200dc4a908ad))) (q (q (w 0x1dfc3114023893a 0x82c03088348057 0xf603d84cc8063 0x10e291849711c9) (w 0x176c0458b0f0c59 0x812025c28505fe 0x82c0b940598402 0x2d041cc406180c2)) (q (w 0x199c0fa854305de 0x278c65b86ea80cb 0x1e61038b810d72 0x256a00dc4b50035) (w 0x1a3400d807b85d6 0x206040891b0426 0x26ec0068069014d 0x17a034c01b05f6))))) (q (q (q (q (w 0x27ec22b405f8aba 0xc23040899296 0xc1be865e8117 0x99c03384f4811b) (w 0x26c2033c00305da 0xdc4448408f8006 0x22c3da40938006 0x93c3d687f68137)) (q (w 0x4c407340ab8006 0x12b428780eb0a4a 0x14dc32e834702ea 0x19243fa85ed00ea) (w 0x83422086630c2e 0x22943df849d071a 0x46c49e40758006 0x198c3458074815b))) (q (q (w 0x185c2b6864d0fba 0x1fe404d80ab0fbe 0x27340588aa50fc6 0x1d6001824f0ff2) (w 0x161c13c82d70539 0x2ae001824f0b92 0x2ac32f83470179 0x19243fa81a10bda)) (q (w 0x1f7c3fd81ff071a 0x1efc588813d0fee 0x1914083800d089a 0x13c45b7803f0072) (w 0x1fc452a89ab06c2 0x26c3f187dd00ea 0xc3fc8aa50c9a 0xbb4241800c807f)))) (q (q (q (w 0x25fc4788369020e 0x1fdc44887410b82 0x93c14387e30a0e 0x32445c840758006) (w 0x192c2db87dd0fee 0x14f410680750fea 0xc12782870fc6 0x23c460f89888157)) (q (w 0x1f34448822112fe 0x1ebc29985490fba 0x1fd45c488dd0586 0x30dc3fb82870fc6) (w 0x50402740af8006 0x134c0e1808912e2 0x8841be808f0e0e 0xc45a404f8006))) (q (q (w 0x2241a3850e8113 0x30a044c64b0fba 0x24cc237800d0146 0x2240708119020e) (w 0x16e412a8447049e 0xe3449087af0442 0x30dc3fb864b0fba 0x22600182870fc6)) (q (w 0x2240388119009d 0x20bc49087cd0f5e 0x79412a8135071a 0x2bc32585b90fba) (w 0x2ac3f88c370fee 0x22c3da82870fc6 0xc3fc803f0fde 0x5e41b483b4809f)))))))) (q (q (q (q (q (w 0x175c2e086710eae 0x328a044c003050e 0x20645e386c50a4a 0xe74055c20d026a) (w 0x14ec29a84d701c2 0x23c3df820d0046 0x1f8c04487f7093a 0x14241668003050e)) (q (w 0x22c3da82870ada 0x1fec3fc803f0fde 0x8e00187df009e 0x295c38d86bd1745) (w 0x1fd40d08407081e 0xabc3ee8643026a 0x23c432387bf0fee 0x1fc443c84ed15e2))) (q (q (w 0x1f8c02787fb0046 0x1fbc04587b5050e 0xc3ef87f9007e 0x1f7a011c7f90126) (w 0x8c3fc83310126 0x19343ee808b0f6a 0x8c19883d8807f 0x13e3fc808b0f6a)) (q (w 0xfc3f780750ff1 0xee405787de80eb 0xfc3f780750fe2 0x1fe404587b50b2a) (w 0x1f7c55a830c807f 0x324198804f18ee 0x8c32587dd049e 0xc3fc808b0f6a)))) (q (q (q (w 0x1d64e687de809f 0xe72044c0030ff2 0x1fec12780890662 0x1ed401187f5007e) (w 0x8e001808b009e 0x120201fc3310fb9 0x9dc09f827f046e 0xc0c341841b112e)) (q (w 0x2a9412786490b82 0x163a027c0030116 0x19442dc80c909ca 0x226001824f0046) (w 0xc3413a82e910dd 0x22e0018b11027a 0x50403d408f889a 0x157408c8103059e))) (q (q (w 0x28ca03dc0030442 0x2f92049c13903f6 0x19c00683fb00e6 0xd9c109804b0516) (w 0x1704127811901be 0xc503404b8006 0xc4f6831080cf 0x2b600180ac80e7)) (q (w 0x194406480891435 0xc08c824f0046 0x1ccc32989d8815f 0x34400e89d11222) (w 0x1ebc403849f00c2 0x133c09687cd0096 0x1efc1c680230cc6 0x1fd43f1820d1676))))) (q (q (w 0xc04d82870c92 0x1e8c03287cc8167 0x1c341ab804b0ec6 0x2b3c4f588070e16) (w 0x1f8c0598171069a 0x198c32487f5050e 0xe3404d820d0046 0x2e62032c0030f7e)) (q (w 0x2ce4cd83c51682 0x20ac39187670572 0x1b1436388110ed2 0xe3403286bd0d86) (w 0x19243fa820d0922 0xa1c04d80230fc6 0x658006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(2,25389360799403214108672004),(4,38386604799000266645168157),(5,15100510272),(8,1148550411231813822),(9,10330428900450345598981),(10,8376949637234110162479240205246519),(12,5679748152584421537332547559735301),(13,119860794826897),(15,140204713058463),(16,38387564200851428122222671),(17,15369674876),(18,100609676443681),(19,4645107603701037671547811119308822),(21,15200626082875171274800),(22,5152326322788259254326881546453128),(23,8560320691077555454101),(24,2109610783328605020073951571918865),(27,1085485721589457049),(28,139103321989175),(29,1992455546985175441412),(30,13490077833),(31,100059920670745),(32,7674638256168252833927),(33,309516445471670216691156254728),(34,8560127016500154392628),(36,3568500366792677371036929277814356127531606022),(37,42540448193913256076967818997240406161),(38,972869339471618183),(39,72846230253995294704804022),(40,8560325187529149284488),(41,549703714459905872631067492484),(43,29233155003406809704853298820156925308857395331076),(44,8701468186055689700984531909287956),(46,12986944728737325260817),(47,1148550411231420573),(48,84628386370167902683955217),(49,2656412220204165152772),(50,2854823455667144171604196570737594073524658204),(51,117110941712541),(52,539802612772142404926092492945),(54,12953264180),(56,85772108046369),(57,14295531654),(58,139099227291700),(60,122416726315819579352817693),(61,77077322994646859696545937),(63,70125556787483128968192145),(64,77078355958244853733818513),(68,1080990919531602109),(69,8191327264457006284935),(70,16980476061),(71,567044548040019319668228784263),(73,279805582297411222432221945887),(75,16979959860),(77,15369674776),(78,1139500876215558196),(80,14462598659850004193286),(82,103364361756724),(83,539804727765020336780639010951),(85,1260124148230925251930395874719319442826928148),(86,125908578640005),(87,8855477612802884239517),(88,1761406),(89,34897276958012782250561588840946255310487443324960),(91,38387564200851427920691238),(93,118211795820703),(98,10367642162315330510870),(100,129757876101284),(104,25389360799404313821626372),(105,28412155085388391460806675),(106,76473450466227646342176944),(107,84627500890423567606530065),(108,123709488275657),(111,968361341596360756),(115,2515249074903823188992562502352900),(119,85772108210197),(121,106691098164737344025075717),(125,277320633504121257557170995209),(126,7969961827572535935108),(127,84122639949876),(133,1085493414815014964),(136,326708294948631377361440619448293177606289),(137,117108257234996),(138,29017651170518961557717020),(139,21103462054620126217443973879103168516),(140,117108525670452),(141,117107988668468),(142,9445818456959444312209),(143,291314939340078887383948192017465290760214),(144,869285998554652808),(159,8560325178182897877156),(160,9799082121),(162,118207768879236),(163,716156463324733575),(169,972895730904850567),(170,118208171532420),(175,6936696433976565342260),(176,557138910629564697202163515527),(177,1153045212618285108),(180,9335079445721493610551),(183,2292179711696147481844534563176480),(186,21103462007575986688474838487481393172),(199,8892312515668482343057),(202,1085494516071661704),(207,309514027546316075879368998941),(208,126451421356105),(211,96717496956336108350971925),(213,869295344537821319),(219,86871619674145),(221,6457081089159628685448),(223,13208377720165559361615),(235,6715326497341832142945),(242,127558718357556),(245,72845824313004892325355529),(249,11806208971389683359769),(271,67102504287595721525436558),(275,126458132308073),(279,12618536826695666352150),(284,255046177048793809618980880415),(288,38387564223371075929112638),(291,11611185204),(293,1139536611417235601),(294,11074052148),(295,15369281588),(321,1867988),(323,125908377215028),(330,13577312602188096708653),(331,126034501461787381667758092),(333,12819341489),(336,38386973733881740769042454),(339,76471679249996407185875025),(342,76472122102469014796402828),(347,12987016787981905371153),(351,968384431541919796),(353,38387195193896964582727705),(354,222652312633348),(355,8322211925),(358,2089062),(377,72845455265533977341075592),(380,1085495065156059188),(390,12617809972),(391,132506520682660),(392,11007066164),(393,103365100077108),(398,38387564200829984893755414),(399,1736805),(413,11437256077716543168534),(418,90170222338100),(422,37781330205429911982964758),(426,1819489987679600669),(430,14020088508101261893661),(432,1013428127953821748),(433,8302007694811181654068),(434,711654509541597217),(438,111225344864159682825822285),(439,869297543091298356),(440,139101174472756),(444,103915459944500),(445,34155475169369098644045873),(446,139100905775156),(455,1720444883556638767),(457,1720444882952609847),(458,8052809881136675462279813547573252),(461,68916630931832553533055028),(463,117110606078004),(465,1031430430359216180),(473,38386973855481679487164441),(474,16174760113),(476,16980385985),(478,5829743137776577470489),(486,29319587400940849180385285),(496,103371053684290898756886553),(500,99135754586070623149301765),(501,495219540881017904787125174297),(503,8892375604549931081892),(504,99139296554609551874768921),(506,1153060608935755995),(507,15237474523479363805209),(510,4056838481617639916476939047993369),(512,6937009983882979716203756388950041),(514,3579060206902842753046),(517,108202919607636518232317959),(519,3837386685925652897799),(521,70126220906301878401376392),(523,258645008276966270890959853798235589541920),(526,824255499839086727),(530,1013428673683046545),(536,556749474090244277097970156648469169831942),(537,446467747392697617418281968272941722968134),(538,2109568691251464602314677927723016),(539,869290946491351176),(540,1044925282630639655),(541,1071984270166794375),(543,117108257103924),(544,38387564173818284277743648),(545,554662426678370931948009996436),(549,8892303538159263228057),(551,224306412503116),(553,4665503919507254166315983365726358),(561,8560325178182092259462),(564,119998505633616958197014537),(572,33249297426092078395867158),(575,9445881507352281227316),(582,104465886683271),(584,4685936918815461416992),(585,13490003984),(604,111225344864159682557124625),(605,980563363679079543260559556668),(607,1013428127148531857),(608,72846340893919642727358599),(612,8855446084306689687696),(614,110510717608068),(625,132506654728328),(628,314470925711982431899725783072),(634,8892362064610836152372),(643,4685981958111478079561),(646,4320648465118686818205550709571609),(647,38385793119740274898313238),(651,4685909893919564873760),(654,12987016787981436035104),(662,1736829),(664,8560320691623687143476),(677,38387195238936259928244256),(687,120410953179295),(688,140202699489439),(693,8560320691077555454004),(717,38387195238940657437827097),(742,34156176249234388490338350),(745,33853944789827131569438764),(751,99136086636478846428848196),(760,13208377720715449131055),(766,33854018585804027250196524),(771,9445881516150320652447),(780,314470926228504788307146055712),(782,1616862092596879415),(819,1720444883556900943),(854,118761551192116),(856,3547409),(857,216057927548972),(860,12987079838376621506589),(861,84627205701971148200394772),(864,3449113),(866,3514649),(867,3547417),(876,3547423),(881,3350823),(883,37480131907821365579317276),(884,217707194990636),(885,222657145061452),(886,222105241501740),(893,167681563672652),(900,1896049531741986838),(902,3547447),(904,3350841),(906,37478951172067865758367772),(914,3547457),(916,572010484359241759),(918,1153027618150424628),(923,100615582834820),(927,1724912745901907990),(929,2793793),(930,227055460081686),(931,1589827299149684758),(937,140202833862860),(945,3514721),(948,3383655),(949,3449191),(950,3481959),(955,96718751605150747711701024),(961,3481969),(970,3416445),(971,16980295892),(988,34155954870289456265691158),(994,61146779990769587233074341389279821870),(999,38385793119740826197688342),(1000,1540300897656692758),(1011,15302557821),(1022,15237402453789557317663),(1026,2892057),(1027,109960826658825),(1031,3383639),(1032,3383607),(1033,1265545583910117398),(1037,1720444884228038718),(1038,14295400517),(1039,106389641527147772022104089),(1043,188574767759422),(1045,3383679),(1047,69824827285535),(1053,119307279958088),(1054,119302649348120),(1055,3210026233039891406868),(1057,118761551241268),(1058,88517129011230),(1059,8215069157965888722086950860898310),(1062,148989866000460),(1064,3137889),(1065,38387564200849228897583136),(1070,141295700901952),(1071,31133566520765789206003734),(1072,3416405),(1077,37782510891631169438613533),(1078,240188780329896536974230421536),(1079,106115557081140),(1083,139104395731101),(1085,117111478493317),(1086,12953534641),(1090,16980082797),(1093,84122639433780),(1096,15369470004),(1097,3320765255823988736044),(1098,117110606028852),(1099,1044961021926613044),(1101,140754468479028),(1106,140754468184116),(1109,421964592040293783853304787450281098002436),(1111,139098758258740),(1112,139102516387892),(1113,38386863053418398359158816),(1116,8449622213886123122823),(1118,1445725306958438462),(1124,28412966746631784332730387),(1125,2089320948200337799179258728742944),(1132,3449175),(1136,3449161),(1137,257520848090832965900827885576),(1142,1753300),(1144,139100905914420),(1146,34155733486830477845659665),(1148,194072325898302),(1149,5152281742740121750094793346826382),(1150,2810167),(1154,12987016787981905764384),(1156,1867861),(1160,257520848017045989605989679112),(1162,103915527053364),(1163,279807698175895011507852148768),(1164,34156139369260889183625233),(1165,140202430685341),(1166,12617556020),(1167,108313439338637),(1169,240188175608732309326825422865),(1170,240188175866946180767973277704),(1172,1000352269977413357876623441949),(1178,11437274089914821238809),(1186,279805582297442755326731616278),(1188,4868332964281059952614886513688712),(1189,8080520668986331078804),(1190,96718234826099057001496593),(1191,314466089639597932580322852884),(1201,124828343063657560008220737),(1210,84627500849890621204365319),(1213,1499238),(1214,210015244132399),(1215,125908376657972),(1221,13208332683068834390054),(1224,123709353566260),(1225,139101174136884),(1226,1761382),(1228,1787959290313760772),(1230,1837530776884428881),(1232,120410952949917),(1235,11437260579666835742739),(1236,1761334),(1237,123709488275589),(1240,118761551274036),(1241,122609976574111),(1242,1823973793681547270),(1250,106390084321065883868069917),(1252,11437233557518913232918),(1253,123709353566356),(1254,139101174267956),(1255,85770296107069),(1256,99135754568056224505602065),(1257,117111142981684),(1264,1860020734723022870),(1269,19647332235249631732432918),(1270,117107988676660),(1271,15237582597774652137494),(1274,38386973832963681350451225),(1275,314470925933212750347128668192),(1276,106115556941876),(1278,140204713058509),(1282,8437762191633267924724018636333078),(1284,9445872501802764116100),(1285,1067478469435760772),(1287,3925084978689892163620292624716289338366803972),(1290,96718677547953526489161745),(1291,72846082630499809720066185),(1295,7969898751338826735668),(1296,1860056472676524094),(1299,31435871731111196889497625),(1300,34155733495849772466307094),(1303,1860043277261791305),(1304,111225344855152483302383633),(1306,7969898751339229552775),(1308,14093884491596093440062),(1312,1085495068914458676),(1313,1085493418036633764),(1323,227054990180374),(1326,1860056470931103766),(1328,62871263855893024783581320),(1329,314470925933356882029489668128),(1330,4612122917624860639254),(1332,14497259653),(1333,12987070831176628543513),(1335,84628386334138555909193748),(1336,96718751334929271772938265),(1338,12544222866020157857817),(1340,140754468323380),(1341,12987079847173117173777),(1342,9408924968812025192593),(1343,28412966823206172338888711),(1350,1139543212447015076),(1357,14093884491596093202487),(1363,118211795853513),(1364,123709353599129),(1366,118211795427380),(1367,7121289985950399856799),(1372,96716463925156082155233305),(1375,11806208974138932191257),(1378,1044941228905644168),(1380,140202833830042),(1384,111225344864159680946511889),(1386,2695489),(1387,15680241429891399680048),(1388,1720444884026400823),(1389,38387453493361538668937248),(1390,1396198901773959223),(1394,240188176125227632593824112665),(1395,123709353959572),(1404,86321663098932),(1405,2064469),(1408,1144046262788145329),(1410,2576175538829759688598220207218732),(1411,108209708009455643145977862),(1418,712789),(1426,572004985794191385),(1431,1736791),(1438,4685909891719199383577),(1440,12987070831176427577376),(1444,77078356133923176916386005),(1456,1867901),(1457,2064612),(1460,2064485),(1463,123709488275652),(1465,123709689569425),(1467,1585320401457225760),(1470,12987016787980898795549),(1472,12986944719391476154397),(1477,1000352269977413360075713994784),(1485,38387564200849228427616281),(1486,38387453493357689371549721),(1496,1860056472676524126),(1499,77078356079871730688172084),(1507,240188175866946180767973294100),(1509,139098758209588),(1513,1819489987813892140),(1514,38387453349227657217417241),(1515,7969709596305851031604),(1518,1499262),(1520,77078356138423473579130932),(1523,1044945627421900945),(1532,105015642783903),(1533,123323420617480157859676189),(1535,255041944922841821393214185492),(1538,4685896367175817945110),(1545,53171411966534631483958987171005988893),(1549,1787969185918369801),(1551,100615985488004),(1554,87421443301508),(1561,91819019935876),(1568,140754468774093),(1572,12987079838375883300889),(1573,96718751551107551914565649),(1574,131956697014345),(1579,959370085729984564),(1597,4685909894469454659606),(1601,1000352270494138369670742736928),(1607,1080994217999040589),(1610,19647295278696244109811718),(1612,12618036868861837647879),(1615,140754468429876),(1618,1000352268206512416001020395549),(1620,130870906009264021897150496),(1623,980554901272057150759902642205),(1630,314466089934835922396606816260),(1631,117108995416116),(1632,1540284404982276118),(1634,84931650928313030515466272),(1638,3579078225696647258134),(1639,53174799136362152023168940810149502998),(1640,38386973864497125548875801),(1641,4685909887870237401113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2717947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6416c86b30141 0x1ac45388777142a 0x165c56c40198e4a 0x6439987a3085e) (w 0x127c03080d1003a 0x1f3402587af100e 0x198c267812d0262 0x19243fa820d0922)) (q (w 0xa1c04d80230fc6 0x6600180650f7e 0x201c215804b0779 0x1924143809b0fc6) (w 0x5c200ec0030cc6 0x7404d820d0032 0x2ca00cc7bf00ca 0x20ac3918767071e))) (q (q (w 0x124435e86c50d8e 0x5d40758116803b 0x7400c852706b2 0xefc106838d0d12) (w 0xa1c04d87e30ca2 0x8c33186490fea 0x21200cc0030fe2 0xb2c0aa89b3043e)) (q (w 0x75c14483a9008a 0x4fc13b889704fe 0x643ef80670606 0x1fc40b383170046) (w 0x17041f782870136 0x660018649049e 0x154403830509e9 0x64058401d8006)))) (q (q (q (w 0x32a41bd40198fee 0x206c2e785370f46 0x1fd412089f710a6 0x192424e84410342) (w 0x1f8c00c8023071a 0x26c3f8820d050e 0x2c12022c0b10006 0x199c40d861b0a6e)) (q (w 0x2c4025c5ed10a6 0x1e54415878306ba 0x29ac3ae875b0ec2 0x6843fa82010a4e) (w 0x1f7c03386490f7e 0x1fc400c849d008a 0x1f8c127809b0046 0x195200cc003050e))) (q (q (w 0x4b42c685c9033e 0x1e543e7856d0046 0xf1445985f70e3a 0x93c2e0838d17aa) (w 0xd6404d816700e2 0x8c18b804f0fbe 0x1fd400c83610f7e 0xc3f787f70c92)) (q (w 0x2652022c7ef0162 0xd6404d8bd50bda 0xc1b087bf0046 0x1143f780190162) (w 0x155c0458072809f 0x186278812d0f9a 0x21142ab815508a5 0x15b41c183970f9a))))) (q (q (q (q (w 0x19143fd8061063a 0x13c3ef86490fea 0x6427880ad008a 0xa1c127809b0fde) (w 0x26c43df40198006 0xc0b384df0a12 0x10c6628892808b 0x96c12e801d02e2)) (q (w 0x1014532834d144e 0x1f8c2038135041a 0x15c14986548087 0x1d9c3ae87250f2a) (w 0x10ac0718a6b10d6 0xd340b8801314de 0xd642938135041a 0x19545a085d2809f))) (q (q (w 0x1b1c66287950ece 0xd64021804f0d7e 0x190c3fa80450a4e 0x2cf43fd85850fee) (w 0x834011840514ca 0x1f8c04d8019026a 0x10e00187f1050e 0x1cac3ad8b410865)) (q (w 0x1fd4203894514ae 0x10c321849d0342 0x161459e820d0ff6 0x4d43f18023099e) (w 0x1fc404d82870032 0xc65f40438006 0x9fc6198276808b 0x1142e08303112e)))) (q (q (q (w 0x12ea027c003049e 0xc4c0b883471836 0x38407186c70f2a 0x10145e387670eba) (w 0x1fdc24e890514ca 0x1efc1008527009e 0x1fc402187df00ce 0x4d43f1824f0046)) (q (w 0xc04d82870032 0xd1c4a581ea8087 0x1c6c35e83c502e2 0xe343e689e1042e) (w 0xc08c8135105e 0xe2c40980d680af 0x17c53e87cd0f5e 0x1f8c02b87fb0ea6))) (q (q (w 0x29041454057826a 0x181c22b8ac9033a 0x1f3433b87530022 0xe0c1c6838b0ff6) (w 0x273c4f540118006 0x63a02bc13500ae 0xc08c8c571296 0xc8447e840080bf)) (q (w 0x6dc038805f06f2 0x1ebc0b3805703ce 0x1f8c4f086bd01ae 0x640118003026a) (w 0xfbc008809b050e 0xc02185c1049e 0x195408a842e80c3 0x100c4f087930e56)))))) (q (q (q (q (q (w 0x2454134801d0b4e 0x47402f8625068e 0x82403881ff0f5e 0x15143e6805703ce) (w 0x301441785330a8e 0xc3c2e487fb07be 0x1843fa80c90c86 0x133c2e083ef0022)) (q (w 0x1f8c12781670046 0x26c1438019026a 0x4600180430ada 0x1ba445588fd08d1) (w 0xd5c0b8801302da 0xd344f089eb0d7a 0x464189401d826a 0x2dcc03d40578006))) (q (q (w 0x15c1a383fd00bf 0x741c587cd1236 0x93c01184cf0f7e 0xb0c3fd840f0086) (w 0x26c2038a2704ba 0x443fb81a10032 0xc3fa82870fc6 0x17440d48296803b)) (q (w 0x1bb412282df06ba 0x2ffc07589b50dba 0x741ac8a050f2a 0x103c2038a2704ba) (w 0x1f8c2c281a10fea 0x441a687f7050e 0x26c00c81350046 0x17ac56b401d8006)))) (q (q (q (w 0x169c36184a105c6 0x50402381710f5e 0x14c4137827900aa 0x11ac2f48c57053e) (w 0x32404481e50b92 0x8c328801d0b72 0xa1c09a87e3049e 0x443fb80190136)) (q (w 0x246c02f401d8006 0x2bc3fa82c30ff6 0x8240db80710f5e 0x59c008801d03ce) (w 0x26c14380190fc6 0x482008c0030086 0x1cac0b883f100aa 0x289c12d8a570d7a))) (q (q (w 0x1f8c0d087f5080e 0x224186401d826a 0x9d2021c003049e 0x1ebc12d83010282) (w 0x7420381fd144e 0x1fdc02181a10fea 0x19c02780450f7e 0x1f8c00c80110fbe)) (q (w 0xc04d824f050e 0x2b4047800c8023 0x20ac3c1804a8033 0x1d6c3b087af05c2) (w 0x12744e2872d122e 0x1a14100852703ae 0x1efc18b86510fe2 0xc3fb85ed0cc6))))) (q (q (q (q (w 0x742788018803b 0x93c02280670046 0xa1c3f187f70342 0x1f7c02780430fea) (w 0xc04d80110662 0xc040a080268033 0x54203872b07e2 0x11400c87ef026a)) (q (w 0x1f8c3fb81a1049e 0x13c02187f5050e 0x26c00883310fbe 0x6605880158006) (w 0x1caa00ec7471389 0x11fc3e683f107ee 0x743f8867b02c6 0x7600187e3080e))) (q (q (w 0x1fc4001867b08fd 0x740fe82010f5e 0x1fec00c87ef026a 0x6843fa87bf002a) (w 0x13c02180670fee 0xa1c3f187df049e 0x8c04d80110662 0xa6c24640118006)) (q (w 0x56135827704f6 0xe8c437848d086d 0xc1358891049e 0x7600889a88033) (w 0x1ebc1f88ad51299 0x105c1c1829b083a 0x542d485c10fee 0x22440228347001a)))) (q (q (q (w 0x26c4bf8025049e 0x1f8c00e87ef080e 0x1f7432587f5050e 0x3200ac0030022) (w 0x25fc1278019008a 0x543ef80110fba 0x157c11e40118006 0x115c26083b5009a)) (q (w 0x14413f827b08c6 0xdc32480831486 0xc08585c1049e 0x1dc231401589f6) (w 0x542b54019801a 0xefc2e0824f0022 0x1fbc3da80030ada 0x13bc06084c8802b))) (q (q (w 0x14413f814f0892 0x20c15f8c410032 0x93c1a286490b86 0xc3200ec4fb0006) (w 0x1ac13d826711e2 0x9a447840238006 0x6403b80a504f6 0xc1a28023001a)) (q (w 0x14841038a628047 0x1efc3f1838d093a 0x1fa43ee87fb0fee 0x7401185b90fea) (w 0x93c00887f9013a 0xefc00a868b0fde 0x14b200ac0030ada 0x5600a801d8022))))))) (q (q (q (q (q (q (w 0x52013c5b90045 0x563da87ef0c8a 0x1f7a01bc26704f5 0xc00a87b500da) (w 0x540088b2e802b 0x10e00188a4802b 0xc32022c00306dd 0x11e001824f13f2)) (q (w 0x37c4d0804500d1 0x1fe2025c003042a 0x93c2e0801d151a 0x1fba026c0030fee) (w 0x1fa4163804f8c8a 0x1fe2028c6390022 0x198c345851f0086 0x15e00887e90ada))) (q (q (w 0x198c345804315f5 0x443f4856d0c2e 0x29d43a18c1280bf 0x18c07980170a3a) (w 0x1aec0b981270262 0x5e2908331041a 0x1c8c3b3851d1825 0x83400b86c50d8e)) (q (w 0x125422040178662 0x3bc29088f5002e 0xe3428b805f0f7e 0x59c3ef820d0662) (w 0x5e21380110fd2 0x218453a83df03c9 0x14843d782b70eba 0x1fa402387bf17ce)))) (q (q (q (w 0xc2e1824f0022 0x17e0708312808f 0x1fec00880510fd1 0x1f740268047002e) (w 0x334c0584017802a 0x1f8c24e87dd0f9a 0x1fbc00a804d002e 0x11e00887e9058e)) (q (w 0xb1c3f780570161 0x3f2028c0110fd2 0x2a40dd8949010e 0xf2419c82d70516) (w 0x2e2c14a8bd306be 0xb1412582130e26 0x15421481271332 0x5b44ba84d10f5e))) (q (q (w 0x142c30b8923124a 0x1fe424e856d02ce 0xb1c3f780df034a 0x4410687e901e6) (w 0x21843b386c70e4a 0x207c3b087830eba 0x14402f80030fc6 0x185c3ee837d008e)) (q (w 0x1fe400a804d002e 0x11e00187df049e 0x1d9c16287251251 0x2f1c40f805b024e) (w 0x3bc29083cd124a 0x1f7c10680470f7e 0x443f4801502ce 0x5c3f1849d0fba))))) (q (q (q (q (w 0x93c3fc89cd009a 0xcc403a40178006 0x1f7400a824f002e 0x1fa431c80030ff2) (w 0xbc18940158022 0xc3200bc0030022 0xc188402f8006 0x1460018312808f)) (q (w 0x3fa02bc0030231 0xc08d405b8006 0x186001833680bf 0xdc2031c0030669) (w 0xc1be40658006 0x1a6001884280cf 0x23c2039c0031115 0xc06f40758006))) (q (q (w 0x216001899280f7 0x1ab2043c0030735 0xc38a40898006 0x1600180048117) (w 0x287a047c00301a1 0xc48e409b8006 0x286001889a813b 0x22ba052c0031559)) (q (w 0xc5f040a98006 0x2be0018bca815b 0x2eda058c00314f1 0xc64f40b38006) (w 0x2f600188b0816b 0x225205fc003073d 0xc4f640c18006 0x31e0018a0e8187)))) (q (q (q (w 0x2642064c00313a5 0xc5eb40cb8006 0x33e0018112819b 0x2be2068c00313f1) (w 0xc0af40d78006 0x376001836281b7 0x1b206fc003049d 0xc126406d8006)) (q (w 0x96001802481cb 0xd12074c003048d 0xc04b40ed8006 0x3be00182f8812f) (w 0x62001c003087d 0x37c07685c31172 0x1d4035803681e3 0x37c07680170032))) (q (q (w 0x3402d817e802f 0x6651a809b184a 0x1fc2013c0df004d 0x4b43844015802a) (w 0x1ed201bc38d0662 0x514212405b81e2 0x1dfc56887af01ba 0x5c3f185a91442)) (q (w 0x1fd402685ed09f2 0xe3401387b500b6 0x1fe401c87b50fbe 0x1eba00bc01d002a) (w 0xe43ef8c4b097e 0xe454d87de803b 0x124c21c40278ff2 0x1c3462581f3126a)))))) (q (q (q (q (q (w 0x1f7c01387a30e4a 0x7202dc7f90072 0xe3402d87cd117a 0x18e43fc80390fbe) (w 0x442e187e90fea 0x5c00a80df009a 0x13440d87f4803b 0x1fe401c87df071a)) (q (w 0x28c47d405b802a 0x50400681610137 0x268403d80db15ba 0x8842ab803900ce) (w 0x1c442389288147 0xdc3e680a30f7e 0x312c4d3840b0f5e 0x1c9438686c70ed6))) (q (q (w 0xcc402d87a30f3a 0x1fe401c87df071a 0x17b400b81670cc6 0x743f181a10fea) (w 0x1fa431c8015009a 0x1fe200ac6490022 0x4447640178f2e 0x13c3fd4015802a)) (q (w 0x1fa458a8015003b 0x29a00ac7dd0022 0x36c00681590136 0x5044d0806716e6) (w 0xde110855700f6 0x1fa200ac64d0029 0x4400b40398022 0x4601c8639002a)))) (q (q (q (w 0x1fbc00ac0a50f69 0x2d8201cc7e9002f 0x333c1d9404d8022 0x1c6c35e80bd0f7e) (w 0x4b402689ef0ff2 0x1f743e6838d0662 0xe43ef87e9041a 0xfcc019404f8fe2)) (q (w 0x864612809501ca 0x640c080ef0422 0x140404185c50896 0x3c0474019819e) (w 0x1b1c22c817307fe 0x10d439986e70262 0x274429b85411222 0x84c3d7850d093e))) (q (q (w 0x32404381eb07be 0x443f181a51342 0x5c40008998801f 0xd5407d86e9108e) (w 0x1c3436389a712fa 0xf141a58a710522 0xd52000c38d0662 0x43b3807912fa)) (q (w 0xcc410683c514e2 0x32f44e44001871a 0x3ac0d383550ae6 0x1d8c02c80791702) (w 0x43d187a10e1a 0x1f8c3fb800f0f7e 0xd1c538804d0176 0xe34198820d078a))))) (q (q (q (q (w 0xce2d689948003 0x4405d87e30fe6 0x19c00740018002 0xe54657400f8ff2) (w 0x1d8c02c8b8101d6 0x1efc019800e80b7 0x204436089a700b6 0x438d871f0e46)) (q (w 0xcc405d87e3009a 0x1f743f987f7071a 0x440278039041a 0x16a000c7ef0fd2) (w 0x1f7a007c05901c6 0x32000c7f10002 0x11a019c0c1013a 0x201cc05f01ca))) (q (q (w 0x1d401940018c9a 0x13e132826b008f 0x16604b8bf90656 0x2da2000c0010fdd) (w 0x2afc1a387f30cba 0x4b419889ef0e36 0x17e00887cd0fba 0x24a4024880500f1)) (q (w 0x16a024c331041a 0x1c8c40886c1134e 0x1c2202dc71b0e3e 0x1e4024875f0262) (w 0x16c538892905b6 0x126198820d071a 0x1243df804316d1 0x5402f80bb0fc6)))) (q (q (q (w 0x185c34587dd0fe6 0x1fa400880010cc6 0x19343ef87f10fde 0x2e40b840018fde) (w 0x1c6c35e85750792 0xcc41c689ef11f2 0x21441c94015841a 0x242400040498aea)) (q (w 0x85455740018022 0x19fc2f3405b81a2 0x4403280a10cbe 0x19401780e900bf) (w 0xbd4074827480cf 0x340728050810f 0x9bc562405181ae 0x1ec022803d00a2))) (q (q (w 0xba03dc5bd00ca 0x445b1402f81d2 0x1f3402587ae811f 0x1b43da81f50416) (w 0x1ebc1808a608097 0x312453d8099091e 0x1e8436c8763039e 0x4b41cb866b0f46)) (q (w 0x1fd204ac06d0f6a 0x1f34153807b10a6 0x1f74266804b012a 0x14400387f70c9a) (w 0x252025c065015e 0x1ed40fa88e300aa 0xab202ac49d00da 0x115c02d809101d2)))))))) (q (q (q (q (q (q (q (w 0x1144d0815310fa 0xf9462680550f9a 0x1b402587e30a16 0x1f743f487f10fe6) (w 0x1443fb80bd0c9a 0x4403280af10ee 0x5640178052808b 0x14cc2a187cd042a)) (q (w 0x1fc40288007008a 0x405780650fde 0x19fc0504007811e 0x1165538066805f) (w 0x1143f1849d19a1 0x1ed432687dd072e 0x150c01787f700da 0x1fcc18f87f10f9a))) (q (q (w 0x19444240458022 0x3c18c859e8097 0x1dfc3c386c70ed2 0x12c30d82410f12) (w 0x127432487f50bda 0x80405d87e3189a 0x26a43fb806d0f6a 0xbc022831f0022)) (q (w 0x23c3f787f10fe6 0x4400387bf0002 0x1e00887f28003 0x10c2007c50100d1) (w 0xaec12f844f0db2 0x152c24f874d08f2 0x8bc20385ad0472 0x1494394800f0fc6)))) (q (q (q (w 0x81c29e84df0a36 0x4e43ef838d0f7e 0x4e463d80010f9a 0x1efc10380070f9a) (w 0xbe00087df017a 0x8640a382f3008d 0x17424787af00fa 0x1f8c517875b0aea)) (q (w 0x1f7c103802f0032 0x14f406780bd0f7e 0xb1c3f487b50002 0x1c31b80010ff2) (w 0x166c3ef40198fee 0x2fa00cc0010032 0x107a017c4e300ea 0xb742d385fd08e6))) (q (q (w 0x21b415782690c06 0xd1c03a804915b6 0x1ebc01987e3093e 0xbc03e806b0106) (w 0x1fd4103838d0b76 0x137c05e87bf0fbe 0x1ed400080190a7a 0x416387f90fd2)) (q (w 0x6600386370fee 0x2ddc3e884750df5 0x23e4413857505ce 0xa8400a8291056a) (w 0x27d45ce838d041a 0x6409a853d0fbe 0x1e438740158002 0x232c51780610eb6))))) (q (q (q (q (w 0x110c3fa83911076 0xd1c02c864b0f9a 0xc05f87bf0e6e 0x1cc3ee80a9004a) (w 0xb1c3ef87b50fd2 0x54000853d0ff2 0x18a413e4003809a 0x2c4019865f00de)) (q (w 0xca00cc5c500ea 0x18bc319806f0cae 0x6417682d104fa 0xc14020402f8b8a) (w 0x16b4006891f07d6 0x1f8c04484d5080e 0x59c195802f0a12 0x1e5c01c80bd0fe6))) (q (q (w 0x123c008809709be 0x1643e6823b0e52 0x1f7c10681670a7a 0x137c3cb804f017a) (w 0x10f426d400d8002 0x1bc01e80c30112 0x171400c82ed04fa 0x1db401a8b068033)) (q (w 0x1e43a4815d0dc2 0x8bc04484070b5a 0x1d6c00c85090fc6 0x340918963183e) (w 0x1f7c3f981670a7a 0x13c05e87bf0072 0x1f7400084df0f2e 0x1fe43ee897b0022)))) (q (q (q (w 0x2d8400180150fee 0x19fc32e40038022 0xc3fc80650fee 0x2132001c01116c2) (w 0x73c0e6809f031a 0x12e43d780cd0f9a 0x1dac3c181bf06da 0x1e8c3ce879f0db2)) (q (w 0x2dc51c825f04ba 0xe3429e85ab0bda 0xfb422b400d840e 0x8f400d841300fe) (w 0x16f401180e5184a 0x604091800d0fea 0x1f8c41e8083030a 0x1c3ef8317058e))) (q (q (w 0x1a2c1fa87b5019e 0x1efc33180030c2e 0x4400087f9017a 0x2f43df820709d2) (w 0x1f7c001853d0ff2 0x18645ce400d8002 0x429e820d13ea 0x1f7c006838d0006)) (q (w 0x3600082c70fd2 0x110c3fa85071079 0x2a439b80590c96 0xc3da87f9019e) (w 0x343ee8039058e 0x236464c40158002 0x2dc51c82610f3a 0xe1c1e087c48037)))))) (q (q (q (q (q (w 0xabc1aa8c830036 0x1ae437186eb0162 0x1c6c3ad877f17f6 0x17b45d880210936) (w 0x9429e88530b56 0x1fe402187bf12f6 0xc30b868b002a 0x1f743ef80070cc6)) (q (w 0xb1c3f48001001a 0x17a006c04d0002 0x9f40438b0108a2 0x198c2de806f0876) (w 0x28a43f1401584de 0x4d45cd87f5002a 0x19401986170a7a 0x5605e87bf0402))) (q (q (w 0x214c03187111339 0x4bc3fa8ccd129e 0x6ac07087cd0c96 0x543ee804f010a) (w 0x2f401987bf0402 0x14f43da87f900ca 0x1b41df80030002 0xe0088b61001a)) (q (w 0x4006c2c70fd1 0x4400187e70006 0x2d41da40018fe2 0x1dc612400381aa) (w 0xa00ac17f030a 0x30c57340038cfa 0xe2e280028037 0x19f44d58a0916dd)))) (q (q (q (w 0x1fe418f80110006 0x1343f78001000e 0x33c00a40038fee 0x2200ac21d09fe) (w 0x3c505400986b2 0x19f426e865914d2 0x8600880cf09fe 0x1f3401080090ff1)) (q (w 0x455480150f7e 0xc7c3da806d0fbe 0x62004c0070006 0x19f4058801b04ce) (w 0x8e60f80588033 0x1c6c35e88471949 0xe443a288c914fe 0x8c3e68549025e))) (q (q (w 0x1f8c0b487dd0072 0xabc3df80710032 0x1e5c3ef80b10086 0x43fc867d0772) (w 0x134008816709be 0x1ed2004c0030012 0x845b4402f8196 0xfc3da8001000e)) (q (w 0x18dc00640098012 0x2600180070012 0x4003801916d1 0x73c0c4803a8067) (w 0xfa43a686d9039a 0x16b420383e110be 0xee09787e309be 0x180c3198a170b4d))))) (q (q (q (q (w 0xec3fa85bb032a 0x4bc1c88a5d0e56 0x1f3415782ed0a92 0x13c01180b10f7e) (w 0x137c003867d0086 0xcc01c8025062e 0xc0008009005e 0xa004c00716d2)) (q (w 0xe004804d001a 0x400386370015 0xc7a001c7f70006 0x1ed400887f3014a) (w 0x36418f40098fde 0x3600887f30002 0x26ac5b78a0b0cbd 0x1cfc01340258022))) (q (q (w 0x1f741c68001025a 0x9418f40278006 0xdc3df8ab9068e 0x312c3d780270f9a) (w 0x43fc83bf0cc6 0x1f74001838d0fe6 0xe3400188bd0022 0x2400689950fba)) (q (w 0x363f7864d009a 0x343f7864d007d 0x2c00040098012 0x260268009001b) (w 0x5b2012c02f0001 0x18742f88c95018a 0x1c43df81350bda 0xd40b38003017a)))) (q (q (q (w 0x1f740b487e30036 0x44000800909be 0x1f7409a803f0a1e 0xb421d40278012) (w 0x198c2de826f0832 0xb603780030c2e 0xb43fa8227004d 0x5a43f1801b09fa)) (q (w 0x59c05e87dd00e2 0x137c0018001004a 0xa0c04780110012 0x2d8400640038022) (w 0x2001c0110006 0x2c94004400d8196 0xc01c80230f9a 0x1fe400687b50016))) (q (q (w 0x2416387e90002 0x74000c01116c2 0x14fc007811e8007 0x2f43f883650f7e) (w 0x1f743e680210272 0xc26f87b50fee 0x2600087f9000e 0x1fc4049883d00d1)) (q (w 0x272c00187cd099e 0x243da87dd00e6 0x27f42b04009899e 0x2e00087fb015a) (w 0x14040c0887b1849 0x3626780730106 0x6ec13f80291849 0x1ebc10c807d0222))))))) (q (q (q (q (w 0x2f400a82d705c6 0x3426780730016 0x238440e85de801f 0xaa00dc49d0e3e) (w 0x101466687690b9a 0xc6418d83851316 0x3c00d83cb078e 0x2fc1a38075055e)) (q (w 0x343f185c7093a 0x81c00587f70b56 0x5405e87f10f7e 0x5c3da87dd00e6) (w 0x1c2ca84cf0012 0x1a004c0110ff2 0x69a004c009063e 0x2b943fe883f0e36))) (q (q (w 0x643f8400b8716 0x10c3e687bf0016 0x1e5c3fd8671003e 0x12006c00109be) (w 0x20fc35e80d30026 0x4d429f800b0ffa 0xa346474005841a 0x33042f8808b01ce)) (q (w 0x1da419d8a6f0026 0x1dfc38686c7101e 0x2464518816f0f12 0x1ebc2e482e30946) (w 0x1efc02b8081011a 0x1ee426f87970ff6 0x143e68135041a 0x343fb85ab081e)))) (q (q (q (w 0xc16387f9000e 0x44004803f0fba 0x126c055400b8002 0x8344948c13136a) (w 0x2df407180c6801f 0x1b043b186bb0026 0x3334007871f0e46 0x8343dc840f0016)) (q (w 0x1fdc2d58135058e 0xfc3ee87f9001a 0x2e00380030012 0x2c3f884fd1691) (w 0x1fec004803f001a 0xc26f87970fba 0x2e00080110ff2 0x3600882130165))) (q (q (w 0x3c05580e10035 0xc43d7800d0f7e 0x1fdc4a2849d0a6a 0x83420287cd003e) (w 0x101c20787f1000a 0x2c3f181690b5a 0x137c16381350f2e 0x1fec3ee87f90006)) (q (w 0x440038009007e 0x2f7400386370002 0x43fd82cd0002 0x217405087f88007) (w 0x18dc00080030fbe 0x110fe6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h44 h58 h60 h64 h92 h110 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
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
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2717947 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z790,(R Z1763 u97 97),(R Z2832 u53 53)⟩,⟨(R u84 Z186 84),(R u21 Z1044 21),(R u101 Z1988 101),Z3306⟩,⟨Z489,(R u84 Z1225 84),Z2264,Z3566⟩,⟨(R Z615 u92 92),Z1547,Z2486,Z3828⟩⟩,⟨⟨(R u65 Z62 65),Z812,(R Z1814 u97 97),(R Z2884 u64 64)⟩,⟨(R Z326 u5 5),(R u85 Z1107 85),Z2030,Z3337⟩,⟨Z510,(R (R Z1364 u25 25) u59 59),Z2342,Z3617⟩,⟨(R Z669 u69 69),Z1583,(R (R Z2618 u49 49) u59 59),Z3885⟩⟩,⟨⟨(R u65 Z115 65),Z900,Z1865,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z399,(R u85 Z1156 85),Z2056,Z3434⟩,⟨Z539,(R u85 Z1481 85),Z2390,Z3680⟩,⟨(R Z719 u110 110),Z1611,(R u84 Z2686 84),Z3959⟩⟩,⟨⟨Z159,(R (R Z957 u17 17) u20 20),(R u37 Z1913 37),(R (R Z3210 u110 110) u122 122)⟩,⟨Z459,Z1198,Z2188,Z3505⟩,⟨Z562,Z1527,Z2424,Z3761⟩,⟨Z774,Z1723,Z2796,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z794,Z1774,Z2842⟩,⟨Z285,(R u85 Z1066 85),(R u101 Z1999 101),(R Z3313 u124 124)⟩,⟨Z496,(R Z1309 u25 25),(R Z2274 u124 124),Z3575⟩,⟨Z619,Z1558,Z2586,Z3832⟩⟩,⟨⟨(R u65 Z67 65),Z816,Z1834,Z2900⟩,⟨Z334,(R u85 Z1111 85),Z2044,Z3384⟩,⟨Z516,(R u123 Z1385 123),Z2349,Z3635⟩,⟨Z689,Z1587,Z2647,Z3897⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z921 84),Z1869,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z403,(R u85 Z1166 85),Z2061,Z3447⟩,⟨Z544,Z1501,Z2401,Z3721⟩,⟨Z724,(R Z1631 u64 64),Z2753,Z3971⟩⟩,⟨⟨Z174,(R u84 Z969 84),(R u101 Z1935 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z465,(R u84 Z1213 84),(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨Z586,Z1533,Z2432,Z3784⟩,⟨Z778,Z1728,(R Z2803 u117 117),(R (R Z4121 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z804,Z1796,(R Z2855 u117 117)⟩,⟨Z293,(R u21 Z1078 21),Z2016,Z3319⟩,⟨Z500,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 Z2285 37),Z3587⟩,⟨(R Z644 u5 5),Z1563,(R (R Z2592 u113 113) u122 122),Z3868⟩⟩,⟨⟨(R u65 Z71 65),Z820,(R Z1842 u44 44),Z2909⟩,⟨Z344,(R u21 Z1130 21),Z2048,Z3399⟩,⟨Z520,Z1400,Z2355,Z3658⟩,⟨Z697,Z1595,Z2659,Z3918⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z925 84),(R u101 Z1889 101),Z3158⟩,⟨(R u1 Z408 1),(R u85 Z1170 85),(R (R Z2139 u41 41) u44 44),Z3454⟩,⟨Z548,Z1512,Z2412,Z3746⟩,⟨Z751,Z1648,Z2768,Z4035⟩⟩,⟨⟨Z178,(R Z988 u81 81),(R Z1957 u110 110),Z3292⟩,⟨Z473,Z1217,Z2250,Z3528⟩,⟨(R Z590 u44 44),Z1539,(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨Z782,Z1752,Z2813,(R (R Z4138 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z808,Z1801,Z2869⟩,⟨Z300,(R u85 Z1103 85),Z2023,Z3325⟩,⟨Z504,Z1346,Z2332,Z3613⟩,⟨Z656,Z1573,Z2604,Z3880⟩⟩,⟨⟨(R u1 Z91 1),Z824,Z1851,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z372,(R u21 Z1141 21),Z2052,Z3417⟩,⟨Z531,Z1447,Z2386,Z3665⟩,⟨Z708,Z1601,(R u84 Z2677 84),Z3946⟩⟩,⟨⟨Z148,(R Z934 u81 81),Z1905,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u65 Z434 65),Z1190,(R (R Z2167 u105 105) u122 122),Z3467⟩,⟨Z556,Z1516,Z2416,Z3756⟩,⟨Z768,Z1656,Z2791,Z4050⟩⟩,⟨⟨Z182,(R u84 Z1038 84),Z1983,Z3299⟩,⟨Z481,(R u84 Z1221 84),Z2256,Z3547⟩,⟨Z602,Z1543,(R Z2482 u110 110),Z3820⟩,⟨Z786,Z1756,Z2824,(R (R Z4165 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z791,Z1765,Z2839⟩,⟨(R u84 Z187 84),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1995 101),Z3310⟩,⟨Z491,(R u84 Z1226 84),Z2267,Z3569⟩,⟨(R Z616 u92 92),Z1553,(R Z2487 u110 110),Z3829⟩⟩,⟨⟨(R u65 Z63 65),Z813,(R Z1815 u97 97),(R Z2885 u64 64)⟩,⟨Z331,(R u85 Z1108 85),Z2031,Z3339⟩,⟨Z512,(R (R Z1365 u25 25) u59 59),Z2343,Z3618⟩,⟨(R Z670 u69 69),Z1584,(R Z2619 u59 59),Z3886⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z906 u17 17) u20 20),Z1866,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z400,(R u85 Z1157 85),Z2057,Z3436⟩,⟨Z541,(R u85 Z1487 85),Z2392,Z3708⟩,⟨(R Z720 u110 110),(R Z1628 u64 64),(R u84 Z2689 84),Z3964⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z959 u17 17) u20 20),(R u37 Z1914 37),Z3211⟩,⟨Z460,Z1202,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3506⟩,⟨Z563,Z1529,Z2426,Z3762⟩,⟨Z775,Z1725,Z2797,(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z795,Z1775,Z2851⟩,⟨Z287,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2000 101),(R Z3315 u124 124)⟩,⟨Z497,Z1331,(R Z2275 u124 124),Z3578⟩,⟨Z621,Z1559,(R (R Z2588 u113 113) u122 122),Z3854⟩⟩,⟨⟨(R u65 Z68 65),Z817,Z1837,Z2903⟩,⟨Z335,(R u85 Z1112 85),Z2045,Z3388⟩,⟨Z517,(R (R Z1388 u89 89) u92 92),Z2351,Z3652⟩,⟨Z690,Z1588,Z2648,Z3909⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z922 84),Z1870,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z404,(R u85 Z1167 85),Z2062,Z3449⟩,⟨Z545,Z1503,Z2404,Z3722⟩,⟨Z746,(R Z1632 u64 64),Z2765,Z3972⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z970 84),(R u101 Z1937 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z470,(R u84 Z1214 84),(R (R Z2196 u41 41) u59 59),Z3522⟩,⟨(R Z587 u44 44),Z1536,Z2434,Z3787⟩,⟨Z779,(R Z1737 u33 33),Z2806,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z805,Z1797,(R Z2856 u117 117)⟩,⟨(R Z296 u69 69),(R u21 Z1080 21),Z2017,Z3321⟩,⟨Z501,(R (R Z1339 u89 89) u122 122),(R u101 Z2317 101),Z3601⟩,⟨Z645,Z1566,(R Z2593 u122 122),Z3873⟩⟩,⟨⟨Z87,Z821,(R Z1843 u44 44),Z2910⟩,⟨Z346,(R u21 Z1131 21),Z2049,Z3403⟩,⟨Z521,Z1406,Z2382,Z3660⟩,⟨Z698,Z1596,(R (R Z2669 u20 20) u60 60),Z3919⟩⟩,⟨⟨Z139,Z926,(R u101 Z1891 101),(R u58 Z3177 58)⟩,⟨(R u1 Z411 1),(R u85 Z1171 85),Z2158,Z3456⟩,⟨Z550,Z1513,Z2413,Z3747⟩,⟨Z753,(R Z1653 u92 92),(R Z2776 u53 53),Z4041⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1018 84),Z1958,Z3293⟩,⟨Z474,Z1218,Z2251,Z3540⟩,⟨(R Z591 u44 44),Z1540,(R (R Z2458 u44 44) u64 64),Z3795⟩,⟨Z783,Z1753,Z2814,(R (R Z4145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z809,Z1809,(R Z2880 u64 64)⟩,⟨Z305,(R u85 Z1104 85),Z2025,Z3327⟩,⟨Z505,Z1347,Z2333,Z3614⟩,⟨Z657,Z1577,Z2613,Z3881⟩⟩,⟨⟨(R u1 Z100 1),Z826,Z1852,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z375,(R u21 Z1142 21),Z2053,Z3427⟩,⟨Z532,(R u21 Z1449 21),Z2387,Z3666⟩,⟨Z709,Z1603,(R u84 Z2680 84),Z3950⟩⟩,⟨⟨Z150,Z936,(R u37 Z1907 37),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z437 65),Z1191,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3491⟩,⟨Z557,Z1517,Z2417,Z3758⟩,⟨Z771,(R Z1657 u92 92),Z2792,Z4055⟩⟩,⟨⟨(R u84 Z183 84),(R (R u84 Z1039 84) u92 92),(R u101 Z1985 101),Z3300⟩,⟨Z484,Z1222,Z2258,Z3551⟩,⟨(R Z612 u92 92),Z1544,(R Z2483 u110 110),Z3823⟩,⟨Z787,Z1758,Z2826,(R (R Z4166 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z792,Z1770,Z2840⟩,⟨Z189,(R u85 Z1060 85),(R u101 Z1997 101),(R Z3311 u124 124)⟩,⟨Z492,(R u84 Z1227 84),(R Z2270 u124 124),Z3570⟩,⟨(R Z617 u92 92),Z1554,Z2541,Z3830⟩⟩,⟨⟨(R u65 Z64 65),Z814,(R Z1817 u97 97),Z2887⟩,⟨Z332,(R u85 Z1109 85),Z2042,Z3341⟩,⟨Z513,(R Z1366 u59 59),Z2344,Z3619⟩,⟨Z671,Z1585,(R (R Z2620 u49 49) u59 59),Z3895⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z907 u17 17) u20 20),Z1867,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z401,(R u85 Z1158 85),Z2058,Z3437⟩,⟨Z542,(R (R Z1496 u89 89) u125 125),Z2394,Z3716⟩,⟨(R Z721 u110 110),(R Z1629 u64 64),(R u84 Z2692 84),Z3965⟩⟩,⟨⟨Z172,(R u84 Z967 84),(R u101 Z1932 101),Z3231⟩,⟨Z462,(R Z1203 u20 20),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3517⟩,⟨Z564,Z1530,Z2428,Z3763⟩,⟨Z776,Z1726,Z2799,Z4115⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z796,Z1782,Z2852⟩,⟨Z288,Z1076,Z2009,Z3317⟩,⟨Z498,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2276,Z3579⟩,⟨Z622,Z1560,(R (R Z2589 u113 113) u122 122),Z3861⟩⟩,⟨⟨(R u65 Z69 65),Z818,(R Z1839 u44 44),Z2907⟩,⟨Z336,Z1128,Z2046,Z3390⟩,⟨Z518,Z1395,Z2352,Z3654⟩,⟨Z692,Z1589,Z2650,Z3910⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z923 84),(R u37 Z1875 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z405,(R u85 Z1168 85),Z2063,Z3451⟩,⟨Z546,Z1504,Z2409,Z3724⟩,⟨Z747,Z1635,Z2766,(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨Z176,(R u84 Z971 84),(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z471,(R u84 Z1215 84),(R u123 Z2215 123),Z3524⟩,⟨(R Z588 u44 44),Z1537,Z2435,Z3789⟩,⟨Z780,Z1749,Z2811,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z806,Z1798,(R Z2858 u117 117)⟩,⟨(R Z297 u69 69),(R u21 Z1085 21),Z2019,Z3322⟩,⟨Z502,(R (R Z1340 u92 92) u122 122),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3602⟩,⟨Z647,Z1571,Z2594,Z3874⟩⟩,⟨⟨Z88,Z822,(R Z1844 u44 44),Z2911⟩,⟨(R Z350 u69 69),(R u21 Z1133 21),Z2050,Z3408⟩,⟨Z522,(R (R Z1416 u20 20) u60 60),Z2383,Z3661⟩,⟨Z700,Z1598,(R (R Z2671 u20 20) u60 60),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z927,(R u101 Z1895 101),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u1 Z417 1),Z1180,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3458⟩,⟨Z551,Z1514,Z2414,Z3749⟩,⟨Z760,(R Z1654 u92 92),(R Z2778 u53 53),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z180,(R (R u84 Z1036 84) u92 92),(R u37 Z1961 37),Z3294⟩,⟨Z475,(R u84 Z1219 84),Z2253,Z3545⟩,⟨Z592,Z1541,(R (R Z2460 u44 44) u64 64),Z3800⟩,⟨Z784,Z1754,Z2815,(R (R Z4151 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z810,(R Z1812 u97 97),(R Z2881 u64 64)⟩,⟨Z308,(R u85 Z1105 85),Z2028,Z3328⟩,⟨Z506,Z1358,Z2340,Z3615⟩,⟨Z660,Z1580,(R (R Z2615 u49 49) u59 59),Z3883⟩⟩,⟨⟨(R u1 Z102 1),Z827,Z1859,(R u58 (R u57 Z2954 57) 58)⟩,⟨Z377,(R u21 Z1143 21),Z2054,Z3432⟩,⟨Z534,(R u21 Z1461 21),Z2388,Z3668⟩,⟨Z714,Z1605,(R u84 Z2683 84),Z3952⟩⟩,⟨⟨Z152,Z954,(R u37 Z1910 37),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u65 Z443 65),Z1196,(R (R Z2169 u110 110) u122 122),Z3495⟩,⟨Z560,Z1520,Z2418,Z3759⟩,⟨Z772,(R Z1658 u92 92),Z2793,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u84 Z184 84),(R (R u84 Z1040 84) u92 92),(R u101 Z1986 101),Z3304⟩,⟨Z486,Z1223,Z2260,Z3563⟩,⟨Z613,Z1545,(R Z2484 u110 110),Z3825⟩,⟨Z788,(R Z1760 u97 97),(R Z2829 u53 53),Z788⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z793,Z1773,Z2841⟩,⟨Z284,(R u85 Z1062 85),(R u101 Z1998 101),(R Z3312 u124 124)⟩,⟨Z495,Z1288,(R Z2272 u124 124),Z3572⟩,⟨Z618,Z1557,Z2579,Z3831⟩⟩,⟨⟨(R u65 Z65 65),Z815,Z1818,Z2890⟩,⟨Z333,(R u85 Z1110 85),Z2043,Z3351⟩,⟨Z515,(R (R Z1367 u25 25) u59 59),Z2345,Z3620⟩,⟨Z684,Z1586,(R Z2643 u113 113),Z3896⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z920 84),Z1868,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z402,(R u85 Z1159 85),Z2060,Z3439⟩,⟨Z543,Z1500,Z2399,Z3719⟩,⟨(R Z723 u110 110),(R Z1630 u64 64),(R Z2694 u124 124),Z3966⟩⟩,⟨⟨(R u84 Z173 84),(R u84 Z968 84),(R u101 Z1934 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z463,(R Z1205 u20 20),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3519⟩,⟨Z565,Z1532,Z2429,Z3764⟩,⟨Z777,Z1727,(R Z2802 u117 117),Z4116⟩⟩⟩,⟨⟨⟨Z35,Z797,Z1785,(R Z2854 u117 117)⟩,⟨Z289,(R u21 Z1077 21),Z2011,Z3318⟩,⟨Z499,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u37 Z2278 37),Z3586⟩,⟨(R Z642 u5 5),Z1562,(R (R Z2591 u113 113) u122 122),Z3866⟩⟩,⟨⟨(R u65 Z70 65),Z819,(R Z1840 u44 44),Z2908⟩,⟨Z343,Z1129,Z2047,Z3395⟩,⟨Z519,Z1397,Z2354,Z3656⟩,⟨Z694,Z1591,Z2653,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z924 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u123 Z3050 123) u124 124)⟩,⟨Z406,(R u85 Z1169 85),Z2117,Z3452⟩,⟨Z547,Z1511,Z2411,Z3742⟩,⟨Z749,Z1646,Z2767,Z4034⟩⟩,⟨⟨(R u84 Z177 84),(R u84 Z972 84),(R u101 Z1941 101),(R Z3261 u125 125)⟩,⟨Z472,Z1216,(R Z2218 u105 105),Z3525⟩,⟨(R Z589 u44 44),Z1538,Z2437,Z3791⟩,⟨Z781,Z1750,Z2812,(R (R Z4130 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z807,Z1800,Z2859⟩,⟨(R Z298 u69 69),Z1102,Z2022,Z3323⟩,⟨Z503,Z1341,Z2330,Z3610⟩,⟨Z648,Z1572,Z2600,Z3875⟩⟩,⟨⟨(R u1 Z90 1),Z823,Z1850,(R u58 (R u57 Z2951 57) 58)⟩,⟨(R Z352 u69 69),(R u21 Z1140 21),Z2051,Z3412⟩,⟨Z528,(R (R Z1418 u20 20) u60 60),Z2385,Z3663⟩,⟨Z702,Z1599,Z2674,Z3940⟩⟩,⟨⟨Z146,Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3199⟩,⟨(R (R Z429 u25 25) u41 41),Z1182,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3465⟩,⟨Z555,Z1515,Z2415,Z3752⟩,⟨Z761,(R Z1655 u92 92),Z2790,Z4049⟩⟩,⟨⟨(R u84 Z181 84),(R (R u84 Z1037 84) u92 92),(R u37 Z1971 37),Z3298⟩,⟨Z476,(R u84 Z1220 84),Z2254,Z3546⟩,⟨Z593,Z1542,(R (R Z2461 u44 44) u64 64),Z3816⟩,⟨Z785,Z1755,Z2823,(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z811,(R Z1813 u97 97),(R Z2883 u64 64)⟩,⟨(R Z323 u5 5),(R u85 Z1106 85),Z2029,Z3333⟩,⟨Z507,(R (R Z1363 u25 25) u59 59),Z2341,Z3616⟩,⟨(R Z665 u69 69),Z1582,(R (R Z2616 u49 49) u59 59),Z3884⟩⟩,⟨⟨(R u1 Z103 1),Z883,Z1864,(R u58 (R u57 Z2955 57) 58)⟩,⟨Z379,Z1154,Z2055,Z3433⟩,⟨Z538,(R u85 Z1475 85),Z2389,Z3670⟩,⟨Z718,Z1606,Z2685,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z156,Z956,(R u37 Z1911 37),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R (R Z455 u89 89) u105 105),Z1197,Z2170,Z3500⟩,⟨Z561,Z1525,Z2421,Z3760⟩,⟨Z773,Z1712,Z2794,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z185,(R (R u84 Z1041 84) u92 92),(R u101 Z1987 101),Z3305⟩,⟨Z488,Z1224,Z2262,Z3564⟩,⟨(R Z614 u92 92),Z1546,(R Z2485 u110 110),Z3826⟩,⟨Z789,(R Z1761 u97 97),(R Z2830 u53 53),Z789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
