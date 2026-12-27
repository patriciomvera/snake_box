import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1557957 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 7583965261) (lf 14093884496544902529086)) (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 16846151899) (lf 3424553)) (node (lf 5838675991) (lf 68723570810909) (lf 125909249589412) (lf 3178861)) (node (lf 8117414155484147122316) (lf 14430052551) (lf 13577312605488242360368) (lf 15771828248))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 57727649128487) (lf 1728595) (lf 3187075)) (node (lf 114909770817677) (lf 3959857203) (lf 121510330736797) (lf 3408183)) (node (lf 963857191877664914) (lf 1040447) (lf 893035) (lf 3539315)) (node (lf 8191075032088930599054) (lf 936859236700815496) (lf 811059) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 120960574963908) (lf 3211529)) (node (lf 12013756563) (lf 12148056213) (lf 140202699612375) (lf 3342661)) (node (lf 32437673631771) (lf 1441185969645944864) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 2214797329) (lf 5436448837) (lf 8523800663) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 125358687682646) (lf 110510650499207) (lf 110510650499207)) (lf 3288719399) (lf 999917328870719638) (lf 3391773)) (node (lf 117108525670547) (lf 12819325107) (lf 663585) (lf 3318163)) (node (lf 51131384602653) (lf 125907840344261) (lf 17114734831) (lf 131951059927056)) (node (lf 1859747) (lf 7449862223) (lf 68727732019261) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 131952670539816) (lf 1335429) (lf 1335429)) (lf 3154452519) (lf 101553901283135817486237712) (lf 17114816751)) (node (lf 9961593105863934074886) (lf 7583703085) (lf 1810525) (lf 3195179)) (node (lf 47830836371463) (lf 103915996946589) (lf 16040648871) (lf 3244399)) (node (lf 86441664369572614550798350) (lf 118211393151111) (lf 16175194289) (lf 86871887822876))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 14698602707) (lf 3260675)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 1135028616763637916) (lf 3522871)) (node (lf 1677910025) (lf 69823216705567) (lf 1941739) (lf 3219847)) (node (lf 8191210140077751713934) (lf 647245) (lf 2056403) (lf 10603487262))) (node (node (node (lf 13355835527) (lf 13422649416) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 120960574849172) (lf 3293461)) (node (lf 29139004465171) (lf 1396180759832051734) (lf 122609976598687) (lf 3293515)) (node (lf 102815008792731) (lf 565315) (lf 139104127590573) (lf 85771570872336)) (node (lf 88521357631633) (lf 14027432133) (lf 8523849851) (lf 11275624488))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 712729) (lf 3490079)) (node (lf 117108525703317) (lf 9224227824150620029082) (lf 1876069) (lf 3473761)) (node (lf 103914654638235) (lf 125907571875973) (lf 17114718383) (lf 86871619387416)) (node (lf 29139809902597) (lf 16040730831) (lf 14020088513050675216444) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 132505178579145) (lf 140204578824415)) (node (lf 96217938911367) (lf 97318524493969) (lf 8389369933) (lf 3326251)) (node (lf 87421443301523) (lf 1135011022429913244) (lf 15973531814) (lf 3408241)) (node (lf 87421577519247) (lf 1646665) (lf 1007733) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 11342749833) (lf 1744981) (lf 3350935)) (node (lf 1543675923) (lf 11363464594523139899412) (lf 6376054863) (lf 3408193)) (node (lf 10805780631) (lf 140200551768223) (lf 1941613) (lf 3441021)) (node (lf 2214846489) (lf 1679555) (lf 1728691) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 139651399532616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 122609976631495) (lf 3293463)) (node (lf 46732801155093) (lf 1482905) (lf 1144036915530088606) (lf 3408215)) (node (lf 120407194820755) (lf 1614019) (lf 8855504637150434525356) (lf 92368640737296)) (node (lf 1335331) (lf 15906480325) (lf 8523833403) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 131956697071716) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1549285556453179416) (lf 3227941)) (node (lf 99516339626117) (lf 8389107771) (lf 107598678076773038304280612) (lf 3375461)) (node (lf 121508719763613) (lf 125908377182341) (lf 1974385) (lf 98966247473176)) (node (lf 55528894275589) (lf 13893165199) (lf 16980599005) (lf 16912769148)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1080978823360118984) (lf 2089201)) (node (lf 44533509398543) (lf 132503030833321) (lf 139103053766869) (lf 3473717)) (node (lf 118207768879239) (lf 516155) (lf 57731139051561) (lf 3506545)) (node (lf 122606218076303) (lf 114912455614601) (lf 974899) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 16107724912) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 121510330785989) (lf 3514795)) (node (lf 12013707411) (lf 93091568025196665124454420) (lf 6375989279) (lf 3522881)) (node (lf 10805780617) (lf 4228259873) (lf 68727060930637) (lf 3359103)) (node (lf 2214830105) (lf 1794255) (lf 8389566517) (lf 117658348077086))) (node (node (node (lf 22541666230281) (lf 15772319828) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 122060220809414) (lf 3162395)) (node (lf 83418980732527781374738436) (lf 94905178124558541550665754) (lf 6376103969) (lf 3178841)) (node (lf 1286173) (lf 1613893) (lf 69826572574799) (lf 109960827043856)) (node (lf 811043) (lf 1695823) (lf 17114816699) (lf 14227767331))) (node (node (node (lf 6198790635083801870468) (lf 16108052592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 14967087323) (lf 3227943)) (node (lf 6641530511650192507012) (lf 4094009373) (lf 125909316706469) (lf 3539301)) (node (lf 6936696433977169445004) (lf 1630279) (lf 62129722695729) (lf 116558433779736)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 16980353213) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 5436448785) (lf 14093884496544902398014)) (node (node (lf 918828891648401540) (lf 139654083887216) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719401) (lf 14967070875) (lf 3457321)) (node (lf 2080563219) (lf 103916399665309) (lf 1062975421309026468) (lf 3309933)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 13577312604388730732592) (lf 131951596797976))) (node (node (node (lf 9463472261) (lf 13422362691) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 14430150867) (lf 3195139)) (node (lf 97317584773257) (lf 483379) (lf 139103053717661) (lf 3424567)) (node (lf 963853893275631750) (lf 8523341871) (lf 909419) (lf 3252619)) (node (lf 8191210140627843104918) (lf 110514207752328) (lf 679987) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 116561655005256) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 120960574963860) (lf 3293449)) (node (lf 14161240211) (lf 846776247694688404) (lf 122610245099679) (lf 3162443)) (node (lf 50029859676187) (lf 175926021586976) (lf 132507057823949) (lf 3506559)) (node (lf 270361) (lf 7315529805) (lf 1040503) (lf 138549069316126))) (node (node (node (lf 110511187370119) (lf 14362173526) (lf 110511187370119) (lf 110511187370119)) (lf 4228259887) (lf 712789) (lf 3440925)) (node (lf 117110136283283) (lf 12819325083) (lf 1585318752055590944) (lf 3342687)) (node (lf 85837127663781805736280084) (lf 112713432342661) (lf 16175194319) (lf 138548129792016)) (node (lf 1351717) (lf 7449731087) (lf 68726792364093) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 2751782919) (lf 132505178595529) (lf 17114816735)) (node (lf 87420906365063) (lf 3288670225) (lf 8389369947) (lf 3244331)) (node (lf 5838725143) (lf 139100905971869) (lf 15973761222) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 13893165191) (lf 16175177937) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 11342766245) (lf 14430134419) (lf 3293443)) (node (lf 7674638256168252850316) (lf 12550824083) (lf 1826911) (lf 3359035)) (node (lf 10330320810210796666888) (lf 8523341871) (lf 1958123) (lf 3375485)) (node (lf 1318945) (lf 745551) (lf 2056371) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 15772221512) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 1761367) (lf 3211543)) (node (lf 46732801122323) (lf 1396180759026647062) (lf 140202699579551) (lf 3342667)) (node (lf 120407194837147) (lf 581699) (lf 130307497500845) (lf 86871082516496)) (node (lf 88521357598865) (lf 14832771277) (lf 8389615707) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 696393) (lf 3522847)) (node (lf 99516071190661) (lf 1548349) (lf 59930430971941) (lf 3490145)) (node (lf 86322065875085) (lf 125908377247941) (lf 16040714415) (lf 10200834072)) (node (lf 55528894308389) (lf 14027448463) (lf 14020088513050138345532) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 11342766215) (lf 114912724066449) (lf 140204578824383)) (node (lf 927837190414786694) (lf 132503030849705) (lf 6241755165) (lf 3375413)) (node (lf 118207768879251) (lf 1135011022429847708) (lf 130857051930790) (lf 3441009)) (node (lf 105014032031895) (lf 4899512329) (lf 958515) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 6241820693) (lf 3416479)) (node (lf 1812111379) (lf 11363716799950764785700) (lf 8523604055) (lf 3440961)) (node (lf 10268893321) (lf 139650796044462) (lf 68727060930661) (lf 3473789)) (node (lf 2214846489) (lf 1794253) (lf 137454121795762) (lf 13087522846))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 122609976631447) (lf 3375385)) (node (lf 29139004465157) (lf 1384601) (lf 1144036915530023070) (lf 3424599)) (node (lf 981871590655615122) (lf 1630403) (lf 9298240007368015970476) (lf 98965710602256)) (node (lf 303139) (lf 13758931085) (lf 16980599003) (lf 1597603))) (node (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 6376104027) (lf 3260709)) (node (lf 117108525670533) (lf 4094074925) (lf 107598678058756990325784612) (lf 3391845)) (node (lf 103914386137229) (lf 7822338331541218279556) (lf 62129856946225) (lf 10201096216)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 16980598973) (lf 17046683683)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 1080978823360118928) (lf 2072817)) (node (lf 114908697059469) (lf 1080961229026328744) (lf 121510733455517) (lf 3506485)) (node (lf 118208171532435) (lf 8523341883) (lf 62129453998121) (lf 3539313)) (node (lf 105014031999119) (lf 114912455598217) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 16912449603) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 121510330785941) (lf 3547567)) (node (lf 10403111059) (lf 12148170917) (lf 8523603999) (lf 3547567)) (node (lf 720660063086346376) (lf 1441185969645944864) (lf 68727060930605) (lf 3383707)) (node (lf 2214830105) (lf 1794243) (lf 7852564565) (lf 125354929586206))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 122060220809366) (lf 3277083)) (node (lf 86321931657363) (lf 12819341499) (lf 778273) (lf 3211609)) (node (lf 33537051025429) (lf 55531042054213) (lf 69826572574767) (lf 116557896908816)) (node (lf 1351843) (lf 6376005711) (lf 16846119099) (lf 14228414548))) (node (node (node (lf 1155085) (lf 16912449643) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 14832853203) (lf 3309863)) (node (lf 1237015) (lf 8389107757) (lf 130307497435301) (lf 3178857)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 13577312605488510992464) (lf 117657945423896)) (node (lf 125906229436549) (lf 1712209) (lf 1139548160517701820) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 7583965257) (lf 14093884496544365527102)) (node (node (lf 918828892453732493) (lf 139654889193596) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703087) (lf 14698569883) (lf 3522857)) (node (lf 5838659603) (lf 139100906021045) (lf 129757741613220) (lf 3162479)) (node (lf 1302559) (lf 13490512007) (lf 16175194349) (lf 138548666662936))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 14698586323) (lf 3227907)) (node (lf 6493974569610265067656) (lf 417811) (lf 139103053652125) (lf 3473719)) (node (lf 963857191877664902) (lf 8523341855) (lf 876643) (lf 3449251)) (node (lf 8191210140627843104910) (lf 114362699792520) (lf 111830139851395718072385586) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 117661166649416) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 117112082825364) (lf 3293455)) (node (lf 7748434236364146507923) (lf 1396149972701069334) (lf 140202699612319) (lf 3195211)) (node (lf 10404369013426366930962) (lf 175925887369248) (lf 132507057823917) (lf 3539327)) (node (lf 270353) (lf 7315497029) (lf 974935) (lf 139648580960286))) (node (node (node (lf 110512261111943) (lf 15772336214) (lf 110512261111943) (lf 110512261111943)) (lf 3288719375) (lf 5839167513) (lf 3490077)) (node (lf 86321931657349) (lf 16845889723) (lf 1859683) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 125908377215173) (lf 16175194287) (lf 139647641436176)) (node (lf 29140078370853) (lf 14027448519) (lf 14020088513050675347548) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 114912858284177) (lf 17114718431)) (node (lf 96217938927759) (lf 7583703081) (lf 8389369941) (lf 3260715)) (node (lf 5838659591) (lf 139100905906333) (lf 15973761190) (lf 3342703)) (node (lf 88521357615255) (lf 14430036103) (lf 1085498367919390896) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 11879653543) (lf 14698569875) (lf 3318163)) (node (lf 7674638256168252850312) (lf 837768498751226002) (lf 6376087639) (lf 3350935)) (node (lf 84122774184073) (lf 8523341855) (lf 1925347) (lf 3391869)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 1859795) (lf 92369580261406))) (node (node (node (lf 13355901063) (lf 131954818023496) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 6376054807) (lf 3227927)) (node (lf 29139004497941) (lf 1396180759831953430) (lf 140202699514015) (lf 3293521)) (node (lf 120407060603027) (lf 680003) (lf 139104127393965) (lf 9663963152)) (node (lf 88521223381137) (lf 15906513101) (lf 8389615675) (lf 12080930868))) (node (node (node (lf 110511187370117) (lf 15301697636) (lf 110511187370117) (lf 110511187370117)) (lf 7449468943) (lf 696345) (lf 3178789)) (node (lf 117108257235077) (lf 4094124085) (lf 59930162274341) (lf 3514795)) (node (lf 103914386186381) (lf 117111747289221) (lf 140203773255855) (lf 10939990040)) (node (lf 55528088969221) (lf 14966972615) (lf 14020088509751603462204) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 132505178579089) (lf 1148555359906676926)) (node (lf 927837191354310790) (lf 132503030849681) (lf 8389369885) (lf 3391797)) (node (lf 87421443301511) (lf 1135011022027194524) (lf 62129454227529) (lf 3457393)) (node (lf 122606218076311) (lf 114912455614661) (lf 1007735) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 5704818709) (lf 3449251)) (node (lf 10134659219) (lf 11363716799950764785684) (lf 6376054815) (lf 3473729)) (node (lf 10805780629) (lf 139650796044446) (lf 62129722662989) (lf 3506557)) (node (lf 2214846481) (lf 1925325) (lf 8389566565) (lf 109961766567966))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 118211661586583) (lf 3424537)) (node (lf 46732801187861) (lf 12080971928) (lf 1144036915261587614) (lf 3490135)) (node (lf 981886983818403986) (lf 1728707) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 319523) (lf 15906611405) (lf 16980598971) (lf 13422362659))) (node (node (node (lf 110512261177481) (lf 139653278580836) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 6241869851) (lf 3309861)) (node (lf 117110136348821) (lf 4094074909) (lf 107598678076771388835266596) (lf 3424613)) (node (lf 121506572181645) (lf 8412634141899923931268) (lf 62129856913457) (lf 13087473688)) (node (lf 125905692598437) (lf 14966972559) (lf 16980484317) (lf 17046986878)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 1080978823360086160) (lf 17047716080)) (node (lf 114910844559503) (lf 1466419) (lf 139103053766813) (lf 3522869)) (node (lf 118208171532423) (lf 516143) (lf 1621357445551784008) (lf 3359091)) (node (lf 122608365592727) (lf 114362699792580) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (lf 1532077) (lf 117112149942421) (lf 3383707)) (node (lf 12013723795) (lf 12148170901) (lf 69825364418591) (lf 3178821)) (node (lf 1269787) (lf 175926021685296) (lf 68726792429645) (lf 3408255)) (node (lf 2214830097) (lf 1053962173398220994) (lf 7852564533) (lf 10604077086))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488437388) (lf 118211594469526) (lf 3293467)) (node (lf 117108257235091) (lf 12685107379) (lf 761937) (lf 3227993)) (node (lf 51129237069845) (lf 97926090784102505085681668) (lf 13503521126143666798638) (lf 117657408552976)) (node (lf 1368227) (lf 7449747535) (lf 9372081034554964132026) (lf 14362001443))) (node (node (node (lf 86321394720901) (lf 16913358972) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 16846135515) (lf 3375401)) (node (lf 1677910035) (lf 8389107741) (lf 129757741859012) (lf 3260777)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 13577312605488510992432) (lf 125354526933016)) (node (lf 6641602578041397330052) (lf 7583965263) (lf 2089087) (lf 109962437656616))))) (node (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 7583965201) (lf 14093884494345342271550)) (node (lf 918828892453707908) (lf 3288703017) (lf 9224371956933029675162) (lf 3162411)) (node (lf 2080563207) (lf 139100906021021) (lf 15235342503) (lf 3211631)) (node (lf 86441664369572614550798358) (lf 14430101703) (lf 16175194321) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 14295916691) (lf 3252619)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 1135028616763703500) (lf 3506487)) (node (lf 1253401) (lf 8523341883) (lf 1007723) (lf 3187075)) (node (lf 8191210140627843072142) (lf 114362699776136) (lf 2056419) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 125357748158536) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 990909030104334484) (lf 3178773)) (node (lf 1220629) (lf 1396180759832051750) (lf 140202699579599) (lf 3244363)) (node (lf 87421711769747) (lf 1597507) (lf 139104127590605) (lf 83572547584016)) (node (lf 88521357631641) (lf 7315628109) (lf 2056315) (lf 11274616867))) (node (node (node (lf 84122371432581) (lf 131955757547606) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 712777) (lf 3359007)) (node (lf 99516339658901) (lf 12550824091) (lf 1876195) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 17114718415) (lf 85772107743256)) (node (lf 55528357437477) (lf 14966989007) (lf 14020088513050675347516) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 132505178595473) (lf 17114718399)) (node (lf 113810124972175) (lf 7583703057) (lf 6241820701) (lf 3309867)) (node (lf 84023517438318590189256710) (lf 1135011022429913260) (lf 15168225446) (lf 3375473)) (node (lf 105014166282391) (lf 7896134315035445444742) (lf 974965) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 11342766217) (lf 8043744303020015894674) (lf 3326211)) (node (lf 7674638256168252833928) (lf 1482805) (lf 8523604059) (lf 3375425)) (node (lf 10268893333) (lf 140200551866527) (lf 2056427) (lf 3416479)) (node (lf 2214846493) (lf 1695949) (lf 1859763) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 138551887888456) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 103367511432038389123694614) (lf 3277079)) (node (lf 29138736029701) (lf 1482921) (lf 1144036915530088654) (lf 3391829)) (node (lf 102815008776339) (lf 811075) (lf 9298240007368016167116) (lf 10939924496)) (node (lf 88521156264080) (lf 14832738501) (lf 8523833435) (lf 1597475))) (node (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 598041) (lf 3195173)) (node (lf 117110136316053) (lf 4094124061) (lf 107598678076773038304280644) (lf 3539297)) (node (lf 121506572230797) (lf 125907840311429) (lf 9372026984762365821102) (lf 92369177608216)) (node (lf 55528894341157) (lf 16040714439) (lf 16980599021) (lf 16912449571)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 132505178546321) (lf 2089213)) (node (lf 1187857) (lf 97318390276241) (lf 68725718556701) (lf 3424565)) (node (lf 118208171548823) (lf 1564735) (lf 62129454227497) (lf 3482023)) (node (lf 105014032031887) (lf 110514274869385) (lf 974931) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 102762974726246480931749908) (lf 3482023)) (node (lf 10403094675) (lf 11363716796102272647188) (lf 8523604047) (lf 3506497)) (node (lf 10268876937) (lf 139650795946142) (lf 62129722662957) (lf 3539325)) (node (lf 270367) (lf 1695939) (lf 8389566549) (lf 116558836432926))) (node (node (node (lf 22541666164741) (lf 14227955796) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 122609976533143) (lf 3522841)) (node (lf 46732801122309) (lf 1531963) (lf 778333) (lf 3539287)) (node (lf 981886983952621714) (lf 1859779) (lf 1957999) (lf 13087408144)) (node (lf 417827) (lf 15906480269) (lf 17114816731) (lf 13423108168))) (node (node (node (lf 110512261243017) (lf 16107044971) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 6376087579) (lf 3211559)) (node (lf 117110136283269) (lf 8389107765) (lf 107598678076773038304034852) (lf 3457381)) (node (lf 121508719730829) (lf 8412670172895966150788) (lf 62129856716849) (lf 109961363914776)) (node (lf 125905424130181) (lf 16040714383) (lf 16980484285) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 1080978823225868432) (lf 3162371)) (node (lf 114908697043081) (lf 434227) (lf 139103053717709) (lf 3359031)) (node (lf 711652314142883974) (lf 516127) (lf 1621357445551554600) (lf 3391859)) (node (lf 7010483411371519295630) (lf 936859236700815496) (lf 1007667) (lf 10469859356))) (node (node (node (lf 2617434119) (lf 17046683715) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 121510330671253) (lf 3178761)) (node (lf 14161207443) (lf 103915996995749) (lf 105785658223678075989245982) (lf 3293509)) (node (lf 17044376608787) (lf 175926021685280) (lf 68726792429613) (lf 3441023)) (node (lf 270365) (lf 1679437) (lf 7852433461) (lf 15771877406))) (node (node (node (lf 84122371432583) (lf 139652204838996) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 122060220711062) (lf 3326235)) (node (lf 99516339626131) (lf 12685107355) (lf 761889) (lf 3277145)) (node (lf 51131384569883) (lf 117111747322053) (lf 13503584176538449985582) (lf 125353990062096)) (node (lf 1466531) (lf 5436465167) (lf 2072701) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 17047576702) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 14832853147) (lf 3408169)) (node (lf 2080579607) (lf 68723570810925) (lf 129757741858980) (lf 3309929)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 13577312605488510795824) (lf 10201423896)) (node (lf 8412526040113757855906) (lf 5436448841) (lf 14093884496544902529118) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc443c31f067d 0x17c03380169113 0x22362e486029117 0x180a447c5c3065a) (w 0x5a2cbc5970b3a 0x1bca2cec06300da 0xf4c04146f38e5e 0x224626384588107)) (q (w 0x223a449c73b0d3d 0x1cbc39648958976 0x226610482c6912f 0xb22049c27f0125) (w 0x1a9c44dc6030b3e 0x1b5431a86390e7e 0x38400b489d8da6 0x227e22084430062))) (q (q (w 0x2286085829f0591 0x116a451c2ab0665 0x1cec39c48a5822e 0x5a454c72b114f) (w 0x1f4455c111022a 0x1112456c0a70276 0x22c607b88af86ce 0xad2459c8970e21)) (q (w 0x1cbc33048b5819a 0x1a5c39286628cc3 0x22de39786b08cc7 0x1b92362c7290d89) (w 0x169245cc7390e76 0x1a5a38ec63d0e3a 0x132c22d48bb8e4a 0x1ebc40a88210846)))) (q (q (q (w 0x224c34948bd902e 0x59c33182b8917f 0xae61c0850e82cf 0x1adc375c6ed0dd5) (w 0x230e45b86949183 0x1102462c38108b9 0xb4c3fb48c786be 0xe0c22f48c985a2)) (q (w 0xc8430148cb8996 0x233e39d86ae919b 0xb1c468c8930d5d 0x67a46ac34311a7) (w 0xb4c3c748d7838e 0x1e44077879891b3 0x192e325810e91b7 0x13f246ec35f0891))) (q (q (w 0xa7c15848df8bea 0x238639d870e8563 0x1992316c62d0ca1 0x3bc42f46518c72) (w 0x1b8436440ef9042 0x199611b83ad0d1e 0x1a42471c0e3002d 0x110a348c2370c62)) (q (w 0x168427948e58846 0x23a626588a491cf 0x22e627188b9111d 0x1932475c1c70275) (w 0x3a440a464d8e46 0x110a46dc8db01ce 0x12841de48ed8946 0x23041a148ef8936))))) (q (q (q (q (w 0xe8c1e483a49183 0x23ce397869491e3 0x117247ac2d30ff9 0x233c39c48f78706) (w 0x23e64618344919f 0x180a47dc2d31019 0x174c24348fd8b9e 0x1a3e347823691ff)) (q (w 0xef2470c8e10e71 0x121a480c479079e 0x5a481c42d029a 0x5a482c1190226) (w 0x44c3d9c7ab0f66 0x1ee2483c1170232 0x241c3ef882d1156 0xe1c1be88449157))) (q (q (w 0x170c19082cc920f 0x185431e88510d3e 0x33415a82e10d26 0x242614e8813055a) (w 0xb2c485c8d1067d 0x185442885c30642 0x2424167821704ee 0xdc442385b505fa)) (q (w 0x6ec14e80bd002e 0x11f43cb884f0b66 0xf3c1de849b0932 0x81c0ee8443088a) (w 0x213a484c0fb1096 0x165442885e90c2e 0x1cc416282cb0642 0x1a5c31e86350d3e)))) (q (q (q (w 0xa7c17a82b50d26 0x140424488470b7a 0xbc3cb84411026 0x5c079803101ee) (w 0x3ec48480c7016a 0x108c10381dd08b6 0x22ee45d87309213 0xc042f4890d856a)) (q (w 0x243e2dc80cd092a 0xb1a44fc8ef113d 0x132c34f87b5063e 0x172434988510c7a) (w 0xa7c48782b50b2a 0x22ec2f448ef8602 0x16d410388ee921f 0x238e07b88e291df))) (q (q (w 0x211c06388ef1026 0xf3c42784fd088a 0x11e41de849f07aa 0x212c211889f0f2e) (w 0x23e4158491183ba 0x91a489c1eb051a 0x844116822b04ba 0x213417a89130ffa)) (q (w 0x213c30d85d50be6 0xf441e9884711de 0x16cc24083bd06d6 0x5c07180b91026) (w 0x110c22080c70062 0x227c3cb81bb1222 0xe3c42184231212 0x13c0ee83531096)))))) (q (q (q (q (q (w 0x17b22f9c5070a12 0x21a443384950a66 0xc8443586170c32 0x18d43588731067e) (w 0xad434a86970c66 0x17a2477c5bd053e 0xf541de4909892a 0xbc2228449084a)) (q (w 0x1404115825703fa 0x23bc430836509fa 0x77440b80cd05ea 0xb0a488c1bb10ca) (w 0xf2c18983a7004e 0x5c1af8449093e 0x16c42128427077a 0x245623e85b28627))) (q (q (w 0xd7c00b83bd0552 0xc4c222844306ce 0x8e4120831391c6 0x56448882cf042e) (w 0x1122471c86503ba 0x12841af891181e6 0x109421383bd002e 0x214c471879b113e)) (q (w 0x241c2f9838110ca 0x7741a9846f08da 0x23722f9c507009e 0x10941de88dd8942) (w 0x245e074889f11c7 0xd7c1d383cb0891 0x109421383bd0b3a 0x15542c6861c9233)))) (q (q (q (w 0x126423e86151237 0xd941ca83bd08f2 0x2464222844306be 0x37400b491986a6) (w 0xd4c48c891d81da 0x6fc17a88ee9233 0x394280879b10c2 0xb4440b8031005e)) (q (w 0x230c15a491f818e 0x1ee417a88891243 0x2dc06d819f0f36 0x4bc09a891f002e) (w 0xb4440b829f018e 0xb4c10b827704f2 0xa2c3ae491f83ba 0x1ac405483451247))) (q (q (w 0x18cc1cb8395010e 0x218434a850106c2 0xbd406a88ef056a 0xe04283879b037e) (w 0x72445648ef8b7e 0xa2c18f875d0f72 0x1d72456c345067e 0x22b40d581c5015a)) (q (w 0x22b61a98397072a 0x22ac492c0730275 0x6ac0e281b70eba 0x219c30c886a924f) (w 0xcfc48989298642 0x1ac4456850110c2 0xa7c15a86950c66 0xcfc1468928915b))))) (q (q (q (q (w 0x72c0414913868a 0x240c0c0817d09aa 0x185c2fa85d30bee 0xef42f6814d10d2) (w 0x140427f83610a62 0x1cb415981eb10c2 0x244c35886330d2a 0x21941a988ad0866)) (q (w 0x1c49385bf053e 0x170c14688d48107 0x186c43588670642 0xbdc43488ad8c2e) (w 0x7f447789270106 0xa7c4008207000e 0x214c2df891f04f2 0x8e413b826f1232))) (q (q (w 0xdf443282d3042e 0xb4440b81dd0a12 0x141c1c085f30ef6 0x2182041c353009e) (w 0x78c0f5853109fe 0x1a5439682b30bda 0xbdc48986b10c66 0xa7c4568869091a)) (q (w 0x1f405248ef8b7e 0x7140df875d0f36 0x167400b88ef0356 0x9bc48c88530106) (w 0x205c11c827904ee 0xb4c1688801042e 0x13c10381dd06a6 0x1dec1be85070a12)))) (q (q (q (w 0x20e1c088650be6 0xa3429987110b05 0x1a544338633080a 0xbdc2aa82b30b1a) (w 0x16f427488650bbe 0x69a2cec1eb0a32 0x1d743dc80ad0266 0x23be0d581c5036e)) (q (w 0x179c30c85c910d5 0x78c27f85310aa6 0x18cc34a872d0566 0x167448988610d62) (w 0x22b443485b905ee 0x8e413b826f11de 0x200410b8817053e 0xf941f682d305a2))) (q (q (w 0x21941c783af07e2 0x7741a988450ef6 0x217a1f8c04f040e 0x171c2e4861511ca) (w 0x17b42f38489091a 0x22b624485e88b3b 0x21542d485c70886 0x211c30e846b0c2a)) (q (w 0x167429884ff0b1a 0xacc15a81e3018e 0x16762dc86950e5a 0x23be08b81cb034d) (w 0x1f12489c7c10ec2 0x244c30c876511de 0xa2c146831f0642 0x18cc3588345067e))))))) (q (q (q (q (q (q (w 0x11122cec2f70b3a 0x4bc48288ef86e2 0x11ac42e842308b6 0x16762ce884f10e6) (w 0x227c1b6847d0951 0x2172489c4450886 0x1d2a48fc84f08d6 0xb141a2831f0516)) (q (w 0x18f4319869f0d62 0xbdc15986930d2a 0xab42d98913123e 0x45c22a8905015a) (w 0x4bc09981310226 0x217a493c35301f6 0xcfc2f68321091a 0x18cc31a86b10e62))) (q (q (w 0xacc29886950d2e 0x247c30e82f70b1a 0x116c2d484230c2a 0x16742de81eb124e) (w 0x16ca2cec2d106a6 0x44c48282ad1226 0x2054211845b025e 0xd4c2ce881308d6)) (q (w 0x2404221459d85a2 0x247648e8901888a 0x904240860b0bb9 0x11ac40a460b8486) (w 0x13fc42a49279026 0x160c494c1eb0a62 0x18dc34a87150566 0xd0c35886b50c66)))) (q (q (q (w 0x101428d828d063e 0x18de421885b0f6e 0x1cb416385950bd1 0x1ac431e86330d3e) (w 0xa3418f83430d5e 0x11ac246884d0f6a 0x16e430c84cb0c6e 0x22a4466492b85ee)) (q (w 0x17b4496c5c90b86 0x24be235848d10a2 0x170c46688a90bcd 0x14c4497885f0b92) (w 0xbdc495861d0b1a 0x1c0fe89270b72 0x247c30585b3055a 0x16742558451123a))) (q (q (w 0x90411c821906a6 0x222a228c2d10486 0x2b408b819f028e 0x1d6c3cc87b70b3b) (w 0x1e5c2ce87b49117 0x22943c4459d8eb2 0x222c211889f123a 0x6fc0db859d08d6)) (q (w 0xd4c22881ab038a 0xdb448d44518486 0x244c222861506e2 0x115c08d801701ee) (w 0x16ca22bc42306a6 0x90c3058901057a 0x229646882c49117 0x1da4454c31f1112))))) (q (q (q (q (w 0x222c22d80fb08ae 0x108c44f876705fa 0xb543c2846b0ef2 0x8641a984510eee) (w 0x1caa228c2430472 0x17a416284579126 0x1df42e483210b6a 0x111430a83710f0e)) (q (w 0x46c00b80f71226 0x125407d88a90ed2 0x222c3b3845b05fa 0x1e143bc8423113e) (w 0xcfa445c24305aa 0xbdc0db831f114a 0x244c48f89270f6e 0x115448282ad0b66))) (q (q (w 0x3ec0978113022e 0x78c31b445586a6 0x249c42f82b30c32 0x108c48e845a8c6f) (w 0x1a5444a8636914b 0x1ac431e86330e72 0x6dc18f833f0d5e 0x249c17b85b90f6e)) (q (w 0x23a42d486148c6f 0x137c2f4491b8996 0x1cec357872b067e 0xc842e182c70d3e) (w 0x246c42f891d8b92 0x249c2dc82f70c6e 0xb4422a88a5123e 0x90410c83531116)))) (q (q (q (w 0x115c16346378486 0x172419085c30bd2 0x7ac34a82b288af 0x13f435888470c66) (w 0xf340db831f0686 0x10643da828d0792 0x214430c891b109a 0xb4449382f708ae)) (q (w 0x247c3bb85b7091a 0x114431b843108d6 0x249c168877688a3 0x205231bc43108d6) (w 0x2412445c77905a2 0x2416211812f1226 0xa343c386190f05 0x1ac416683450642))) (q (q (w 0x1cb431e86330d3e 0xbf424a85e90e56 0x24143c28767037e 0x16cc305845b01f6) (w 0x18dc4458423113e 0x164c2cc859f053e 0x9dc1378451053a 0xd4c10b824304f2)) (q (w 0x864027820703ba 0xab42f885b288a3 0x229409781130886 0xf342fd460b8846) (w 0x180c20c85c7094a 0x136c17587970b3a 0x6ac0e281bf036e 0x1abc39f8343067a)))))) (q (q (q (q (q (w 0x1a7c351863d0c6a 0xc842e1828d058e 0x81c0ee8851109a 0x160c0f189288b3b) (w 0x18f433e870f044a 0x146c14682c70d3e 0x216c19085c3080a 0xa7c2ce846b10be)) (q (w 0x9dc137860b124e 0x85c120824304f2 0x86410381dd05a2 0x23322cec61b0c2e) (w 0x3ec2cf845b0956 0x1a7c39c82cd058e 0x170c1a186af0c7a 0x227c3b381bf0642))) (q (q (w 0x11ac14687790846 0x1e043bb87870f06 0x114430b861b0b3a 0x13c10381dd06a6) (w 0x1ddc235877888a3 0x18de19082c68b3b 0x20c1f8838708a1 0x114628485070be6)) (q (w 0x170c190890b058d 0x14cc27f877c8e73 0x244c00b49058a62 0x31c22d86150236) (w 0xad418b87690956 0x1a5c19f888909c6 0x18cc31a86b10dce 0x24142f6872d0e62)))) (q (q (q (w 0x1e0c2dc8495080a 0x1e1c30b86190f0a 0x6fc17a829f0e72 0xb3c11587670ee2) (w 0x1e043bb876f113e 0x1a5e211820703ba 0x904452860b08a9 0x232410b8807053e)) (q (w 0x10c434b82d105a6 0x13c10381dd06a6 0x17cc04183f1070e 0xfc622885090a0e) (w 0x23d422ac46b0ffd 0x22dc396460b85a6 0x1672373c33f0d2f 0x20c22883f10c16))) (q (q (w 0xbdc48e40838be6 0x19fa1f8c29f10be 0x894228c6950e5e 0x7ac14685170566) (w 0x1a0439286b28be7 0x1e640b580a48c17 0x1edc0cf813b0eb6 0x14c0d581c5037e)) (q (w 0x88c1a2831f01f6 0x19fc35882c70596 0x1a5431e86330d3e 0x201e14f82b30d26) (w 0x13fc28083d10aa5 0x17cc42a880703c6 0x9bc30c885b051a 0xbdc11c827904ee))))) (q (q (q (q (w 0x16e43ff821707e2 0x222c169829f0b8a 0x141c10381dd10ba 0x118c23488590ef2) (w 0x4ea1f8c04f0106 0x1cc05288d702d6 0x1d6c3cc87b701f6 0x7140df81b7089e)) (q (w 0x1b541a185970356 0x18d431c86af0e7e 0x1a7c35186a70c7a 0xa3413c827704de) (w 0xa7c3ff8217058e 0xb4c2e183210966 0x186c42f885b1116 0x210c3bc83f10c2e))) (q (q (w 0x13c10381dd06f2 0x20c234846708c6 0x201e24184ce87e3 0x222e0d3819f07da) (w 0x1e24452c37d122d 0x13c0ee83530f6a 0x16cc2f884429217 0x113c31d86d69227)) (q (w 0x244c16584210d52 0x3ec0978111055a 0x6dc26d890b1116 0x81c0ee8379037e) (w 0x242e233844b0a0e 0xbd442888a50f4d 0xd4c1a183450642 0x1f12452c04f03ba)))) (q (q (q (w 0xc7c19080fb1116 0x18f434f82c70596 0x81c48588a50d5e 0x2462485c4670896) (w 0x142402781dd06fa 0xc8446988a4922f 0x187448588510356 0x7f2452c467040e)) (q (w 0x211c27f84fd06e2 0x154c17b85b90be6 0x22922f9c571109e 0x141c10385f30c2e) (w 0xebc13c824105a2 0x245c2258353071e 0x8e4121827704de 0x13c0ee82d3042e))) (q (q (w 0x15c41f8808308ce 0x16e448e4279851a 0x214442785f385ee 0x229614f86190c36) (w 0xa7c45282791099 0x245c47a85c5040e 0x8e4121827704de 0x13c0ee82d3042e)) (q (w 0x204c041846707e2 0x90c13b826f122e 0xb4416982170472 0x20c233804f03ba) (w 0x1c9c343424387e2 0x8406c82370c8e 0xad415981bf0512 0xc8414f8739067a)))))))) (q (q (q (q (q (q (q (w 0x5242d882e884f3 0xbac17a8767113e 0x414085876904f2 0x181c2c8844f0ab6) (w 0x1cfc36a86030b2e 0x18d431c86930d5e 0x1a7c35186a70c7a 0xc8425985d5058e)) (q (w 0xde41a987870c3a 0x1e04027820703ba 0xa7c2e2877f0ed6 0x17b213cc57105ae) (w 0x1abc395833f09be 0xb5e163869f0c7a 0x71406389210689 0x1d1c2248635851e))) (q (q (w 0xd7c1d384130796 0xc7c3b484c5077a 0xbdc2dc890505ae 0x185c2ec87850c2a) (w 0x118c103835304f2 0x11a423387770f02 0x1e1213cc29f0b8a 0x186430d87870be6)) (q (w 0x8ac12382790f06 0xb5414f822f0422 0x141c284820703ba 0x1ddc1be878107e2) (w 0x20c23484670486 0xd942804279855e 0x5c1e8891085af 0x109421385fb077a)))) (q (q (q (w 0x1d9c2ea889f0946 0xbac17b82f50f0a 0x176c2d945d98f02 0x77410c82168c73) (w 0x18d43c146878472 0xf2c20887470892 0x18d61af83a70826 0x185415680b91201)) (q (w 0x1ce43c385d70b66 0x109444f8767037e 0x1df42de8635077a 0x8bc11582d7053e) (w 0x81c0ee86870ede 0x1a1e11e82af0f02 0x10942fd854d0779 0x1d9c44f84a30b52))) (q (q (w 0xbac17b82f50f0a 0x7741a982790d0e 0xfc42838509009e 0x90c3bb837d0f02) (w 0x9e6041846908ce 0x17643c286170665 0x109444f454d85ee 0x18d40df83bd0ece)) (q (w 0x1abc2de854d067e 0x1a7c16b863d0efa 0xa7c163822f0456 0xc5c13b82d50b8a) (w 0x7741a982af04f2 0xfc4283804f040e 0x90c3bb837d0f02 0x9e6041846908ce))))) (q (q (q (q (w 0xc4c44f80f511c5 0xb3c10b82390482 0x7741a982790ee2 0x1e041f88507009e) (w 0x119c121877706fa 0xaca041c08308d2 0x16e41808495121e 0x9e60db87688487)) (q (w 0x15741d686c50e0d 0xfc610c82d48627 0xd0a283c7250da5 0x1a8a2a6c1b7064a) (w 0x18d639f85d98e4a 0x154a31ec603058e 0x1a1e27e850104ae 0x1c4c340c7250d01))) (q (q (w 0x1b161b886868d47 0xbdc369c29f0565 0xc8446a47078b72 0x127424347138b86) (w 0x170c31b489f8296 0x234e2a384fc914b 0x170c46ac29f058d 0xc1c186824691c7)) (q (w 0x13ca186c183060f 0xb8c19948f583d6 0x18ba480c1a70342 0x77410b462f8c62) (w 0x1b52482c04f0c63 0x7ac11246d58dda 0xc84471490b8a2e 0x243e190863c91c7)))) (q (q (q (w 0x17a2488c5d30b65 0x146427949178b92 0x1cac2f4491983d6 0x247637385e89237) (w 0xad4490c8c3067d 0x22862e288a09253 0x85a495c28d0685 0x179a10bc26f045a)) (q (w 0xbdc2dc83450d2e 0x195e31d8656925f 0x189631386250005 0x2132313c3d509f9) (w 0x24aa498c8470a66 0x1ff442681c30642 0x24ce21486389257 0xbc449ac6910e19))) (q (q (w 0x14c42c6493785f6 0x1e3c02d87969273 0x1a1631d86849277 0x91a354c63b0d51) (w 0x18ec34e493d8422 0x1a2e34582368c77 0x13ba34ec3170c29 0x1464438493f8b36)) (q (w 0x1b1e36383ac9283 0xc0e1848303048d 0x1c52184c6970bd9 0x1ba637487158e2e) (w 0x250e439861710e9 0x251630b86191101 0x2514442861b1105 0x25260a58486928f)))))) (q (q (q (q (q (w 0x242a4a5c5d7098a 0x1bcc33f490b851a 0x16fc06882b6929b 0x30606082ac81a3) (w 0x253e20284070eb1 0xb324a8c54909fd 0x180a4a9c5c301fe 0x18de31b89558b3e)) (q (w 0x187e310861f0005 0x1a0a310c32d12a5 0x75c06846838e2e 0x1c9432a40d183a6) (w 0x171418f82cc8cab 0x85e0ee821692a7 0xb12367c8b70d9d 0x110a162c2cd0b32))) (q (q (w 0x108c22d42cd8912 0x255e1fd83a6916f 0x110c1e784990779 0xd4c1c78423088a) (w 0x256e1b8850092b3 0x24ba4aec2f70bcd 0x51c0be492f851a 0x25862cf85e892bf)) (q (w 0x1a543968963856a 0x1c9c32c46338c66 0x1a5614089388cb3 0x16e439a869b12c5) (w 0x1cb603380a68d37 0x19f239ac5c3121d 0x23b2487c69f0e76 0x52c0be4939884e)))) (q (q (q (w 0x248649082b292cb 0x1cb24b3c5330bc9 0xb7c187496980fa 0x25ae1458344861f) (w 0xc46188823d0629 0x170425985c91199 0xd0c46882c4862b 0x25be15782d492db)) (q (w 0x25c628083d109fd 0xe9a4b9c3590891 0x1a14112497580da 0x25e6211844492ef) (w 0x1a7e34f873b0de1 0xadc2d0c5a109e1 0x146c02d822692f7 0x5040a1866492fb))) (q (q (w 0x2386470858092ff 0x11724c0c4e70a1d 0x1643ac49838856 0xfbc2b7475980b6) (w 0x168e2d1844e930b 0x179a37ac7250de9 0x1c5c37b47258a66 0x1c5e0a482e88def)) (q (w 0x160a4c3c0450a1d 0xa459c5e51166 0x42c3e0462f8c5e 0x262e1c283a49313) (w 0x2636146828b0ec1 0xfe235cc6bb0d71 0x11c052498f811e 0x3409049918086))))) (q (q (q (q (w 0x139c2854121824a 0x264e0148444824b 0xd024cac25109fd 0x19aa1a0c5330612) (w 0xbf43cb466b8d76 0x1ae41a146bb909e 0xac12a8200932f 0x24e1fb80929333)) (q (w 0xab24ccc1db1331 0x14bc2ee42ad83be 0xe3e1a9838e8a5f 0xdda217c355085d) (w 0xd441b9437786a2 0xdd61a8837486e7 0x153a2b7c52b0add 0x14a42a8454f8a52))) (q (q (w 0x154e29485528aa3 0x802294c5290aa9 0x76c0fe420183b6 0x80e0ed820283fb) (w 0x7fa102c1db0409 0xb9c06041ff83b6 0x155629589848183 0x8322a0c5210a81)) (q (w 0xd241ae420d83aa 0x157e291855e86bb 0x7ca2aec5230ab9 0x47446541f383a6) (w 0x232e0e689688bbb 0x2462466c5c31199 0x42c4a949198b7a 0x22762e1889c92a7)))) (q (q (q (w 0xd0231ec5c30c79 0x18ac00143418b6a 0x188e31180028c57 0x8da001c6290005) (w 0x1a3411b46298d12 0xb6635582d8846f 0xeb2344c6c30759 0x1b2c1d6468d8d92)) (q (w 0x1aae38f85a4875b 0x199a2d2c7210b49 0x1cec16c46678e76 0x1aae39786aa85b3) (w 0x1c12334c6ed0cd1 0x1c9c34446c38e4e 0x19be394866e8d13 0x18a2311c7290c45))) (q (q (w 0x1c8c33846298e52 0x19e639186788ce3 0x19ca364c7230db9 0x1c2c37e46738e16) (w 0xe38580028d97 0x190a11bc70b046d 0x1b8432246438dc2 0x192637086488c8b)) (q (w 0x1afa32ec6e10cb9 0x1b8436646bf8dc2 0x18ae370862a8d9b 0x197a346c6e10d19) (w 0xedc00b465f8d5a 0xd561aa8016876f 0x5a1a8c351002d 0x20d400b46ad8f9e))))))) (q (q (q (q (q (q (w 0xd1e1a380168dbb 0x5a1a9c353002d 0xec400b435786ae 0xeee1dd80168763) (w 0x5a370c7fb002d 0x209400b46ed9062 0x1c1641480168dfb 0x5a385c83d002d)) (q (w 0x20e400b471f9082 0x1c8e41680168e43 0x5a393c775002d 0x1d5c00b47299022) (w 0x5e3ca80168e5f 0xef200ac0150779 0x2c1de473b8fa6 0x4600883bc8017))) (q (q (w 0x3021dec7e90e75 0x74435640c183be 0x1ab63f386dc83a3 0xd5a1a3c7d1068d) (w 0x1f24370435783c2 0x1b863f186ec8dbb 0x1c12376c7d70df9 0x1fc438546fd8fb6)) (q (w 0x1c2e3fa871e8e0b 0x1c8a38fc7ed0e41 0x1db439347218fbe 0x1c9e3e687288e47) (w 0x5a394c74f0e5d 0x7ac4bd40178f1a 0x2284468833a8e5f 0x239c159433b863e)))) (q (q (q (w 0xbdc3d2473b83d6 0x1bcc39d474f85ea 0x1ac239dc5bd11e6 0xbd424b83450c66) (w 0xaca319c0d50b7e 0x1cc431d86f50b42 0x145c29985e70e6e 0xb222d0c5b903d6)) (q (w 0x1c9237ac31f0216 0xbf43c847258b6a 0xc7c3da473185ee 0x1dd61ac84ee8eaf) (w 0x222219dc2f50675 0x1bdc278478d85ea 0x1684159859b0d32 0x14cc0f585bd0a2e))) (q (q (w 0x16862d0859f0f2b 0x1a240f686bd06b9 0x10141fe84f109de 0x166c2e5848d0922) (w 0x1c5439285ed0b06 0x1ac435a86f3112e 0x14cc2da8517068a 0x95c2a847c9851a)) (q (w 0x1f4e0e187c88f9f 0x23f23f3c1e70d1d 0x10041d647e9895e 0x16ac2fd47fb87fa) (w 0x1fc04082c30aa2 0xd12408c1831332 0x148c2be4825851a 0x74c11248298a42))))) (q (q (q (q (w 0x10a444f482d83aa 0x312418c5d30986 0xaa441ac42b0236 0x18ba41cc0df028e) (w 0xeb241ec05700aa 0x160c2c085350ab2 0xa8c07e82c89083 0x82c10486910c5e)) (q (w 0x8a411381ed03ce 0x25a615282c8913f 0x20f444f497b81fa 0x1fec420483d92f6) (w 0xdd241ec83d0fd2 0x132c22c48418066 0xcb425d8606913f 0x38c07b8346930b))) (q (q (w 0x12ac07d889a9337 0x26762e1845908ba 0x128c4cfc0f50885 0x268e1bd88909343) (w 0x110a4d2c49f118d 0x4438549a781ee 0x2ba4d4c87f0016 0x180a4d5c07d00d6)) (q (w 0x13c43f043298652 0x1e5a4d6c1d303b2 0xe0422c49af8702 0xb224d9c4231363) (w 0xf8c4bf49b581fe 0x1cfc0c58187130a 0x170c35385d90cd2 0x194a2ecc4bb065a)))) (q (q (q (w 0x167c0958603114e 0x176431082c9043e 0x12242498443018e 0x12ec19680ff0b86) (w 0x25fe33581868bb3 0x1aa444dc8a71135 0x13ba4dbc6ef0dca 0xd3c417883b0a66)) (q (w 0x179c43d49b98692 0xdd24ddc5210a4e 0x60c22383d3005a 0x149c2f249bd81ea) (w 0x270608e88f6937f 0x17a24e1c4c908bd 0x26843d349c58b9a 0x149629284f0938f))) (q (q (w 0x27124dfc521137d 0x24fc2f249c585e2 0x272e1e0835c9393 0x98e13182650315) (w 0x1492132c3810a15 0xc6c19f45258a42 0x267e211899e939b 0x1e224e7c03306a1)) (q (w 0x1b824e8c7b7133e 0x274e00580150022 0x7b60f680570451 0x217a4eac4231189) (w 0x1d6a4ebc7a7133e 0x76c4e7499f933e 0x1c26384855c939f 0x12a24ecc4b70c05)))))) (q (q (q (q (q (w 0x1eca4edc445079e 0x1b824eec011002a 0x541a949df823a 0x278e386855c93c3) (w 0x27324f2c3fb0749 0xa1c34749cd85e2 0x4439049e78506 0x219643280150016)) (q (w 0x27a64e286971399 0x182e1a1860b044d 0x18124f5c209063a 0x233c302c6070b2a) (w 0x17542fd46078686 0x27be31589e693db 0x176614182870bb1 0x1abc44dc8931135))) (q (q (w 0x17fa4f9c34313e3 0xe041d249f58aae 0x188431a889493ef 0x31c23c844293f3) (w 0x195c2b1812b09a6 0x225410387450a22 0xdd232bc5fd13f2 0x27ee2218445079e)) (q (w 0x29a4fec00701c6 0x23c20784a90392 0x1b9c48b49ff8772 0x2144500c3210dcf) (w 0x2c24d86bb0c32 0x212c2ef85b513fe 0x186c4274a038912 0xf3c0168a03140b)))) (q (q (q (w 0x1bb407b8443088a 0x116402689fd023e 0x280e423842308b6 0x1aa41a1821f0c41) (w 0x25ec4f7421f8d72 0x1ae435489cd0686 0xc842e1888d0e8a 0x281e30c885093df)) (q (w 0x208c42487d513de 0x16c02a8057140a 0x11b44218a030956 0x49c029805b0eb2) (w 0x1f0c25d888480b7 0x1164026811e9407 0x281621189fd08b6 0xdd2504c011139d))) (q (q (w 0xf3c4204a0b8016 0x282a420c4430586 0x28362218445079e 0x247624a82fd1239) (w 0x283e25b84af0d19 0x1b1a4f5c28313d5 0x1442257c4b7095e 0x13ca483c563120e)) (q (w 0x544d44a11929a 0xe1c28849a990fe 0x170c3004a138ac6 0x1d5c2658850942b) (w 0x224c4538636942f 0x132c3da46378b86 0x172448e4a1990a2 0x286e42787970b6a))))) (q (q (q (q (w 0x1324506861b01ea 0x108c42587b50986 0x287e2ab8604943b 0x28344ac849b1435) (w 0x239450383870642 0x281408e86ed01ee 0x27f4423845b08b2 0x211a50dc84b0846)) (q (w 0x286c5038321143a 0x56c3cb4a1d824e 0xcfc09589a1030e 0x1abc329884f0cd2) (w 0x188431b89f90d4e 0xdd2310c0ff0642 0x11e44f784410032 0x186c269884f0766))) (q (q (w 0x1884103820b120e 0x281c2fe8a1d030a 0x210c2118a1b0956 0x11bc3ea88491046) (w 0x16e093805b08da 0x15f2310c51b1281 0xfbc30a49078abe 0x210424d85ab141a)) (q (w 0x213c3e982eb0d76 0x212c42488470c2e 0x108c22284591046 0xf9420c484191ca) (w 0x66c0c780a69283 0x8742c988e6831f 0x224c37982c50592 0xc8449586af0d62)))) (q (q (q (w 0x63c42088510b86 0xd641b6802d1282 0x4741a980f7088a 0x49c22d8a0508b2) (w 0x211c42685170fae 0x14c10c842313fa 0x14dc2bd418f8eb2 0xeb434787fb07c6)) (q (w 0x4fc1df862b0c5e 0x4413481430282 0x1bb40c58187058a 0x199c44987151276) (w 0x1abc35a80f501ee 0x13042638343141a 0x211c4288a171432 0x208c42588490faa))) (q (q (w 0x506255842313fa 0x170c19089f11255 0x4a40c784ab0282 0x145c146805700aa) (w 0x11b44218847109a 0x1f4a02ac46f0432 0x256424d884f0d76 0x3dc4728387141a)) (q (w 0x281422c811d06a6 0x2124423812708b6 0x27f4411884b0fae 0x195409540578846) (w 0x3fc50686b3018e 0x286426084c70686 0x108c4258851142e 0x18ac2e887e68283))))))))) (q (q (q (q (q (q (q (q (w 0x25ec46681ed0452 0x82c44988a70d02 0x24ac30586af0d66 0x12ac0a085c30642) (w 0x145c02a89eb00ae 0x1f544248823051a 0x11bc4218847109a 0x15610c805b08da)) (q (w 0x47402bc38d08b9 0x3d407b801680b7 0x50408e87888283 0x70c02a418f81ea) (w 0x9a637984ee843b 0x15ee1bd838313c1 0x163416182570a51 0x1792051c1710146))) (q (q (w 0x1ae444b83430d2a 0x23341f987450e7a 0x15ec22c84ab09a6 0x111424483cf0936) (w 0x108c45880f513a2 0x1e243d587bf0862 0x5c63e283210b92 0xecc21584d308b1)) (q (w 0x1ac1bb87b3075e 0xe044fb839d00c2 0x105c3e185b502e2 0x5c63dd861b0c32) (w 0x11141e7849b13b9 0x22c407a89d11346 0x1e243df84310846 0x1a5623687b68cab)))) (q (q (q (w 0x108c4ce46558caa 0x229c23683810f6e 0xc841a186af1126 0xa3432a86bb8f8a) (w 0x24720b8c1710f82 0x19562da85c90642 0x186c30c87c30f8a 0x1eae17e87d28eb3)) (q (w 0x1eac3e186170d75 0x5c43ac87c1051a 0x1eec3d887bd0e96 0xb0c4cc817882e3) (w 0x5dc14a80aa8d77 0x2ec05186bb0606 0x18438580a38552 0x11741d283f307ea))) (q (q (w 0x126c4d4857b08b2 0x3d44eb8445079e 0x1e9c21884231162 0x1d6620b887f0fea) (w 0x1d643dec46d10bd 0x186c10e82190eca 0x1b3434747598c32 0x14f429f83df0812)) (q (w 0x26fc2f284e30546 0x225c37582c90316 0x1cf43a186a90cd6 0x223c0ea82090e8a) (w 0x12ec2da85c913f2 0xa8e2e1832d01fe 0xfd403080a30e09 0x11741d284d307e6))))) (q (q (q (q (w 0x1fc443e857b08b2 0xd7c244849b0546 0x86407a844511ca 0x108c45885710722) (w 0x195c4d940a3882e 0x223c3a289af043e 0x108c25d83910f4a 0x195a1efc32d01fe)) (q (w 0x15ec3a28459043e 0x21cc1af849b111e 0x111447287e310de 0xcb41ef80f50146) (w 0x108c45884bb01fe 0x267c24482a28147 0x28c3af87490ec6 0x28e2b883910862))) (q (q (w 0x13942f182210ee9 0x143c19f8343073a 0x1cf435c86f30702 0x223c15182070e8a) (w 0x12ec1c885b513f2 0x11b442e4657865a 0x195e2b886570f7f 0x1d6a3f3c46d10a9)) (q (w 0x195c20b884188da 0x18643ac80a30fce 0x28e10e81710c36 0x195e00a801106a1) (w 0x21e400a80110e3d 0x1bcc44b89c88eb3 0xa3429983430d62 0x122424d87590a2e)))) (q (q (q (w 0x1114472835906be 0x16d421188b101ea 0xff449a855e9097 0xb142c1857d0412) (w 0x1abc35a88930e2a 0x14cc17882fb0686 0x1e8c3e98517051a 0x212c3cf87930f16)) (q (w 0x195a3e9c0ff063e 0x1114472835f0936 0x1fc43d2887d01ea 0x274a32bc4231162) (w 0x1114472835f0936 0x1f4c437879d01ea 0x108c30b89a30cae 0x195c4e3861c8caf))) (q (q (w 0x26bc4ce46578846 0xd0c3578893114e 0x26843d1831f051a 0x108c32b85fd0c3a) (w 0x24dc2af46578722 0x15f410487c907fa 0x26e44d688290b06 0x224c3798715058a)) (q (w 0xd0c35786b10d6a 0x16d428b828d0a66 0x15f6236885a8abf 0x1efc07f831f0abe) (w 0x1f4e2fe86170fce 0x12ec2be828d13e5 0x1ef42e1832d01fe 0x28c32b87d31097)))))) (q (q (q (q (q (w 0xb22051c21d02e2 0x165432bc6af1126 0x16d448e833f0b3e 0xc7c07f887d85fa) (w 0x18642b88875128e 0x239e24a82a290ff 0x87c0c3815b0255 0x4ae19680ff0cd6)) (q (w 0x15720adc5c31135 0x138c386821f87ba 0x1fbc41d85d90d22 0xbbc37288e710f6) (w 0x26141a1828305f2 0x222409587450b86 0xcb40ad86530d5e 0x21ca44dc4bb01fe))) (q (q (w 0x1abc444889b05fa 0xcb407f84bb02b6 0x226e2b8861b10fe 0x21f6438887d1289) (w 0xe044d9860d0a21 0x224c16282071257 0x21f414683430d5e 0xd4a49ac0ff063e)) (q (w 0x1ba4271493781c6 0x226c49a46e98b06 0x261249ac3910846 0x1d14271870d043e) (w 0x4ac14185d90d22 0x22241a182ef05f2 0x56c35786530dca 0x1fac44184bb0b86)))) (q (q (q (w 0xc7c07f883710ee 0x18bc3fd85808257 0x14440a1813f0aae 0x26cc2558381030e) (w 0x56a09fc829107e 0x4fa0a1c31f0976 0x50c43a851703da 0xb140ea82070416)) (q (w 0x199c44986810e2a 0xd0c35786b30d6a 0x108c18f812b051a 0x170c4db412b81fe) (w 0x226c49a812a827f 0x4ae0b883910846 0x21f43f3855f0f7d 0x185c30c85fd063e))) (q (q (w 0x239c3df421f81fe 0x15c430d887f0fce 0x28c095821f1096 0x28e10e839102e2) (w 0xe9a095c4231161 0x87e209817186c6 0x76c175818f0585 0x1c7c3e487ab03be)) (q (w 0x1ab438286e106a6 0x4ac22c811b068e 0xbbe0c28423116e 0x23c4214840d0015) (w 0x1ac1c08459074a 0x1e8c3b088390e3e 0x1774265861910f2 0x132c4d845d9843a))))) (q (q (q (q (w 0x143c2b486308ca7 0x86418b86150702 0x1b962e585e48d5b 0x157c07d838108bd) (w 0x255a356c5fd0d5a 0x1ab43df482986b2 0x132c32985a90b5a 0xc241a246538bba)) (q (w 0x21f617d853b0613 0x176430b86530fcd 0x132c2ee861705de 0x176610e80a30c32) (w 0xc222bec6190af9 0x16d4299849505fa 0x15f43f3828d0f7e 0x177430b82ef0bb2))) (q (q (w 0x28c10e86190996 0xdec26484588613 0x120c1af857a8afb 0x31422288b708ba) (w 0x108c15480e30236 0x1841d245d98256 0xdec20683a48ca7 0x3c440884a50016)) (q (w 0xe8a3dfc30b00d6 0xd42408c8f106ee 0x63c222835f077a 0x116422e84c30236) (w 0x108c2be812b030a 0x5060718140831f 0x5c1a9849b0779 0x20e43d085d890ff)))) (q (q (q (w 0xd7c43f47a18026 0x63c0a0844511ca 0x1e84211857d0256 0x1c7c30d8704831f) (w 0xd0c19f828d05fa 0x1c2c190815b0d5e 0x117425580fb0236 0x195438247a188b2)) (q (w 0x12a232ac6e10e16 0x239445b8483076a 0x38c08d80c50bb2 0x4ac32a80130552) (w 0x108c4e0818f02b2 0x77c48883bc876b 0x244a43fc35706a6 0xaa407185d90a5a))) (q (q (w 0xed44d2887f0026 0x15f44e0818f0f42 0x143a0c7c4230256 0x105c1ce835103ba) (w 0x23c21dac72906ae 0x1d6c00585d980d6 0xc840ad489b90b2 0x130c236889a91cf)) (q (w 0x18c244dc57d08b2 0x24d6287850b04f6 0xed444d893b8b5a 0x11721dac3810432) (w 0x10ac08d8839135e 0xed61c8861d076a 0x1efa44dc46d0df9 0x1e643ad81c91062))))))) (q (q (q (q (q (q (w 0x130c22c47bf90b2 0x20c629685ad0016 0x1efa10fc06b043d 0x1efe10c889b08da) (w 0x1efc41c846d0f31 0xed60c783b50c36 0x1d6c008806111e1 0x105c1d247bf90b2)) (q (w 0x11b43df494580c2 0x270422f84290992 0x1e823dfc383023a 0x24d23d0c89b0856) (w 0x87c1d2840d1062 0xe043d0821900d6 0x63c3df83b51082 0x28e10e80a30612))) (q (q (w 0x106a184c04100f1 0xc241dac3a511e2 0x18644d1838108ba 0x108c04b8219024e) (w 0x102c26943098256 0x1e8622c83a508f2 0x1e43dfc8e50702 0x25c10c81270282)) (q (w 0xf7a0a0c12b0846 0x23944e889d701ea 0xe0c22e80410f42 0x50621184310282) (w 0x1e432a80e30f7d 0x14421efc12b0846 0x12c32ac3a50b0e 0xf7c1c1845d0082)))) (q (q (q (w 0x864093861b0282 0x5061848423012e 0xc261da83e70749 0x1e41c083df88b2) (w 0xf7a095c4230256 0x4ac1c1845d0082 0x86409384230282 0x1e4408412b812e)) (q (w 0xe94014839c80f3 0x10a4269840b0283 0x1c08f845d08be 0xddc1ce407980f2) (w 0x134c1d7840b07bf 0x10422e845f0852 0xe0403c80051022 0x25c10c81270c32))) (q (q (w 0x1e863e9869480f3 0x1e43d0884b0d29 0x1e6051821d0256 0x1864265861705dd) (w 0x4ae211818f1382 0x63e47386af0685 0x3ec3de82ef8642 0x24ec22c845d0956)) (q (w 0x143a34ac2190516 0x270440885ad0086 0x1a561c08695000a 0x1ab442d47a18c32) (w 0x11b42d685a910ba 0xe043f384590c2e 0x1e8434a84cb0bba 0x87405180790256))))) (q (q (q (q (w 0xc7c25d860680f3 0x4ae07184448147 0x87607f831f0abd 0x138a2eec42b06a9) (w 0x17242ff469587f6 0x1e60e180788bff 0x1e4356c46f1089 0x8760e1821c8f43)) (q (w 0x1ef64cc85b10585 0x1efe07a81830886 0x10941af83d910c9 0x122c2218449075a) (w 0x218c41584890922 0xd541bf88648923 0x1f4e3ef8427084a 0x13ac33282090445))) (q (q (w 0x248c1a144eb8a7a 0x1c843e986b9128a 0x109c1af83670e8a 0x135c2218449119a) (w 0xb0a26bc3210912 0x5dc4cc87df8552 0x21941bf89ff0e42 0xd9c3e984430936)) (q (w 0x1ee41d283a706be 0x1643ae82a3082e 0x15c41c8821900a6 0x24743cd80f509ae) (w 0x172419088610b6a 0x11b4429861910d6 0x1e40e187a110d2 0x26643ef872086ff)))) (q (q (q (w 0x23c05680ab00c2 0x1efc250849b10ca 0x105c3dc81c91356 0xa04145875d0546) (w 0x15c43d083910432 0x172448e879b01ea 0x1b9c175846d10a6 0x21a443085b50642)) (q (w 0x1892151c0790386 0x1a2c305820b03da 0xd0c359868113d6 0x1fa44ec85e509d6) (w 0x229c44b868112f6 0x1abc35886b31126 0x1b9c17d82a30686 0x3d426b89e906fe))) (q (q (w 0x170c190891d0f36 0x1f7430c886b0b92 0x1e840e188631056 0x214c43088690b6a) (w 0x265a151c07908da 0x160c348871b063a 0x218c3ee84dd0922 0x6940b780a686ff)) (q (w 0x2194266840d011e 0xc5c3df84a10936 0x4a43ae855f0392 0x1e8410c805300b2) (w 0x1eac3cd846d10a6 0x218c0e187c905d6 0x17f410e87b91056 0x16603c886110d2)))))) (q (q (q (q (q (w 0xff43998715120d 0x13ba094c8b30bca 0x1a1437981ed06ba 0x12fc38d87110752) (w 0x172c3fd86e90b06 0x1b8c38681290b36 0x1644f586910d82 0xe443ee85fd043a)) (q (w 0x1e6c07a837f0b6a 0x1f2417882fb0f56 0xa34299882b10c6 0x11b442988610a2e) (w 0x1e40e187a110d2 0x179434b834280b3 0x16443585c90642 0xbc417d80f506fe))) (q (q (w 0x14cc3d587c90f36 0x218c4158517051a 0x21a42da87a10386 0x1e4236885310c2) (w 0x164151886680b3 0x4a630d805980f2 0x20f20f6c61700b1 0x224c45386810e2a)) (q (w 0xd0c35786b30d6a 0x7b443585c30642 0x4a44338517051a 0x2184431882b0fba) (w 0x1ee2094c0790386 0xfa42b741ed81fe 0xa8e2608458843b 0xbc607f831f0589)))) (q (q (q (w 0xdfe28580830a19 0x832100c3650401 0x1aac39e43a9821a 0xcd4120833687fb) (w 0xcde2988504866b 0x160a248c043130d 0x18c1aa44bf880e 0x8061b3820089af)) (q (w 0x13762a281f909fd 0x13f2275c4e709fd 0x1704446455f89ce 0x80610084488b83) (w 0x155c305c4e706fd 0x1b8e1c0839c8d83 0xb1a0afc15f030d 0x16ca386c1d503ae))) (q (q (w 0x110c413473389ce 0x26c23d0c82308d6 0x208a3d5c4850906 0x1eae3b987ab08de) (w 0x1e823dfc2f70b41 0x1eac1c0845b025e 0x11fc241848508b2 0x110401884428f43)) (q (w 0x1f4e1c088228f57 0x1d14335832d030d 0x113a3efc8950976 0x12f625e87e7913a) (w 0x20aa418c0b7068d 0x1eac418483d88d2 0x11fe23f84850886 0x20aa420c2d1101d))))) (q (q (q (q (w 0x1e8423f882708c6 0x1e86076883088ff 0x20c607983670891 0xc32425c4bb030d) (w 0x20cc3e8807d011a 0x226e1be850a861b 0x105400549078ace 0x1f405280af011e)) (q (w 0xa2c41b875500ce 0x71c1408833051a 0x255e4bf86d69247 0x246a4bfc42311d1) (w 0xd3414f82f70e3a 0xd2c25e471d869e 0x113a25ec10b069a 0x246e1a6834b12ae))) (q (q (w 0x255e00a800b068d 0x7f24c3c0d50569 0x51c3c9499784ae 0x267e1b284449333) (w 0x17ea4d5c3810745 0x5041ef49b78946 0x2dc079834687bf 0x26664cc87b09373)) (q (w 0x3cc005857d02a5 0xd9c2118445134a 0x11bc23488231056 0x246a4dfc3471066) (w 0x208a48dc10b096a 0x27261b389c788ce 0x128c47284491056 0xb4c3fc49d181da)))) (q (q (q (w 0x1ac4379891913af 0xb0c40782f5067e 0xd9c4e7882f1046 0x3b41a7834906e2) (w 0x21401a49dd868e 0xb4416981cb03fe 0x3ec3f340358276 0x2162e1834d0696)) (q (w 0x1b404288df0069 0x20ac25984671046 0x11242d68423093e 0x20fc19089dd088a) (w 0x185c0df823d05be 0x27443c9815502a6 0xd1c4df877301da 0x10dc367833e806b))) (q (q (w 0xd3406a82f50b7e 0x11b43b941ff8692 0x203c367c2d1086f 0x20fc19081ff0fcf) (w 0x1e4c30b848f037e 0x248c42587b0891f 0x224c33486af0686 0xc842e182c90d4e)) (q (w 0x237e30d88369097 0x1adc37584e3080e 0x1ec414584bb0686 0x4ec0e681c70eaa) (w 0xb4c3fc884b01f6 0x208c3b980e500da 0xc8409e846b08da 0x12cc042484b853e)))))))) (q (q (q (q (q (q (w 0x19c09d81171056 0x1ec43b9875501ca 0x6ac0db81c3038a 0xc84367880f1096) (w 0xd2447a4085891e 0x25dc37c46cf869e 0x23d630b883e9097 0x11a40944085810a)) (q (w 0x7ec3fc87731247 0x3c416182cf05a2 0x8c09d49778616 0x1442011c0e50306) (w 0x238c103846b0fa6 0xd0c2ab86af1126 0x1d543d8828f0146 0xd1c01181cd038e))) (q (q (w 0x186c41b846d0ee6 0x8e30b883f0642 0x1a9c25d8669030d 0x3ec08b82c90f62) (w 0x4f4231882b0046 0x170c2368773053e 0x8e30b883f0642 0x7140c1807d0ea9)) (q (w 0x1dcc07280230356 0xad2011c34708da 0xcfc35888f30866 0xa7c30b883f0642) (w 0x4ea334c8270b7e 0xcf4357815b01f6 0x29414088f50642 0x13643aa8067061a)))) (q (q (q (w 0x5a40ab8669038a 0x8c17582df02da 0x203c236877301ca 0x123c042848912ee) (w 0x11fc01a8827068e 0x13fc02a87f88047 0x20ac15d82cf0afa 0xb443b981c308d2)) (q (w 0x20cc2fa84a50016 0x116a01ac5b10b5e 0xb42648183031a 0x4a42a385010016) (w 0x20ac15d82cf0ff2 0x3c42d7883308d2 0xc2c01a85fb0b62 0xb443b940358b56))) (q (q (w 0x55c0aa803500ab 0x11fc01180c105ce 0x18ec37c4023868e 0x1172042c2b7006b) (w 0x11720b4c82306f6 0x209a0c6c45b07da 0x63400a42df88da 0xb9e05d80c31066)) (q (w 0x2314186c46b1045 0x30c05b88e5104e 0x7fc420448f8176 0x185c0df883f0642) (w 0x127c25288270f26 0xb7a0ffc48f0912 0x7fc3b9848f093e 0x118c41341ff85ce))))) (q (q (q (q (w 0x72c49242df8886 0xacc0f589d685cf 0x16f419f86b111e6 0x23d2247c29f05ea) (w 0x123c40744d98642 0xd940df882f05a2 0x208c25184450f26 0x11a423388270ee6)) (q (w 0x6fc4cc45ab88c6 0x2dc2d54669836e 0x58a26cc4d90186 0xb7a2d5c2b50cc6) (w 0x2de05b80c309b2 0x20aa16fc5c51235 0x239205bc1ff016e 0xa7c4da41ff893e))) (q (q (w 0x198e25188e489b3 0x8e23f80b70045 0x16e418080cd0b55 0xf3c22240b7853e) (w 0x108c4ed88e48b57 0x16ae2d584428fa7 0x20f2420c9db0885 0x2dc407899b0fa6)) (q (w 0x20ec3c984950376 0x189c22440b7827a 0x1e5441786c506e2 0x20ec4198619106e) (w 0x6ee38e85c9107e 0x16e418082d30ff2 0x1714168880f053e 0x20ac2d680c306aa)))) (q (q (q (w 0x1dcc3d087d31082 0x1f443c98495016e 0x7143aa40b79076 0x1ec418f82de8c4f) (w 0x6ea3cac1ab038e 0x203c14f85b905ee 0x20ec16982d10ff2 0x16b41a389b90046)) (q (w 0x6ee211882b0b8a 0x6ec24489c90891 0xd1c4dc84231056 0x246401a82b28377) (w 0x203c14f82f703d6 0x16d416982d10ff2 0xdc41b3882f1046 0xd3c1a481bb088a))) (q (q (w 0xd1c4dc80231076 0x1e8623787728377 0x11141b388230376 0x11fc01180b71372) (w 0x108c41e47d3868e 0x2dc0dd87730fa6 0x22420ddc47f0046 0x131c22d47d3870e)) (q (w 0xb7e16f883f1056 0x19a418f82f70dce 0x122405d813d0b72 0xb7a334c0c30886) (w 0x3fc0d9831f0fbe 0x19a440782d10ee6 0x51c3d885ab002a 0x26e40dd80c30176)))))) (q (q (q (q (q (w 0x11fc09e8833016e 0x5a205bc0231076 0x6d43aa416988d6 0xfd41f387df1196) (w 0x1ec40a9811f107e 0xdec2be89a308b2 0x8c41d847f027a 0xc3405d834701f6)) (q (w 0x54e05b882702d2 0xb44355829f101d 0x45c3d888950e7a 0x170c2db834f069a) (w 0x18520b4c4370b92 0x47c0c981b38ace 0x6d632b833e8327 0x45c0ab82e30365))) (q (q (w 0x114c0b4883f0326 0x209c011883b08fe 0x54c21585a9016e 0x131c1c3845e82a7) (w 0x1aac14f87e682af 0xd343d888950e7a 0x17242e185b7069e 0x117c1bd882282d3)) (q (w 0x20fc0b484c908d6 0x2dc413815302ae 0x8e41580231076 0x23c20a9c28b0685) (w 0x2c03681578702 0x2ee41980bb068e 0xb4c46283811275 0x11ac3b988230176)))) (q (q (q (w 0x11fc415802308da 0x209c23180b7104e 0x17244664023816e 0x2ee2e483fd016f) (w 0xd341a58101089d 0x64e19684d882d3 0x21636781eb0109 0x6ce22c804d08b5)) (q (w 0x178427741bb8846 0x8541f9856e85bf 0x42171c50f0a16 0x117422f83e70852) (w 0x10c02583a511e2 0x18341f984d2861b 0x47402584830a22 0x16b41c6845d0366))) (q (q (w 0x108c235882687fb 0x12c186882308ba 0x20cc1c683fd0a1e 0x12c22e43fd8046) (w 0x1fe43df880e886f 0x1dca229c2d305a2 0x20bc229847f88d2 0x152c0fe44d99076)) (q (w 0xdac27e85010bc3 0x16cc242842f0022 0x1dcc16982d10182 0x182c2b3860908d2) (w 0x3441984d909ce 0xff44158023000a 0x19a630c88370c2e 0x203c3fc85170d9d))))) (q (q (q (q (w 0x20dc16882d3105e 0x155c30d87730c16 0x18142c8883b0202 0xc8446680b7113a) (w 0x1b4436a86f30e86 0x123c3c946d18966 0x123a3aac1ab0f2a 0x4ec0748793037e)) (q (w 0xc841b2882f0eaa 0xe14031880f0746 0x1dcc07d882305a2 0x5a4227882708ce) (w 0xd2c25986d108c6 0x19a441f85c5069a 0xff44158023027a 0xa7c19082c88047))) (q (q (w 0xff62d3837e82d3 0x2692247c0c70569 0x3a447646698846 0xcfa3cac4230eab) (w 0x208a3f3c31f0362 0x110a41ec82705ae 0x444ab489d884e 0x96c2a948f59066)) (q (w 0x2496213899e9237 0x1c724abc4e70a01 0xa3417749778b92 0x5fe040817e9333) (w 0xd1a4cdc4290365 0x10a44d849b581ba 0x26fe10385129373 0x1b3a4e4c2cf101d)))) (q (q (w 0xa342c046cf8b7a 0x138438a857e93a3 0x181430385310e82 0x182c1b285570abe) (w 0xb9c31383428e83 0x21437c80c70d72 0x20bc2de85170d9e 0x209c07d88230e82)) (q (w 0x1b44231844f08ce 0x1fe414f87b1051a 0xb44169880f097a 0x12cc2e2834d0696) (w 0x21623487730642 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,1269827),(26,2924853),(42,12147253272),(43,118211594076295),(44,9298185933376228499481),(45,118211594150023),(60,8412683671043014205465),(65,1630375),(66,69826572378179),(73,131401304367238),(81,572017629037068319),(91,210015244755038),(93,314474553264303619820694945842),(96,12081062043),(104,1387155418031349785),(119,9371635122109512581172),(144,117658348617879),(146,15973785798),(148,1026920226614485017),(149,959382182505652371),(159,1589840493758890006),(160,114362699792517),(161,227057674215446),(169,1441185968370745361),(171,118211258949768),(173,1860056471401119766),(175,5801001907481576369783034735730710),(179,19275672069133640936976286897315938316),(180,1396185711392497686),(184,936861435924906117),(191,66498484090639526938230929),(198,118211594543254),(199,4685896367175280885782),(201,11437553347727341117465),(217,122060220809351),(218,4353710857561055690774),(221,122060220833927),(232,80273342496803),(246,963857187447447575),(249,10773348923201055662084),(254,810742502202318980),(255,1139528917520588948),(256,66498779297098099254927508),(257,1026919682362613892),(258,1026919682631049348),(262,1324083581899038726),(267,11879637126),(270,1144046262788169902),(271,112713431916677),(283,14794766160564486242338),(289,4612235486722340978717),(305,86441664311034065799340054),(306,130857052070089),(308,126034796825896133218549828),(316,86871619411992),(337,1148538315932844230),(342,102266662445202),(344,1387141674136010772),(348,124259243991206),(354,170428463366166),(358,117112082432093),(363,1031448573777617060),(364,124826092160020613624643610),(367,7220847341088565082198787138027581),(369,9372026977614801977479),(371,7416307274094698725521),(375,572008832944046102),(376,170426852696089),(385,8633927506343123763357),(387,9335106447525364908189),(388,8855441568611695722632),(390,8634044610930162327687),(391,1135011022027194523),(392,138551150149788),(393,277332120402534598015944507438),(394,210015244755031),(404,115457101795695840444506143),(410,17047216286),(411,125907236061293),(413,3209972185996139421725),(416,309519165702405850142901403680),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,11953868503918762827780),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(447,1949922),(455,963883583378350214),(468,10847077353800249696279),(470,15053020595190753755202),(472,923326993851793540),(474,8855365007418030424200),(475,932334193106534532),(477,986377388634980484),(478,119860593524899),(495,8412670175095459225798),(504,12080840745),(510,2056430),(535,981902380739747986),(539,968389381894496391),(552,2531625),(553,689119470048550979),(554,116559507431464),(555,38388006981251042021621798),(575,10201260099),(583,11363865449525263376434),(584,15167725703),(599,14610393321811133169730),(607,13577312604388730470417),(619,63778253305456582278062212),(620,1135032458006945859),(622,1085493419445756077),(629,15839568036),(643,3449175),(658,13134604256868827963428),(660,1135037413527748780),(663,1144052860663316666),(672,13429734148748914294828),(678,175930383663135),(679,1135039063399366860),(680,1080994217999302828),(681,1135039063399170220),(682,1144046262788087982),(686,1648379043718479918),(687,15839568068),(695,1144046262788145326),(701,579421832775745762476176982148),(702,968389382498754719),(715,1720444882952806462),(718,116561655562264),(720,4612194980714644938793),(721,103367511432038388318232598),(722,130568490055422470280331314),(725,117112082899092),(736,14093884498192559169598),(748,923348437818286213),(750,968389929234120836),(752,71637304344289428509073540),(761,572025875709968422),(767,14093884498194169970782),(770,1720444884026638398),(771,4685968442362444513312),(773,1949925),(783,14351864145614343290884),(784,1080989261941514281),(785,14499438098204019703812),(786,14647012050793696116740),(788,14499618255385133416482),(789,14942159955973048942596),(790,3318039),(791,15089733908562725355524),(792,95668787273862),(793,4612068853535994019869),(794,3137847),(795,1860056471401119782),(796,1017933926403367090),(797,3547445),(798,4686022485557972975654),(801,3318025),(802,3318031),(804,3318037),(805,118477903297335521668382726),(806,3252503),(808,3514653),(809,936859236700397703),(810,1085478024403796104),(811,1445720355733127190),(812,3186971),(814,3318043),(815,3350811),(816,3416349),(817,1139528917520195732),(818,2150158270771006118241827568320546),(819,3383583),(820,1139528917520589001),(821,3547423),(823,3219749),(824,3252517),(825,3285285),(828,3252519),(832,3449129),(833,3481897),(834,3547433),(835,76171182126845240645615812),(836,14352044320389790793794),(837,14610298719827390726178),(838,14942340130748496445506),(839,14905446625006743552034),(840,15089914065743839068194),(842,1585381974108504096),(843,3121473),(845,15790975927630359339028),(846,1148555359906676799),(847,2924855),(849,3023145),(852,3547447),(853,126035018231867610875183154),(854,117661166649369),(860,3547457),(861,4624854909797813294788254985568404),(863,3318085),(864,1876079),(865,3187055),(866,623994323983116211369488777349),(867,14610298737421724516418),(868,3252569),(869,3285353),(870,3318097),(871,13134550210372281212969),(873,1387172460931489828),(874,3514711),(878,756685010740740136),(880,1026900988382969956),(881,118211460276420),(882,14020088509751603462235),(883,38388006981251042155921440),(884,279807093712971693394382684192),(885,3514721),(886,900800198816596040),(889,3416421),(890,1396180761509773343),(891,3481957),(894,954843394345042004),(898,1134987379439861884),(899,169333179719716),(900,1783487032539594798),(901,1143994578694602878),(902,170432221659171),(905,571984643688284192),(906,3481969),(907,75564874335441879278280861),(910,37783433399999680718856245),(911,1080944183911415920),(912,963850593599782998),(913,684627416702812184),(914,14020088513050473963580),(915,810728206269186100),(916,657604719426961424),(918,62870046267194771252543621),(919,7221300425027028199148616788811796),(920,98966516506685),(921,137454323122354),(922,572024229193990182),(924,571990141380640800),(925,126034354072493372836585513),(935,138548934582325),(938,1139527817807241369),(939,109961766567999),(940,8855419053362740494448),(954,107601666485343975495213154),(966,175925417467933),(970,1139528917520195737),(976,10201145411),(981,120960574963845),(985,711649014467035166),(990,68916557090809215412502669),(991,563012082606710825),(996,309519165886913825475666452512),(999,1080994217999302821),(1001,140202162667727),(1007,4686035962269914054678),(1011,175925887229977),(1012,1720444884563484734),(1021,15053052129185043718210),(1027,1144036915261587611),(1032,8412670171246765342852),(1042,1441214007192395808),(1044,110510046060613),(1046,1333122667527872547),(1048,990909029500035205),(1050,7932901679850289528979),(1052,968373436358566035),(1054,8449626689440351584323),(1056,9298140914980463280276),(1061,13171443669380897226788),(1074,981902380337037398),(1086,37783212016539600974880800),(1087,626461136084909589234153734276),(1091,175925887238175),(1092,175925887229981),(1093,628938224830982475546805584014),(1094,14093884498194169839678),(1095,1720444885033271327),(1096,1148536116574019782),(1097,3383607),(1098,210015244754975),(1099,3416445),(1100,11437512784544168009769),(1101,130857052004553),(1102,120960574455955),(1103,1148536116573946015),(1104,1396163717401845791),(1105,1144019320726470803),(1106,170432825540646),(1107,3383679),(1108,2213834489719316258838),(1109,689133764974657566),(1110,14020520860264573075516),(1111,959382182840926341),(1112,959382182841196677),(1113,2535603292889062655211326757535792),(1114,93091568025196665124397081),(1115,122060220833942),(1116,38388006882171851561500703),(1117,3121461),(1118,54407196473381263413510174),(1119,2548021),(1120,194067963445280),(1121,2629941),(1122,118211594494102),(1123,990909030104408265),(1124,10268082216),(1125,7674552683927042113669),(1126,210015244730462),(1127,3137857),(1128,2629943),(1129,1139536614974398660),(1130,1396180759832076326),(1131,57429843203460139597349006),(1132,85772174950428),(1133,689132662241525788),(1134,959379434061930644),(1135,16979460163),(1136,14130714927699528908848),(1137,170432825565222),(1138,120960709206164),(1139,227057674731542),(1140,1148536116573626521),(1141,5866771764703841648776),(1142,1139527817807241364),(1143,1031441426750275717),(1144,112713432350856),(1145,3416373),(1146,119860593524803),(1147,968389382095683719),(1148,169878573416480),(1149,139648245415976),(1150,14093884494344268505150),(1151,9335052421375286984858),(1152,76774980683611986398986382),(1153,9224371956933029240979),(1154,109413085282471),(1155,140202900840649),(1156,14020088513050674954269),(1157,10920981453922841731110),(1158,14056941434712359321620),(1159,2548009),(1160,1139534965237235890),(1161,9335070431924901527700),(1162,1017935026519163058),(1163,14020097521899197399100),(1164,107598124629397786098835497),(1165,1135039063399170189),(1166,4612235521357762527261),(1167,138552693817468),(1168,35061136435334504106983456),(1169,125356472606745),(1170,1031441426146295955),(1171,116561655791668),(1172,35061136435334504106950676),(1173,1148536116775297190),(1174,209465488941150),(1175,37783433377477281918033952),(1176,8855464086055177527368),(1177,1017933926738911410),(1178,124258102870150),(1179,64382642513860942950875268),(1180,1139527814250397843),(1181,116011765661830),(1182,8633913990596103823522),(1183,107598936367221066481573956),(1184,1080978823225868487),(1185,125352782299236),(1186,1085478024403624071),(1187,8456732784),(1188,75566055071195379098968221),(1189,9408830389920510238877),(1190,2924841),(1191,109960827379793),(1192,1139536614974136484),(1193,170430141087775),(1194,14093884494344268267571),(1195,15369535652),(1196,626468389898090701793703133318),(1197,1031448573777313925),(1198,14020088513050675347509),(1199,66497856775239681491239059),(1200,14020088509750529458227),(1201,940927521757207821935511511060),(1202,66499000599473590939918484),(1203,114852565098911132782731356),(1204,1396180759831822355),(1205,1441184868859117585),(1206,279249567726436374),(1207,11275534389),(1208,125909249663140),(1209,120960574455877),(1210,936859236566245509),(1211,38388006990271437563519029),(1212,118211795779732),(1213,1396180759831846931),(1214,89464679944432381115809817),(1215,1148536116774953113),(1216,15369552038),(1217,118210788769939),(1218,1720444884563640351),(1219,93091568137790504300855325),(1220,1080950779504418839),(1221,114362699284615),(1222,131951059410985),(1223,71939277558301698171330705),(1224,6494006103054195196039),(1225,959382179284066437),(1226,1031448571361468580),(1227,1067452079008948356),(1228,4685981953159917207574),(1229,122060489285767),(1230,115463853722912168000610366),(1231,1031441426750709908),(1232,1139527817807437981),(1233,1148536116574019785),(1234,1139527817807634633),(1235,990909030104211589),(1236,1144034165945630846),(1237,118210990473352),(1238,13135108664975164244003),(1239,968383331761192988),(1240,122060220809417),(1241,122060220833993),(1242,7859002108065866612803),(1243,9335178530960543547549),(1244,122060489285833),(1245,1711506404651393084),(1246,4624934147632914851794182187778205),(1247,130857051930663),(1248,968389382095757447),(1249,968387732626989206),(1250,1711436585662906427),(1251,13422485571),(1252,11341946932),(1253,11953868506667541897220),(1254,1441221708136013856),(1255,108312969494662),(1256,13577312605488242360361),(1257,8634103167071704154212),(1258,118211795820694),(1260,14093884496544902275134),(1263,68916704534140921744228452),(1265,1837530228068040750),(1266,110514207260753),(1267,14905446625006944854050),(1270,1139540462862303419),(1274,14094388902452215595102),(1275,118211460276360),(1276,572025874703179801),(1277,8412674679794329354372),(1278,8412674679794329624723),(1280,4686036008453496340512),(1281,1144052854421422175),(1284,70730204155725630730969234),(1285,70730573144651400432124101),(1286,579424855201015800836289790100),(1287,14942434715137905098818),(1288,89767022219441209998868516),(1289,132505581248678),(1290,1720444884832075838),(1295,1720506457818644542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1557957,get4 s1557957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1557957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c23381e31079 0xcf435888f30566 0xa7c2dc82f7051a 0xb44169880f0ff2) (w 0x20fc30b84d91076 0x1364273847f010a 0x11fe042883f0c2e 0x203a25ec2f70565)) (q (w 0xb5c16881e30e0e 0x118c23488270ee6 0x185c26c84e71076 0x1b5c31d8085107e) (w 0xf542244627938e 0x4d42af86870da3 0x209c41181a306ca 0x1dcc231846701f6))) (q (q (w 0x18343138469089e 0xc7c273860b0f62 0xd2c23f84d9062e 0x15c4011834d1066) (w 0x21441f86170b8a 0x78c47982b28047 0x209c1a282d70d62 0xbdc146846309b6)) (q (w 0x203c3fc829f0b72 0x11a43b982d105a6 0x185c41d84d909ce 0x271c0118085107e) (w 0x260418689348047 0xb3c3fc807909ce 0x1e641583811066 0x143a042c42b1189)))) (q (q (q (w 0x4d61c08935061a 0x1fe427785bd1391 0xd3c1a4828d0ae6 0x256407689b4861b) (w 0x229c4ce8387071a 0x6fc19f86af1126 0x1dcc3ca879305ea 0x108c419882308de)) (q (w 0x20fc19080231056 0x15d418643498c2e 0xb4c3b981c30e26 0x20bc103890b0ff2) (w 0x18142ab860b0a22 0x1aa433e86f10e8a 0x3ec25582c911ce 0xd2446289b30702))) (q (q (w 0x8c4158423053e 0x185c41f83210b86 0x8bc0ab88f4861b 0x26cc4d1892b0982) (w 0x1fe43b9846f1046 0xbdc21185a108a6 0x3b42d586c48693 0x2f423783470ee6)) (q (w 0x116c0d987331046 0x182c30686091366 0x18741a4882f09ce 0x20cc211830d1076) (w 0xc36011882b0ae2 0x20bc1a3c4e70269 0x20ac419845305a6 0x208c23687730046))))) (q (q (q (q (w 0xd26186882708d6 0x12ac367815b0de1 0x231422c851701f6 0x4d41a385ad105e) (w 0x20fc3fc83210702 0xd2441d861705a6 0x208c011882b1066 0x209c236877308d6)) (q (w 0x11bc02a415b861a 0x1dca186c15b101e 0x208c03cc2d100f2 0x8c0ad880f061a) (w 0x1e622580788047 0x170c2e4848d0e39 0x186430d883f1076 0x56e2df8023106e))) (q (q (w 0x186441f85c312ed 0x1e40ad880e861b 0x18ec24788e482b7 0x16e418685a50912) (w 0x20ec2e185c905ee 0x209c30c861b107e 0x1e4407829f02b6 0x8c41b834f069a)) (q (w 0xd3425980ba80f3 0x16e414f85c5069e 0x2ec30c883e8177 0x1e44158023106e) (w 0x203c23480548177 0x15603c882b0176 0x15441d802311bd 0x1e4c07488e480ab)))) (q (q (q (w 0x12242468495104e 0xb4440785b9061a 0x8c41b861b1076 0x8c233882a8047) (w 0x208c3d080551046 0xd941ce402380aa 0x1e61bd840b00ab 0xcfa05dc37d0749)) (q (w 0x3b4477415b837e 0xd26214845a861b 0xd2e280899709f9 0x7dc280434d8b5a) (w 0xecc269434f89ce 0x11fe12a81fc88a7 0xcfa0a6c14d0189 0x5437e448f85ee))) (q (q (w 0x136642c80110016 0x117c22d838d0bb9 0x168613a856e89b7 0x94c2d2c03303f9) (w 0x263a129c4ff09fa 0x6dc3a545dd881a 0x70c13c4627838a 0x164c2c782c884f3)) (q (w 0x91c18389ec8d9f 0x32c06b862e8daf 0x4400a87228df3 0x1d62383c7810016) (w 0xab238ec8790016 0x1c723a0c0b9057a 0xa8a3acc4a10936 0x45447542a38852)))))) (q (q (q (q (q (w 0x172418089088ee7 0x1dac27489228f03 0x1e4e16787c705a2 0x12f23cac5911199) (w 0x1f6225ec1d303ae 0x108421186ab0b6e 0x12ac25987dd08b6 0x229419086a10c7a)) (q (w 0x7640eb81d50b86 0x287c30544218b92 0x6ac09d46ab864a 0x1abc111834300a6) (w 0xc8435288930d06 0xb4c3e3828d114a 0x1e860e981d703aa 0xa343a680710f8d))) (q (q (w 0x31c3d04071851e 0x10843f7861b0fd6 0xbdc47c84bc8843 0x88c22884bc8e9b) (w 0xb4c3e587c70b72 0x88e0e981d505a2 0x18643f5805300e2 0x10843f986170fde)) (q (w 0x1f2c2dc874c80e3 0x1d3609d81ab05a2 0x1d3414682d30f8d 0x185c3f587ef00e2) (w 0x31c21087f30c32 0x10861b383a280e3 0x113c3ec87d506f2 0x12cc2cb846308ce)))) (q (q (q (w 0x12f2227c5c50642 0xb443e544bd8b72 0x185c3f784bd0b2f 0x1a84479844f0fe6) (w 0x1aa43a286a70daa 0x75c0ea85c50596 0x44408a87dd03a2 0x113e09980fb022e)) (q (w 0x1fac25d81b71331 0x1fbc30b861b0fe6 0xb1435088f3097a 0x75416987c7063e) (w 0x165c07d844f0f52 0x2d40e8407180e2 0x165e0d7833e889f 0x742353c28d1059))) (q (q (w 0x1b560058011002a 0x25423a6c1010595 0x139c13247a183f2 0xd0c468870c8f63) (w 0x1fe630b87f28e1b 0x1c32411c2d10ed5 0xc84146876b0386 0x186c3f987eb05a2)) (q (w 0x1c3616787c70c2e 0x1c3638685c30ff1 0x10144be86a30b01 0xd1c2ab87d50a36) (w 0x1f940ea81290c16 0x1fac14685c50fba 0x1fcc16787c70c32 0x1f52351c8230b86))))) (q (q (q (q (w 0x1dac02c834708de 0x1f9416782d10f8e 0x1f5202cc44b0e1a 0x14c427547f9868e) (w 0x130c26486d4904f 0x7543a646d58fca 0x224c411874d83ae 0x1f1c35186a70cfa)) (q (w 0x1a8e02c87dd059e 0xb5c34382c10da1 0x1f841b2855f09ce 0x15c438687e50f26) (w 0x146c16787c68d4f 0x118c3ec46a38d46 0x1f7435187d50d4e 0x12cc39a46a380b2))) (q (q (w 0x75430c87f30b92 0x1fac02c87dd03ae 0x16638687ef0d46 0x1a8e3f085331359) (w 0x1434353c3ef071d 0x1f2c47984bc8da3 0x12f43e5470d80b2 0x16e4351473580b2)) (q (w 0x111a351c0590f96 0xe14287479386ca 0x1a843a648238426 0x6fc3c5474d8e1a) (w 0x6ac029813b01d2 0x1fac14683450446 0xbdc16987c70c32 0x238c3f980590f96)))) (q (q (q (w 0x1ac43ec80590f96 0xb2c07d874d0ed6 0x75c0ea870d0d42 0x1d361e683a68447) (w 0xdfa111c4630445 0x96c2a8482f8ac2 0x1c43b5425b87ae 0x74c0eb80d1056e)) (q (w 0x34602c87cb0b7e 0xada419c0c712e5 0x1a8431e88f30b22 0x75c0ea88a50642) (w 0x18f602c87cb03a6 0x12cc234876b00e2 0x88c3f786170fe6 0x17cc3f942238b8a))) (q (q (w 0x75430d86190fde 0x20de02c87cb03ae 0x864093805905a9 0x146c3fc87e09077) (w 0x260411783a28ff3 0x104227483d8702 0x1f741d1845d004a 0xd9441e444f8446)) (q (w 0x20ec3e382230fba 0x113c222483b8faa 0x113e11187dd0846 0x1abc27a85790685) (w 0x6c435088930de6 0x1b543d4831f05e2 0x26cc227835906be 0x20ec3f085bd0702))))))) (q (q (q (q (q (q (w 0x7640e981d50faa 0x20dc3f580590f96 0x76623782230fba 0x18f40e884ab0375) (w 0x23943d580c701c2 0x1ce417a878b0946 0x1a8438687ef0386 0x1f2c0eb81d511c6)) (q (w 0x88c3ee842300b2 0x1a8c237883a83a3 0x1fbc25e86990dee 0x1f2c0e887f30c2e) (w 0x76441b87eb00b2 0xbd43aa878a83a3 0x74c39a82b10fde 0x1f7421180590f96))) (q (q (w 0x242c3fc41d38446 0x1a6434181d7905a 0x1c43e3828d03a6 0x7540e8876b05a6) (w 0x1f7402c87cb0fca 0x1c641b87eb0446 0x75410c828d03ad 0x1f7402c87cb0fca)) (q (w 0x1a0c41b87eb0446 0x11b43b540598d32 0x1f1c03887d905a6 0x3443ec405980b2) (w 0x21202cc05900e2 0xbd40ad40718226 0x34621188ae810b 0x26120e8c3d71235)))) (q (q (q (w 0x171437a41d38b86 0x75e0d7833a83ab 0x18da0ecc5b90f01 0x6fc48e42238642) (w 0x28e0db80a285e3 0x21f219dc5bd0e5d 0xebc20e43d78512 0xee426a441d883e)) (q (w 0x109c4fe441f89a2 0xe8c0188810889f 0x134605a8982897b 0x60a26ac0151411) (w 0x7c415b425b84b6 0xadc01a84f28af3 0x21bc4e940358b7a 0x464089870a8c6f))) (q (q (w 0x1a8e07b89368c7b 0x71c0aa46d58886 0x16ca0aac1a70352 0xa7c2f946f58c12) (w 0xcee379833a8be7 0x138a32bc6570679 0xfc08740998132 0x1812386c2c9058e)) (q (w 0x14dc332472f91c2 0x16427984f1078a 0x111e2d68446878b 0xa30fc0590c3d) (w 0x164311400380b2 0x18be02c862e8c47 0x18aa312c0590c49 0x164347462b80b2))))) (q (q (q (q (w 0x1a4602c86908d1f 0x18a2345c0590d15 0x16411b462980b2 0x199602c8664846f) (w 0x1be239ac05913cd 0x16644aa405980b2 0x217430d885a8b33 0x16640db89288df3)) (q (w 0xc9425d86030b22 0x18ac33d820c8ed7 0x62401d862e8cf7 0x34c0ae80c9030e) (w 0x61c01d81888f03 0x16602c81450f17 0x1aaa3d4c47909a5 0x18ac34746ab8976))) (q (q (w 0x238c058810704d6 0x224c29184bb11ce 0x1814355887303de 0x1aae01084bb064a) (w 0x1e0a3e3c61b1011 0x1f1e3e382d30c36 0x100423886c90d8d 0x2cc0c346c9880a)) (q (w 0x196432340b38162 0x89a32cc0d9028a 0x19b428ec1f30a3a 0x147c277466d8df6) (w 0x9ac336851f83d6 0x174384823504ce 0x1fec36383c30806 0x18fc29183dd1396)))) (q (q (q (w 0x62231fc6fb0d7a 0x57436383e387c6 0x18bc31f84e30926 0x148c23381090c4a) (w 0x166c2c887e90c0a 0x2cc32380d90c06 0x8419284bb036e 0x1e041f183ac8c5f)) (q (w 0xf8e291849302ba 0xffc36381070c49 0x11c41f184e307ba 0x191c36c80d90c5e) (w 0x1fa40c980210a46 0x12ec0db80b30c0a 0x147c28e43e3864a 0x1574133c23504ce))) (q (q (w 0x1b6c36f866f0d96 0xf0c1ff83c108e2 0x138c1ee86c90d12 0xec0c4865902ba) (w 0x187c084803f0072 0x148c0a183e30d86 0x2cc010859b0b22 0x199c4498193036e)) (q (w 0x180c2e886050fd2 0x1f1a01dc3250976 0xe40c5410983ca 0x8dc135826d04ce) (w 0x51432d86730d96 0x99a0a1c5230f16 0x1bfc320826b00ba 0x18ac311868b0cea)))))) (q (q (q (q (q (w 0x100c08481430c4a 0x148c25d84010786 0xeb432f80588213 0x35427183dd0212) (w 0xec2358433086a 0x166c2c885230d56 0x174444981930042 0x181444687e90c06)) (q (w 0x12ec0db86670166 0x1a043758023064a 0x1ac435986b70de6 0xc940db833f0d5e) (w 0x180c2c889210ed6 0xc9425d81b70b32 0x1ae419f403b8b86 0x6dc192803b0e8a))) (q (q (w 0x7cc31586748077 0x426202872e80b3 0x18120a1c4050b01 0x127438341898966) (w 0x7ac15b4237894a 0x24f2136c29f04cf 0x8402c43ad83ba 0x143a02cc2b3056a)) (q (w 0x258a1e0c213071a 0x225c479849701aa 0xb2446888888787 0xbd44c343dd863e) (w 0x3b422443e38b7e 0x16bc17443ff86ce 0x14ac1bf42e98b4e 0x12cc2e044038a5a)))) (q (q (q (w 0x124e022838e88e3 0x199224bc1eb0451 0x212c27844a58a76 0x8a422882b28a3b) (w 0x11462de81eb053e 0x147e27f85a509f9 0x34026804902a9 0x12c02381548093)) (q (w 0x12c3184155801a 0x42c0db82ee8a57 0x36c1a942ef8966 0x14b60e6813b01ca) (w 0xe922aec8c30679 0x188c32545a580e6 0x188e338868a8b83 0x12a221bc04f086d))) (q (q (w 0x18be220844501d2 0x14de29b85350cc9 0x18fe0f585bd0565 0x1892320c02f03f9) (w 0xe3a325c68b0416 0x70c2474659809a 0xc8c18d868e891f 0x196e10382c48647)) (q (w 0x1a2a312c10d0c49 0x86c46a465f8632 0xc327466d867a 0x82c31540038e1a) (w 0x54e0e281528c9f 0x1a3a337c2050465 0x16020f3c68d03ce 0x179a1edc3e107b6))))) (q (q (q (q (w 0x81c287453f8a7e 0x14fe17d853e8b03 0x6e00d80210451 0x1812194c5d10651) (w 0x22c02845e78ab6 0xae015847e8ce7 0x7f223fc10512d1 0x100c12346898a92)) (q (w 0x1aae20186c4848f 0xc0a183c403060d 0x100c34343038806 0x2e201800a8d0f) (w 0x52008c4030021 0x100c50640158806 0x1b0e2018a0a8d7b 0x4d22bdc4030af5))) (q (q (w 0x100c1a341358806 0x1b1620186d6868f 0xeb226ac40309a9 0x2c39343ad8806) (w 0x1b1e14685828807 0x1c12364c31d0d1d 0x4420146cb802a 0x151427f4403802a)) (q (w 0x5436e454583ea 0xcc412346d78016 0x1b6e17b85ec8db3 0x1b2a36fc59f0565) (w 0x1a3a365c00b0022 0x1e3a37dc2ed05e6 0x1b7c2f446ff85fa 0x1f9c45087708dbf)))) (q (q (q (w 0x2042a84709863e 0x1dae0c185fb00fe 0x8cc1498299048d 0x83c04880508527) (w 0x5400880168123 0x7bc159420f8016 0x4436b429985e6 0x1e062c482328daf)) (q (w 0x1432368c6d10a1d 0x7d44a8478b8aaa 0x1f2e2b2850c8f8f 0x259a1a0c28f0681) (w 0x4443dd47d5927e 0xf442a947d98dc2 0x1c6a3eec50109fe 0x156c33d47e18d72))) (q (q (w 0x129629c84a48fcb 0xd0a3f3c1110e4d 0x166c1e247eb8fc2 0x15b62b686148fdf) (w 0x14123f9c3730d0d 0x91a3fcc54306c2 0xeb43e5482d854e 0x26541194837848e)) (q (w 0x444385483b83ea 0x24b448b483d822a 0x199242cc4b31097 0xa7c0ea486f8ab2) (w 0x21f60a5817a90f3 0x22860e2828f0685 0x237e14b8291048d 0x12fa311c62303e5)))))))) (q (q (q (q (q (q (q (w 0xc6436444bf851e 0x238617581828d93 0xdfa0afc16102bd 0xf64383416193ea) (w 0xfcc1fb890091df 0x222c4c048f58ad6 0x15bc13d827d04fe 0x1a9c49a48f991ea)) (q (w 0x242613d89808d4f 0x1fba48dc5630a21 0x1814301855b0ab2 0x1a2428043298652) (w 0x7ec280468989fa 0x12c28747ef86d2 0x24b62b4850c923b 0x143a1a7c369069d))) (q (q (w 0x4437649378f16 0x246a376c0150016 0xeb4496491b86fa 0xd84469492d848e) (w 0x15842b189a891a7 0x226e2b1889a927b 0xcfc2ccc8cf0b31 0x172467c3210e72)) (q (w 0x140fe405d838a 0x147c12584fe927f 0x174c24e85fa92ab 0xcbe19786d892b3) (w 0x2bc05382730535 0x242c48788d484e7 0x21ba14dc31d0412 0xb9c3b246d98ab6)))) (q (q (q (w 0x23e647c860a90df 0x1c487c3730d11 0x259e14286fa92c7 0x24a24b4c1e50565) (w 0x121421745998b32 0x1c5436340c38186 0xc842ae82b4890b 0x171423f4973853e)) (q (w 0x5a62e1816888ff 0xa622bcc5bd0af1 0x16e44ae42998b7a 0x1b6e2dc86da92bb) (w 0x23d21e1c5b90785 0x148425248f58ace 0x14de2908536894b 0xf0a1e2c5250789))) (q (q (w 0xd4c49a43c38602 0x14441f5856e92ef 0x84c0288091074a 0xfbc32c4091870a) (w 0x196603183a487d7 0x177626685670bb9 0xcfa4bec14b0345 0x70c3b345998b32)) (q (w 0x8544c04983837e 0x193c37d4985870a 0x15b2327c29b1216 0x4ea198c4cd0662) (w 0x159c1bf456d80ce 0x5ea4c7c4e7130f 0x14dc27749958906 0x540058356932f))))) (q (q (q (q (w 0x4543f349998022 0xcee479833a8fcf 0x95c2fa802f0401 0xd9416b84fd0d12) (w 0x1a2607089388403 0x256c49cc02f0891 0x259c1a1499d86e2 0x60a4b3c323067e)) (q (w 0x13ca4d6c07d01e6 0x139c16b435d86ba 0x69c1f380ac89e7 0x95c10249b5811e) (w 0x27261388246938f 0x83a337c2390cdd 0x272e2518499093e 0x256a4e9c2890645))) (q (q (w 0xd124ebc4e703ee 0x1bea4e9c33f13a6 0x259e4b389d3046a 0x15424e9c0e10e4d) (w 0x91c362814902fe 0x257a0bfc2970522 0x1e2c4c0429781c2 0x8cc148817f09ce)) (q (w 0x99e2de826682ff 0xa46179828912e5 0x259c3b381ab02fd 0x18ac17582f503c6) (w 0x16f42bc82b5056e 0x1e0c2fe877f0eda 0xd4c213844082ff 0x1df41a783651302)))) (q (q (q (w 0x5fe03a876d02fe 0xea60b483a911c5 0x84c3c5c3850a21 0x128c34487ab06ae) (w 0x23cc15a82f50ece 0x19e42d683a90d42 0x156c148868b06fe 0x18142c885d10aae)) (q (w 0x1de414f877f119a 0x86419084b308c6 0x128c04287668753 0x81c03a809102fe) (w 0x1d1c3b480fb021a 0x7540b488e308fe 0x1ae4354863b1142 0x119c3bb83a90e8a))) (q (q (w 0xa7c23187790046 0x2163c183210bfa 0x145c29b84850d31 0x1a443be87fb04ce) (w 0x156c36085590522 0x1fa430285910ba2 0xa7c3bf8023119a 0x23e43be40918642)) (q (w 0x5a413381ab01f6 0x1ae4354863b0686 0xbbc3b480910e8a 0x1e0c042876f051a) (w 0x171422583210c36 0x12cc2fe8771053e 0x185c3c3408588d2 0x1eb2042c469010a)))))) (q (q (q (q (q (w 0x541a84091931a 0xdc41b583bd0022 0xa46212840282ff 0x18844268517108d) (w 0x10941de83528753 0xe141b3835f084e 0xe941d3844306fa 0x12440ee8354890b)) (q (w 0xe5c2d684270a1e 0x121422184490052 0x18864818014890b 0x3c0ee81e10da1) (w 0x1b0624f84028cf3 0x1b02148c9070521 0xa405346c18932 0x36247cc375005a))) (q (q (w 0x191e011861f0c8e 0xcae195820911a9 0xe5428583e90e0d 0x11242d684250792) (w 0x23b625188ed090a 0x239c302810d0fc9 0x1ce419f86af114e 0x34c06482f5037e)) (q (w 0xc8410c88ed0ece 0x1ddc3c182d5053e 0x1e1c25984670c36 0x1dc40118085018e) (w 0x185c23184690ef2 0xa341478750810b 0x1f944c688088fcb 0x257e04580a691db)))) (q (q (q (w 0x259e1e483e90021 0x1cee39d88330561 0x18fa419c69113c5 0xa7c31f455d8aba) (w 0x276e212844292e7 0x277624c84250881 0x69a4f0c0dd0e3d 0x2344da819f100e)) (q (w 0x26d621285b2900f 0x278e0ef81e1077a 0xe924f3c1e1105d 0xe2c28949e98816) (w 0x3e24f5c56b042a 0xa340eb49ed816a 0x27be1de835483af 0x110c09d842709ad))) (q (q (w 0x4441a849f187fe 0xffc4f88449022a 0x27d607a876693e7 0x27f607484a313e5) (w 0x60a4ffc073074d 0x26da3dec9bd0f7a 0xd1212dc4a304b6 0x1122143c2f9050e)) (q (w 0x10344d442f981d2 0x71c4fe49bd8826 0x1f043f687a313fb 0x278607689e0940b) (w 0x8ca082c1050c49 0x103405d4625840e 0x281e045870a8177 0x7600e801f09ed))))) (q (q (q (q (w 0x10641e683c909f9 0x1e3c3c687ac803f 0x3b41a643c98fee 0x13de212894a869b) (w 0x165a077c0ef0f0d 0x1044005459785ea 0x16b4411478d8816 0x17ec3e782c29047)) (q (w 0x252e1e885fa8f9f 0x94a12dc5a904b5 0x13ec16142538bee 0xbd40df89208bef) (w 0x6fc0e287489413 0xd14461863e8e93 0x1dda461c1bf05ea 0xca2505c46708d2))) (q (q (w 0xc84406432991fa 0x26dc1e887ce91fb 0x268422485a90b62 0xf4625180f50616) (w 0xc8439784e10c0d 0x12cc1d4837f0aae 0x2134146861710a2 0x230a270c7550b5a)) (q (w 0xa342708797053e 0x211c3fe8813109a 0x186c50582d108ce 0x1744193860289c3) (w 0x18a417682b2864f 0x83433d867703e2 0xb2408682990b7a 0x1aa431d88d508fe)))) (q (q (q (w 0x24bc43b410d853e 0x148430b861910f6 0x108c22c420d8a4e 0x149e2b181248a43) (w 0x251c3e1874f0075 0x21a40eb87c28c07 0x75e40587a5128e 0x138a314c1b7110d)) (q (w 0x1a4425287fb0972 0x16542e582c70412 0x17b44e283d70b3e 0x224c18f81af05e2) (w 0x1bac35888970d5e 0x125417e88890d6e 0x22dc306860a8973 0x75407d8815102e))) (q (q (w 0x12e42c986cf0b6e 0x186440e87c91032 0x224c45388951042 0x6bc18f88890d5e) (w 0x22f22c9c2fd1036 0xd94300881308ce 0x14c4305855f0aae 0x225c36785eb01f6)) (q (w 0x1abc3588893114e 0x20542c8858f067e 0x163e2da88190b6e 0xd9433bc4671025) (w 0x225c2f585310abe 0x205c14683450d62 0x208430c897f103a 0x205440c858f0642))))))) (q (q (q (q (q (q (w 0x1fdc2c885b70b6a 0x163e16887af05a6 0x45c22f83811025 0x12c41ed88170a36) (w 0x12943fd84e30956 0xf6e40d80230d22 0x172c1ed831d1131 0x17b44e2859f0b2a)) (q (w 0x225c38a86eb0bd2 0x1ac435a86b71126 0xa341eb83450d5e 0x28044108619103a) (w 0xbf40df84950b1e 0xb4c3fb85930f5e 0x207c1edc2d10046 0x192a252c2d10f22))) (q (q (w 0x173446a858f8412 0x41c16245938b2a 0xb64380858f0c3e 0x17a41e3815d0a82) (w 0x324069859312ba 0x7ac2cb86af1126 0x16e40d7892103ca 0x16e449489bb053e)) (q (w 0x1ac444b81af053e 0xd3422040d38b2e 0x78c413415d8892 0x23cc44b82b30bda) (w 0x1d3c0df83450d62 0x17b20d7c5b9053e 0x1ac40f18897104e 0xc7c0db86291242)))) (q (q (q (w 0xa7c3a781af0f12 0x7543cd41af8b72 0x1abc063889311ca 0xc7c0db86291252) (w 0xa7c24484950f12 0x84311434d8b72 0xbc450489290b9a 0x1e3c3d681bf063e)) (q (w 0xa341448285100a 0x1d3c169834d035e 0x6be2dc84e9053e 0x1e8c069c31f01a5) (w 0x6bc2cbc8090f82 0x6be3a782d30046 0x213c2e5c51b0285 0x1c5430583470aae))) (q (q (w 0x75c14688890d6a 0x202c3d289470f86 0xb4c252874f035e 0x230a0d7c61d0bfa) (w 0x1e944a381d7851a 0x1eea30fc80b10e6 0x16e410687bf0972 0x225c2f64623837e)) (q (w 0xf2440186b10a66 0x1efc311879c8c97 0x165c2dc834d0c96 0x1d3c16881af0c3e) (w 0x129401182d3053e 0x165a0d7c61d0bfa 0x12e43db434d8e9e 0x16e4146820d0c66))))) (q (q (q (q (w 0xf0c358420d837e 0x83610683c90ffe 0x224c44b85930bd1 0x1abc35880cb01ae) (w 0x18a4246892907ae 0x23643cc831f036e 0xd34106879f0f12 0xa7c3a782d10b72)) (q (w 0x1874252802305a6 0x354494420d835e 0x21740df831f0b7e 0x6bc10687a50f86) (w 0x356252829f0e9e 0x28043e280d31019 0x34e2dc81bf092a 0x34c3c4803b0f4d))) (q (q (w 0x3542b886190c06 0x12943a782d30046 0x1434482850a81ab 0x64e2e18192835f) (w 0xcca106c7e10afd 0x7842d9434d84fa 0x221c3e241df83be 0x7040d8874a8787)) (q (w 0x12e623188168793 0x95428f4593902a 0x5041aa459789fe 0x219423184d88c07) (w 0x17ac2c885ec8c3f 0x12dc2ac86048bd7 0x17b624d84f6896f 0x188e2b383870a15)))) (q (q (q (w 0x16629d853300b1 0x1b9c19f88d10d9d 0x1b2432b453b8642 0x1d4c03988128c53) (w 0xbfe17f89688c97 0x195e1a9835508b1 0x155c2b086010e15 0x1c0617a803a8dcf)) (q (w 0x20023a5c2f70075 0x784287479f8252 0x130420147cf83ba 0x1f743f144c7898e) (w 0x76c11d85df0f7e 0x19ea11dc7ed03c2 0x98401f80b10042 0x5a436982b50436))) (q (q (w 0x1ae4354863b067a 0xa7c2f986e70e8a 0x2400985c30642 0x16e42e487d1001e) (w 0x1fd430d87f105ee 0x7740f0850d13ce 0x2400782d10e4e 0xbdc19e421b8026)) (q (w 0x77430b89368dcf 0x8ec3f8823f03c2 0x1c9c10d82d30dba 0x24009876d05a2) (w 0x5fc1ba41dd801e 0x8ee2eb89e28437 0x8fe0f081db09fd 0x24009837b10fd)))))) (q (q (q (q (q (w 0x35c00147d1801e 0x50a001c29f0196 0x11bc0ee47dd8fd6 0xee41d9823a8fc3) (w 0xb3c09486dc8477 0x12841ea80f90a06 0x11f429789a3077a 0x108c22281df0882)) (q (w 0x11b423486fd0e42 0x2400981dd024e 0x9140f081db001e 0x26ca0edc7e10fae) (w 0x916122852f0902 0x9144d1823b0779 0x1c841af842303be 0x77423684690dfa))) (q (q (w 0x3c004801303b6 0x142a0edc7e10fae 0x11642e983bd07e6 0x19a421187d103be) (w 0x11b423486fd0e42 0x3c004801303ba 0x76c3f087d703c2 0x76e24586e48013)) (q (w 0x11720efc0090cad 0x22ac004835506a6 0xeec0e181b70e0e 0x112c00483b1076e) (w 0x91603a83a28477 0xef614f82f70369 0x17a4245c48d0c8d 0x842ca80b305e2)))) (q (q (q (w 0x49c1648929007a 0x47c14f82c50da6 0x225c47988930b72 0x1abc333818b0d62) (w 0x3ec3d982f7067e 0x1c9c168811e807b 0x117425584cb007a 0x8ec1aa835308b2)) (q (w 0xf600486170e0a 0x1ecc00484cb0cad 0x26fa01ec03d063e 0xd5c30382230aae) (w 0xd0c357800906a6 0x12ac32b40b38642 0x2414680b30447 0x140e01e870b0476))) (q (q (w 0x1bb2111c0090445 0xa3c394846f048a 0x140c36e82230166 0xedc1a983510776) (w 0x1c2c11d80090762 0xb4c36e40b3807a 0x239c3578343051a 0xd541a9845d01f6)) (q (w 0x1c1c01e870b0476 0xeec1db83b10166 0x77e0ef84ab0012 0x77c19288ab08b9) (w 0xf438580b30e0e 0xec41db83530776 0xf6225800906aa 0x143c285827b0add))))) (q (q (q (q (w 0xe8c03a841a8167 0xd4c1a88571073a 0xec41db83bb0dda 0xd5c2c041df8012) (w 0xd5c0ef89768447 0xd5c49a41df8012 0x91616980848477 0xedc01e846710c9)) (q (w 0x77c00483bb0762 0xede2eb89b483bf 0xc8e19185e70d1d 0xf3e2d383cf1295) (w 0x6cc089830d06ad 0x77a186c5ad08b6 0x2092281c71d0016 0x6e42c0c5eb0d2e))) (q (q (w 0xdf41ef45d785fa 0x225c4b0863e8bcf 0x7144b5466791e6 0x23cc44b86de8dcb) (w 0x1bb616888208dbf 0x149a38ec2cf1041 0x18740bf8729870e 0x13e42d9891308fa)) (q (w 0x4a44728423088a 0x1e1c42f846910d6 0xb0415d880d0dda 0x251a27cc71d1042) (w 0xcc49c46ed904a 0x1ece2a184fc8e3b 0x4ec05280dd140d 0x130c1a447d18396)))) (q (q (q (w 0x23d449a817f0926 0xd9427381390922 0x251c2e382428927 0x10f42b887a70b66) (w 0x4ec2b780e90e82 0x251a3f0c29f11ea 0x1c5436985cb0b72 0x1b9435886b511e6)) (q (w 0x1f840e387a705ea 0x124c3e887650516 0x182c2ab84e7101a 0x2482249c36510a2) (w 0x1f723e8c5b905ee 0x251c3eec28d0a36 0xa7c0db831f0fa2 0x1f1441e84928fc3))) (q (q (w 0x155c1b288510fc2 0x95c12a860b0abe 0x7f411c823d0496 0x203415781e30406) (w 0x26f41e5841a8407 0xe8c1d3837d0f1a 0x21ac212846710a2 0x1c7407684450846)) (q (w 0x80e10180270066 0x25ba125c28d0dcd 0x1b6a101c2d30406 0xabc04244938e6e) (w 0x46c08e870a8e3b 0x1fae23788508fc3 0x1fb621187e1118a 0x108c019802f0889))))))))) (q (q (q (q (q (q (q (q (w 0x11a443587ed104f 0x217c27c82030f0e 0x21ee1ea855e8fdb 0x8141f982390add) (w 0x10dc1c689810a22 0x209c344870b0376 0x186c38e886b0846 0x1f42102c203055e)) (q (w 0x22140d8831f053e 0x80c3c381e3040a 0x1ac41e142058f8a 0x78c17a82b111e6) (w 0x1f143c381ad019a 0x80c3f682050f4e 0x5fa0d6c85f09f2 0x136c22e847907da))) (q (q (w 0xfcc22c42038846 0xfcc22f42058a16 0x247449a42b187de 0x128424d800a8787) (w 0x4ae213812a89f3 0x1c761c280610741 0x60a3f6c4250889 0xd12187c17b061e)) (q (w 0x5fa0dec2fd037a 0x1f8445b818d0986 0x255a43fc42306e2 0x21fe42f887f035a) (w 0x1b943b2841713ed 0x78c19b8874910f 0x1b7c33383970db6 0x10ac358845d112e)))) (q (q (q (w 0x4cc3b2870b0dca 0xbdc036807300c6 0x199c3588886866f 0x16fc246833705ee) (w 0xb4c40682d11042 0x186c442846d0f0e 0x118c435846b10a2 0xcdc1a38874866f)) (q (w 0x2144435878705a6 0xcde235846308da 0x942c5c58b074d 0x116418686a313da) (w 0x11e424d845b0366 0x1fe43fa80791352 0x16b42208505088a 0x217c1b281ad05ae))) (q (q (w 0x4dc2c54079866e 0x1e443584690f0e 0xd942d684450a0a 0xcdc0d6885f05ae) (w 0x230c07487a680f3 0x1d94212828b088a 0x102c20b84111352 0x203403c8875074e)) (q (w 0xcdc42f829f05a6 0x11a43c382d11042 0x199e24d8442861b 0xa2c46187a701d2) (w 0x105c4d48765084a 0x203403c88750816 0xcdc42f829f05a6 0x11a43c382d11042))))) (q (q (q (q (w 0xa2c41e886e8d47 0x1d3c44288c301a6 0x20fc24d84990f4e 0x3744ed829f101a) (w 0xdf41c289a90e16 0xd9c1af86a3074a 0x1e443a8571061a 0x1e1c168882105a6)) (q (w 0x34e19b885f08d2 0xbdc36f86b10dc9 0x230c3d38755110a 0x27c414584270912) (w 0x4cc09c87650e16 0x1b409b807300c6 0x16f40f5829f01a6 0xb4c168880d1042))) (q (q (w 0x217c3fa84690f0e 0x34e03c8875066e 0x231431e81330841 0x217c09cc4230702) (w 0xc36069886b066e 0x1a8e10c82af05aa 0xbd43d387551109 0x8bc288474f85ee)) (q (w 0x11641d283f30ff3 0x126c4d4857b0816 0x23942d587a706ce 0x1fd406380cd088a) (w 0x1e340a0483f8846 0x117422c87e10986 0x24a418f87c50702 0xbdc14f81c3107e)))) (q (q (q (w 0xc343c3861b110a 0x21d42de86a3101a 0x34c435842300f2 0x1e1a186c33710be) (w 0xb3c40681290272 0x34c435830d1042 0x1e619b885f00f2 0x35423c80e90885)) (q (w 0x108c43f861b09a6 0x34e42f863d116e 0x27ec06e838d0e15 0x18f422e818d01a6) (w 0x251a069c85f0846 0x1cdc48c859b0bd2 0x18fc34c863b0dee 0xd641b888750b7a))) (q (q (w 0x3b43d584450912 0x208414f874f01a6 0x108c16982d1101a 0x119c237886b0f0e) (w 0xcdc42f807910a2 0x166c16f40798ae2 0x201c137867281a7 0x110a09cc08b1116)) (q (w 0x24a2071c42701c6 0x6e614f81b9019a 0x1602137c0951195 0x44c22e42df8e62) (w 0xebc1dc84a8861b 0xe040428816866f 0x15ec1bd800a8953 0x2064273820086f7)))))) (q (q (q (q (q (w 0x21416988c90a2e 0x12c05f86028af7 0x2cc158820507d2 0xe0430584e71302) (w 0xebc1f485e6817f 0x100a158c50b0166 0x179e23c83e70796 0xc8430346038dc6)) (q (w 0xa3c0e088210aae 0x8bc3a9892b0a22 0xe04169877100ea 0x18fe306861c8383) (w 0x122424a88db0885 0x1cc442546738862 0x25613f80948d47 0x1e3608c81130e4d))) (q (q (w 0x109c1e1804d0e4d 0x126c252404d8b5a 0x1ae445048078932 0x138c3a9881d0dde) (w 0xe941fd840d0816 0x1224403840306fa 0x1342d589fb0886 0xb4c099831f036e)) (q (w 0x1ebc3c68817096a 0x267c1f547e78fce 0x182c273804d0786 0x136169878d0fce) (w 0xe1c1f5c467102d 0x20fe2b385108fcf 0x1d4a437c3eb1025 0x239c39686af02a6)))) (q (q (q (w 0x12ac2f383f5063e 0x224422c87af1042 0x204c3f3886f022e 0x201c01683670806) (w 0x3ec3d584450b56 0x4c402682d30fee 0xffc1e583a68e5b 0xfbc201838f06da)) (q (w 0x108c21283c306fe 0xb4c099872d0b5a 0x12fa026c04d000a 0x1c543f483270a6e) (w 0x1ad42ad8559114e 0x1d2445086070d5e 0x1ebc4fe82e70ea6 0x2084259832105de))) (q (q (w 0x145c14686170b8a 0xb4c02687f709c2 0x13a440f880f0f9a 0x1f1e27387c68e5b) (w 0x1cca3f3c98f0805 0x185c40f480788f6 0xc9425d818e90df 0x11b43b8418f81f6)) (q (w 0xa3443fc8c9064b 0xac42d6845d031e 0x186c40e84e90702 0x207c40984310b26) (w 0x2062443c86f1042 0x186c3e68887017e 0x207c40984310b26 0x117205fc1b710de))))) (q (q (q (q (w 0x4d416a85ad022e 0x10c42c982190702 0x2fe05f87af1026 0x21fa443c2d30649) (w 0xdec22e40bf817e 0x108c33488b70986 0x205c0c789d490ff 0x21bc410881f010a)) (q (w 0x6c405f88151026 0x4dc414418f8ee2 0x164439686c709de 0xc9c40c84e50a6e) (w 0x182c1bf87e9119a 0x156445386f30e2a 0x1ac435a85570ab6 0x6fc1a186070d5e))) (q (q (w 0x15ec3d789fd0f22 0x203c3e684b305de 0x208419085c3102a 0x2074146881310de) (w 0xc9e40f80bf0c36 0x205c4ea812f0099 0x205440982d5064e 0x1c9a193c7f7017e)) (q (w 0x15f408d86c10f56 0x108c3e6887f1382 0x154412b82328af7 0x27b41dd89590426) (w 0xd9c47284d3016a 0xa041d185e707ce 0x27540c781c1074a 0x1f3427484a91366)))) (q (q (q (w 0xbac30d881d0cd2 0x12ec47386af067e 0xc842bd87af01fe 0x1dc40e1886f1042) (w 0x204c193881f05a6 0xe8a0c7c0bf102a 0x20641b289dd06f6 0x22843a9818f00ea)) (q (w 0x3fc25d88e70d5e 0x1dc4190857b0f5e 0x186c33482d3103a 0x21bc410881f0f9a) (w 0x204c05f8327102a 0x2fc1228816817f 0x42205fc81f064e 0xc8440e851b051a))) (q (q (w 0x138430585570c36 0x12cc05f83910fee 0x112c2c9886f1042 0x3fe40f8245103e) (w 0x195a084c4c9023d 0x63e26d811d0236 0x3e20e0c46f017d 0x3b40264245800a)) (q (w 0x7043b883278f1a 0x1c9a254c0ff102e 0x23943d580dd071a 0x12a422e818d0d82) (w 0x207c0e087710846 0xe4449380ff102e 0x174446640bf817e 0x13bc4a6822681ff))))))) (q (q (q (q (q (q (w 0x12a61c082b08383 0x16ca2a8c14b0349 0x2d405c845b0902 0x80c05e85b28903) (w 0x1204221844508fa 0x157a101c4e70846 0x150e0bf847d8a86 0x11722bdc6031365)) (q (w 0x1c9c07c838d0f1a 0x1746263845a8b27 0x136a04ac3f70129 0x1c9c3e6878d000e) (w 0x179c1f5805f00ce 0x12ec45c43eb9026 0x195e1c082a28c07 0x155c334c3211429))) (q (q (w 0x1cb608b83488d83 0x2052407c04d0275 0xf2c201849b08c6 0x21be23487709053) (w 0x2fc2ef8829094a 0xd942d68686894b 0x1a741644829933e 0x11342cf85c70d52)) (q (w 0x12fc37488b30e36 0x20642da85330a2e 0xb4c07487f71052 0x15c42e280bf0bbe) (w 0x10343a9886f051e 0xfa42f3848907f6 0x12941dc84a7066e 0x177c2b8861d0796)))) (q (q (q (w 0xfac40744bf817e 0x12fc33b43eb81d2 0x12942058676897f 0x1dc420683ea8cef) (w 0x6ac0e281c30ea6 0x129c33b881d097e 0xf2c25283b9066e 0x129a1f5c0bf0bbe)) (q (w 0x25041dc84a58a42 0x129220cc3cb0832 0x12961e583b907ca 0x1cc407d81bf0a75) (w 0x122424d88b70f22 0x18644108927017e 0xf2c25284030832 0x177c2f383eb102e))) (q (q (w 0x100c23d89b1017e 0x177c1f58817094a 0xfae2f383cb017e 0x100a20cc78d1189) (w 0x100a23dc4c30992 0x12963e6837b13d2 0x129e2b783811211 0x114a25fc06d09ad)) (q (w 0x177c05f4453875e 0x179e02f895e89af 0x23da33bc4e70781 0x264044469d8846) (w 0x19740a283ab08ea 0xbec131868f0c8a 0x25ec0c5818705fa 0x19ac19f8343139a))))) (q (q (q (q (w 0x4fc3a286af0d52 0xcb40d880b711ce 0x135c40f881b0b86 0x1ebc07d8771006e) (w 0x6cc255869d023a 0x1102044c4231026 0x131c1af839f07d6 0x1040d980891042)) (q (w 0x108c40983830d3a 0x204c21180050832 0x26607689928113 0x1e34096802912f1) (w 0x11e41cb821a825b 0x37447289790b56 0x11740c680450e4e 0x4b421188b70132))) (q (q (w 0x1e4446d88ea8133 0x3a406e8592825b 0x20842e885ab01da 0x110a0a2c423064e) (w 0x10c446d812d0f52 0x6340a285fd07b6 0x26419380bf116e 0x177c30e40998846)) (q (w 0x5162fe80bf025b 0xd4a0c3c0f313a5 0x14840dd88b7016a 0x6c622983748317) (w 0x10dc1c8811d1302 0x1eac0448057071a 0x204a044c4230882 0x61c4f689d508de)))) (q (q (q (w 0x1dc421187ab0112 0x204a044c5fd0132 0x22421f846f0af6 0x14ea044c0990ee2) (w 0x3ec3d587310912 0x6ec45b818b030e 0x2fc21187cd0112 0x22604c87710386)) (q (w 0x100c24d87310a75 0x148445b838701f6 0x2643b881c3017e 0x81c4fc41b38912) (w 0x100c1f685630a22 0x6cc23d84790f5e 0x51404485ab0886 0x2643b88423017e))) (q (q (w 0x5160a788348113 0x9120a7c49b1291 0x126c43e41b3801a 0x11bc46388128437) (w 0x2643b88489098e 0x91604488210846 0x108c3d5818b11c9 0x1f3424482450317)) (q (w 0x98e1908152848b 0x2a405681cd010d 0xbee13e856e810f 0xc9e40582d30f09) (w 0x8c4287839712ad 0x27221cfc4e7045e 0x76a1d5c2db049a 0x2c415b41db8b6a)))))) (q (q (q (q (q (w 0x1a9434c81690e1a 0xfb62e18321053e 0x18e220cc42d1229 0x9641614475885a) (w 0xd4212cc1f909fe 0x1c7a26bc50112b6 0x135c0fd859383be 0x135e214891083f7)) (q (w 0xede2b383b70021 0x37e06f80f10b25 0x1de4078c4630ef5 0x1ffc23188008ba3) (w 0x13f60bf84fc8c73 0x1114220849b0365 0x17844ab41b3884a 0x1786273817f09fa))) (q (q (w 0xe8a322c97503f9 0x1cb232ec35306a2 0x3d40c3468f8986 0x5161558144830f) (w 0x53a186c42b0619 0x16e417f414f884a 0x8161c3820485ff 0x20ca069c59101a5)) (q (w 0x16e436f469d8a46 0x1b7e07a87bc8d4b 0x162001c0230005 0x171408640598b72) (w 0xca62928328821b 0xe72374c36108f9 0xdfc1be856b043a 0x13d629984f48e3f)))) (q (q (q (w 0x1cb62dc83011169 0xae2280c3690a01 0xe2c29347a989ce 0xd5400886870a4f) (w 0x111409583d5084a 0x423dec4e70892 0x149e27387b30a4e 0x1723d9c0e11139)) (q (w 0x71c4be405d8386 0x8bc1d2480f898a 0x125e28c84969037 0x255a360c6c10a19) (w 0x1ae4336481f804e 0xe3c49a466d8d52 0x20ce1c085a49053 0x19063c986d50c81))) (q (q (w 0x1b5608c81130e09 0x1e6209cc4cd0271 0x6f23c9c79713aa 0x15c430e41bd851e) (w 0x21f605f886f8bbe 0x19cc46e85ad0521 0x119c3b8881311b6 0x2054122881708d2)) (q (w 0x21f405f84950f22 0x236c02682e68523 0x13640a815905aa 0xb7e3c881bf05bd) (w 0x23741af871d030d 0x194e1c286528ce7 0x81c02983590381 0x14441d2839d09ca))))) (q (q (q (q (w 0x100c2b3837d120e 0x194c0c384850936 0x101c40987530ce6 0x16d428b83fb080a) (w 0x61e40a80bf0a66 0x12ac25a89b3102d 0x23720e0c1b709c6 0x11a4201877111b6)) (q (w 0x26cc30a88170ace 0x71418b84e30956 0x17b4026875302a6 0x205410c81c10f5e) (w 0x1bac38d86b902b2 0x13614685830e32 0x126c2d689870805 0x236c22484450942))) (q (q (w 0x134409846f0ee2 0x166c37984ef06b2 0x160c45987110b8e 0x21bc16f8159030e) (w 0x16d428b88150522 0x13614680bf0a66 0x1320c3c46b1025 0x20cc25c41c1864a)) (q (w 0xfec0e084070ea6 0x89a0e0c04d030e 0x14c031806d0446 0x205c1c080710746) (w 0x17ac069835908c6 0x61c2da848d1166 0x225c379871b0d0a 0x145c14685830e22)))) (q (q (q (w 0x70419280bf0a66 0x76c3fd404d809a 0x91440a40d38a66 0x49c1f84187891a) (w 0x76e1b684488383 0x1f9a111c5a30591 0x15c430e83810546 0x1412122c0bf0bbe)) (q (w 0x23c41ce8231079a 0x9141c0823186c2 0xd7c2bd8440848b 0x11b440a42918846) (w 0x1dc0ab42918522 0x1dc148877080ef 0x1164263861c80ef 0xa4605f85df0b5a))) (q (q (w 0xac42b382a30015 0xe8c1b3829106fe 0x9142b8806f0702 0x131c059424580ee) (w 0xf4215820508b2 0x15c41c082910782 0x205203bc077048a 0x18644108089110e)) (q (w 0x1dc203bc077103a 0x204c493846f0132 0x61e0c380be8133 0x1a5203bc0770131) (w 0xd8435b839d0dd6 0x13414688190686 0x1fdc0c38619103a 0x6dc18f809900ee)))))))) (q (q (q (q (q (q (w 0x12ac26384cb0f5e 0x104c4af8726848b 0xa4622980810bb2 0x1ebc0db89e50c05) (w 0x734039829108f6 0x2642368771061a 0x22440a85b70d46 0x1ae41318753030e)) (q (w 0x208425580b70e8a 0x1dc3fb80bf048a 0x61e026881c8113 0x22604483810131) (w 0x9163a286b904c5 0x5c2148c077068d 0xe0c1bd87270822 0x117c1a4842b097e))) (q (q (w 0x26aa0b8c7cd08b6 0x20740b8878d00da 0x1fdc1488819009a 0x129216fc08900ee) (w 0x1b416f83631372 0x13440e81710f1a 0x1dc3fb82911032 0x1dc16a40898112)) (q (w 0xf4c05340778112 0x1de03b80988113 0x26603b8469102d 0xe9c1f582d302b9) (w 0x29e04c877106ca 0x4ec1bc80fb0445 0x1d4c20b81cd074a 0x141c3c888db04c6)))) (q (q (q (w 0x1cfc17886b90d52 0x12cc18a83210e8a 0x186441085c50b92 0x1dc40b804d103a) (w 0x16d421880990ee2 0x13605f80a71032 0x1a1c12b83cd0c89 0xc52053c9570abe)) (q (w 0x18640c3415d848a 0x57449288211032 0x18c325806d0e4e 0x204c40a88db009a) (w 0x2fc464846708c6 0x2643b88077102e 0x2fc04c877107b6 0x30c06085b2809b))) (q (q (w 0x2662ab85ca80ef 0x193a05fc0e50ad9 0x1a04164801b0162 0x1ac435988930676) (w 0x170c28b828d0d5e 0x172061c29f0642 0x1b1c105801d080a 0x1bdc38a82250452)) (q (w 0xd0c2a683ed0d06 0x16f428b882b0186 0x1bec316864303d6 0xc84146829f0aba) (w 0x762e1829b10c6 0x18ec16480b104cd 0x14dc3f487450d52 0x193c02e85cb0ab2))))) (q (q (q (q (w 0x157437d864305da 0x170c14d8321053e 0xa34112820b0452 0x15e202ec1eb0a2e) (w 0x400d870d117e 0xfb4341871500ba 0x16f428b882b036e 0x157437d862d03d6)) (q (w 0x218c190828d053e 0x600e85c30536 0x156445387e90a6d 0x41a186070d5e) (w 0x1bec00e8535141e 0xa7c14d855d05da 0x170c146882b10c6 0xb4402640018642))) (q (q (w 0x137200ec29f0037 0xf0c230405d89ce 0x108c0fd838d05c6 0x191a061c4e70012) (w 0x6d40108103020e 0xc7c14f87d11252 0x11fc18e865e8207 0x19d4338864901b2)) (q (w 0x1f6206cc02103e6 0x61441882e70ee6 0xb44187417181d2 0x29446f824d09c2) (w 0x26b40bd81490322 0x45c3ec886100fa 0x6143f1813b0ee6 0x5c60b881c701d2)))) (q (q (q (w 0x61e0c281150fb1 0x91c31b81390dc1 0x69c0a4814b028e 0x61c0e487e311ae) (w 0x31209cc08100fe 0x91c370842505ba 0x23c046808b0c6e 0x1df20c8c7e3033e)) (q (w 0x82e0c381f388d2 0x1fc03e81730322 0x88e040816d0392 0x89608e811b0dc1) (w 0x7240c8822310c2 0x5cc03e808100fe 0x130c31b416d82da 0x27ac31b41918992))) (q (q (w 0x16b4212842706aa 0xb6c19987e30886 0x5cc0bb816d065e 0x1f4040807f0fc6) (w 0x27e04f83f882db 0xe2413b827d00a2 0x52c08e8011034e 0x72414b817d0dc2)) (q (w 0x644046816d00fa 0x8940d041738102 0x7240c8817302de 0x5ce046807d0102) (w 0x5be0b7820b0341 0x5c2111c07d0415 0x11404f422580be 0x1441f280ac808b)))))) (q (q (q (q (q (w 0x9dc13e8271008a 0x52c0088223034e 0x5bc14b817d0dc2 0x5b403e80810392) (w 0x27e0b98861011a 0x1f4138813903e5 0x259209cc861011a 0x17c0f9416f8936)) (q (w 0x7cc09c80ac83e7 0xf9c0b98861011a 0x7240b6816f0c6e 0x27ea04fc09f0102) (w 0x11a43be818705ce 0x218404f86e1084e 0x277a04fc07d02e6 0x1df42348861028a))) (q (q (w 0x4e60a481a1030e 0x17c4fd84270dc1 0x11a43be813b05ce 0x82c0cf4145833a) (w 0x4e40c88861028a 0x1f8c04f82470292 0x18dc047807d00fe 0x2040e4816d02de)) (q (w 0x4e62348860813f 0x47409c41458322 0x1df40b581c90342 0x384370808b01d2) (w 0x1df40a2807d013e 0x27e040809f01d2 0x27c0a2c46310a9 0x526040819110c2)))) (q (q (q (w 0x240c15581770e2d 0x18dc12386e10bb6 0x1f8c047808d0116 0x52403e808100fe) (w 0x5b6231886082d7 0x51c3708173823a 0x7240b581a5034e 0x52404f885500fa)) (q (w 0xf940b9805082d7 0x9dc1388045015a 0x1f8c1978247069a 0x1df42328860808b) (w 0x4760c3811d02e7 0xcbc02282411202 0x4740d040458fc6 0x72402286370296))) (q (q (w 0x27c42a807d0102 0x11603f816b0292 0x6840c3811b02e5 0x72402286e1028e) (w 0x52403e809f10aa 0x3140ba8486808b 0x1b8421682e505c2 0x22c0cb8637048e)) (q (w 0x1140cd808f011a 0x20403e814902d6 0x1df2022c7e300fe 0x36c42a807f88da) (w 0x11c4430409f81c2 0x228c3958835114e 0x31618b85fd122e 0x1cc08ec46b108d))))) (q (q (q (q (w 0x2154057846d0efa 0x1b4a0a4c4a10796 0x5b20a5c63b0cda 0x2154236877d0d1e) (w 0x21d40a486370bda 0x13443985b9018a 0xc0c1d583070912 0x27c0bc817b05d6)) (q (w 0x7243f1808f011a 0x18da062c147008a 0x2ac1e5814987ce 0x5e40bd83ab08f2) (w 0x3140d0809f0fc6 0x3160a380450392 0x61c08d81390ef9 0x21d2062c0c502d7))) (q (q (w 0x118c43084cb1096 0x128442a85b90956 0xbac24484790c6e 0xc0c026808f0346) (w 0x67c046830710e6 0x2363f181c9028e 0x5ac046809f02f5 0x3140a380450392)) (q (w 0x23404f8178811b 0x23602281c9028e 0x217204fc11900ad 0x22ba062c86908c6) (w 0xbc1a5414781e6 0x5ae1b2899f05ae 0x223a0b6c5610c15 0x164a0b9c1930c6a)))) (q (q (q (w 0x46408989e101a2 0x5d6260834881a3 0x1e620bbc2390a51 0x154a0bcc48d092a) (w 0x139c4ab84ff06d6 0x1ef42af419183fa 0x13cc1b287ef0582 0xf0c02b419389ce)) (q (w 0x1a5c4ae4197871a 0x8e428f419b8dce 0x8341a2419d8ade 0x7ce23a8014834b) (w 0x692105c4c30e0d 0x21ea106c405051a 0x139c4ce86ab06e2 0x8e62a9851e8447))) (q (q (w 0x1672122c46f109d 0x10940b5424d88de 0x98e1b7800a82d7 0x77a138c5db100d) (w 0xca213bc8310f66 0x1abc4538023063e 0x77a13ec6b10de6 0x46409983a306ce)) (w 0xa464ea838100e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,529876724378334593636402274328),(1,51509978373950099690519739928647213062),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1253428),(14,1253427),(15,8855468603954093998280),(17,67),(21,98967322140813),(26,257522057164172478927826354196),(29,69823015329823),(30,968354193227153521),(34,8412431456273702166628),(36,549711271242537766876087525511),(38,1474612),(42,1031441426616492230),(43,118211594076295),(44,419248647526212502388084480795719975976966),(45,118211594150023),(46,132506520559789),(56,118210990121107),(59,9224389968032534266011),(60,17047625854),(63,125354526933077),(65,1630375),(66,139100301754455),(67,4219246330294658315468693994274948),(68,62871706672328035255042184),(70,68914638489795267929342052),(72,8855193846989065691166),(73,131401304367238),(74,131402243891334),(76,13577880060688477847593),(79,118211594100871),(81,69826370732063),(83,5111761500558419935956785194926233),(89,1144046261915730118),(91,210015244755038),(93,113812943544456),(95,5903665252851260727429),(96,12081062043),(97,628946083955727234188233212050),(98,138552828133500),(104,72543482236206677406965872),(105,1010273924621928677555458154562),(106,138549069578393),(108,421967749281364232150968892771525921538069),(111,1080963426908545158),(113,120960574726291),(119,9371617095063800545304),(120,117657945415704),(127,210015244501051),(129,20771581045700020181500139301461262360),(130,1787976885251268612),(132,67405547475795967481102470),(134,8782545832198088770197314368553000),(142,125357748158549),(144,117658348617879),(146,15973785798),(148,1026920226614485017),(149,117111143178387),(150,17047617661),(154,124259243991208),(156,125358687682585),(159,1589840493758890006),(160,114362699792517),(161,13577312605488242303024),(162,125358553464919),(163,959382182841000069),(164,8412719720189254008932),(165,130870573927336649278529577),(166,66196437058138960729112723),(167,9224371956382870790301),(169,175926021529617),(170,549711270910478348705445650567),(171,118211258949768),(173,175926021685277),(174,572025877991596049),(175,708130115659372115451963482134),(176,14094330355657059778654),(179,19275672069133640936976286897315938316),(180,170432825565206),(181,69219342087664266842112168),(182,17114734821),(183,66196547783641049131622548),(184,4624934147631033090224635966980196),(185,4686035996356250951705),(186,140202431144086),(187,1135037413527748783),(188,116558702551133),(191,1031444175731146949),(195,8412431454075081490532),(196,1720444884026581054),(197,999920077985456290),(198,118211594543254),(199,999917325649174660),(200,623994323798576687746836136068),(201,9298190454575760580770),(203,1017931727379955847),(205,4612235516959716188208),(206,5152326322788406886840010811015336),(210,34156213174242234534854688),(214,139649050722388),(215,130857051734184),(216,76775202265239245437517956),(217,8080633278769633886343),(218,4353710857561055690774),(220,4279923881266418786329),(221,122060220833927),(222,1441220607818833937),(224,12079931417),(232,138554573168781),(233,210015244632095),(234,170430141186079),(235,4169419053361137000477),(236,1711437685778194461),(237,990909029768396933),(238,1335320),(239,80273342496881),(243,17614319690372888063741565640026431525),(246,963857187447447575),(249,8338856175002692501651),(253,594280438199043157025853948038),(254,810742502202318980),(255,1139528917520588948),(256,76473007717341681539252392),(257,69219083815232833781391492),(258,124259244064975),(261,67405547471320955692974104),(262,34156213174238386244100128),(263,981897982155915292),(267,11879637126),(269,66196547657539709675143308),(270,1144046262788169902),(271,112713431916677),(273,1135039062862372997),(274,4624934147631033090224635966972004),(280,1031437028100194473),(283,9335047910074916995096),(284,623994323798635247736668389544),(285,891805094995083396),(287,15839568035),(289,4612235486722340978717),(290,138551887888409),(291,102266259734690),(293,11806479219254102499369),(294,116561655562313),(297,9335083949869199949992),(300,8449626698792509481108),(301,5132043909859360581162755589120148),(305,1031444175261311109),(306,130857052070089),(307,11363649242107862130708),(308,126034796825896133218549828),(310,11363716822490753081364),(311,4219251281449836056367211893276805),(312,1031445825401086130),(313,594274089346039146732810502280),(315,8117526769664288407665),(316,10604445729),(318,53337849489078325451960259268172873759),(323,1441176622521909277),(328,968391031363149937),(329,72844643581776435227148424),(332,1387164214124494893),(333,4353940563682241404969),(337,140202431144134),(342,102266662445202),(344,76775645009629307261755590),(348,124259243991206),(354,170428463366166),(358,117112082432093),(363,1031448573777617060),(364,124826092160020613624643610),(371,7416307274094698725521),(372,1022421581635739802),(375,69824827228191),(376,563017031415742493),(380,990909029164490905),(381,1144046262788145343),(383,11363757328498919055401),(385,851279847053607069),(387,1139514621251829917),(388,8855441568611695722632),(392,138551150149788),(393,277332120402534598015944507438),(394,210015244755031),(401,1000371008844342418965220769836),(403,138546786926616),(405,11437553347727341248553),(407,1148522919883980959),(408,1148555357825917087),(410,17047216286),(411,138553297854620),(416,309519165702405850142901272593),(419,125908511432872),(420,122060489285782),(421,8449626707038980866180),(423,125907571646597),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,484615926582262697145456058895828160643076),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(447,1949922),(455,963883583378350214),(463,125907571646601),(468,1080989268317118505),(470,102266125492391),(472,923326993851793540),(474,8855365007418030424200),(475,77077839562030470518947975),(477,986377388634980484),(478,4612217477271835115542),(480,124259243729031),(481,124258102870167),(482,3969690555134157295794631275832246199942234148),(484,86871082541081),(487,1139535514053419196),(488,9335133490566223274141),(491,4612208498112744235040),(493,84121028558877),(494,4353701844862967717910),(495,8412670175095459225798),(497,1387155418031472669),(510,2056430),(511,990909029500002437),(524,1017935026518900883),(526,131955422724240),(527,139652943757470),(528,959377234837176453),(535,981902380739747986),(539,118211594215559),(547,1022438075987951764),(551,1026937826452086931),(552,31435797822528365793714184),(553,139652943683742),(554,116559507431464),(555,38388006981251042021621798),(574,132506520756420),(576,8338914727846705537171),(578,990909029970157716),(581,309513118379776874917964857348),(583,1441220604396478489),(584,15167725703),(585,1945623765749301301),(587,89464237222577361335427080),(595,76775645059170552631640265),(596,76775645009629307463172297),(599,14610393321811133169730),(603,1720444884227842110),(606,8412670171246765449352),(607,7785431311701242953865),(616,118210788761747),(618,981897982156251301),(619,1139534965237276850),(620,981901280825409620),(621,999917325649100932),(622,1085493419445756077),(624,9335079439123485098071),(629,15839568036),(633,125908377215140),(634,881451091183207300280309284900),(635,9408830389920711565469),(636,995412629462950021),(638,8707894651365021622478),(640,1031448572972007557),(641,8855419053362740609158),(654,2353026940507877404979661744947236),(656,122060220833990),(658,13134604256868827963428),(659,1085493418909008007),(661,95668787273879),(662,492749102924242514252317917318),(663,1144052860663316666),(667,279807395833728110513388732462),(669,4686035995257209094166),(671,14020088513050675290157),(672,13429734148748914294828),(673,8892362087703735025869),(674,1085493419445690537),(678,175930383663135),(679,1135039063399366860),(680,67103463518288104782012558),(681,1135039063399170220),(682,1144046262788087982),(686,30527664611779644701933609),(687,15839568068),(695,1144046262788145326),(702,968389382498754719),(704,37783101313557161385992224),(709,1085497815814668424),(711,262463237744544753136515039236),(713,131951194325124),(715,8707894651362471116941),(716,314471832295522556093642571796),(718,116561655562264),(720,1144046262788145329),(722,936859236700463249),(725,117112082899092),(736,212945635140021792123253735428),(741,13577312605486161723433),(744,117661972496408),(747,37783101313557160110825497),(750,9408771833228944466065),(752,567042432309113992829350510724),(755,62870046294220767264604295),(757,1711436585126035516),(758,1148538315798208669),(761,69827377405990),(763,71637304308265030409142420),(767,14093884498194169970782),(770,1720444884026638398),(771,4685968442362444513312),(773,1949925),(783,981902380739707084),(784,75566055071188231870718099),(785,140202900906191),(786,792726454156722215),(787,10604380193),(788,1000291218965245880774225657878),(789,1823994134176776196),(791,76170370375519958413639833),(792,95668787273862),(793,4612068853535994019869),(794,3137847),(795,1026940575633997924),(796,117661972627496),(797,3547445),(798,9371914347487110922366),(799,138554573185247),(800,311735206190136958869126669605837936541830),(806,3252503),(808,3514653),(809,114362699358343),(810,1085478024403796104),(811,140202431144137),(812,936859236700463239),(813,170435509993494),(814,7416320781044350500996),(816,3416349),(817,1139528917520195732),(818,262470492037476332793191841836),(819,986405430476644500),(820,210015244730478),(821,3547423),(823,564555066070058200467288162436),(825,64382974663362101793398836),(827,125908511170695),(828,14362935459),(829,19948973304261589440970756),(832,3449129),(834,3547433),(835,9298240002969432588484),(836,139102516387987),(837,1783483730447679532),(838,14942340130748496445506),(839,120410952949913),(840,1842030525603495980),(845,15790975927630359339028),(846,4132570614954423861292),(847,2924855),(850,15385147558008749203492),(851,8818561598410118725766),(852,3547447),(854,117661166649369),(860,3547457),(861,4624854909797813294788254985568404),(862,68916815457832183499653268),(863,3318085),(864,1720499313610580090),(865,8412697195593711812805),(866,76473265944715673285705885),(867,13577312604388730732585),(868,222108462866476),(869,1135026966690889852),(870,3318097),(871,170432154550294),(872,1017931176953036934),(873,1387172460931489828),(874,9298127371192272715900),(875,981897982156013608),(876,2576145827664243249198766473297964),(877,1711436585126035509),(878,756685010740740136),(879,4624934147632545862865663305187485),(881,118211460276420),(882,175925887311889),(883,1441220604396478512),(884,132506520756425),(885,3514721),(886,11806483728900909506592),(889,3416421),(890,1148549311787319474),(891,3481957),(892,116556554960980),(894,954843394345042004),(895,756690507694317608),(896,69822545387549),(898,1134987379439861884),(899,981897982155882520),(900,96725503361227535547858975),(901,1143994578694602878),(905,571984643688284192),(906,3481969),(911,9372026977613728260292),(912,963850593599782998),(913,684627416702812184),(914,14020088513050473963580),(916,132506520838351),(918,11363757328498918924313),(919,314470926191642825358326612016),(920,98966516506685),(921,137454323122354),(922,1819512527466668073),(924,571990141380640800),(925,69292256807204661012440982612533911588),(928,12483715221),(932,10470162465),(933,69827377405983),(934,1067465825119142024),(935,76774648804344395706376245),(938,1139527817807241369),(939,109961766567999),(940,8855432568010047725680),(949,42041906563379013144303608042341171345),(954,107601666485343975495213154),(960,8892407096758819389576),(965,130855373947015),(969,7932802595705986809884),(970,210015244689502),(975,8412679167448890130457),(976,1139536614974202029),(980,125908511432870),(981,120960574963845),(984,130857253396681),(985,120960574529683),(991,563012082606710825),(995,139103590260905),(996,309519165886913825475666452512),(997,132506319184038),(999,1622179),(1000,4611965270744698748960),(1001,140202162667727),(1002,63145550647122476797166260155119796292),(1006,4169459596753704919072),(1007,4686035962269914054678),(1008,9371914350785645805694),(1010,92368641335345),(1012,1720444884563484734),(1013,139651399532569),(1014,120410819035284),(1017,623994323798635252136325742724),(1020,130855172645001),(1031,77077101530108245583274134),(1032,8412670171246765342852),(1037,936859236700594343),(1039,125907235840133),(1041,116011966996615),(1042,1441214007192395808),(1043,118211795525765),(1044,8338892204900095426694),(1046,815249950523097250),(1047,17114734818),(1048,990909029500035205),(1050,7932901679850289528979),(1051,8892348559309915103394),(1052,968373436358566035),(1053,8449626694393858932872),(1054,9371662145907978174590),(1055,140201625698470),(1056,9298140914980463280276),(1068,4686036008453496561724),(1074,981902380337037398),(1084,170430141210655),(1092,175925887229981),(1094,14093884498194169839678),(1097,3383607),(1098,210015244754975),(1099,3416445),(1101,132506319446217),(1103,1148536116573946015),(1106,170432825540646),(1107,3383679),(1108,2213834489719316258838),(1109,689133764974657566),(1110,14020520860264573075516),(1112,959382182841196677),(1115,122060220833942),(1117,3121461),(1119,2548021),(1120,194067963445280),(1121,3726481021160592318493),(1122,118211594494102),(1125,7674552683927042113669),(1126,210015244730462),(1127,572008833749401632),(1129,1139536614974398665),(1130,1396180759832076326),(1131,57429843203460139597349006),(1132,85772174950428),(1134,959379434061930644),(1136,8117288054694178029629),(1137,170432825565222),(1138,120960709206164),(1139,227057674731542),(1140,1148536116573626521),(1142,131952670801969),(1143,981896879153995800),(1144,112713432350856),(1145,3416373),(1146,1076474121133744278),(1148,564563529583925776382690467982),(1149,139648245415976),(1150,139649251532840),(1151,9335052421375286984858),(1152,76774980683611986398986382),(1155,140202900840649),(1157,10920981453922841731110),(1158,14056941434712359321620),(1159,5132016674573996467982646822371460),(1163,14020097521899197399100),(1164,107598124629397786098835497),(1165,132505044328614),(1167,138552693817468),(1168,35061136435334504106983456),(1169,125356472606745),(1172,35061136435334504106950676),(1173,1148536116775297190),(1174,9408857393373782548642),(1176,8855464086055177527368),(1177,1017933926738911410),(1178,124258102870150),(1179,1144046261915467942),(1181,116011765661830),(1182,1085498916467212414),(1183,810742502202318983),(1185,125352782299236),(1186,1085478024403624071),(1187,8456732784),(1191,109960827379793),(1192,1139536614974136484),(1193,170430141087775),(1194,8707894651362471190696),(1195,15369535652),(1196,1139540462795194525),(1198,1711436586065690677),(1201,5132016674573996467982646822371475),(1203,1076480171736342663),(1206,279249567726436374),(1207,11275534389),(1208,125909249663140),(1209,1387164214594281513),(1210,936859236566245509),(1212,118211795779732),(1215,1148536116774953113),(1216,15369552038),(1217,10470228001),(1218,125907571695751),(1220,1080950779504418839),(1221,114362699284615),(1222,131951059410985),(1223,17114636495),(1224,6494006103054195196039),(1226,67405731997284298554245260),(1227,3969690555134157295794631275832247299990831150),(1228,124809201172684),(1229,122060489285767),(1230,1031448574247477381),(1233,1148536116574019785),(1234,1139527817807634633),(1235,990909030104211589),(1236,1144034165945630846),(1237,118210990473352),(1239,968383331761192988),(1241,122060220833993),(1245,1711506404651393084),(1246,9371927889075674161278),(1248,968389382095757447),(1249,968387732626989206),(1250,1711436585662906427),(1251,1067478468093321348),(1253,1139532216055480348),(1254,1441221708136013856),(1255,108312969494662),(1256,13577312605488242360361),(1258,118211795820694),(1259,125908376952965),(1260,14093884496544902275134),(1262,139102919499972),(1264,8855396506223854534768),(1271,65894242622850078675615876),(1273,544758000001782588701643317396),(1274,7859128210505706209304),(1277,8412674679794329354372),(1278,76472417308913291784069273),(1279,936859236566245521),(1280,4686036008453496340512),(1281,1144052854421422175),(1282,626470203286797579894965649436),(1284,4279923877417926819869),(1288,89767022219441209998868516),(1289,132505581248678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1557957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116422e81330611 0xa5e09a83810b5a 0x1e7216dc12905a9 0x118c3cd42dd8f7e) (w 0x23cc39d42df8f32 0x11a443442e183d6 0xb9638087ac85c7 0xa84176831b0ab9)) (q (w 0xc2624a85d68543 0x8ca186c5ad1189 0x84c32a406980d2 0x5dc2c6430f80ca) (w 0xc6e10b863102ef 0x1e1a192c4f90f55 0x161c10e432985a6 0x9ec0218333874a))) (q (q (w 0x9ee2738981126a 0xd2a19dc46310d5 0x11ac428434b86e6 0xd8e10887ca869b) (w 0xb6a194c46d0651 0x60a16dc80d024e 0x1e9c44282eb093a 0x28243e889211352)) (q (w 0xc7c0db83e7005a 0x5044d5829f03d6 0x4cc02687c508a6 0x45c31e812f0262) (w 0x116416d878705a2 0x203409a85ad118a 0x112c43a85bb0652 0x60e19d834d0702)))) (q (q (q (w 0x1ea41cf82110665 0xe040c1860b068e 0x16820c1c33b069a 0xba411985110526) (w 0x197417582130782 0x239406384d11252 0x9e423c8483063e 0x1f844d483350f8a)) (q (w 0x55c1d2836707ce 0xa7c16987f51356 0x21d4167804d0b7a 0x27544d981ad09e6) (w 0xa4e1c0818310be 0x110c2d584791351 0x1c2c28884d107e6 0xa4c032806f045e))) (q (q (w 0x217c4d984230702 0xf2c1ce42938306 0x11a43c342db86be 0xb4c149886b05d3) (w 0xb9c37287648527 0x1ac443c87c5107a 0x21ac34988f31126 0x1d3c03880dd0566)) (q (w 0xb5414f85bd03d6 0x109c003880d009a 0xca6234886a80e3 0x1c416889230f0d) (w 0x13cc43a8293101a 0x1c60c1885f035a 0x18603580610e15 0xcce14f81eb0069))))) (q (q (q (q (w 0xccc026892301dd 0x139424c8443018e 0x2cc212861d0a2e 0x10344de888306b2) (w 0xe1432989450746 0x217c0d684f310ea 0xcd6149880d0306 0x105c4de89dd0c39)) (q (w 0xcd432e8367074e 0x1c40c1885f0fea 0x112407b82d4866b 0x1e420d40f787fe) (w 0x197407b83cb0677 0xe9c1d1838506fa 0x102c19d434d8fea 0xa7c0eb433b8c3a))) (q (q (w 0x16bc161804d06db 0x251c4b387a706fe 0x177c24c84a30bf2 0x13cc43a843f0676) (w 0xe941af880d035a 0xd341b3865d070a 0x1fd40388293066a 0x3ba1b8c18310be)) (q (w 0x110c063833308d2 0xdfc43585ad09ca 0x145c1f383e91366 0x177c30d89470836) (w 0x20340d684f310ea 0xe141d2835f06b2 0xa4c1a683670cba 0x60c42f87f500e2)))) (q (q (q (w 0xd7c19d833506e2 0xd9c32e8385074a 0x1c41498335069a 0xcd60c1885f0fea) (w 0x3dc2d6849106a9 0x94385434d8882 0x16b428884450086 0x186c20d871f07d2)) (q (w 0xe6c1a683cb0676 0x60c42f87f50732 0xa4c038833500c2 0x1c2c03682e8804b) (w 0x1b8c1ce886b070a 0x960128071066a 0x1e1c02089d50651 0x941b3870b00c6))) (q (q (w 0xcd4038818310be 0x3ba030c7eb004b 0x21440c182af08de 0x90c3764063804a) (w 0xb8419986b10b36 0x60c42f851903d6 0x6fc14f802510a2 0x1614106888280db)) (q (w 0x182c27f85570a62 0x6fc036887509ce 0x1e1c3a780e90f4e 0x6b4031804d0382) (w 0x94428818310be 0x11bc3c34063818e 0x18c40682d300db 0x21440c1885f087a)))))) (q (q (q (q (q (w 0x21aa031c359004a 0x217c03188e508ce 0x18e01288510306 0x1f14271831f1181) (w 0x6fc29081170956 0x1af43d38387031a 0x101430e84990946 0x10e4244802510a2)) (q (w 0x60c42f8063087e 0x21440368883051a 0xb4c0844071804a 0xe1c0c6880d0a42) (w 0x187424c86bd00e2 0x10fc4fd8005000e 0x217c0318439004a 0x24342f540ef8306))) (q (q (w 0x16f444282f70a66 0xb3c0268085053e 0x426031848905a6 0x16d437988970fa9) (w 0x138430e41c18a66 0x21d4077886b0212 0x220c0c1885f004a 0x13fc2fa861c81df)) (q (w 0x6b4077810989ce 0x1e1a077c0630306 0x1efc02682d100c2 0x1e407740619106) (w 0x75c47d878681df 0x221425187a7019a 0x217c031829f025a 0x1e444180ef0306)))) (q (q (q (w 0x21ac2708884819b 0xb3c406807100c2 0x60c42f80cd009a 0x424012807910ea) (w 0x1e40318183035a 0x18e211844080c3 0x3b431e80570e15 0x25e4036842301ba)) (q (w 0x217c012885100c2 0x119c42840618306 0x96030886b004a 0x27ea036c3fd0c29) (w 0x13e40ed4071864a 0x133403640798016 0xb4c3c1406d8ace 0x43406c40cd8c32))) (q (q (w 0x8c1448339050a 0xc5c03640d98d52 0x17b446e86e70e0e 0x8640df898301b2) (w 0x1da415987790efe 0x1aa406686b90e12 0x18ec15a80c7055e 0x1ddc17b829f0b72)) (q (w 0x1894165406d88ce 0x1a2c3a3810500ea 0xc7418c8281051e 0xa64036833f068a) (w 0x119c3bb84f30efa 0x1dfc06685c50046 0x78c35486b90ef2 0x18ec15a82b30042))))) (q (q (q (q (w 0x9417b829f0b72 0x119c3bb406d88d2 0x1df42af836501b3 0x9406685310a66) (w 0x40a077c4690ef2 0x9e4167804d0b72 0xe92082c5c50ed2 0xe8c288810992ce)) (q (w 0x9dc1c280650426 0x1d9c2338777025b 0x3343bc8489092a 0x4120c1c469004a) (w 0x12540c1876709ee 0x1cdc07786db0912 0xb3c02682f700da 0x432036c7790bfa))) (q (q (w 0x245a077c33d04c2 0x1ae444b833f09be 0xc8418a87450e7a 0xbdc2dc80cd004a) (w 0x1c1a066c2cf009a 0x1c8c26187b30942 0x16c5098325031e 0xbc43b482070ece)) (q (w 0x1724190803b0be6 0x1dec211861900c2 0x1db42dc82f7019a 0x15c4167804d0ef2) (w 0x33430d8326819b 0x3cc0ef40cd8432 0x1702079c6630d12 0x282449480210192)))) (q (q (q (w 0x4142558794820b 0x3ec01f88a7116e 0x56c39c81b50d5e 0x16c07987671306) (w 0xa7c011803b0ed2 0xc842e1877b0846 0x155c31a81d2820b 0x3ec28887690592)) (q (w 0x15c21b838d00b6 0x41417a876701e6 0x185c03085c30642 0x1de4042877b0846) (w 0x2392030c04d053e 0x1ac40638897115a 0x40c19f89290b2a 0xbdc2dc829f036e))) (q (q (w 0x40e265818e810b 0x40c3b4831f0109 0x108c3e98767064a 0x3ec0ba40858ef2) (w 0x165406383dd1082 0xa7c18f82f11252 0x56421182f70b72 0xa040344105837e)) (q (w 0x1ae40de83450e8e 0x1df429986db0e6e 0x11644eb88270106 0x4143b484cb0206) (w 0x18740428495037e 0x1de40ee877b0846 0x1e0c030832705ee 0xb3c02682d3019a))))))) (q (q (q (q (q (q (w 0x1b430e40698432 0x1e0c030832700d2 0xb4c1678219019a 0x81c45386c080d3) (w 0x172448b84570e56 0x21603b81a880db 0xa066c48900d9 0x5a447182b7007e)) (q (w 0xc842e186a90c76 0x3c2001c5bf053e 0x5a2078c06905a6 0x12ac07d86050c6a) (w 0x416190845908ba 0x412001c0030e89 0xaac399410d8aae 0x43428841598baa))) (q (q (w 0x81c2d6810d8702 0x10c42f9837f0b3a 0x3c416982cf009a 0xb4c30d878500d2) (w 0xad4219891682eb 0x1d1439e863b112e 0x17240ba85570cd2 0xa7c30d878505ee)) (q (w 0xb4c167804d0b7e 0xd3c391417580d2 0x16b421588230952 0x10c42ce8381020a) (w 0x17f40ba82cf009a 0x5d603480f105a6 0x1c1f3820b023d 0x8bc4088157074a)))) (q (q (q (w 0x43446284590426 0x167430585ad0702 0xb3c026843106fe 0x155c03480f105a6) (w 0x1fe4478417582ea 0xa8c22c87070c1a 0x16b43e9859d0702 0x5d416980250862)) (q (w 0x23c20c1c0f100d2 0xae41518707045e 0xb4c218859d0702 0x940c1862300d2) (w 0x164a034c0f102ea 0x155413d40f18232 0x265a08cc4e7035e 0x166c2e7855b0ab2))) (q (q (w 0x8c466860501fe 0x1ac437986af114e 0x60e190802482eb 0x12602481551301) (w 0x69c00280bf0125 0x15020aac1170206 0x1c0c11a82830aba 0xf1c1f0868d0626)) (q (w 0x2de05b860108e6 0x6b642a83e30f39 0x245c4dd80b712b9 0x17240a587370e8a) (w 0xbdc14f80230b86 0x11dc16c40b78b72 0x52e1f0869d0626 0x163a078c0f109b5))))) (q (q (q (q (w 0x173446a82c90162 0x6be14f80230b2a 0x1eac06e809f06a1 0x6f621188e500c6) (w 0x166c27288a702c1 0x31c13380350d26 0x170c220844306b2 0x29a01ac1eb053e)) (q (w 0xd94053c4e705a2 0x76e11e82ac82c3 0x20a4168854b127d 0x263c2af89570d0e) (w 0x1cc4d541df89ce 0x136a105c069052e 0x1172078c0f10226 0xe040ab85ad0266))) (q (q (w 0xab43994113826a 0x246c32c831a841b 0x8662b1840b06fa 0x110a11ac1171385) (w 0x108c244849513ea 0x132429042438ef6 0x632142c38704c3 0x138c383813f01f6)) (q (w 0x108c2448499093e 0x62c3d581b08513 0x12ec196828900c6 0x1da4211876d0bfa) (w 0xa26005890e8363 0x8140bf848106a1 0x18c472899d032e 0xa4e27380690846)))) (q (q (q (w 0x1dea169c06912dd 0x118c3bc42d981b2 0x13416c819305c3 0x1dec2ef81dd05a6) (w 0xb0c0f1851c85a7 0x14442d784e5040e 0xb661be89070ace 0x9e2174c4250ccd)) (q (w 0xbac18187c90662 0x1c1c48382d90b4e 0x1de407a88dd05d2 0x145c146877f03ba) (w 0x1efc02685330b6a 0xc4e1be85dc85b3 0x1d9c4c182fd0f91 0xb6430e43198efe))) (q (q (w 0xc642b885df08c6 0x8c034876f0efa 0xb4e3bd82d301b2 0xdfc47c85ad0889) (w 0x1c1c2b1840f011e 0x3d436f816f0942 0x1d1c13c898300d2 0x1864012408f838a)) (q (w 0x1794244848485b3 0x1d9c20b889701ea 0xb5417887470e7a 0xc842e4815d062a) (w 0x18643bb8779004a 0x1a43b7846708c6 0x16d416987830ef6 0x81c48d87068637)))))) (q (q (q (q (q (w 0x1da44a988dd05d2 0x1aa43bb877901ea 0x118c02687670392 0xbc43a3874508ce) (w 0x17240ae8315016e 0x177c30c80250642 0x7263c180690ede 0xbac09e80f50d75)) (q (w 0xcfc3ef829d0ef2 0x9e408581d508c6 0x172417887670ed2 0x1d1435486b90642) (w 0x19cc47741d5862a 0x119c1fd84090eee 0x178c366816f09c6 0xcfc4e6873505d6))) (q (q (w 0x1d1c259877f0686 0x163214ec04d01ea 0x1c1c2b1891b042e 0x5bc20b88dd0ca6) (w 0x86a047c0f5011e 0x10541ba870700fa 0x1634223840f082e 0x159414a848906fe)) (q (w 0x23c175830310b2 0x1e0c0ee80f5053a 0xbc43b3815d0e8e 0x1bac3a286b90b92) (w 0x1340ea83150e86 0x177c3b78321016e 0xb8403485310392 0x16d418d853d05b2)))) (q (q (q (w 0xb4c3c1877b09d2 0x177c0c980d880fb 0x2dc02682e103ba 0x139c41780250642) (w 0xb4c3c1807d0efa 0x177c034876f0ef6 0x23e0e585e680fb 0x36603e85b90035)) (q (w 0x1a9c0398589015d 0x5be03484e70c16 0x1f404781cb028a 0x23604685928393) (w 0x9cc0eac25112a9 0x1a9c03982d1015e 0x2be03484e70c16 0x23c0e581c9028a))) (q (q (w 0x37409d41c980fa 0x1cc1b3818706a2 0x2da0c3c1cb13fe 0x119c42342518642) (w 0x61e0ee818704e7 0x7240c3816f015d 0x2be03e81cb011e 0xb442cb858503a1)) (q (w 0x1a4305816f89ce 0x198409e81648393 0xd1419786b1033e 0x17c0568281049e) (w 0x1ec0e581150116 0x17c0c3814480bf 0xbf424a8a01004a 0x724022879d037e))))) (q (q (q (q (w 0x1f42ef81dd015e 0x76c1db405f81b2 0x161430e8191015b 0x255c27f837305a2) (w 0x3430584e700d2 0x1a4c4538314815f 0xa7c17b82b3004a 0xab4026834b076e)) (q (w 0x139c034823d03f2 0x5960f1800d0c16 0x5940c3c2d103f9 0x5962ef8069015e) (w 0x67e2b4882d0de9 0x1220c3c069030d 0x1ccc29786130c22 0x7e415684fd085e))) (q (q (w 0x139c0c3823d0a96 0xecc1d7800d0c16 0x1a4353816512e2 0x182c273807d0bbe) (w 0x61e248898a8093 0x1dc1a881110351 0x187430686090c1e 0x255c27f84f30b0a)) (q (w 0xb4430584e703ba 0x131430781a88393 0xc5426a802502a2 0x1a4c2af88a706c2) (w 0x7f408882b304ae 0x7241be835303c6 0xbdc0c389350126 0x124168804d053e)))) (q (q (q (w 0x1f42ef81dd00d2 0x25d2024c60b09ce 0x12400286a706d2 0x1f403484e70c16) (w 0x546353837e8093 0x12b4226868d0c51 0x160427185390962 0xbdc14f85c50046)) (q (w 0x123424288548353 0xad406381a90912 0x1adc47986eb05fe 0xbdc20386e50d62) (w 0x18640268871053e 0x714145886d05a2 0x1a4401815d004a 0x17c024875f04e6))) (q (q (w 0xb62024c0d900fa 0x17e034880302ba 0x1e7442a81c713e5 0x31c2448495091a) (w 0x23cc17f82b50352 0x1b9435c86b10dde 0xb44026829f05ee 0x71402f8871083a)) (q (w 0xfec0ee80970516 0x17e034880310da 0x8940b880670119 0x18dc2068272811b) (w 0x3a410d808d0942 0x11602285710396 0xf6a046c79d028a 0xf5c35b86eb0352)))))))) (q (q (q (q (q (q (q (w 0x23417e8495068a 0x17c3af886d07f6 0x2360348803051a 0x2340df80450f39) (w 0x1240a2805f0ebe 0x6a022c07d01b2 0x18640128321016e 0x1a4401804510e2)) (q (w 0x182a022c07d0bbe 0x11c042405f8b0e 0xf0c30686090c1e 0xe5430e8981126a) (w 0x7c05382d106ca 0x139c30583e900be 0x177c0348049008a 0x7344c8404580fa))) (q (q (w 0x12441c28981076a 0x21e4048404789ce 0x12635c86a9068a 0x1ac43e088250f59) (w 0x78c49086a5063e 0x1cdc36d853109fe 0x2a424486270092 0x2541ca83970c42)) (q (w 0x75402389350b26 0x29c1b083690472 0x1834304829f05ee 0x187406a804d131e) (w 0x177c034816f05a2 0x11e30584e700fa 0x13fc47981e30da5 0x15fc1a285310d62)))) (q (q (q (w 0x210a024c7e5129e 0x216231805f88ce 0xebc1d980690bc2 0x1a9c002816505a2) (w 0x139c03e8069008e 0xb4403e40478c16 0x1d2c05b87ac811b 0x94190808d009a)) (q (w 0x139c0238571105e 0x6a023c5df00d2 0xc7c0db810b077a 0x36402280470f76) (w 0x222022c07d0b8a 0x22c4ab80af003e 0x6ac3ae81e311ea 0x18ec41286e50da6))) (q (q (w 0x124408a871b0d72 0x211435385cb000a 0x155c273807d0bbe 0x16e417b88610c16) (w 0x219c146808d009a 0x11e03480451002 0x68c3cd81ab0c65 0xda443288ab101e)) (q (w 0x1dc053885306c2 0x18244c781610c1e 0xa34023861d0c1a 0x200403e85df10ce) (w 0x218430584e700d2 0x1143dc808d009a 0x20bc1288024808f 0x66a044c5df0ae2))))) (q (q (q (q (w 0x224c27f81af0a62 0x1abc0f181e903ca 0x6dc12587d11252 0x219c023828d063e) (w 0xa7c17b85b90112 0x2184273808d009a 0x1a4022880110c6 0x11e3df801a808b)) (q (w 0x13414f81eb0fa1 0x2dc16c408985a2 0x15c403488010bbe 0x25e19082d88123) (w 0x1f404b80910035 0x24402388668123 0x11403e80691002 0x1b5a048c463008f))) (q (q (w 0x1d44250849b0626 0x6fc0e289f311b2 0x16b416640a78356 0x155c44b837f0db6) (w 0x101c1a281a50d62 0x2a057c2f7051e 0x1b7410f83670fda 0xc4c17381150222)) (q (w 0x1a405380af0ea2 0x29e168804d03ba 0x1e3c31d84950925 0xbdc06380e9056a) (w 0x177c053861c815f 0x29c23387fc814f 0x1efc04887ff015e 0x1142da80690a66)))) (q (q (q (w 0xb44026829f008e 0x119c426409180fa 0x88435f835c814f 0x1b2400c853d0b36) (w 0x17a40df88c3050e 0xb2416585930db6 0x45408884890f46 0xb9c4f9875901f6)) (q (w 0x16d405383910626 0x7ac43b829f0b8a 0x1a6437b86931126 0x1d840e5863b0e6e) (w 0x25cc47986b10dca 0x29200cc85b05ee 0x230c0b3828100f6 0x1e8c04581bf092a))) (q (q (w 0x31c09b80e913c2 0x16d40ee885b0032 0xc5401281eb053e 0x72c0238693114e) (w 0x23cc35886e50ec2 0x1a4404804512e6 0x244168804d05ee 0x66023846300fa)) (q (w 0x262418f81b70779 0x6d203dc5c50f82 0x1eb418f81b70216 0xa7c17b807b0f7e) (w 0x11c00c801b0b8a 0x1ee022807d00d2 0xc5416c408b8ae2 0xbdc19f86af114e)))))) (q (q (q (q (q (w 0x1ec04b808d009a 0x1ae4077407b808e 0x17cc05b8745100a 0xbdc2ef8023062a) (w 0x11c022806905b2 0x1f400d80970116 0x11400c87c0808b 0x66045807b036e)) (q (w 0x7c078800504dd 0x18744c785690c1a 0x1eec273860b068e 0x189c168804d0f7e) (w 0x1da43e087ad0f12 0x642ef81dd00d2 0x14cc4014045837e 0x1ee081861c808f))) (q (q (w 0x1f600c85df03ba 0xc4017895705b9 0x19c05f813b0f1e 0xc60df81ab00d2) (w 0x1d7c09d8029103d 0x1d443a487bf01ca 0x1a408b807d0062 0xb540e281ab0032)) (q (w 0x1672018c069009a 0x22e0348019068e 0x22c06182230205 0x642ef81dd00d2) (w 0x16b444f861c8117 0x177c03481350702 0xd640e0408d8032 0x3d421184450e22)))) (q (q (q (w 0x2463bc86c70486 0x145c3bb846b080a 0x20e4045877d0a66 0x112c034876f1306) (w 0xb44018808d0032 0x2fc03d40318062 0x1e0c3d18761022e 0x6fc0e280450062)) (q (w 0x642ef81dd0356 0x1162ef82508063 0x25fc03dc46b10b5 0x640268045004a) (w 0x23442680691012 0x14cc47981ac808b 0x253c1a281a50d62 0xbdc0e581c70fca))) (q (q (w 0x58c412878e814f 0x1a6c47986510d62 0x19c09d80c7056a 0x68c0498179027a) (w 0x183c05381a702aa 0x1a40ee837f0aae 0x16e417b829f022e 0x16b4265897f000a)) (q (w 0x19e026801911d2 0x1a640e587150091 0xbc01382b30276 0x98c2ab895703c6) (w 0x117c1c380670c16 0x1a447484cb0b5a 0xa7c00c81170d1e 0x187402685b905ee))))) (q (q (q (q (w 0x234168804500fa 0x172c3da40458bbe 0x182c1a387150aae 0x1efc41287bb0d6a) (w 0x1eb4146801905ee 0x1143e0801b00d2 0x24418c40458062 0x1014225853308d6)) (q (w 0x1ae441240678a36 0x27443b3871b05fa 0x182c04585571072 0x6401180670efa) (w 0x1ddc28d84050062 0x1dbc3c18769011a 0x26203ec069008a 0x1df435a860b0e2a))) (q (q (w 0x13417b87bf104a 0xa34046877700fa 0x1143b787830ed2 0xb52018c0690062) (w 0x1404a404580d2 0x7c02480f11196 0x263c2ab860d01aa 0x774273860b068e)) (q (w 0x942dc81850bbe 0xcfc35a87150e96 0x1a4026804505ee 0x64018831f036e) (w 0x144407d865a803f 0x6bc02c404988ba 0x8c1eb86db0bd2 0xa7c49487d10042)))) (q (q (q (w 0x26ec47986af1126 0xbdc19f86b1112e 0x122a02cc5df0b72 0x2c40838059092a) (w 0xc7c49487d10042 0x6dc2dc829f05ee 0x12340de88548043 0x16542f487250912)) (q (w 0x11400f8021077a 0x16e419f86b1112e 0x640ee804d05ee 0x7e01881b7063e) (w 0x8624682430ef1 0x11600c844b05a2 0x1b1a02cc2d1003d 0x1f6299851701a6))) (q (q (w 0x65c37a82a90079 0x1df4273860b0446 0xf5c012869100fa 0x1c543678895138a) (w 0x82444988a7112e 0x25b435786b10d6a 0x1de414684230686 0x8c02c877f0ede)) (q (w 0xc7c00c85df00d2 0xc400f8045036e 0x1163ee8776807b 0x1fc30583470aae) (w 0xc7c00c80690ede 0x144203ec2d1036e 0x81c2d684590c7e 0x1ddc4b681350702))))))) (q (q (q (q (q (q (w 0xb443b78067051a 0x1a4011803d00fa 0x6dc18f80190bbe 0x4d201ec01f0062) (w 0x19c3bb407d861a 0x7c01182d10ede 0x6401e80fb00fa 0x155c3ee401f80d2)) (q (w 0x1dbc3be87770c16 0x3ec03e801f00b2 0xc7c00c8069007a 0x17aa00fc031036e) (w 0x216c44b8531091a 0x78c11186b109fe 0xbdc3e880f1067e 0x1874026860d053e))) (q (q (w 0x774273860b05a2 0xc40db831f0bbe 0xf600c801f0f06 0x202401e808910e1) (w 0xc7c0db801f0f06 0x114a00fc0690062 0x16b439184590236 0x1864329814107be)) (q (w 0x105c09a838100fa 0x54c3a3846b0eee 0xb443b784e9012e 0x10c40348019003e) (w 0x1ddc28c82268063 0x3ec087807d0072 0xb1c162864d054a 0x14f41418209095e)))) (q (q (q (w 0x27642f2853f0d3a 0x172444a888d0c02 0x25c2b880230b86 0x224c034876f0efe) (w 0x1acc34086af114e 0x16d43588897138a 0x112c00f82d10042 0xc416c80218032)) (q (w 0x5dc2954031803e 0x103c0c68437042e 0xba438385631426 0x1d9c3a380f50b56) (w 0x172401082f102a6 0x1de430c8423004a 0x1a4168876f0062 0x7c04b80190bbe))) (q (q (w 0x332010c5b509d2 0x36c41a817b0b5e 0x23c05583b10332 0x2fc20a808109b6) (w 0x284c34781170dae 0x1dbc3d687510f1e 0x7742f980b7040e 0x16d42b880190bbe)) (q (w 0x6dc0d5815b053e 0xcf4140833f038a 0x25c010804d05ee 0x7a018c069003e) (w 0x9ac0a540398c32 0x22343008299077e 0x1a3c45388f30dae 0x1eb435786b11426))))) (q (q (q (q (w 0xc410388050ede 0x172401d85f3016e 0xbdc01c80250b86 0x8c010804d053e) (w 0x15c400c85df00d2 0x1ffa010c01f012e 0x1b42c2848d09fa 0x284c273860b0d1e)) (q (w 0x2dc10388030f5a 0xbdc2dc874b0be6 0x1a4168804d053e 0x25c2b880190bbe) (w 0x1672018c021003e 0xa9c49987070a86 0x13426e8565048e 0x139c3058729068e))) (q (q (w 0xc43b7877d016e 0x642ef806903ba 0x8400f80970ae2 0x21ca00cc01f05b2) (w 0x247a00fc0190c2e 0x185c30680f10446 0x186400f860b068e 0x7e00c81dd00d2)) (q (w 0x6441b5800d0159 0x58411181df02a2 0x1a41688617018a 0x5b430584e70032) (w 0xc627088548043 0x6400f80211285 0x185c3c2401f8bfa 0x167200fc019003e)))) (q (q (q (w 0xecc2a388d309fa 0x643c284e7075e 0x1ccc15f85fa8043 0xe62e98499084a) (w 0x1a42e8834706e5 0x15ac25186c4807b 0xe43ee87071306 0xd9403087770f42)) (q (w 0x13ec019803d0862 0x1a43b7832103ba 0x155c27380190f0a 0x13cc3bb40398c16) (w 0x140d5803d0fba 0xfbc1e1893511ea 0x155c27380690ede 0x12ac2a8403d8c16))) (q (q (w 0x1f7439781ab1306 0x16614684050a36 0x1ddc1a382d70ba1 0x15bc17d827f00b2) (w 0xc8401c803d0e0e 0xa34051876909ce 0x643c2861b0f06 0x155c03480250ede)) (q (w 0x190201cc0210c16 0xd1c4c285d1084a 0xbec13f80590eee 0x7741dc856f0166) (w 0x28c3b484e70642 0x1dbc30d8783051a 0x182c2ab8069004a 0x157c2a485f512ae)))))) (q (q (q (q (q (w 0xf600c87850072 0x23d41d081ab0089 0x24dc1e189350086 0x1c1c2b583ef07d2) (w 0x1da40108039007a 0x186c3c1828d0146 0x1e14273860b0aae 0x64034876f0efa)) (q (w 0x8600f80250642 0x3ec4c088f50f75 0x167c16382c9040e 0x6ac35488a70c02) (w 0x50c3ee871b0e1e 0xfbc19085c30a36 0x7c012828d0146 0x63c42240398aae))) (q (q (w 0x140d586070966 0x139c1e1893511ea 0x28c01c88470f6a 0xc8403481dd051a) (w 0xfcc2ab801f004a 0x117c400403987de 0x1ff427383c308ce 0xfcc03480391006)) (q (w 0x9544a8403987de 0xa044c680a9010e 0x12cc11a8866807b 0x1f0447a81ab0c0e) (w 0x10c002803d0146 0x139c4c083c3126a 0xe4440880910e2 0x158c1fb83ef07d2)))) (q (q (q (w 0xc8400c80690aae 0xebc010801f004a 0xc623180308073 0x634235842310a9) (w 0x153435788e701f6 0xe1c11a87bb0976 0x21c4146803110c2 0x21cc40188470c36)) (q (w 0x6403480390c16 0xe6010801f004a 0x47442a849f0379 0x21cc31b803110c2) (w 0x8400c81dd00d2 0xf54317403d8072 0x5fc27e84230bea 0x10e27381dd0526))) (q (q (w 0x151c022c61b0339 0xb4402184d910ba 0x8400f801900d2 0xf430584e70072) (w 0x16602f88528087 0x4402c82d10bc1 0x1a40218829000a 0xf427380390042)) (q (w 0x11616880448087 0x151c022405989ce 0x6403480c50c3e 0x139c01c8021003e) (w 0x10c218803d0c16 0x17e2a38058808b 0x114c30281850005 0x1b540f184db0956))))) (q (q (q (q (w 0x11f42c2836f09fe 0x774034805f0c3a 0x7c01283210032 0x112c305855709ce) (w 0xe01082d1009a 0xb4400182890d95 0x139c0218431008a 0x640348039007a)) (q (w 0x80430f40038042 0x1ba430e40398d96 0x9ec1f7803911a6 0x1a4273860b068e) (w 0x269431b40398032 0xdfc28885ad06fa 0x181c4678557040e 0x27f43ce81bf05ea))) (q (q (w 0x12cc17788550f76 0x9419081dd08c6 0x186c438828d009a 0xe4401801910e6) (w 0x7c001802105a2 0x52422c403d80d2 0x44c14b85ad0b4a 0xf443081350702)) (q (w 0xb4401c88730c36 0x7c00c80690006 0x11ac42a40038042 0x1f423c8847037a) (w 0x1abc47380fb0692 0x1a3c3dd84bb0a9a 0xc00f802503ba 0x21cc30d8871051a)))) (q (q (q (w 0x1a440180210032 0x155c103878a8073 0x37430388cf0776 0x1e7422181bf05ea) (w 0x27f424c804d06ce 0xb443dd842513ba 0x12cc01882ef10aa 0xa3401c886108c6)) (q (w 0x21cc401861b10e2 0xc8400c806903ba 0xc010801f004a 0x26343a486068063) (w 0x12ac20f88d705ce 0x23fc15680bd0e82 0x155c01283210e66 0x174c03b82fb0c72))) (q (q (w 0x9041dc80590bea 0x31430d811904fe 0xc27382d102d6 0x1a4010801f0032) (w 0x1eda01cc0310c16 0x1c0450481cb0b7e 0x60420d82df014a 0xbc4ba81e30056)) (q (w 0x12fc1aa850106d2 0x17d413f8039085a 0x94c08c85a100ee 0x31430d85d300b2) (w 0xe14026829f02d6 0x1a40ee827b05a2 0x7c01283210032 0xc1d983b90042))))))))) (q (q (q (q (q (q (q (w 0xae018860b09ce 0x15bc21282410419 0xee430d85d3121e 0x213a017c4e70766) (w 0xbc01cc86908ce 0x8400f801905a2 0x20a4002800d0c16 0xee401884e70056)) (q (w 0xab2015c0690006 0x17d412081bd12c6 0x186c02c84d70ade 0xecc1dc801f03ba) (w 0xd1c30584e70006 0x8401582d100d2 0x80c1b940218062 0x13fc2af8033139e))) (q (q (w 0x65c010861d0b0a 0x182c01583470852 0xc1d9803109ce 0xe0ee8069003e) (w 0x31c48f80bf13f5 0x7340b4826701f6 0x1d143b186a90c76 0x1f0c05181d30516)) (q (w 0x158c36584290d1e 0x28243d284e90aae 0x25c2de8619004a 0xb4402681eb053e) (w 0x64034880b0006 0x1b2c06d814c803f 0x1b5402b818d0e0a 0x246434f80488043)))) (q (q (q (w 0x25e40388359070e 0x139401080e5123e 0x7c1bf85af0b5a 0x28243d2884f09d2) (w 0x7ac14f80970b7a 0x202c00182d1009a 0x1c200fc01900d2 0x1e94274891f0846)) (q (w 0xa7c04b85bd1412 0x1a4405800303d6 0x3a448f40218032 0x7c1d780208057) (w 0x16f450487a50056 0x1340f5829f012e 0x64001880b05a2 0x119c434401f80d2))) (q (q (w 0x7e00c884f003e 0x1532010c0190071 0xc843e18a0302ea 0x1f4c0c68025022e) (w 0x108c4bc807106b2 0x16f4427851909d2 0x75c3d2802b051a 0x13414f801f1102)) (q (w 0x64001880b05a2 0x6448f802100d2 0x8630b8024803f 0x185c01284bb02e9) (w 0xbe22a87fc8057 0xb4402685bd0055 0xc18f81b70686 0x11ac3da402b803e))))) (q (q (q (q (w 0xba015c02b0f6e 0xae034802b051a 0xc63fe835b0ffd 0x1b1c27683930451) (w 0x82019c28d080a 0x9b402640398976 0x210c2dd843505a2 0x23cc34087150066)) (q (w 0xd0c35886b30d6a 0xc4146831f036e 0x1ed2018c0690006 0xac01887b706b6) (w 0x14543fe402b8006 0x13a4034802b0752 0xae00f861b0006 0xac018c07b1099))) (q (q (w 0xc2015c01f0c36 0x1992018c01f0c36 0xc8425b832b0fd2 0x14d430b80250b86) (w 0x229c38d85250d8e 0xbcc17686f31126 0x114433f867d0d0a 0x8c14681eb092e)) (q (w 0xc28a84050b7a 0x82019c06908aa 0x32c06b858f114a 0x19f4479889304ce) (w 0x8a417982ed0cfe 0xea414681eb08a2 0xcc42487fd1086 0x134029829f0062)))) (q (q (q (w 0x45c0e382d10276 0x13a403480230056 0xae00f861b0006 0x75c019c46b0f31) (w 0xac018801b053e 0xf603484550006 0xa3400188c30035 0x1e5c01880690ffa)) (q (w 0x7600e803d0056 0xd0c2a681bf0f11 0xa0405488ec8057 0xc8447386af0056) (w 0x3ec25583e707ea 0x8d40c68521004a 0x1b0c01483870fa6 0x1d544fd802d0932))) (q (q (w 0x108c4bc81bd03fe 0x13a403481dd003a 0x7600f861b0006 0x1ec211809f13c1) (w 0x7400f861b109a 0x13c420081e68063 0x14dc2c8859b0b06 0x1c543f488cd01fe)) (q (w 0x156c2ac88a70de6 0x1abc35886b50a46 0xa3401183430c0e 0x1e5a01ec3210b86) (w 0xf40df80338066 0x186c00184e90752 0xca021c031003e 0x3ac026829f1186)))))) (q (q (q (q (q (w 0x77402184ab01e2 0x7c30d8003003a 0xf12019c031051a 0x1fa425b88cd0b36) (w 0x1a4c34c88a70dee 0xa8414d82670956 0x3c414f85bd03d6 0xcc07380e5009a)) (q (w 0x77401185c30642 0x13a41d4801d018e 0xa3400f861b0006 0xbc00f80210062) (w 0x27c2c9402180d2 0x8421180ed01ba 0x7600f861b003a 0x214422846b10a5))) (q (q (w 0x400d4021803a 0x20044338617004a 0x186c00e802109c2 0xc2748069003e) (w 0x3ca00ec59d0037 0xf4229898300b6 0x18c3d584ab06ea 0x1ddc28c81dd0316)) (q (w 0x1e0c3bd84230ede 0x13a400e84e10c36 0x643c280690006 0x6c200fc0250036) (w 0x1c1c4c1838704c2 0x7c24c849f0946 0x1e0c202877b004a 0x13a400e84e10c36)))) (q (q (q (w 0x643c280690006 0x1e1430b801b0eee 0x1dea00dc0190036 0xf425584b31366) (w 0x1e0c1e885171306 0x13a4034876f05aa 0x185c012861b0006 0x4433401d8036)) (q (w 0x109401a40019002 0x9400189cb041e 0x74168804d0c2e 0xd7c20983a6803f) (w 0x1d2403980bb003e 0x96a00fc01d0036 0x6ac00f875501d2 0xdb42ae803d05d6))) (q (q (w 0xc274828d0a2e 0x185c01283210c36 0x74168804d053e 0x441f4837e803f) (w 0x9dc2d6835f090a 0x1d5417c80e905d2 0x8600e801b0946 0x229c31580ff0645)) (q (w 0x7bc06486af007e 0xcfc39c81b503e2 0x6fc17a8a090b32 0x7c40280210f1e) (w 0xc842e180690046 0x16f414f8617004a 0xc00e82d1009a 0x16a40e6876a803f))))) (q (q (q (q (w 0x1d54074898d05d6 0x1e8c177803b0946 0x20240f58a09140a 0x13a403484b3003e) (w 0x185c01283210c36 0xb4402685bd053e 0x7e001801b003a 0x403e829101a1)) (q (w 0x74168804d003e 0x1a430d8617004a 0x1b2a00ec01b0006 0x3a417488dd0432) (w 0x13a404b8a090f4a 0x7ac2de829f0036 0xc3c282d1009a 0x64034801d1016))) (q (q (w 0xd64508890a803f 0x13942888445040e 0x241c1be85670b5a 0x3a417488dd0d96) (w 0x187428b836d0f4a 0x16f40f5801f1102 0x1e1440582d1009a 0xc00c8069003a)) (q (w 0x11e4470401d8036 0x6dc01686cb1242 0x3544d583e7063e 0x44c22c81410f86) (w 0x45c098812f0266 0xa7c0f585ad0daa 0x4d41c0807d0b76 0xb44062885d009a)))) (q (q (q (w 0x6403487851016 0x7e00e801b0006 0x3ec15988bf02d1 0x1cc3b5813b05d6) (w 0x12742e9829f039a 0x145c0e2803c8043 0x118c25986f90eb6 0x6414b80010c72)) (q (w 0xb5430d801d0006 0x185c01282af00d2 0x1be2017c01f0036 0x6241df88570db2) (w 0x8c000861f08c6 0x619085c30fd2 0xe04089800b1021 0xa6436982ed0002))) (q (q (w 0x1a8435488f30e8a 0x8409d80fb02d2 0xa7c00e84e90032 0x9430d80030b7a) (w 0x73403980bb0c2e 0x6c00f82d5005e 0x14b2000c2af00d2 0x1cc09784bd070a)) (q (w 0x116424e89948033 0x16b440886d7005a 0x4d41c081130416 0x6400081eb0c72) (w 0xc27481dd039a 0x1cc05d861b003a 0x1a400f82d5005e 0xb92000c01b055e))))))) (q (q (q (q (q (q (w 0x18e43c7807d022e 0xabc03482d5003a 0x7c00d8617004a 0xe413e40198002) (w 0xa3428b87890056 0xb7c3d1807d022e 0x400c81eb1412 0xb5401285c30642)) (q (w 0x6c034861b0c2e 0xa7c157801f003a 0x5f2000c0030b7a 0x27040ca823701be) (w 0x260c13c830b0afa 0x1164255803d0356 0xe0403e85170b5a 0x1dbc2e88783026a))) (q (q (w 0x4012804d05a2 0x7400f861b0c2e 0x603480030036 0xb3c1a3844b0252) (w 0xc23687fe8007 0x2001c2cf0002 0x11b4429401988d2 0x76000801b8032)) (q (w 0x7200fc27b0249 0x7b2001c04d0006 0x248c02340218202 0xd1435888970bd6) (w 0x11a4433402b8fca 0xf24171802b005b 0x24c16181a705d6 0xdfc013860f0c1a)))) (q (q (q (w 0xf2c30e81cf074e 0x1e4005849f043e 0x24d409181fb06fa 0xb3c000812706aa) (w 0x10942d685b10912 0x10e421d84270846 0x12441d1402b8012 0x161c1bf402f870a)) (q (w 0xce00589ee8063 0xbac010853b05c5 0x73c04982c31202 0x94093806b004e) (w 0x1c82013c0010386 0x1594013803588d2 0x4093812306fe 0xc41d380330942))) (q (q (w 0xdf430d8619099e 0x10e401789350056 0x109421184270876 0x122416785b10b5a) (w 0xae0958034804f 0xb3c018c0190f3d 0xac1b280338002 0x22c40008381070a)) (q (w 0x15dc34e402b804e 0x97c0e980ff0492 0x1d14271896d119e 0x1aa409f82070c62) (w 0xfcc02480250a22 0x5418f83d91346 0x46c25584790f5a 0x70c03e89b301f6))))) (q (q (q (q (w 0xb3c00081291002 0xd941af800d0912 0x1bfc40540398256 0x423480388077) (w 0x24aa01cc02b004e 0x64c0948801086e 0x430c86170b26 0x26aa01ec8b1059e)) (q (w 0x10423c85110212 0x1b7403e89b3086e 0xf400f81291002 0x1f3c45882cf0002) (w 0xe401580270032 0x3da00fc04d0006 0x70c000402786ce 0x10944b3850a8057))) (q (q (w 0xe622184490b5a 0x57a01fc9230001 0x138c44487450cd6 0x155c09f86af0c0a) (w 0x144401288fd11ce 0xf407d84ab0f5a 0x1f44d989c1086e 0x1e3c00c88010846)) (q (w 0xb0407a84f3007e 0x38c16783fb0072 0xca00cc7cf0056 0x1541d2804100fa) (w 0x38c11d82cf0032 0xd200cc2cf004e 0x9c00c8381070a 0x4001801f01c6)))) (q (q (q (w 0x4a2001c04d059e 0x14342258585047e 0x164c1a980830cf2 0xb3c00086dd06ae) (w 0xe3c1f7837e8033 0x644d385ad0846 0x24ec4d3401981c6 0x6411d8019059e)) (q (w 0x1ff200cc0e3059e 0x9e491801f88de 0xdd401cc60d08a5 0x16c0318513007b) (w 0x142118521086e 0x41678026807f 0x18c01e8510804f 0x108c290843700b6))) (q (q (w 0xf600c80050066 0x13fc2f785850c39 0xaf416086f50e66 0x149a021c4e70886) (w 0x17da022c56302fe 0x255a023c5b1087a 0x17ea024c4490582 0x91c30e8305008e)) (q (w 0x10f41b58259076e 0x16c421280450092 0x260410a80430b52 0x3c01e84e7024a) (w 0x5fc024400f8032 0xe341c584250062 0x4167800f0032 0x3c1c68032807b)))))) (q (q (q (q (q (w 0x10c28640338032 0x13c01e803309ce 0x1442007c019001e 0x3a00cc557071a) (w 0x140a007c04d0006 0xaec39940118022 0x17d42af84ff0872 0x13f2019c4e70be2)) (q (w 0x67c1db842507aa 0xf627381f90576 0x11bc12283090f2d 0x11bc42640438002) (w 0x13fc29880010086 0x139c00486a7007a 0x1cca01ec60b0066 0x6ec21185930552))) (q (q (w 0x182c3068609007a 0x88c30e8337059e 0x400f80270066 0xaec138401f859e) (w 0x8fc27584fd048e 0x17427385650b0a 0xf619b860b0067 0x202c01d85b51401)) (q (w 0x70c23481291006 0x186c30c8025007a 0xc0078489003e 0x7e02682cf0002) (w 0x9c30585630065 0x18744c7817e804f 0xc2019c4e70d0e 0x159c1bf85ad0fa6)))) (q (q (q (w 0x4416780010c3a 0x12840138033089e 0x3c00f84a30936 0x42007c003009a) (w 0x11b40004011802a 0x932013c843003f 0xc0138001024e 0x11bc4214003801e)) (q (w 0x139c4b8400f88da 0x16d419082f0804f 0x2184434879b0b92 0xce17a81b88063) (w 0x2604115893f0c61 0xc15783ef0ad6 0x10942e987328077 0x13f42a38864807b))) (q (q (w 0x56201ec2ad007a 0xd641344043884e 0xe8c35085750ae6 0x81c11788d50e26) (w 0x70c0868321020a 0xb542d684e50b86 0xe0430b82b1004a 0xa7c429885b001e)) (q (w 0x409382af08d2 0xc2de84e90c36 0x181421b8018808b 0x18c3d584ab06a2) (w 0x9400484230316 0x8cc4e389588033 0x9dc03a812d0426 0x1d7435684a31062))))) (q (q (q (q (w 0x219c146828f1002 0x1aa414087450032 0xc84452871305d6 0xa7c30b80250e72) (w 0x400182af08d2 0x128c34484e90c36 0x11a403186ac8033 0xe3401f40478002)) (q (w 0x11c1ba83cf0d5a 0x186c00084690b26 0xfe27484a30d12 0x1eac2d684230da1) (w 0x7ac33d4047800a 0x24a449080fd019e 0xa7c0118321036a 0xc1c12f85c30b7a))) (q (q (w 0x164c01f803705d6 0x240008003008e 0x9425186890c36 0x8e00c82070c2e) (w 0x144410e82750cdd 0x164c0328385074a 0x81c011883105aa 0xabc00081270032)) (q (w 0x128c344861b0006 0x1140e184e90c2e 0x127c00840198002 0xc8401940238932) (w 0x15d43ba40378f36 0x1c4c1d184e50ae6 0x81c11782650de2 0xb54255855711ce)))) (q (w 0x26cc08280fb021a 0x11bc3cb89af0f26 0xa7c19080330f46 0x9401b84230056) (w 0x186c2de80190c2e 0xc09382af08d2 0x2b8002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,24),(1,52),(4,163),(5,119860593524869),(7,14228717593),(8,131956026753228),(10,119860593524883),(11,702641815212294172),(12,139098757832788),(13,14363033625),(14,1753300),(15,85),(16,117658347577367),(17,1139542661952872654),(18,2080894),(19,15369609380),(21,139102515929172),(22,131955757547545),(23,124258304426119),(24,9298185951522868682838),(25,522451645192445977),(26,963850593599782937),(28,131406606475422),(29,1076486218915872933),(30,42041480598110783860692068307330809942),(33,1139536614101835923),(49,120960709206212),(89,1144046261915730118),(93,113812943544456),(96,12081062043),(98,138552828133500),(121,9335020892325443321969),(129,1148536113352401028),(130,7933045816477029875765),(134,7933045818128914702389),(144,117658348617879),(146,15973785798),(156,125358687682585),(163,959382182841000069),(167,9224371956382870790301),(171,118211258949768),(185,4686035996356250951705),(191,1031444175731146949),(193,2080831),(195,124258774229127),(198,118211594543254),(210,34156213174242234534854688),(217,8080633278769633886343),(218,4353710857561055690774),(236,1711437685778194461),(249,8338856175002692501651),(257,69219083815232833781391492),(258,124259244064975),(263,981897982155915292),(270,1144046262788169902),(273,1135039062862372997),(280,1031437028100194473),(290,138551887888409),(291,102266259734690),(305,1031444175261311109),(315,8117526769664288407665),(322,118211795869855),(337,140202431144134),(348,124259243991206),(365,995412629396201670),(369,138552827412505),(372,120410818715796),(391,1085478024403820679),(392,138551150149788),(402,959382183176544389),(416,309519165702405850142901272593),(419,125908511432872),(423,125907571646597),(424,887298196832829572),(425,896305396087570564),(427,124804368744580),(433,132506319184041),(443,1026937276964839556),(447,1949922),(455,963883583378350214),(463,125907571646601),(470,102266125492391),(472,923326993851793540),(474,8855365007418030424200),(477,986377388634980484),(495,8412670175095459225798),(524,1017935026518900883),(528,959377234837176453),(539,118211594215559),(583,1441220604396478489),(595,76775645059170552631640265),(620,981901280825409620),(633,125908377215140),(634,881451091183207300280309284900),(638,8707894651365021622478),(674,1085493419445690537),(679,1135039063399366860),(681,1135039063399170220),(687,15839568068),(695,1144046262788145326),(709,1085497815814668424),(713,131951194325124),(725,117112082899092),(757,1711436585126035516),(767,14093884498194169970782),(773,1949925),(797,3547445),(811,140202431144137),(814,7416320781044350500996),(827,125908511170695),(835,9298240002969432588484),(854,117661166649369),(881,118211460276420),(884,132506520756425),(890,1148549311787319474),(891,3481957),(894,954843394345042004),(912,963850593599782998),(918,11363757328498918924313),(920,98966516506685),(928,12483715221),(934,1067465825119142024),(939,109961766567999),(960,8892407096758819389576),(980,125908511432870),(981,120960574963845),(984,130857253396681),(985,120960574529683),(995,139103590260905),(999,1622179),(1001,140202162667727),(1017,623994323798635252136325742724),(1037,936859236700594343),(1051,8892348559309915103394),(1053,8449626694393858932872),(1055,140201625698470),(1074,981902380337037398),(1099,3416445),(1101,132506319446217),(1108,2213834489719316258838),(1117,3121461),(1122,118211594494102),(1129,1139536614974398665),(1138,120960709206164),(1155,140202900840649),(1165,132505044328614),(1168,35061136435334504106983456),(1172,35061136435334504106950676),(1174,9408857393373782548642),(1176,8855464086055177527368),(1178,124258102870150),(1179,1144046261915467942),(1182,1085498916467212414),(1195,15369535652),(1207,11275534389),(1216,15369552038),(1228,124809201172684),(1229,122060489285767),(1237,118210990473352),(1255,108312969494662),(1258,118211795820694),(1259,125908376952965),(1262,139102919499972),(1277,8412674679794329354372),(1280,4686036008453496340512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1557957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e6401986170305 0x16f400080190056 0x80c0bf40198006 0xce23780008057) (w 0x6d407982f50f39 0x43416a80fb0426 0xc84019884713aa 0x218443884230386)) (q (w 0xc1578469053e 0x170c30d8001024e 0x219201bc617004a 0xe7c01d89dd1356) (w 0x11a4279836511a6 0xee3e384e70002 0xe3c120800d0079 0xf627380b30ade))) (q (q (w 0x91c10980430e41 0x11a401e856b126e 0x240008003055e 0x275c3e384e70c36) (w 0xac031403b8076 0x81433b80230b26 0xb544eb803b0846 0x185c01b84e70c16)) (q (w 0xc1578001024e 0x3a011c61b0012 0x186c2348853094e 0x215430586170002) (w 0x3a015c0190046 0xfa44c0822f074a 0xb54305802b070e 0x64011885310aa)))) (q (q (q (w 0x49c00182af08d2 0x66000846d0002 0xfa410e82a30021 0xe7c10883a50b0e) (w 0xd1c3d887a90462 0xd9400d40118702 0x139c00880190d0e 0x1d342af40238002)) (q (w 0xb541cf802306c2 0xc1578001024e 0xe7c2c5855e8047 0x49c00182af05aa) (w 0x161c092402b8002 0xaac0f94037872a 0xd400988370077 0x15140158037030e))) (q (q (w 0x1ba444d82d5069e 0x49c27380110046 0x460008003055e 0xba4009c4690061) (w 0x186401280190002 0x8c07080128047 0x4400c80010702 0xe92011c619004a)) (q (w 0x142c287822f0b0e 0x409382d50046 0x22a2011c003055e 0x21a43dc879b0e62) (w 0x26c0d0802108d2 0xba4188825d0142 0xed406080b9017a 0xeb437a82a3074a))))) (q (q (q (q (w 0x81c115822f045a 0x143c05989350c1a 0xc14f82af0a16 0x10b400680190002) (w 0x22ec2f540218046 0x1e6c39885330e5a 0xabc434886710c2 0xc6244802b88d2)) (q (w 0x30405c848705d2 0xdfc30486f50c1a 0xc14f82af0c3a 0xde21680190002) (w 0xda01ec0e105d1 0x8c2a780210702 0x1c008801906ee 0x1062010c0150076))) (q (q (w 0x10b422084450e82 0xae411789aa8047 0x409382d50036 0x8c01bc003055e) (w 0x8600a803b0042 0xf7a011c6570039 0x6a01dc50b0b0e 0x8c30e803b0702)) (q (w 0x6401b83770016 0xaa00dc0010022 0x4001829f0b0e 0x51c244837f0032) (w 0xd9c1d384250882 0xe1401a806f0016 0xb5401080110702 0x40938003055e)))) (q (q (q (w 0x108432e400b8036 0x1f3c2878213045e 0x8416a801b0016 0xc1578001024e) (w 0x226c483861c8017 0x1eda005c0190016 0xa8c261802502e6 0xc000885d09b2)) (q (w 0xf9c23684ab0032 0x741c0845907be 0x2c2d680110002 0xe9411782d48037) (w 0x49c1f983e70a22 0x11640008003055e 0x10dc08640218702 0x18c3d580b506a2))) (q (q (w 0xa8c23c802511ca 0x231422c80211332 0x16b40f080030702 0x187403287808043) (w 0x18ec15b81e305aa 0x14442ab85ff0e8a 0x414f82af024e 0xe1400185b90032)) (q (w 0xb52011c5c30bfa 0xabc09380230426 0x8e25580010006 0x183416a82130a21) (w 0x110c0638023004a 0xabc000812708f2 0x266400d85ad0006 0xaa011c3850016)))))) (q (q (q (q (q (w 0xc14f84890936 0x219a01bc0190002 0x1bdc234886109ea 0x110c06382b70d32) (w 0x27411981e3006e 0x1941d28051076a 0xa7c30c82d50426 0x4401084e50b5a)) (q (w 0x6cc1ac83850b72 0x266400d8001024e 0xee0058003055e 0xe1416a830f0c39) (w 0x409380190076 0x110a01dc003055e 0x144407c85870062 0x104025814f074a))) (q (q (w 0xe14011803b0242 0xabc093800d000a 0x640008003053e 0x6c01085ad0b4e) (w 0x3600589990022 0x4001829f0055 0x12543cd40238032 0xf4015c02308d2)) (q (w 0xdc22087ab06a2 0xc600080250c32 0x64000849b0025 0xd4401e8012806f) (w 0x401b84410f56 0x266400680310032 0x6c01085ad03c2 0xd02006c0110016)))) (q (q (q (w 0x21843ae81c305ee 0xc5c001800108d2 0xe9405d83e70c2a 0x18742b38511045e) (w 0x49c13b848905aa 0x640008003055e 0xdf400880210b4e 0x15c4005801b001a)) (q (w 0x1874109883e8063 0x49c2b8803105aa 0x6400182af0002 0x206a018c00d06fa) (w 0xb41be891b0816 0xabc000812705aa 0x2c00d80210006 0x84015400d801a))) (q (q (w 0xc400085710022 0xb8c00d800b001a 0x4005801b0042 0xe04171400b8032) (w 0x64000844105b6 0xb8a006c00b06be 0x64000800d0846 0x116408d8038801b)) (q (w 0x14441d885ad118a 0x8bc03780650572 0x34062838102ae 0xb5400c87f10016) (w 0xc1578001024e 0x18c1e586e2801b 0x8bc0ab401b86be 0x1bd401240218572))))) (q (q (q (q (w 0x38405c80130057 0x1bc01a84270b56 0xdfc00880190002 0x8400e835f005e) (w 0x14cc0d2402d8016 0x219c0e182f7051e 0x104420984690eba 0xd7c01683a707f6)) (q (w 0xdfc2ab8021003a 0x3400580010006 0x9430c8022801b 0x110424484a10026) (w 0x64000835f0036 0x134a009c00b0022 0x14441ab860d0236 0x1164117806f00ca))) (q (q (w 0x741c08157118a 0xecc1d785ad0026 0x3409c40138016 0x4400080130042) (w 0x25bc001400b8016 0x2e00081270016 0x2006c001001e 0x273a007c00b0d5a)) (q (w 0x13fc30682031336 0x139c111860b02fe 0x17ac29889310abe 0x76401287d30c32) (w 0x18ec23787370fae 0xa7c3968301092a 0x2c00c80010006 0x6400582450846)))) (q (q (q (w 0x3e006800f0002 0xc940c68285023d 0x40938007000a 0xd8c30e40058846) (w 0x159c13140078ad2 0x20ec30e85090546 0x13fc01485850aa6 0x460fb8957004e)) (q (w 0x2c00c82450001 0x1ecc25080148027 0x41449e40158406 0x164c1a983b10776) (w 0x562118557002a 0x83c27e83d500c5 0x5400b820302fe 0x108c4eb82050012))) (q (q (w 0x5633b84e70006 0x152c37a82ab1259 0x139c2c287f30c3a 0xc84155802a802f) (w 0x78c0fa8921048e 0x1bf4215801709fe 0x19dc0058003053e 0x6427380070fb6)) (q (w 0x5427380190022 0x40e1801f0b72 0x182c009800305ee 0xc157812705aa) (w 0x40a003c00f0002 0xcc3cb8757000a 0x2c19080250012 0x14cc30c87a28013))))))) (q (q (w 0x28042f5879d004a 0x23944fd8489000a 0x24a435880c7112e 0x342118009091e) (w 0xa7c0e182f7000e 0x4c2dc800b0002 0x43568003001e 0x84690016)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h48 h64 h115 h116 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1557957 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R u48 Z2025 48),(R Z3233 u64 64)⟩,⟨⟨Z288,Z4163,Z288,Z288⟩,Z1182,(R u101 Z2316 101),Z3510⟩,⟨(R u27 Z522 27),Z1519,(R (R Z2591 u116 116) u122 122),Z3810⟩,⟨Z722,(R u115 Z1799 115),(R Z2884 u64 64),Z3935⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,Z996,Z2064,Z3318⟩,⟨Z394,(R u57 Z1242 57),Z2373,Z3574⟩,⟨(R Z561 u91 91),(R u32 (R u27 Z1560 27) 32),(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨Z772,(R Z1867 u116 116),(R u57 Z2927 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4102,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R (R Z2164 u108 108) u122 122),Z3352⟩,⟨(R u65 Z449 65),(R u92 Z1328 92),Z2420,Z3641⟩,⟨Z621,(R (R u32 Z1630 32) u64 64),Z2776,Z3884⟩,⟨(R u32 Z794 32),(R u37 Z1906 37),(R u57 Z3011 57),Z3977⟩⟩,⟨⟨⟨Z174,Z4125,Z174,Z174⟩,(R u21 Z1130 21),(R Z2222 u123 123),Z3452⟩,⟨Z492,(R u85 Z1484 85),(R u48 (R u44 Z2453 44) 48),Z3756⟩,⟨Z687,Z1750,(R u115 Z2837 115),Z3914⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z3167,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z941 27),Z2034,(R u128 Z3239 128)⟩,⟨(R Z323 u5 5),(R u32 Z1197 32),Z2329,Z3519⟩,⟨Z530,Z1543,(R u115 Z2639 115),Z3821⟩,⟨Z748,Z1809,(R u128 Z2894 128),Z3940⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u121 Z2102 121),Z3323⟩,⟨Z402,(R u121 Z1271 121),(R Z2379 u112 112),Z3579⟩,⟨(R u44 Z574 44),Z1569,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z776,(R u37 Z1873 37),(R u121 Z2940 121),Z3961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R (R Z2169 u108 108) u122 122),Z3418⟩,⟨Z465,(R (R u27 Z1364 27) u28 28),Z2426,Z3668⟩,⟨Z647,(R u37 (R u1 Z1666 1) 37),Z2797,Z3896⟩,⟨Z805,(R u101 Z1932 101),(R u57 Z3106 57),Z3982⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u21 Z1141 21),(R u48 (R u44 Z2230 44) 48),Z3465⟩,⟨Z498,Z1496,Z2541,Z3761⟩,⟨Z700,Z1754,(R u115 Z2850 115),Z3919⟩,⟨Z897,(R u101 Z1987 101),(R Z3181 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z969 115),Z2049,Z3251⟩,⟨Z343,Z1214,(R u48 Z2343 48),Z3525⟩,⟨Z539,(R Z1549 u96 96),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3827⟩,⟨Z761,Z1818,(R u57 Z2915 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1029 92),Z2117,Z3328⟩,⟨(R u1 Z408 1),(R Z1309 u28 28),(R u48 Z2387 48),Z3615⟩,⟨(R u92 Z597 92),Z1599,Z2753,Z3876⟩,⟨(R u32 Z783 32),(R u101 Z1890 101),(R u121 Z2944 121),Z3967⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,(R u85 Z1106 85),Z2207,Z3428⟩,⟨Z475,(R u124 (R u92 Z1436 92) 124),(R Z2431 u112 112),Z3718⟩,⟨Z657,(R u101 (R u65 Z1692 65) 101),Z2802,Z3900⟩,⟨Z830,(R u101 Z1937 101),(R u57 Z3118 57),Z3991⟩⟩,⟨⟨⟨Z184,Z4144,Z184,Z184⟩,(R u85 Z1157 85),(R (R u44 Z2247 44) u60 60),Z3491⟩,⟨Z502,(R u32 Z1504 32),Z2563,Z3775⟩,⟨Z713,Z1758,Z2859,Z3923⟩,⟨Z903,(R u101 Z1997 101),(R u128 Z3187 128),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,Z989,(R Z2058 u112 112),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z363,Z1221,Z2361,Z3568⟩,⟨Z547,(R u32 (R u27 Z1554 27) 32),Z2663,Z3831⟩,⟨Z765,Z1851,(R u57 Z2922 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4096,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z2148,Z3337⟩,⟨(R u65 Z440 65),Z1313,(R u48 Z2391 48),Z3619⟩,⟨(R u92 Z608 92),(R u32 Z1614 32),Z2767,Z3880⟩,⟨(R u32 Z789 32),(R u101 Z1895 101),(R u57 Z2953 57),Z3971⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u85 Z1111 85),(R (R Z2217 u108 108) u123 123),Z3441⟩,⟨Z481,Z1470,(R u48 Z2439 48),Z3725⟩,⟨Z671,Z1712,Z2814,Z3906⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R u121 Z3144 121),Z3995⟩⟩,⟨⟨⟨Z188,Z4155,Z188,Z188⟩,(R u85 Z1167 85),(R u101 Z2304 101),Z3501⟩,⟨Z506,(R u32 Z1514 32),Z2577,Z3783⟩,⟨Z718,Z1765,Z2872,Z3929⟩,⟨Z927,Z2009,(R u128 Z3200 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,(R u48 Z2026 48),(R Z3234 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4164,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1187 32),(R u101 Z2317 101),Z3512⟩,⟨(R u27 Z524 27),Z1532,(R Z2592 u122 122),Z3816⟩,⟨Z723,Z1800,(R Z2885 u64 64),Z3936⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),(R u121 Z2093 121),Z3319⟩,⟨Z396,(R u57 (R u27 Z1248 27) 57),Z2374,Z3575⟩,⟨(R Z562 u91 91),(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z773,(R (R Z1868 u108 108) u116 116),(R u57 Z2928 57),Z3957⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R (R Z2166 u108 108) u122 122),Z3357⟩,⟨(R u65 Z450 65),(R Z1339 u122 122),Z2421,Z3661⟩,⟨Z622,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2791,Z3885⟩,⟨(R u48 (R u32 Z796 32) 48),(R u37 Z1908 37),(R u57 (R u27 Z3012 27) 57),Z3979⟩⟩,⟨⟨⟨Z176,Z4127,Z176,Z176⟩,(R u21 Z1131 21),(R u48 (R u44 Z2224 44) 48),Z3454⟩,⟨Z495,(R u85 Z1487 85),(R (R u48 Z2459 48) u64 64),Z3757⟩,⟨Z694,Z1751,(R u115 Z2838 115),Z3916⟩,⟨Z883,(R u37 Z1974 37),Z3178,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z944 27),Z2043,(R u128 Z3240 128)⟩,⟨Z331,(R u32 Z1199 32),(R u48 Z2332 48),Z3521⟩,⟨(R u27 Z531 27),Z1545,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3823⟩,⟨Z749,(R u115 Z1810 115),(R u128 Z2899 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1017 92),(R u121 Z2106 121),Z3325⟩,⟨Z403,(R u121 Z1280 121),Z2382,Z3589⟩,⟨(R Z586 u28 28),(R u27 Z1571 27),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨Z777,(R u37 Z1879 37),(R u121 Z2941 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),Z2170,Z3424⟩,⟨Z469,(R (R u27 Z1365 27) u28 28),Z2427,Z3670⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),Z2798,Z3897⟩,⟨Z808,(R u101 Z1933 101),(R u57 Z3111 57),Z3983⟩⟩,⟨⟨⟨Z180,Z4132,Z180,Z180⟩,(R u21 Z1142 21),(R u48 (R u44 Z2234 44) 48),Z3467⟩,⟨Z499,Z1500,Z2554,Z3762⟩,⟨Z702,Z1755,(R u115 Z2851 115),Z3920⟩,⟨Z898,(R u101 Z1988 101),(R Z3182 u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z972 115),Z2050,Z3252⟩,⟨(R Z349 u69 69),Z1215,(R u48 Z2344 48),Z3563⟩,⟨Z542,(R Z1550 u96 96),(R (R u115 Z2646 115) u123 123),Z3828⟩,⟨Z762,(R u44 Z1833 44),(R u57 Z2918 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),(R u44 Z2130 44),Z3331⟩,⟨(R u1 Z411 1),(R Z1310 u28 28),(R u48 Z2388 48),Z3616⟩,⟨(R u92 Z599 92),(R (R Z1601 u91 91) u96 96),Z2764,Z3877⟩,⟨(R u48 Z784 48),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u85 Z1107 85),Z2209,Z3432⟩,⟨Z476,(R u124 (R u92 Z1440 92) 124),(R Z2432 u112 112),Z3719⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1698 65) 101),Z2803,Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),(R u121 Z3137 121),Z3992⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,(R u85 Z1158 85),(R u37 Z2278 37),Z3493⟩,⟨Z503,(R u32 Z1511 32),Z2565,Z3776⟩,⟨Z714,Z1760,Z2863,Z3926⟩,⟨Z906,(R u101 Z1998 101),(R u128 Z3188 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R Z2061 u112 112),(R u128 (R u124 Z3301 124) 128)⟩,⟨Z383,(R Z1230 u96 96),Z2362,Z3569⟩,⟨Z551,(R u32 Z1557 32),Z2666,Z3832⟩,⟨Z767,Z1857,(R u57 Z2923 57),Z3951⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),Z2150,Z3339⟩,⟨(R u65 Z443 65),(R u92 Z1316 92),(R u48 Z2392 48),Z3620⟩,⟨(R Z613 u108 108),(R u32 (R Z1627 u28 28) 32),Z2768,Z3881⟩,⟨(R u48 Z790 48),(R u101 Z1898 101),(R u57 Z2954 57),Z3973⟩⟩,⟨⟨⟨Z161,Z4120,Z161,Z161⟩,(R u85 Z1112 85),(R (R Z2219 u108 108) u123 123),Z3446⟩,⟨Z486,(R u85 Z1475 85),(R u48 (R u44 Z2442 44) 48),Z3726⟩,⟨Z677,Z1726,Z2815,Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u121 Z3150 121),Z3996⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u85 Z1168 85),(R u101 Z2307 101),Z3505⟩,⟨Z512,(R u32 Z1515 32),Z2586,Z3793⟩,⟨Z719,Z1796,(R Z2880 u64 64),Z3930⟩,⟨Z929,Z2011,(R Z3209 u122 122),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,(R u48 Z2028 48),(R Z3235 u64 64)⟩,⟨⟨(R Z297 u69 69),Z4167,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1191 32),(R u101 Z2320 101),Z3515⟩,⟨(R u27 Z528 27),Z1533,(R (R Z2593 u116 116) u122 122),Z3818⟩,⟨Z724,(R u115 Z1801 115),(R u128 Z2887 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R u121 Z2096 121),Z3321⟩,⟨Z400,(R u57 (R u27 Z1251 27) 57),Z2375,Z3577⟩,⟨(R Z563 u91 91),(R u32 Z1563 32),(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨Z774,(R (R Z1869 u108 108) u116 116),(R u57 Z2929 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R (R Z2167 u108 108) u122 122),Z3388⟩,⟨Z455,(R (R u27 Z1362 27) u28 28),Z2424,Z3663⟩,⟨(R Z643 u5 5),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2792,Z3886⟩,⟨(R u48 (R u32 Z797 32) 48),(R u37 Z1911 37),(R u57 (R u27 Z3015 27) 57),Z3980⟩⟩,⟨⟨⟨Z177,Z4128,Z177,Z177⟩,(R u21 Z1132 21),(R u44 Z2227 44),Z3456⟩,⟨Z496,(R u85 Z1488 85),Z2488,Z3758⟩,⟨Z695,Z1752,(R u115 Z2839 115),Z3917⟩,⟨Z894,(R u101 Z1985 101),(R Z3179 u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u51 51),Z2044,(R u128 Z3245 128)⟩,⟨Z334,(R u32 Z1200 32),(R u48 Z2341 48),Z3522⟩,⟨(R u27 Z532 27),Z1546,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3825⟩,⟨Z751,(R u115 Z1811 115),(R Z2908 u116 116),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1020 92),(R u121 Z2109 121),Z3326⟩,⟨Z404,(R Z1282 u91 91),(R u48 Z2383 48),Z3613⟩,⟨Z593,(R u27 Z1572 27),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u44 Z2177 44),Z3425⟩,⟨Z471,(R (R u27 Z1366 27) u28 28),Z2428,Z3694⟩,⟨Z651,(R u37 (R u1 Z1677 1) 37),Z2799,Z3898⟩,⟨Z814,(R u101 Z1934 101),(R u57 Z3112 57),Z3984⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,(R u21 Z1145 21),(R u48 (R u44 Z2236 44) 48),Z3488⟩,⟨Z500,(R u32 Z1501 32),Z2560,Z3763⟩,⟨Z705,Z1756,Z2852,Z3921⟩,⟨Z899,(R u101 Z1995 101),(R Z3184 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z981 115),Z2053,(R Z3263 u123 123)⟩,⟨(R Z352 u69 69),Z1218,(R u48 Z2345 48),Z3564⟩,⟨Z543,(R Z1552 u96 96),Z2659,Z3829⟩,⟨Z763,Z1845,(R u57 Z2919 57),Z3948⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,(R u21 Z1044 21),(R u44 Z2132 44),Z3333⟩,⟨(R u65 Z434 65),(R Z1311 u28 28),(R u48 Z2389 48),Z3617⟩,⟨(R u92 Z603 92),(R (R Z1602 u91 91) u96 96),Z2765,Z3878⟩,⟨(R u48 Z786 48),(R u101 Z1892 101),(R u57 Z2951 57),Z3969⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,(R u85 Z1108 85),Z2211,Z3434⟩,⟨Z478,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R Z2433 u112 112),Z3722⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),Z2804,Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),(R u121 Z3138 121),Z3993⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,(R u85 Z1159 85),(R u37 Z2285 37),Z3495⟩,⟨Z504,(R u32 Z1512 32),Z2566,Z3778⟩,⟨Z715,Z1761,Z2866,Z3927⟩,⟨Z922,(R u101 Z1999 101),(R u128 Z3198 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R Z2062 u112 112),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨Z389,Z1235,Z2365,Z3570⟩,⟨Z556,(R u32 (R u27 Z1558 27) 32),(R (R Z2668 u51 51) u60 60),Z3833⟩,⟨Z769,(R (R Z1865 u108 108) u116 116),(R u57 Z2924 57),Z3953⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1062 85),Z2152,Z3341⟩,⟨(R u65 Z446 65),(R u92 Z1317 92),Z2401,Z3632⟩,⟨Z618,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z3882⟩,⟨(R u32 Z791 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2955 57),Z3975⟩⟩,⟨⟨⟨Z163,Z4122,Z163,Z163⟩,Z1128,(R (R Z2220 u108 108) u123 123),Z3447⟩,⟨Z489,(R u85 Z1478 85),(R u48 (R u44 Z2446 44) 48),Z3727⟩,⟨Z678,Z1734,(R Z2829 u51 51),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3155,Z3997⟩⟩,⟨⟨⟨Z284,Z4159,Z284,Z284⟩,(R u85 Z1170 85),(R u101 Z2310 101),Z3508⟩,⟨(R u27 Z515 27),(R u32 Z1516 32),(R (R Z2588 u116 116) u122 122),Z3797⟩,⟨Z720,(R u115 Z1797 115),(R Z2881 u64 64),Z3932⟩,⟨Z930,(R u48 Z2019 48),Z3211,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u48 Z2031 48),(R Z3236 u64 64)⟩,⟨(R Z298 u69 69),(R u32 Z1193 32),Z2325,Z3517⟩,⟨(R u27 Z529 27),Z1536,(R u115 Z2636 115),Z3820⟩,⟨Z747,(R u115 Z1808 115),(R u128 Z2893 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4081,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u121 Z2100 121),Z3322⟩,⟨Z401,(R u121 Z1268 121),(R Z2376 u112 112),Z3578⟩,⟨Z565,(R u27 Z1566 27),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z775,(R (R Z1870 u108 108) u116 116),(R u121 Z2939 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2168 u122 122),Z3412⟩,⟨Z459,(R (R u27 Z1363 27) u28 28),Z2425,Z3665⟩,⟨Z645,Z1659,Z2796,Z3895⟩,⟨Z804,(R u37 Z1913 37),Z3105,Z3981⟩⟩,⟨⟨⟨Z178,Z4129,Z178,Z178⟩,(R u21 Z1133 21),(R u48 (R u44 Z2228 44) 48),Z3460⟩,⟨Z497,(R u85 Z1490 85),(R u121 (R u115 Z2516 115) 121),Z3759⟩,⟨Z697,Z1753,(R u115 Z2849 115),Z3918⟩,⟨Z896,(R u101 Z1986 101),(R Z3180 u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,Z2047,(R u128 Z3246 128)⟩,⟨Z335,(R u32 Z1202 32),(R u48 Z2342 48),Z3524⟩,⟨Z534,(R Z1548 u96 96),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3826⟩,⟨Z756,Z1813,(R u57 Z2914 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1023 92),Z2112,Z3327⟩,⟨Z405,Z1288,(R u48 Z2385 48),Z3614⟩,⟨(R u92 Z594 92),Z1595,(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u32 Z780 32),(R u101 Z1889 101),(R u121 Z2943 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),Z2196,Z3427⟩,⟨Z473,(R u124 (R u92 Z1435 92) 124),(R Z2429 u112 112),Z3708⟩,⟨Z656,(R u37 (R u1 Z1678 1) 37),Z2800,Z3899⟩,⟨(R (R Z829 u96 96) u112 112),(R u101 Z1936 101),(R u57 Z3117 57),Z3990⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,(R u85 Z1156 85),(R u48 (R u44 Z2241 44) 48),Z3489⟩,⟨Z501,(R u32 Z1503 32),Z2562,Z3764⟩,⟨Z706,Z1757,Z2856,Z3922⟩,⟨Z901,(R u101 Z1996 101),(R u128 Z3186 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),Z2056,(R u128 (R u124 Z3291 124) 128)⟩,⟨Z353,Z1220,Z2348,Z3566⟩,⟨Z545,Z1553,Z2660,Z3830⟩,⟨Z764,Z1848,(R u57 Z2921 57),Z3949⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),Z2142,Z3335⟩,⟨(R u65 Z437 65),(R Z1312 u28 28),(R u48 Z2390 48),Z3618⟩,⟨(R u92 Z605 92),(R (R Z1604 u91 91) u96 96),Z2766,Z3879⟩,⟨(R u48 (R u32 Z787 32) 48),(R u101 Z1894 101),(R u57 Z2952 57),Z3970⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,(R u85 Z1109 85),Z2214,Z3439⟩,⟨Z479,Z1447,(R u48 (R u44 Z2436 44) 48),Z3724⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1704 65) 101),Z2806,Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),(R u121 Z3143 121),Z3994⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R u85 Z1166 85),(R u37 Z2291 37),Z3500⟩,⟨Z505,(R u32 Z1513 32),Z2567,Z3780⟩,⟨Z717,Z1763,Z2869,Z3928⟩,⟨Z925,(R u101 Z2000 101),(R u128 Z3199 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R Z2063 u112 112),Z3317⟩,⟨Z392,(R u57 (R u27 Z1239 27) 57),Z2372,Z3572⟩,⟨(R Z559 u91 91),(R u32 (R u27 Z1559 27) 32),(R (R Z2672 u51 51) u60 60),Z3835⟩,⟨Z771,(R Z1866 u108 108),(R u57 Z2925 57),Z3955⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),Z2161,Z3351⟩,⟨(R u65 Z447 65),Z1319,Z2408,Z3639⟩,⟨Z619,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2771,Z3883⟩,⟨(R u48 (R u32 Z793 32) 48),Z1905,(R u57 Z2956 57),Z3976⟩⟩,⟨⟨⟨Z172,Z4123,Z172,Z172⟩,Z1129,(R (R Z2221 u108 108) u123 123),Z3449⟩,⟨Z491,(R u85 Z1481 85),(R u48 (R u44 Z2448 44) 48),Z3729⟩,⟨Z681,Z1749,(R Z2832 u51 51),Z3910⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1962 37),Z3158,Z3998⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R u85 Z1171 85),(R u101 Z2311 101),Z3509⟩,⟨(R u27 Z518 27),Z1518,(R (R Z2589 u116 116) u122 122),Z3799⟩,⟨Z721,Z1798,(R Z2883 u64 64),Z3934⟩,⟨Z931,(R u48 Z2022 48),(R Z3232 u64 64),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
