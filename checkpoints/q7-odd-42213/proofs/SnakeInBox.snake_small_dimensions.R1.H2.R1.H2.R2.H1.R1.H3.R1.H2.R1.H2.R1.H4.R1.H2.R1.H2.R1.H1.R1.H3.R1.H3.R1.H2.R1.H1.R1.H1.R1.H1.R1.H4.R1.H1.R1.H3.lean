import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (lf 88521357615255) (lf 9298023808194401632412) (lf 139103322218709)) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (lf 29140078370853) (lf 56629748359175) (lf 129757540286628)) (node (node (lf 29138736029715) (lf 1597603) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 16040845519) (lf 2056419)) (node (node (lf 18143619751945) (lf 14228111444) (lf 18143619751945) (lf 18143619751945)) (lf 104465954128038) (lf 999917878962077846) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (lf 18144022470673) (lf 864796144299262110) (lf 69825498701911)) (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (lf 11745435815) (lf 1477220814650114056) (lf 2040009)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 123709085573321) (lf 16711884985)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 119311307448473) (lf 3490073))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 106115557105825) (lf 1843297)) (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (lf 12416589993) (lf 1679437) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 131954281152576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607917) (lf 8855446076609906933904) (lf 139105067180221)) (node (lf 981886983952629915) (lf 35738222026805) (lf 16846151899) (lf 3408169))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 46734143692805) (lf 141302345490593)) (node (node (lf 7674638256168252850316) (lf 136349911810076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686309) (lf 14832738445) (lf 132507192058063)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 990910679573217476) (lf 141303956250817)) (node (lf 121508719730843) (lf 139101174472891) (lf 68725987057693) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1204357) (lf 1204357)) (lf 122606218076311) (lf 35738356146207) (lf 139103322218653)) (node (node (lf 92919001325701) (lf 85771570872336) (lf 92919001325701) (lf 92919001325701)) (lf 10773132750418740527108) (lf 127008023060679) (lf 15503777959)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 1712209) (lf 1859763)) (node (node (lf 1261021641035644936) (lf 131955757547606) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465551376534) (lf 136903762043093) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 35736342749209) (lf 1441187619047702560) (lf 69825498701855)) (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 11745419399) (lf 13490495625) (lf 893035)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 132505178595473) (lf 16846119099)) (node (node (lf 32437673631771) (lf 16644923512) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405299277976) (lf 136904298930329) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (lf 88521357631641) (lf 9445602264933595545776) (lf 1585320401457348688)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 483375) (lf 6241755205) (lf 16980484269)) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855301943827497320616) (lf 14295916691) (lf 1153060609606910140)) (node (lf 51129237069845) (lf 35738221977645) (lf 1810525) (lf 3522857))) (node (node (node (lf 40134925950983) (lf 3473785) (lf 40134925950983) (lf 40134925950983)) (lf 106113677861009) (lf 13758963909) (lf 141302345441489)) (node (node (lf 1543675923) (lf 92369580261406) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 6376005711) (lf 1080995317913600174)) (node (node (lf 10268893319) (lf 131954818023496) (lf 10268893319) (lf 10268893319)) (lf 101716973625493) (lf 990910679573102740) (lf 1157563658807279808)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 68725718491165) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (lf 7010483411371519295630) (lf 11732696719070832476190) (lf 139103053652125)) (node (node (lf 110511187435657) (lf 105562780467216) (lf 110511187435657) (lf 110511187435657)) (lf 12148088997) (lf 127007486173319) (lf 1892553)) (node (node (lf 29138736029701) (lf 16643981347) (lf 29138736029701) (lf 29138736029701)) (lf 12819226767) (lf 53331750412305) (lf 991335)) (node (node (lf 119307280507017) (lf 126458870415456) (lf 119307280507017) (lf 119307280507017)) (lf 16711622837) (lf 123709622509721) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 53330676293663) (lf 106115691421873) (lf 123710025195679)) (node (node (lf 112710479093893) (lf 98966247473176) (lf 112710479093893) (lf 112710479093893)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 123709085556881) (lf 208915598770268)) (node (node (lf 102815008792731) (lf 16107159664) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 1794139) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (lf 88521357598865) (lf 9445602263833815416992) (lf 1585320401457250336)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1532079) (lf 14027432133) (lf 1957999)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 1744981) (lf 1720444884026638398)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 68725718605909) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 8265006124671624773784) (lf 13490495621) (lf 9445746397716005126304)) (node (node (lf 10403094675) (lf 116558836432926) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 7449731087) (lf 62129722499121)) (node (node (lf 118208171532435) (lf 117661971955796) (lf 118208171532435) (lf 118208171532435)) (lf 828761849185206420) (lf 119311441748119) (lf 3227907)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 105181121531399715324264476) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (lf 8191210140627843072142) (lf 12953575583) (lf 53332690034775)) (node (node (lf 7379454317793297612932) (lf 116557896908816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6641602578041397330052) (lf 40136939708425) (lf 15503794345)) (node (node (lf 46732801187861) (lf 1335422) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 62128917192777) (lf 843863)) (node (node (lf 119309428007061) (lf 15435915366) (lf 119309428007061) (lf 119309428007061)) (lf 12416524441) (lf 123709622493385) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (lf 35736342732817) (lf 141300197744801) (lf 122610245099679)) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 1333091880732508168) (lf 1695939) (lf 13429734148749316948012)) (node (node (lf 99516339626117) (lf 109964048269376) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849681) (lf 132505178546321) (lf 1711436585126035516)) (node (lf 120409073901723) (lf 12550824091) (lf 14967087323) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 1630403) (lf 141302345490649)) (node (node (lf 97317584773257) (lf 117658213859356) (lf 97317584773257) (lf 97317584773257)) (lf 4094042157) (lf 14832738501) (lf 69826572574799)) (node (node (lf 10256777027746147745798) (lf 16913031292) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661720085) (lf 186923151433748) (lf 141304224686305)) (node (lf 103914386186389) (lf 68723570810909) (lf 68725987057749) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (lf 1368227) (lf 14295801989) (lf 1941701)) (node (node (lf 12013756563) (lf 131951999451166) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 14027448463) (lf 1657386792661942320)) (node (node (lf 14429708439) (lf 15772319828) (lf 14429708439) (lf 14429708439)) (lf 12819308695) (lf 118211661586583) (lf 3318163)) (node (lf 52229017165847) (lf 139100905971869) (lf 139103053766869) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (lf 122606352326807) (lf 1564735) (lf 123709890928797)) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 29139809902597) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 46730922074131) (lf 13423108168) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 14966972559) (lf 2056403)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954128022) (lf 999917328870719638) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (lf 35736342749213) (lf 1581121) (lf 53332690001951)) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (lf 11342766215) (lf 1477224663142154248) (lf 2039977)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 114912858284177) (lf 140754200232120)) (node (node (lf 7969822190145161576584) (lf 15436071014) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 136903762026649) (lf 3522841))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 53330676293657) (lf 141300197728417) (lf 53332690051153)) (node (node (lf 113810124972175) (lf 136349643374616) (lf 113810124972175) (lf 113810124972175)) (lf 6789194545579406164104) (lf 5436448837) (lf 139104396091565)) (node (node (lf 7822122132367603810436) (lf 136352327729216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833297) (lf 8855446076609772716176) (lf 141304224653501)) (node (lf 981886983818403986) (lf 68723839311931) (lf 14967070875) (lf 3424553))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 106113677893777) (lf 11953832472922519257092) (lf 141302345474265)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 15906480269) (lf 132507191861423)) (node (node (lf 87421443301511) (lf 123158724870216) (lf 87421443301511) (lf 87421443301511)) (lf 1387141674136010772) (lf 990910679573217428) (lf 141303956119745)) (node (lf 88521223348365) (lf 103916399665309) (lf 68725718556749) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 105014032031887) (lf 69823350956079) (lf 139103053717709)) (node (node (lf 110511187370117) (lf 86871082516496) (lf 110511187370117) (lf 110511187370117)) (lf 99517413531813) (lf 118210990497927) (lf 1071983720075411622)) (node (node (lf 15944596496389) (lf 15435874339) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 53331750412361) (lf 1728691)) (node (node (lf 1261025489527685128) (lf 136353804124246) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953526453) (lf 119311441764505) (lf 3457297))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 53328528793625) (lf 1441187619047604256) (lf 105784551419033653416149022)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (lf 15503581351) (lf 7969930299079227113608) (lf 909419)) (node (node (lf 117110136283283) (lf 11275321384) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 123709085556937) (lf 1135045110511911098)) (node (node (lf 50029859676187) (lf 1032299) (lf 50029859676187) (lf 50029859676187)) (lf 4228341787) (lf 136903761928345) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 88521357631633) (lf 9445602264933595545760) (lf 12986944728738600452128)) (node (node (lf 927828394321764486) (lf 10940022812) (lf 927828394321764486) (lf 927828394321764486)) (lf 10994736881380318609442) (lf 7315497029) (lf 15906480301)) (node (node (lf 7822230220957885309060) (lf 14362894422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8855234388183685070992) (lf 14698602707) (lf 1153060609606779068)) (node (lf 51131384569877) (lf 35738221977629) (lf 53332555817045) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 3506553) (lf 22541666164741) (lf 22541666164741)) (lf 123705863905425) (lf 112713432342661) (lf 9445746397716005191888)) (node (node (lf 1812127763) (lf 105563719991326) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 7449747535) (lf 1076488969238724782)) (node (node (lf 118207768879239) (lf 136352864600136) (lf 118207768879239) (lf 118207768879239)) (lf 103915996881045) (lf 1761367) (lf 1157561459784024256)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 105181121531399715726983196) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (lf 8191075032088930599054) (lf 12953575611) (lf 8265136760400524181660)) (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 12148121765) (lf 127008023044231) (lf 1892521)) (node (node (lf 46730922074117) (lf 16644333688) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 53331750395977) (lf 991319)) (node (node (lf 119309428007063) (lf 131956428636256) (lf 119309428007063) (lf 119309428007063)) (lf 12953526441) (lf 136903762043081) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 18143888220177) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (lf 1384489) (lf 1695949) (lf 1941613)) (node (node (lf 99516071190661) (lf 131953475846196) (lf 99516071190661) (lf 99516071190661)) (lf 97318524493969) (lf 132505178579089) (lf 208915598770236)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 16845873339) (lf 6376104027) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (lf 106113677910169) (lf 565315) (lf 1585320401323032608)) (node (node (lf 82209907429036952849055752) (lf 13087506460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532067) (lf 14832771277) (lf 69826572574823)) (node (node (lf 17044108140551) (lf 16107044931) (lf 17044108140551) (lf 17044108140551)) (lf 1532083) (lf 51132995510293) (lf 141304224751857)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 51133398294557) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 303139) (lf 14295867589) (lf 9445746397715736690848)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 14027448519) (lf 1657386792662171728)) (node (node (lf 14429642899) (lf 123159530176596) (lf 14429642899) (lf 14429642899)) (lf 846776247694688404) (lf 122610110881943) (lf 3252619)) (node (lf 1302559) (lf 139101174472861) (lf 123709890978005) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 8191210140077751713934) (lf 106115691307167) (lf 69825498701915)) (node (node (lf 7379454317793767399558) (lf 117657408552976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1368103) (lf 44535120437257) (lf 2040049)) (node (node (lf 46732801122309) (lf 105564391079976) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 53331750363153) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 15772467302) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622825) (lf 136904298930389) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 53328528777233) (lf 106115557171377) (lf 122609976598687)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 1333091880732491784) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 132506252353681) (lf 141304224768221)) (node (lf 120409073868947) (lf 16845856923) (lf 16846135515) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (lf 123708011454623) (lf 1728707) (lf 123710025179297)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 15906480325) (lf 69826572574767)) (node (node (lf 10256777031044682629126) (lf 1032259) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 169328817643556) (lf 186922681532436) (lf 141304224686273)) (node (lf 121506572230805) (lf 68723570745373) (lf 53332555767837) (lf 3473717))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (lf 1466531) (lf 7822338331541218279556) (lf 1941669)) (node (node (lf 7748434236364146507923) (lf 136350046027806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 14966972615) (lf 1657386792527724592)) (node (node (lf 14429642887) (lf 131955623329876) (lf 14429642887) (lf 14429642887)) (lf 12416508055) (lf 999917878962176198) (lf 3326211)) (node (lf 52231030431767) (lf 139100905906333) (lf 121510733455517) (lf 3293509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 122608365609119) (lf 35738356244511) (lf 139103322218701)) (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 29140078338053) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 14228414548) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 16040714383) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101167016493206) (lf 123709622509781) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (lf 53328528793629) (lf 11806208975238779502624) (lf 69825498701903)) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15503532199) (lf 1477224663142137864) (lf 16711753897)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 132506252353743) (lf 16980599003)) (node (node (lf 7969822190145161560200) (lf 16107044971) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 136904298930377) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 53330676293649) (lf 141300197695649) (lf 53332690051105)) (node (node (lf 96217938911367) (lf 138548666662936) (lf 96217938911367) (lf 96217938911367)) (lf 385069) (lf 6241787981) (lf 132507057627309)) (node (node (lf 7822230220957885309074) (lf 12885934144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607889) (lf 14430150867) (lf 141304224522429)) (node (lf 981886983952621714) (lf 68723570860085) (lf 16846119067) (lf 3457321))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 22541666164743) (lf 22541666164743)) (lf 123705863938193) (lf 11953868503918561476612) (lf 123709890961569)) (node (node (lf 7674638256168252833928) (lf 10470015004) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 8707854109071898083468) (lf 131407143362735)) (node (node (lf 10671562903) (lf 126457259802696) (lf 10671562903) (lf 10671562903)) (lf 99517816152213) (lf 972894631594852500) (lf 1157563659344281824)) (node (lf 103914654638229) (lf 139100906021045) (lf 51132995575837) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 122606218076303) (lf 69823350956063) (lf 121510330736797)) (node (node (lf 110512261111941) (lf 10939924496) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552453) (lf 127008023109831) (lf 1974503)) (node (node (lf 29139004497941) (lf 15436374118) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 62127843434569) (lf 137454121795762)) (node (node (lf 1261025489527668744) (lf 138552827412566) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12416622761) (lf 123709622509769) (lf 3522833))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 35736342749201) (lf 1441187618913386528) (lf 105785658223678075989245982)) (node (node (lf 112710479126669) (lf 10939990040) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427527) (lf 647245) (lf 1941739)) (node (node (lf 86321931657349) (lf 109963242962996) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 114912724066449) (lf 2072701)) (node (node (lf 10404369013426366930962) (lf 1925246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1414164371881811994) (lf 9150562459341049888920) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 106113677910173) (lf 9445602264933595480224) (lf 1585320401457348640)) (node (node (lf 927837190414786694) (lf 92369446043676) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433773) (lf 5167947789) (lf 139104127393965)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 14430134419) (lf 1139548160517701820)) (node (lf 51131384569869) (lf 68723839311925) (lf 68725987057755) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 40133852209157) (lf 40133852209157)) (lf 123708011454617) (lf 14295834821) (lf 8302034753247350751392)) (node (node (lf 1234000593027235859) (lf 13087522846) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 15906218149) (lf 6375989319) (lf 1974385)) (node (node (lf 14429659287) (lf 138551887888456) (lf 14429659287) (lf 14429659287)) (lf 846777897163571364) (lf 1540282755446259734) (lf 3162371)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 8191210140627843104918) (lf 106115691405471) (lf 9298167940976811278492)) (node (node (lf 7379382255801213173892) (lf 13087408144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185285) (lf 8486430125394151096454) (lf 16712081639)) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (lf 16040452239) (lf 62127843418185) (lf 1040487)) (node (node (lf 101715094446217) (lf 136354475212896) (lf 101715094446217) (lf 101715094446217)) (lf 12953526425) (lf 119311441666201) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 35736342732825) (lf 141300197744825) (lf 123710025162911)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 1333091880732508196) (lf 1679555) (lf 68727060930637)) (node (node (lf 117108257235077) (lf 136351522422836) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783057) (lf 132506252353737) (lf 208915598639164)) (node (node (lf 102814874558611) (lf 16644030584) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 6241869851) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (lf 123705863954585) (lf 581699) (lf 123710025212065)) (node (node (lf 97316511015053) (lf 109961632350236) (lf 97316511015053) (lf 97316511015053)) (lf 1053944579064430754) (lf 15906513101) (lf 62129856897103)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 1466515) (lf 186923151433796) (lf 141304224751841)) (node (lf 103914654638235) (lf 33538661785629) (lf 68725718605853) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 319523) (lf 117111747289221) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 123155906297886) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 14966989007) (lf 1657386792662171696)) (node (node (lf 10671546503) (lf 126458065109076) (lf 10671546503) (lf 10671546503)) (lf 846777897163456660) (lf 119311441649815) (lf 3260675)) (node (lf 18144022454295) (lf 103915996946589) (lf 139103322218715) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (lf 1318945) (lf 12819325087) (lf 53332690034719)) (node (node (lf 7379454317793767399556) (lf 123154966773776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 56627600613383) (lf 1477224663142154308) (lf 1974473)) (node (node (lf 83418980732527781374738436) (lf 109962437656616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 62127843385361) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 123709622493337) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 53330676293661) (lf 106115557171361) (lf 1008928926708908190)) (node (node (lf 87420906365063) (lf 123155503644696) (lf 87420906365063) (lf 87420906365063)) (lf 12416524455) (lf 1794243) (lf 16980517101)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 8855378520966094717072) (lf 141304224768189)) (node (lf 837756402579759250) (lf 9224227824150620029082) (lf 14832853147) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 1613893) (lf 141302345490641)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009381) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 87421443301523) (lf 1597566) (lf 87421443301523) (lf 87421443301523)) (lf 169328817643540) (lf 1531274456545656852) (lf 141304224555201)) (node (lf 103914386186381) (lf 106115557187765) (lf 68725987057741) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (lf 1859747) (lf 1630279) (lf 1613989)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 16040714439) (lf 16175177937)) (node (node (lf 7895918115861830975622) (lf 136353669906516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819259543) (lf 999917878962176150) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 139103053766813) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3490121) (lf 1106053) (lf 1106053)) (lf 87421577519247) (lf 69823350956091) (lf 123709890863261)) (node (node (lf 110510650499205) (lf 83572547584016) (lf 110510650499205) (lf 110510650499205)) (lf 10773096719422698307588) (lf 113812943986823) (lf 16040911047)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (lf 11879702671) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 1261025489527685140) (lf 14362173526) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 104465954029718) (lf 119311441764553) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (lf 18144022437905) (lf 1441187619047702576) (lf 53332689936415)) (node (node (lf 86321394720901) (lf 9664708624) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774343) (lf 13490512009) (lf 1117024664419893416)) (node (node (lf 99516339626131) (lf 136350717116456) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 123709085573265) (lf 16980598971)) (node (node (lf 17044376608787) (lf 16643981419) (lf 17044376608787) (lf 17044376608787)) (lf 136901614182553) (lf 123709622395033) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 87046201075363972919820304) (lf 7121298999747529801888) (lf 53332689952801)) (node (node (lf 113810124955783) (lf 10201579544) (lf 113810124955783) (lf 113810124955783)) (lf 483373) (lf 7315529805) (lf 16980484301)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7084346957107568115856) (lf 14698586323) (lf 1153060609606910172)) (node (lf 1286173) (lf 68723570860061) (lf 9224371956933029675162) (lf 3506473))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 40133852209159) (lf 40133852209159)) (lf 123708011454621) (lf 117111747322053) (lf 141302345474209)) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 1695823) (lf 1080995317913796782)) (node (node (lf 118208171548823) (lf 13422649416) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 990909030104334484) (lf 1157563659344281792)) (node (lf 121506572181645) (lf 139100906021021) (lf 68725718556701) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 122608365592731) (lf 11732417495893935505438) (lf 139103053717661)) (node (node (lf 92919001391241) (lf 92368640737296) (lf 92919001391241) (lf 92919001391241)) (lf 11611218085) (lf 118211393151111) (lf 2040039)) (node (node (lf 46731190542357) (lf 1925283) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 62128917192783) (lf 1040505)) (node (node (lf 101715631349911) (lf 14362329174) (lf 101715631349911) (lf 101715631349911)) (lf 12416622745) (lf 136904298930391) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 53328528793617) (lf 106115691421881) (lf 123710025195735)) (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (lf 15503515783) (lf 745549) (lf 1958123)) (node (node (lf 99516339658901) (lf 117659824472116) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 9150593986187708924056) (lf 3293473))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (lf 123705863954589) (lf 9445602264933327044768) (lf 12986944728738600452128)) (node (node (lf 927837191354310790) (lf 98966515908636) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 1482931) (lf 14698569875) (lf 1153060608667254972)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 53332555816989) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 123708011454609) (lf 117111478853765) (lf 9445746397716005191840)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 7449862223) (lf 62129856946225)) (node (node (lf 10671546515) (lf 13422805064) (lf 10671546515) (lf 10671546515)) (lf 846777897163571348) (lf 119311441748167) (lf 3187075)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 105181121517887267174711324) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 8191210140627843104910) (lf 12953575599) (lf 1826911)) (node (node (lf 7379454313395251101828) (lf 109960827043856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12148056197) (lf 1646665) (lf 16175128745)) (node (node (lf 29139004465157) (lf 1032227) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 62128917192781) (lf 1040471)) (node (node (lf 119307280490633) (lf 15033417824) (lf 119307280490633) (lf 119307280490633)) (lf 16711688377) (lf 136903762043033) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 53328528777241) (lf 141300197744817) (lf 123710025097375)) (node (node (lf 918828891648401540) (lf 109961363914776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1333088032240467976) (lf 1794253) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 12080627764) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 16912466044) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 1558297154291458074) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (lf 106113677910161) (lf 1614019) (lf 123710025179345)) (node (node (lf 88520417992841) (lf 116558702215196) (lf 88520417992841) (lf 88520417992841)) (lf 3288703013) (lf 14027432077) (lf 62129856897071)) (node (node (lf 47830433718279) (lf 16644595832) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 1531274456545656852) (lf 141304224751809)) (node (lf 86322065875085) (lf 68723570810925) (lf 53332555767885) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (lf 1351843) (lf 13758931077) (lf 1892579)) (node (node (lf 12013723795) (lf 126454441230366) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 16040730831) (lf 13577312605488510795824)) (node (node (lf 118208171532423) (lf 14227955796) (lf 118208171532423) (lf 118208171532423)) (lf 12819308711) (lf 122609976631495) (lf 3293443)) (node (lf 34636831121431) (lf 139100905971885) (lf 123709890977949) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (lf 18144022470681) (lf 12819226783) (lf 53332690001999)) (node (node (lf 1155085) (lf 126453501706256) (lf 1155085) (lf 1155085)) (lf 10847144907794593103878) (lf 12101424440460528091144) (lf 1974441)) (node (node (lf 83418980840616371454885892) (lf 116559507521576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622097) (lf 62128917192721) (lf 17249018041)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 136903762026697) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35736342700049) (lf 141300197728441) (lf 1004422578034032798)) (node (node (lf 96216999387271) (lf 126454038577176) (lf 96216999387271) (lf 96216999387271)) (lf 11342766217) (lf 1053962173398220994) (lf 16175177933)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 8855446076609906966672) (lf 139105067180253)) (node (lf 981871590655615122) (lf 1548349) (lf 14967070931) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 46734412161093) (lf 123710025113761)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234853) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 10268893331) (lf 116561655005256) (lf 10268893331) (lf 10268893331)) (lf 169328347742228) (lf 119311307415701) (lf 141303956250849)) (node (lf 121506572230797) (lf 106115557187741) (lf 53332555702301) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (lf 1351717) (lf 56630687899719) (lf 15906414757)) (node (node (lf 15944596496403) (lf 10604232734) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 12819161239) (lf 972895731106496662) (lf 3416479)) (node (lf 86441664369572614550798350) (lf 9298023808194401697964) (lf 123709890928845) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26e63ce8867106d 0xd3c1c149bb8c9a 0xba417581e8937b 0x1e14411856c937f) (w 0x15b6311818b0f32 0x21ca3c2c11506b9 0x270641a882390ea 0x3324e1c64d0e62)) (q (w 0x1af43a349c5862a 0x7c41d881c4938f 0x220443f49c983d6 0x6bc09381e89397) (w 0x18cc2428580939b 0x4fc2378564939f 0x274e086835c93a3 0xe9e4a183a71235))) (q (q (w 0x275620a841b05a9 0x1e9a4ebc2530345 0x4dc2b147a790ea 0x23ec12d894293b3) (w 0x21d43f549db932a 0x277e1d283a693bb 0x27864db87571289 0x249a4f1c8711019)) (q (w 0xe9e1d389df0746 0x26d23ecc8670fb1 0x21d440c49df93c2 0x230a4f2c83513c3) (w 0x20ea4f3c8b70d42 0x27ae3f889e9907a 0x27743eb49ed8ca2 0x193a4f8c42513df)))) (q (q (q (w 0x20d432749f393d2 0x27de3eb835e93eb 0x12242bf49f98efe 0x206e433881a93f7) (w 0x15824fec6350af9 0x122c2c0446788ce 0x280644087e893ff 0x2322501c7270779)) (q (w 0xcec16a4a0584be 0x28261248212940f 0x2142505c0b503dd 0x1af43a74a0d9102) (w 0x1de63bc8796941f 0x26023c0c7810f51 0x204a3cbc937026e 0xb2c25887d31066))) (q (q (w 0x284615183848f53 0x4ac509c35106dd 0x285e2458018942b 0x1f5250cc3ed0e95) (w 0x158a3eac2cb0efa 0xfe43a54a1b8a8a 0x287e38b89b4943b 0x10aa510c72705a9)) (q (w 0x183c2b14a238806 0x289e1a7836e944b 0x1f5a514c2e105a9 0x255c00c4a2b90ea) (w 0x1b043a749579226 0x1f72517c611145b 0x28ce40f8a31907a 0x16ae2ca85ab1315))))) (q (q (q (q (w 0x16ac4b5859712c1 0x28d64f286528b57 0xe1a51bc3f906dd 0x280443f4a398542) (w 0x207e41e881e9403 0x1d2a50bc459142d 0x219c4324a3b8cc2 0x160251ec7ed10cb)) (q (w 0x1c2c1c24a3f8c6a 0x290e39285c69483 0x19aa522c0f10421 0x1f4c1654a478c0a) (w 0x21fe506887e8fa7 0x28362a781b70b8d 0x239e47388ed0031 0x23b613c827b0709))) (q (q (w 0x6251bc34f146d 0x29264ae816902be 0xd743ecc7d910ed 0x1cd2526c7351497) (w 0x29461b18a4f8fb2 0x1c32529c5e10e69 0x11b42b24a558b76 0x29664f7835c94af)) (q (w 0x68a52dc0910339 0xe4445840918122 0x1cec3864a5d873a 0xc2c18184468e77) (w 0x29864ee887294bf 0x21d43e04a638852 0x219c3f64a658fae 0x29642164a678f86)))) (q (q (q (w 0x29ae394870c94d3 0x292e39a80fd1495 0x8c44554a6d8ac6 0x29c6206842a94df) (w 0x219c4014a738462 0x128c53bc83714eb 0x1cc4434a798ca2 0x29f61fb82d494f7)) (q (w 0x29f23e1c8670f85 0x21cc39a4a7d87ca 0x270439a4a7f8efe 0x1cca541c6531503) (w 0xdc2439c77f10e6 0x21d44004a85869e 0x17f42e34a879032 0xa4c1b64a898366))) (q (q (w 0xf9c1fd82d49517 0x1dee3be877a87cf 0x15523bec35101f5 0xb52546c77f1032) (w 0xdc41b7841d05d2 0x118a547c34f137a 0x284a231c76f0fee 0x49c51b4a13824e)) (q (w 0x2a4e1a982d49523 0x1c3254ac139146d 0x4642ac4a978e4a 0x9fc1af4a998bb6) (w 0x2a764f2864c9537 0x10a2531ca630e69 0x2a7e1ae89ef93de 0x194a550c1150ab1)))))) (q (q (q (q (q (w 0x2a043264aa38a32 0x10b45308732954b 0x5542b64aa7879a 0x201e41e88068adb) (w 0x1e0c3d14aa98f8e 0x2752555c18d0f47 0x934228844f07de 0x2abe28f8650955b)) (q (w 0x1e12467c10f119d 0x2514527c3cd149e 0x1dcc3b880049563 0x1dce1e68a4c8ee3) (w 0x2ace18583030891 0x2ad618583030899 0x24da4ddc9bb0319 0x6c410a4ab78722))) (q (q (w 0x29ae2a58a6a9573 0x1cc255dc14d030d 0x210435c4abd8996 0x2afe258880b0ede) (w 0x9e41558a930705 0x2b061a7836c9527 0xae43e4c7830f91 0x2b1628c84a29587)) (q (w 0x6c40f74ac780ea 0x1e0e3c187de9593 0x2a123efc2931581 0x29dc3294acb8722) (w 0x1dfc40c8558959b 0xb2a567c8351033 0x8740c647cf8f9e 0x203e40784b095a3)))) (q (q (q (w 0xb52569c3dd05a9 0x1ce256ac3f507c6 0x216442b4ad794c2 0x1bec56cc83910af) (w 0x29dc24e4adb8ca6 0x26dc3a989b095bb 0x1f5c43a879a95bf 0x2b8e08788d495c3)) (q (w 0x262572c03906dd 0x27744fb4ae7805e 0x27de174836e93bb 0x201239ec73d0e19) (w 0x2ba63cf880590b2 0x632467c115119d 0x147c44b4aeb95d2 0x29c0f84aed8a32))) (q (q (w 0x2bc61c88ac095df 0x223a579c6c90e99 0x2b1257ac07500e2 0x194a575c07515d6) (w 0x26f257bc18d1372 0x8dc4684af98722 0x27843cd4afb8486 0x2bfe2eb855495fb)) (q (w 0x1dbe3b7876d0009 0x1e7c3e2c8590f89 0x14231876c9603 0x156457e818688c7) (w 0x1562581c14d0edb 0x8ac2b64b0595fa 0x1e76433879c8adb 0x2c260c38b078fda))))) (q (q (q (q (w 0x2c2e2ed8a9d1531 0x15f2586c71711b1 0x2c1c0c54b0f8a8a 0xbc41d984009623) (w 0x2c4e088818c8767 0x38258ac1af03d9 0x1f5c1ae4b178156 0x28c41ae477f8efe)) (q (w 0x2ba40c547d78f42 0x2c661a180e09463 0x86258dca7f0f35 0x11e42b44b1d8832) (w 0x2c862368560963f 0x4a4591c1af01f5 0x263438b89b6964b 0x2ca6555883e964f))) (q (q (w 0x194a595c7dd06b9 0x5fc52e49eb93d6 0x2cb60d981ec94bb 0x293251aca351531) (w 0xd6a597c3d90232 0x89455249ef93de 0xee43864b3187b2 0xf5c39943b98776)) (q (w 0x278c41843bb8d6e 0x18b631688318962 0x3324f1c3b107fd 0x1fc42164b33861a) (w 0x20ee329883b107a 0x234259ac3290859 0x5940d14b3787b2 0x2b4e1f48ad29673)))) (q (q (q (w 0x19b259dc29706e1 0x13cc3364b3d8c6a 0x2d06584842c967f 0x10b25a1c5450ac9) (w 0x2cba5a2c3d3046a 0xc340674b2f8bce 0xae4580818c968f 0x1d415c4b4980ea)) (q (w 0x2d362f385589697 0x38a5a7c58f0e45 0x6ac3d44b518182 0x21fc37c41a98352) (w 0x21fe2cd87228357 0xc1421082cf0691 0xb34167842096a7 0x2a1e54384a496ab))) (q (q (w 0x10025abc763169d 0x18cc2bd4b59875e 0xd3c5728af096b7 0x152c317857a95cb) (w 0x5cc2a6857e96bb 0x2d860b9895696bf 0x196e2c1865b0afd 0x2d8e03a806f112d)) (q (w 0x2d961ef83ef05a9 0x2ba62518ae90309 0x2d9e02e805f0709 0x21525b4c2eb03e1) (w 0xc2c158486790ce 0x1c2c520838316d7 0x2dbe02881a296db 0xe141c18b6716d5))))))) (q (q (q (q (q (q (w 0xdc25b5c16d0afe 0x2dc609981a5005e 0x113c228841716c9 0x1814295867496e7) (w 0x2dde350896e96eb 0x23b25bcc6350ce5 0x2dae5b58b7b82da 0x2df629286330ce5)) (q (w 0x2dfe31785f70cdd 0x1a2a5c0c67d0ac9 0xb40cf4b8388fa 0x219c4014b858346) (w 0x114419f89d49007 0xd0416a48678896 0x112c2288413082e 0x2e261558380970f))) (q (q (w 0xb525c5c45d09c9 0x6c41de4b8d8826 0x2e46332857c971f 0xdd25c9c585161d) (w 0x1a025cac02d005e 0x1b4c4ba4b978d66 0xc145144b9992f6 0x2e6e09b85649453)) (q (w 0x12925cec68b0d4d 0x14742524b9f88ba 0x2e8e2a28b9a9743 0x125d2c4d50ce9) (w 0x2840d4477b8ef6 0x28611081d103a6 0x12920d4c2e70d01 0xabc1c2422180e6)))) (q (q (q (w 0x26c419688a6974f 0x2eae06082189753 0xe025d6c3af0841 0xc2c1c24baf861e) (w 0x128a5d8c34f137a 0x2ec45d648039006 0x27dc1b84bad937a 0xcac19488a093ef)) (q (w 0x2ed633381a49767 0xe023f9c7f50fe5 0xc3410c4bb78806 0xe1a5dcc41f070e) (w 0xb841a44bbb8606 0x2ec45478bac977b 0x141a5d6c34f06de 0x1d8c3914bbf8186))) (q (q (w 0x14402b80da9783 0x3c00381429787 0x2f1e02d8380978b 0x158a5e4c67d0ad1) (w 0xf8416a4bcb8c02 0x4645a64bcd87e2 0x105c5dd844e979f 0x2f4601885649777)) (q (w 0x2f4e448832d1281 0x287a5eac6790e8d 0x28f42154bd78e26 0x25b41e988d497b3) (w 0x2f76380868097b7 0x14144e24bdf8e8e 0x2d1e02b8b46938b 0x1caa599c0571665))))) (q (q (q (q (w 0x1abc37546b18d62 0x1b9e35786e68dd7 0x11ea24ac4590929 0x16344e7447b88ae) (w 0xac613c82b08e57 0x1b3a357c6af0dd1 0x9dc14c46ad8d5a 0xece3a083b28533)) (q (w 0x28a2367c58b1745 0x1aa435d46e984ee 0x1ae635486b88d77 0x119213ac275053d) (w 0x1154241429f88a6 0x119635586de88ab 0xa1a241c6ab0db9 0x9cc144428784e6))) (q (q (w 0xa2648c8a4884e7 0x219a36ec39115c9 0x178459846df84ae 0x219e5d88a8e8e83) (w 0x123bbc7770009 0x1e3c07640058eea 0x1dd63e582ca81db 0xb2a3c7c7cd0595)) (q (w 0x1f841d642cb8fa2 0x1f2e40584b0875b 0x12c23e6c80d0961 0x204c25847d19022) (w 0x12c640a84b08fc3 0x16da405c8250b6d 0x22043d645b7904e 0x3b644080ec8f5b)))) (q (q (q (w 0xeb2405c8811015 0x21d42db43ad90ea 0x1e2e42c878a8b6f 0x1eaa3d0c83d0f41) (w 0x1fd43c647ab8fea 0x1ee643787b88f1b 0x1dd23fac86f1091 0x21bc3e5477590de)) (q (w 0x1e3e438878e8f97 0x1eca3e6c8710f99 0x217c3dd47b390be 0x1fe642f87f88f77) (w 0xb2a002c84d0009 0x21343e842cb909a 0x1e1e41987868fa3 0x1fea3d7c8330f5d))) (q (q (w 0x20cc41647fb9066 0x1dde4198776901b 0x1eda3f0c8330fc1 0x1f9c3d247b78fce) (w 0x1efe3f387be8f4b 0x1e223c9c7e70f25 0x12e400c47898fce 0x116e22d80188973)) (q (w 0x6222bc4570031 0x12d400c445988b2 0x12f625e8018896b 0x623f3c9490031) (w 0x257400c481192b2 0x20564a580189027 0x62412c9510031 0x253400c4827916a)))))) (q (q (q (q (q (w 0x20ce44a8018905b 0x12fa00cc8d30031 0x240425f4017802e 0x3600684be907b) (w 0x20f2009c013097d 0x24143f344bf921e 0x204648a88108fcf 0x2052409c9191025)) (q (w 0x24344124815920e 0x209e4568826904b 0x20ca416c9091059 0x232c00c4833911a) (w 0x20f654983868033 0x255a424cb970e71 0x26a40068013002e 0x5a40af8456909b))) (q (q (w 0x4641e58a6890b3 0x5a40af895690bf 0xd36182834c90df 0x19aa438ca3d0851) (w 0x69c07648758a4a 0xcd419f8b8c81db 0x113a0d3c4510896 0x2f3419a8881882e)) (q (w 0x90c551488d834e 0x22d601c836c912b 0x155a465c5190949 0x1292469c18d15fa) (w 0xb9c5104901959a 0x1c8a487c74f0e96 0xcd416a49498b12 0x145c258494b867e)))) (q (q (q (w 0x1c0c2bf494d8a1e 0x42e085818c92a3 0x10b24acc61d0c99 0x1aac37a495d8656) (w 0x152c54449cf8d52 0x2172510c7250c72 0x5c407d4a298f46 0x49c0d783510a9a)) (q (w 0x26a44a588a29493 0x143ca4a699226 0x211435d400582b6 0x10641c1415b8fc2) (w 0x1552422c1790f2b 0x186c3264a898b96 0x2a4e20c88fe951f 0x61a566c5cb12b1))) (q (q (w 0x2b02572c103029e 0x2b3c3264afd8716 0x2e3636886f89663 0x2a3a5cbc27f06e5) (w 0x121c2554a8f8b9e 0x18ec31c884c9747 0x34009881297c3 0x17242ac4be3935a)) (q (w 0x2f9e05580da97cb 0x194a5f4c38b0705 0x47c0c445178a2e 0x2fae03a818a823f) (w 0x158a4ffc17713fd 0x18ec2c04bed8b0e 0xf1e1e3873497df 0x2fc60b8817712ad))))) (q (q (q (q (w 0x6325b0c17b16c1 0xd3c1b94bf381fa 0x2fde244857a97eb 0x2fe61a7838b06dd) (w 0x1ce25fdc6a90e61 0xf0c39a42d985b2 0x1ac089818c97fb 0x30061f68bf897ff)) (q (w 0x2b02601c7a310d9 0x17ba602c38b07da 0x1dc4415810301fe 0x2fb207fc80f0fa2) (w 0x1c143a54bed8a8a 0x1c72604c373180f 0x15142b34c039806 0x303603a84a29817))) (q (q (w 0x2fa2607c4070851 0xf422b4be9869e 0x304e03a818c9823 0x30561e184050851) (w 0xdca60bc2ab0711 0x40c2ac4c1981fa 0xb6616d82d89837 0x27ea16dc45d1815)) (q (w 0xaea60ec5450b0e 0x30860c68c1f9602 0xb6a611c80710d5 0x4f42b342db81fa) (w 0x9dc6084c258a8a 0x28f651e871c9823 0x5e41c44c27885a 0x30ae30b85809853)))) (q (q (q (w 0x11f46154c2d829a 0x10242154c2b829a 0x159426c8614985f 0x30c29480e09863) (w 0x1b8424685069867 0x1b8631d80c30a52 0x1cc261ac01708b1 0x26e40c54c37898e)) (q (w 0x303e1e18c0e9873 0x30ee18d83230fa5 0x194461eca770949 0x1d4438a8482987f) (w 0x10463f284108907 0x1f962158a670571 0x15f2620c3d311c1 0x5ec2bf4b6196c2))) (q (q (w 0x1fcc2144c438916 0x1e8c5f98c0a988b 0x194461f883f08ba 0x212c203848297e7) (w 0x10a2241c7cd0f52 0x6323e6c79d0fda 0x28043a8484b960e 0x17f44264a018856)) (q (w 0x1c9c3a64c478c22 0x1e7c40284a49893 0xfac09e8bf89897 0x313e3e282ba989b) (w 0x31461a282570899 0x2fde2c3854517ed 0x382629c47d0b01 0x1c9c3a44c55814e)))))))) (q (q (q (q (q (q (q (w 0x3166425842a98af 0x1f8262dc6291549 0x203a62ec6250c36 0x2f8a62fc6250c36) (w 0x158a5f1c9ad002e 0x62a630c5450b12 0x117461f4b019602 0x31963ce818298c7)) (q (w 0x319e1a0833705a9 0x31a60a6847d0b05 0x634635c9b90ca1 0x31be249857e98db) (w 0x6261ecc3d0c91 0x30d2638c13d027e 0x38261ac4850916 0x4ac22c4c738672))) (q (q (w 0x31de56c864e98eb 0x10b24e8c54513a1 0x2b5e1e886b715ae 0x15ea63cc4890b01) (w 0x31c263dc4850c76 0x23b45b64c718256 0x22d41b74c7d8af2 0x122c0bd8580916b)) (q (w 0x32062a6845a98ff 0x382641c0ad03e1 0x321e19c8c858182 0xdba5c4c41f1711) (w 0x2362644c13d15aa 0x2f406d4c8b821e 0x323e2068a00991b 0x13dc3574c918c52)))) (q (q (q (w 0xc7e18f8c2e9927 0x15ea60cc3bf1831 0xac0704c2f88fa 0x189c3284c9581c6) (w 0x32661508380992f 0x1ac264dc0f50389 0x165c3914c9d876e 0x328628c8648993f)) (q (w 0x1942651c9e910d5 0x19ca652c2410a36 0xc440664ca78a42 0x18c4654c2150426) (w 0x1d543914cab8976 0x13840f380b8995b 0x37407182e50066 0x79e32a8a3a8173))) (q (q (w 0x32b2172c7590e8d 0x3c04b44e18b52 0x220251dc1a30292 0x2e1c1f08bcd18ce) (w 0x157640f855c970f 0x1252657c16d033d 0x59c4fe4cb180a6 0x27043274cb38b22)) (q (w 0xe1402881a09383 0x32de0b6857c996b 0x1d22651cca30ca1 0x18a43a04cb98d92) (w 0x32ee364874e8e83 0x2e1a5e7c9e1179d 0x20c0d24b878eb6 0x3041084cbd825a))))) (q (q (q (q (w 0x33063ab8722997f 0x15fa661c5db1661 0x116a662c16d1482 0x147c56d4cc780fe) (w 0x13ec24a4cc9865e 0x15fc666c57d1997 0x58c0d14ccf8a9a 0x1d42668c07704a2)) (q (w 0x2b643294cd38da6 0x13c0d24cd58df2 0xb9c3a64cd7833e 0x336e066821899b3) (w 0x159a66ec33f088d 0x20c0cd467f8cfe 0xc0c06d4cdf825a 0xc4c5d74ce18182))) (q (q (w 0x338e09f8b3a975f 0x15a2672c5450afd 0x2f1c57c4ce788da 0x16c1584bc7869e) (w 0xf7c4a58aac99d3 0x2ab62a2856087bf 0x2cea1efc3df0dbd 0xfa454546df8272)) (q (w 0x95c4a584469517 0x2c862cc8b2099d7 0x286a673c59919cd 0x1c45d04ced8b0a) (w 0x33c620986e899df 0x2b02679c5090df1 0x18043a74cf199e2 0x2236137888c99eb)))) (q (q (q (w 0x33923efc3f50fbd 0x8240f54cf782f6 0xb6421642038406 0x1114336420987a2) (w 0xb6631985210cd6 0x158a222c5b30ab1 0x125267cc5610076 0x8dc3294cfb8cee)) (q (w 0xdbc1a88c1099fb 0x15745954cff86ea 0x4ec23785688abb 0x1d6429d86709a03) (w 0x32606482189a07 0x272259fc633167d 0x308c2504d058162 0x342608c835c9a0f))) (q (q (w 0x67a685c3f30e9d 0xfcc3a54d0d84a6 0x308e611871c9a1f 0x4b40f8802b0339) (w 0x344e29386729a23 0x34562be84fb0afd 0x27f268bc5890af9 0xe9464f49fd8b1e)) (q (w 0x157608c855c9a33 0x346e2b184d90ac9 0x1932618cc310ac5 0x8ac3264d1d8462) (w 0x3486194842a9a3f 0xd7a691c5ff0ad1 0x1742be4d258f06 0x123c2c04d278af6)))))) (q (q (q (q (q (w 0x349a695c1771a53 0x160a696c5450b12 0x16c2bf4d2f82ee 0x34ce127866e9a63) (w 0x15a4385874506dd 0x2ec10c4d359736 0x123c2c140bb8806 0x34e60988a249a6f)) (q (w 0x111a69dc5450b16 0xf641ae4d3d93aa 0x35061d8874a9a7f 0x1d3a6a1c7031a4d) (w 0x18d44ff4ba5974a 0x3516295866c93ff 0x158a6a3c2290851 0x1af462b4d498a92))) (q (q (w 0x18cc0b58d289a97 0x353617986ac9a53 0x19b26a7c54914ad 0x18bc5214d518c6e) (w 0x354e69384589487 0x15846aac7030e8d 0x12aa6abc4d109aa 0xf2c54f4d598116)) (q (w 0x35761d087229ab7 0x357e197851d0df1 0x1fb26b0c2f10d59 0xcac37c4d6394ea) (w 0x27ee2a689fa9acb 0x3926b3c13118c1 0x8f42144d69815a 0x1fc27a84aa9ad7)))) (q (q (q (w 0x15ea6b6c16b0b02 0x162c50d4d6f892a 0x11b45564a1b826e 0x35c62018388955b) (w 0x256a6b9c54b0af9 0x353a6bac9550e1e 0x1fc0d14d4f824a 0x32d26bcc1691aef)) (q (w 0x1c544ad4cb582d2 0x35d66ba868f129e 0x283a511ca230711 0x168c3914d7b8eb2) (w 0x35fe38583829afb 0xe126c0c6010ac1 0x4dc1b84d83854a 0xc401d81a09b0b))) (q (q (w 0x1440298cc49b0f 0x362e25b863c9b13 0x1d326c6c8630e39 0x24c0d14d8f8b92) (w 0x36463dd82748127 0x10a20dbc1b701f5 0x5c3f34d93879a 0x25e64bc8013001a)) (q (w 0x16042be84931901 0x181c05681ea9903 0x365e18486ae9b2b 0x2a72503c331140d) (w 0x2a762ed8a99044a 0xdc25dfc523177d 0x36661a78391027a 0x3122537c24314dd))))) (q (q (q (q (w 0x1dea624c2d507ce 0x1df26cdc1090236 0x290a6cec5490256 0x70a521c5f50a96) (w 0x14ac00943b5876a 0xebc16a4d9f8a42 0x1d2c3a382f11b43 0x1540b280ca9b47)) (q (w 0x32e5998395070e 0x369601a802b0585 0x294a6d3c3b50425 0x140c2c14a5387b2) (w 0x1602066c0cd091a 0x1a026d4c16d0b22 0x17fc2334dab8d96 0xb3416883fe88cf))) (q (q (w 0x1c54347890a87ff 0x1f340c3490b922e 0x1d423f856c8f9b 0x36b63148b308adb) (w 0x3166037832918b1 0x78e07181e301bd 0x2e6a6d7c6290c99 0x5b42bf4db18b46)) (q (w 0x242c38789109b67 0x24460bd8a109217 0x245a4e8c58713a1 0xa44602490b9216) (w 0x28461118428922f 0x2cc26dacc03030d 0x6326dbc5db044a 0x36240d14db980de)))) (q (q (q (w 0x36f638583709b77 0x36fe2a2858714ad 0x194a64fc3a1193d 0x17642ac4dc18bc2) (w 0x371628d86529b87 0x34f26e3c14d0b05 0x168452b4d3d84a6 0x372e3ac89c69b93)) (q (w 0x138228bc5d70a2d 0x18243a544e1873a 0x1f064fc87c09b9b 0x19d24fcc33316a1) (w 0x13142f74b5189ea 0x37461d28cc09b9f 0x374e3e287db06b5 0x27ea6eac5d91499))) (q (q (w 0x18145d249fb82c2 0x1f7440f8a98974b 0x15142c28bca8fbb 0x376630185629baf) (w 0x10e60d18439070d 0x2f1a6a6c4e31a99 0x151468b4bc78722 0x27fe2c689fe9a2f)) (q (w 0x353a556c5871559 0x16544fd4d4f8b42 0x355e2698d5693f7 0x3b26cac2651b29) (w 0x3c66740ed820a 0xc7e116831e999f 0x56a16cc58d05b1 0x8c4648415b8d52))))))) (q (q (q (q (q (q (w 0x22363ae888c9923 0x2b5a62cc23f18b1 0x1c04e4ad7864e 0x12cc2a0409b8136) (w 0x240a5409d8a86 0x178c61b4145828a 0xa2e1458c048297 0x15062e585d70961)) (q (w 0x1d3c60487030cfd 0x4f41fc860f0e96 0x2d8c53d88b68a87 0x29ee54385548cff) (w 0x2a1e14e8065056d 0x2872231c90b08c5 0x1d3a50ec7250bfa 0xe443914c0989b6))) (q (q (w 0x376e2d18d5c986f 0x267a6eec5370ce9 0x204a6efc7130e32 0x5226f0c16b02c2) (w 0x31d26f1c00f000e 0x9240e14c75827e 0x263a0e1c2190436 0x23fa10dc6290c46)) (q (w 0x86e10d88f30c42 0x379628f851b12d1 0x15625a8cb510cdd 0x18243a64de78e5e) (w 0x14bc30386709bd3 0xbe417f86f89bd7 0x37be2c28d809bdb 0x7b418882ef1b41)))) (q (q (q (w 0xbbe10a8a0903d6 0x368602d805f0b01 0x37c602780530b01 0x2d720d5c1ab0ea1) (w 0x9641094df38912 0x14c4293800c9beb 0x37e636487469bef 0x5546fdc2290315)) (q (w 0x1944262864c9bfb 0x28648580a09bff 0x1dea3b7c90b0edd 0x242c3b8477b9216) (w 0x1dde48587768ee3 0x1f523e9c90b0fa5 0x242c3e747d59216 0x1dd648587748f9f))) (q (q (w 0xb2a3c7c90b0f1d 0x242c00242cb9216 0x120e4858482800b 0x30ea3d4c90b0f51) (w 0x242c07f4c3b9216 0x242e4858d9a81ff 0x351a6cdc50b0f51 0x162c4c54d47881a)) (q (w 0x168c45d4e019186 0x22e2700ce010b12 0x255a701c9710b2e 0x20aa702c121025a) (w 0x1143bd4e078fa2 0x72408281fd03fe 0x1140ff4e09822e 0x242c0d6804583fa))))) (q (q (q (q (w 0x20a47048dcf0212 0x13ac25887cb0f4a 0x1aac32686511bfe 0x1fc44f487e90f5a) (w 0x1e962dc863c835b 0x380a414c7770fa5 0x25d26e7c71b1c02 0x38266308e038d1e)) (q (w 0x1724704868f1309 0x10a43f889e90c9a 0x18a4206823101fa 0x26ba704c7150e2e) (w 0x25ac28c8e0b8d1a 0x1fc44f486510d22 0x8c4704899f0852 0x1c3c38a8629081a))) (q (q (w 0x38262068231153e 0x2592706c115153d 0x120c28c868f0d42 0x13ac0d682c70592) (w 0x19343288dff0bb2 0x2a7c3f889e9159a 0x1c543a886ab0852 0x8c43148e091aea)) (q (w 0xb2424142c7881a 0x17642758519035a 0x2b3432686511bfe 0x27bc14087f113d2) (w 0x1a4c4938429153e 0xb1c4cf869112d6 0x1aac1188e091aea 0x1c54314840d0ea2)))) (q (q (q (w 0x311444241ad8e1e 0x6b6118840d035a 0x6aa163c58f1959 0x146437c42c98a32) (w 0x27be3bd84b08907 0x219642a88650e39 0x31162a681730af9 0x1d1a604c4d91811)) (q (w 0x1c444d14e098e0a 0xbc40f84e0f8e1e 0xe3c5d842f185e6 0x5ac6f8819c9c23) (w 0x5b41ca83829c27 0x5b45874e158e16 0x320424a8580961f 0xb3416883fc9c2f))) (q (q (w 0x296e2ca8a5a9c33 0x186630f8619101d 0x187e099838f1675 0x386e26f84d50cd9) (w 0x27ba684c3cb1a11 0x16842b449ef88be 0x2e0a70ec46f026a 0x34944364b838536)) (q (w 0x387e38789ac9a4b 0x26a2710c29b0d15 0x3f41af49a99c3e 0x34be2498d2e9c3f) (w 0x388e0d180ef0349 0x6224d6c7151359 0x1e8c0c44e25822a 0x15146b74e2790da)))))) (q (q (q (q (q (w 0x1adc3d44d6f9a5a 0xe0467483829c53 0x374e6e982ba99d3 0x266e4d6868f1335) (w 0x32ba02dc05b16dd 0x4940d049ad872a 0x3c422c4b6f82c2 0x2f6438e4caf8076)) (q (w 0x37be2a28dee97b3 0x38ae300854519f1 0x66a716ca410af9 0xf243ea4e2f82ce) (w 0x17645274e318782 0x100c0a683889c67 0x38de121842a9c6b 0xe1a71cc5d10e61))) (q (q (w 0x29042c14e3b82da 0x1d415d4e3d82f2 0x15fc658819c9c7f 0x34c602f8d309c83) (w 0x1252427c7d5109d 0x1b5c3d44e4380be 0x391e1ac842c9c8b 0x1dfa724c27f06c5)) (q (w 0x4c40cf4e4b822a 0x212e425842c9c9b 0x9540b38b851901 0x394603b81a29c9f) (w 0x394e2168a670575 0x125272acb291545 0x9fc3404e5780b2 0x396e1df835c9cb3)))) (q (q (q (w 0xa7a4cdc99b1351 0x2c924d4c77b0ffa 0x2c962a4835502de 0x144c25284c90ca5) (w 0x2cf62c68b3c9cbb 0x19b272fc0750949 0xcac2134e618a6e 0x399614182b69cc7)) (q (w 0x1ea4733c3c50e65 0x364e1218d929cd3 0x194a735c393089d 0x14dc2d64e6d8bae) (w 0x1bea737c6710cde 0x13b424e44c5898a 0x101c3e94e7189d2 0x10647354e738816))) (q (q (w 0x1d743048d0a9cd7 0x39de09d8b1e9ceb 0x1c7251eca3d084d 0x4d40d0487190e2) (w 0xc7c28887a89cf3 0x144628484aa863f 0x3932049c5950125 0xd545914e4d84be)) (q (w 0x2a664f08a989647 0x1be208dc11b0ee1 0x17b2277c4ef09d2 0x3fa2f6c7d11056) (w 0xbe413a40ff8b66 0x50a3e8c2b70576 0x20ae6008c050072 0x9d273dc06f0575))))) (q (q (q (q (w 0x1bcc4d24e7d858a 0x93413388f49cff 0x3a0e0d882109d03 0x11344878ab50711) (w 0x28da55ac99b0eba 0x1f3a51bc12f071e 0x28dc4724d919b22 0x105c13c82d49d0b)) (q (w 0x266c1c183850826 0x3a1674288c69d0f 0x3a2614083c906c5 0x1d4255acc071569) (w 0x2f40304e8b8db6 0x3a3e1ca819e9d1b 0x3a46192831d0f9d 0x3a4e2f185d1101d))) (q (q (w 0x3a5620284090f9d 0x23223dfc7bf04e9 0x24da47ec8fd0c12 0x2f7a74bc9b71802) (w 0x1af450783bf1c92 0x17b426784c49c93 0xe02262c4ef0b66 0xd8a267c27b04f2)) (q (w 0x1ed274cc28107aa 0xcac37d4e9b8ff6 0xb564cd82d49d3b 0x20f24eac99b13a9) (w 0x266c433483d9336 0xf9e4cd83e690cf 0x2b4a56ac99b15a9 0x266c5b24ad39336)))) (q (q (q (w 0x2dce4cd8b7296cb 0x2f32374c99b0dd1 0x266c53e4bcd9336 0x2eb64cd8bac94fb) (w 0x69a006c99b0019 0x266c48741a79336 0x252e4cd894a921f 0x5a009c99b0025)) (q (w 0x266c64440179336 0x319e4cd8c669913 0x30d25c3c99b170d 0x266c6754c359336) (w 0xf7e4cd83de99d7 0x33c2446c99b1119 0x266c6d14cf19336 0x281e4cd8a069b47))) (q (q (w 0x31226cfc99b1b3d 0x266c6fb4c499336 0xbbe4cd82ee9bef 0x194a4cdc99b1a79) (w 0xc642234d3d8476 0x3a860ba83869d3f 0x3400b80131049 0x236c12d88c89d47)) (q (w 0x9dc1b84e819d02 0x11744244ea584f6 0x3a9e1f08a069093 0x281a502c2531409) (w 0x3aa6228844b0826 0xf845e68a071101 0x369c10c48819d52 0xfa755c163018e))))))))) (q (q (q (q (q (q (q (q (w 0xf243e94ead814e 0x4544994eaf8782 0x46445849339182 0x1bd2458c8cf1152) (w 0xf243d44eb185fe 0x281412488ea9d67 0x2ac0d882d4940b 0x3ad61f381f103da)) (q (w 0x3ade20f841d05a9 0x1442735cea71cd5 0x14460c6865100c6 0x1d2a177c1af05dd) (w 0x4e44134ea794fa 0xb5275cc8a9024e 0x176c4724ebb8826 0x9dc60289149d7b))) (q (q (w 0x96c7358ea8922b 0x5741774e6b8eba 0x3aee20b8eba85df 0x2b026bcc5a71af1) (w 0x11844f74ac194fa 0x5bc0ba882c93df 0x40c089877a9d7f 0xbbe00a82ee9d83)) (q (w 0x3b0e3ac85250ce1 0x2ae675b8ab905a9 0x1132762cbcd0895 0xcc45b24ec798ce) (w 0x255a754cea916e6 0x230a764c17502de 0x1be2765c8e1021e 0x43c4634ad995b2)))) (q (q (q (w 0x3a1c5d64ecd91ca 0x268a767c34f13ee 0x5a40a14ed18e32 0x3732769c0ef000e) (w 0x58c4ab4dcd8eaa 0x17dc426415d82ba 0x149c298884c82c7 0x37161228dc49dab)) (q (w 0x3b5e3ac853b0ce9 0x3b0a76cc6371099 0x1b8c37f4edb8c6e 0x3b7603e89568dc7) (w 0xdd276fc6c905a9 0x2172770c12f15aa 0x1ad47144ee38fe6 0x17dc30380169c53))) (q (q (w 0x3b9e771842a9dcb 0x13ae37d84eb0de9 0x128a625cc4b0315 0x18246994ee9900a) (w 0x3aa61338ea89a67 0x255a0b1c60702c5 0x14ac4264eeb835e 0x34763118d1c9ddb)) (q (w 0x1162664c2451991 0x1c5449f4eef96ce 0x2642779c9451de3 0x17443d44ef58e2a) (w 0x147c3294ef78bc6 0x1dc474a4ef98482 0x1c4197884a9d2b 0x3bf64518efb847e))))) (q (q (q (q (w 0x192277fc41f0711 0x19d24f2c55913ca 0xe4c7544f018a5e 0x3c0e57087849d53) (w 0x1e6c782ca2b1a11 0x3c260af83849e0f 0x2132740ce810895 0x334a785c5f50c0a)) (q (w 0x2a744704cd3881a 0x396e5158e5a9e1b 0x2392787c4e11321 0xc144874f118232) (w 0x29ee22e8a7a9e27 0x88278ac0731741 0x1a3c7684f178a36 0x3c6e42b84829e33))) (q (q (w 0x26e478ec2411b71 0x2232557c241155e 0x240e03a8b631206 0x69c22783e11295) (w 0x622227c41904ae 0x133c7624c1f983e 0x27be22989ee9d8b 0xb5278fc7171e31)) (q (w 0x31416a4b8f971e 0x3c8e78f8bd69e43 0x319a792cbcd0899 0x1c5c4b74d4b9a96) (w 0x94c0b28bba9e4f 0x74c05180a09e53 0xe241558b8e8143 0x2e3e1c98e6a8147)))) (q (q (q (w 0xd8a735c9d51d8d 0x17f43a54ae195c2 0x28e75b80a29d8f 0x7c40d980b51099) (w 0x8d446d4f2b83da 0x3cbe75b82189e5b 0xd22798c39d0e45 0x3cce07280dd060e)) (q (w 0x2ce279aceb71079 0x8fc6104b39873a 0x1c9c76f4f3780de 0x1b1c30887469dbf) (w 0x3cee38b8b769e73 0x31b279ec7191339 0x2baa79fc24300ea 0x3c0c0c64aeb8486))) (q (q (w 0x3d0613280e29e07 0x3d0e2d482610ce9 0xf9c3a58edf0e9d 0x3d1638c88f69dbf) (w 0x3a727a3c3af07f9 0xaac77f4f498d66 0x1d411a884a9e97 0x11fc34789a29097)) (q (w 0x3d360348ac488ff 0x232a7a7c3211d5d 0x182476f4aa99552 0x391636a8e449ea3) (w 0x184429680ad09c9 0x10b27a9c6c708d2 0x3d5e1228f5593da 0x1aba577c12d15dd)))))) (q (q (q (q (q (w 0x170c0e24d519aa2 0x3d6e52c84269eb3 0x2c3a6f9c58d1be5 0xd3c30f4b0f8b16) (w 0x38ae2c28e2a8c3f 0x2dba502c1c71409 0x10c46784b6f8b16 0x114e22984628863)) (q (w 0x2202231c5891add 0x3a9443348818726 0x33c631a8e4e90cf 0x38a26b7c00f1d55) (w 0x1aac7224e298d52 0x2eb67528bac9c8b 0x21fa262c9cf0989 0xe2c21849cf8eaa))) (q (q (w 0x33c62c88cf08863 0xbba6b7c4bb1add 0x169465642ef8242 0x8fc038818c995b) (w 0x32b61cb8cac9c9f 0x3b62755c7050711 0x2eac55c4ed98c62 0xa6c5114bab9d6e)) (q (w 0x3d7611a81869447 0x2e1a427c84f08c9 0x21640d14b87872a 0x1c0434084a908e2) (w 0x3aec37486c90e92 0xe54228844b0826 0x8f412188a888e3 0x216655482ba8953)))) (q (q (q (w 0x22da554c0830339 0x93c3384ae395c6 0x3d8629386709ebf 0x327b1c6db1401) (w 0xc843ea4f658d9a 0x1c241c14f67864e 0x3dae0dc85c69ed3 0x1d2a7b6c1751025)) (q (w 0x3d8c3e94f6f8e02 0x3d3c1e083c91ce6 0x3dc611488fa9ec7 0x19425c4c70b1711) (w 0x15245124ad995b2 0xe5c6604f738252 0x3dd61cb89ce9983 0x55432889b9030d))) (q (q (w 0x183c6854f778c46 0x1e1e3c387d29a17 0x31b603a851918d9 0x243a7bcc0390ad1) (w 0x2ca27bdc44d066a 0x300c0c64b2980ea 0x2f327bec0751807 0xf0461d4f7f8182)) (q (w 0x2e265c485669f03 0xb527c1c94b01c1 0x1d644cb4f858556 0x10a47a7842a9f0f) (w 0x37727c4ce731e9f 0x23b479a45998b32 0x29c09d81f09bbb 0x81c6fb80dc9e6b))))) (q (q (q (q (w 0x30c10c42078366 0x3aea7c6c6371f17 0x3c4c2284f8f8d92 0xb2c20844518896) (w 0x104618282d48597 0x2a7a789c7a31625 0x3ba43cf4f91881a 0x3ba672780710a3a)) (q (w 0x8d47ae8e350851 0x3d761938e729c6b 0x3e4e300860911ad 0x81e053824f040d) (w 0x3d762148f5d0859 0x3e247ae82c51d5d 0x3e261a98388858b 0x255a58ac1291629))) (q (q (w 0x149c4bc4f958252 0xd8c16b842c9f2f 0x1b9434542d78792 0x340e12c8d029f33) (w 0x38227cdc3290575 0x5c22b46fd8dfa 0x11e423984bf0026 0x3e7e13384509f3b)) (q (w 0x7c405381af0fcd 0x146465147e783da 0x1d747404ca38e3a 0x1d747cf4e818c82) (w 0x391c15d4f9f87e6 0x10a42038c3a9c8f 0x283400b4fa1885a 0x1fcc3e48e46941b)))) (q (q (q (w 0x3e8e1cb84509c8f 0x372635cc6b0315 0x1f3a7d2c0370062 0x1e4408e4fa78502) (w 0x3ad208ecd750ede 0xcac7aa47918496 0x14140304eb58a32 0xd32030c4910d16)) (q (w 0x2f406e434d96aa 0x3b760448edc8923 0x39aa7aacebb1079 0x1d2c3a787270d86) (w 0xaec53283629cd7 0x67c03180fd14cb 0x151c2b04fa98346 0xa1a7d6c5f91f57))) (q (q (w 0x93473540218042 0x1c44b54e6b8c1e 0x168c6e84faf9146 0x1b0c17186fe9ba3) (w 0x116c0a085669f63 0x12fc00b800d0026 0x25ba7d9c6c71f3a 0x3ed647f88c70ada)) (q (w 0x434570cae10319 0x28c42514fb78796 0x2f3463386e29463 0x1d46fe46e387c2) (w 0x14843354c6792d6 0x3eee07781409f73 0x1c8a7dec5a31e61 0x2f547d64723872e))))))) (q (q (q (q (q (q (w 0x35546c04bd58e4a 0x35563008f9d1f66 0x4c7d6c4bf08b5 0x3dcc73b87031e72) (w 0x18047ce8d551b02 0x2e1e1368b869aab 0x39aa6c0c0590431 0x144c30c4e6b87e6)) (q (w 0x177c32946198c9a 0xc6c2154f738a26 0x3e6e0398f9a8637 0xb5218dc40b0635) (w 0xe5479443398672 0x11b42d085609e53 0x3efe15783809f67 0x17ba180c3010595))) (q (q (w 0x1ac0854e079c0e 0x1ae0358b128217 0xf3e1e783230859 0x9fc34086770d4d) (w 0x1bec15d845d0d66 0x125c19680730442 0x3f06387896e8443 0x3f0e472822511fd)) (q (w 0x39fe35486ab1cfd 0x128c24e801f053d 0x444080877a9f8b 0x3f2638a88be9f8f) (w 0x3db27e5ceaf184d 0x1c5c4d14f6d82de 0x3f3e135866c9f9b 0x231a7e8c0350531)))) (q (q (q (w 0x5d41c44fd38f2e 0x2f342198c989fab 0xf2c5084c998e16 0x39861328e609423) (w 0x3f5273dc32d1cf5 0x1c3c4cb4fd5855e 0xa5c23c86809faf 0x1d4c3ad89429fb3)) (q (w 0x3f6e20387a88ea7 0x3f7611e82451111 0x1f143f88a231695 0x288e195879f0f42) (w 0x26964d285191cfd 0x39e273fce43070d 0x15c45204e798116 0x1e8c723818c8ae3))) (q (q (w 0x15142c2857a9fbf 0x1c5434789989fc3 0x3f8c38789a69fc7 0x8647bf8c509fc7) (w 0x1c3c4d54f7f8832 0x3f9e0bc8f8c9fcb 0x2f027f1cfe31355 0x3fa62c78bc1872e)) (q (w 0x16ba7f5cf9d0ac1 0xe5c3ca4fed8a8a 0x3fbe08a81868f2b 0x203c74985d50239) (w 0xe2208ecd750ee2 0x132c35c4ff182da 0x3fce1a783848997 0x15f42bf863b0929))))) (q (q (q (q (w 0xec40ea81bc9feb 0x35cc3a5820101ea 0x19bc39281d59486 0x372c29e4ff78bea) (w 0x3fe67fb898a9b97 0x12ec6e54ffb9e46 0x1a8439285f5096e 0x9643358ffb1ffb)) (q (w 0x263a7fdc5f50cde 0x1c4c6b98fff8e1e 0x17d433782011ff6 0x8045218ffe8403) (w 0x6f2100cffb0e26 0x3c8c7ff42d385a6 0x3ff2800cff71ff7 0x1fcc6a34ffd8a76))) (q (q (w 0x263c36986f310ba 0x9bc347893d130a 0x1acc7fe853d1312 0x22ec3a58747077e) (w 0x12ec7fb898b11e6 0x14243378725096e 0x3c8c10085f50cd6 0x7544c54201a002)) (q (w 0x19bc39282010d42 0x7568008f230bea 0x400479186a11ff1 0x12ec0ea826b1b96) (w 0x19ac3378725096e 0x1c4c49e41d58bea 0x372e38789808403 0x128a7fbc71312e1)))) (q (q (q (w 0x1e8c403818b18d2 0x1dea634c86d10d6 0x3fe6258814f02a6 0x3ffa7fec7111309) (w 0x7546e587130b0a 0x400e1c98a38a003 0x39ba3c3c7870149 0x9f4386500584b2)) (q (w 0x8a4445427d84f6 0x89c4485007847e 0x3a5a475d00711d6 0xb4a74bc72d0e1e) (w 0x17c1c442d3802a 0x35066a081bca013 0x305c16a500b8e4a 0xfc43a54c179d76))) (q (q (w 0x3e42c18495182e 0x402c00780f50376 0x12ec12d826705a6 0x152c3928a430bea) (w 0x1d7431781d50b1a 0x3e460b849485a7 0x3e625d800f0376 0x3e40de83b11569)) (q (w 0x1c942ba8df91d76 0x1d7452181d50b1a 0x350207cc62f0bea 0x1c9407c858302e6) (w 0x18bc2fa854b1486 0x252c79240f98eba 0x1bf41c441bb8182 0x8640dd853d1666)))))) (q (q (q (q (q (w 0x12ec0dc841902f2 0x343c07c41b9896e 0x163452187250372 0x17d43ae867103aa) (w 0x152c392827d0c5e 0x19ec16140f985a6 0x6e4040817c8373 0xa8451c838106aa)) (q (w 0x1d1c2198441179a 0x1f5c0c140818e96 0x1bc7fe8f55029a 0x22ec4c58921021a) (w 0x286449788d91136 0x204656826f043a 0xefc07c825b04da 0x17d43ae874b07e2))) (q (q (w 0x632040cf230e4a 0x1d2c1df81838fae 0x22ec4b0810d00e2 0x286449788d91136) (w 0x1d7439280f90bea 0x3c8c136826f043a 0x244c38989068377 0x3e40dd8cad0102)) (q (w 0x20421e874a8103 0x2063ae87250bea 0xe5c0ddc70f1315 0x3ffa0dec0f9131e) (w 0x8cc0c1427d81f2 0x22ec1df88b105a7 0x13843a589710cfe 0x9f44c589cf195a)))) (q (q (q (w 0x24840de888d1136 0x241c49788d91102 0x1d7439285f51432 0x26d2040c08101f2) (w 0x6f64cf80f98e2a 0x17d46878f230101 0x112a040c75d0e4a 0xe2c1f682931d76)) (q (w 0x281c224427d980a 0x10f655983808763 0x3aec2248d4b0696 0xd3c1f6875d0526) (w 0x24541c5888d180a 0x12142bd434b8e5a 0x38ac0a08bca8dfb 0x12fa48ac5450b0a))) (q (q (w 0xfcc1338c0916a2 0x16146f789150c02 0x1d7400a8907120a 0x2f7c1f88fd0939f) (w 0x11a436384e50e9e 0x3ee2234c75d0a56 0xe5c5a74a198c66 0x25c46e5897d1487)) (q (w 0x35525efcf230eba 0x16147158b610c66 0x354a687c98b0a8a 0x35543198fe1188a) (w 0x35062a285851c56 0x35047ba8fff1a1d 0x273c5ef875d0102 0x2f7e79180810696))))) (q (q (q (q (w 0x343c4e78d411ffd 0x3c8c040875d122e 0x25f248bcf7517be 0xe4c16389cf9b96) (w 0x20ac0b98e869a1f 0x25c2145c34f0516 0x3c8c5ef89171a1e 0xa2e1c9828a9057)) (q (w 0xe0c07d84130381 0x245e1aa854d02e6 0x195422c8f650e9d 0x1634395857d0afe) (w 0x15f43328cba97bf 0x2f7c32d8e430c66 0x196e3ae88810102 0x10cc32d87031971))) (q (q (w 0x360c1c18e87070a 0x2e3c48b88811222 0x2041c9875d1d52 0x10cc51c8bcc8cb7) (w 0x2e443a54a398726 0x1c143858a3903ce 0x79e3ae88810cb6 0xe4c1a9837d0761)) (q (w 0x11241de8a0686fb 0x6fc1c987491f1e 0xdf40408b8f1d52 0x369417a437d8eba) (w 0x1cfc2bd8459051a 0xa3638186550cca 0x21341d8c70f17c5 0xdfc1468cba8cb7)))) (q (q (q (w 0x1c9c50384491d76 0x1d74440839306fa 0x3aa41c9891702f6 0x79c0408b8f0eba) (w 0x13fc27e8316851b 0x19942bd8459001a 0x321bec6050caa 0x15ec33584f309aa)) (q (w 0x195638788a686ff 0x3ebc32a80711f81 0x18cc363800c8cab 0x12d432d437f86fe) (w 0xdf4163837f0972 0x25604a81b886ff 0x6e61ae870f126d 0x12042e980ed13dd))) (q (q (w 0x2e842738ae90142 0x1b1c4d7800d0a3a 0x25ac349899f0d3e 0x24d44ed88e11146) (w 0x201404a81b912aa 0x1e643cf87a71456 0x163432a81850f36 0xe041be8e0906fe)) (q (w 0x2f3464c82f70542 0xa341df84330882 0x245c0f3814d02f6 0x8741458145119e) (w 0x3aa45c78881111a 0x2043ae84230c82 0xb1c4158fe30aa2 0x1c3c48c40958726)))))))) (q (q (q (q (q (q (q (w 0x254076c9130143 0x231a04ac393058e 0x13f437f41b98e1e 0xa2e0dc88c283cf) (w 0x2561c98095058e 0x3c8c4c786a30375 0x233c1694095812a 0xfcc1f688d9125e)) (q (w 0x301a0ddcf23077e 0x2acc22583810cca 0x243a146c75d082e 0x1d742248ec50cca) (w 0x1d7465d428d851a 0x1e6c4f08be506fb 0x6ec1468ebb031a 0x32b4481888d1136))) (q (q (w 0x1c8c04a88bb1242 0x3c8c48383970eba 0x3004497428d9056 0xdfe79180fd022a) (w 0xe4e21d8c571295 0xa34219cfff1315 0x20ac79188bb06fe 0x23cc20c8e80851b)) (q (w 0x226c11382330376 0x32b41cb888d1206 0x24841468ffb1316 0x20ac79189071176) (w 0x3e8c47d41bb812a 0x874113823311fa 0x2f3420c875d0e5a 0x1d747a8428d882e)))) (q (q (q (w 0x2f341be8eba86ff 0x163437e437d882e 0x2a6c49a443b8c66 0x1d24380834b0d02) (w 0x1724469845d0d92 0x6343cd8a2b06fa 0xa34521837f1d96 0x6ec04a882b0eba)) (q (w 0x1bc20b8bcd1d76 0xdf63ae8a42851b 0x8cc1bfcb050319 0x1bc2e4860911c2) (w 0x1b445ce4441822a 0x147460686f708fa 0xb6415c896b0536 0x1b1c4d7884d065a))) (q (q (w 0x1d3c7b78a0f0d66 0x28ac037835d077e 0x20143e2875d022a 0x2ad216cc44110ae) (w 0x8cc0a688e107e6 0x1e7c0c68189043a 0x1bc040875d05b2 0x24d42208115051a)) (q (w 0x2540dd837d0716 0x2ccc75542d99056 0x19c410c874b09f2 0x23ec470863507e6) (w 0x8741138233029a 0xb643cd818d0312 0xe2c49a81150882 0xa34037882b0eba))))) (q (q (q (q (w 0x89e0dd837d1146 0x1124382843d121d 0x1bc16942d98e96 0x1bc1f6893480df) (w 0x238476582d9077e 0xdf4415875d1f3e 0x24d2037c28d0376 0x89c03784410696)) (q (w 0xdf445180951056 0x1bfc353406f8376 0x10bc7558c17061e 0x1d1c1f083f1179a) (w 0x1b1c3a783931c12 0x18cc2c68573109a 0x2543ae86710cea 0x22340408ed504de))) (q (q (w 0x6ec1be891300de 0x1d408a837e844f 0x23ec20c8fe6851b 0x16344b5828d043e) (w 0x3c2c47086330ce6 0x24d411385c90c12 0x9bc4468ed50716 0x20ac040875d00de)) (q (w 0x249c0dd837d1226 0x230c0dd837d012a 0x19c2037c1bb06fa 0x5e464d42278c6a) (w 0x3aec0a38ab503da 0x20425f8017001a 0x2541a581bb0aa2 0x1b2436382671056)))) (q (q (q (w 0xfcc3a587271cea 0xcc05b428d8eba 0x5e464d81ef03da 0x19c429384f30b06) (w 0x1c0c393828d0c66 0x99c3a586c70d92 0x2043ae83f31cea 0xdec22840b78376)) (q (w 0x160c707868b04f2 0xa367b7874b0e06 0x19dc34582791f09 0xf841f88e0f04f3) (w 0x19c427b84f3051a 0x6ec319806f0eba 0x2bd433f891c851b 0x15640e680d285a7))) (q (q (w 0x28ac4f0878b06ba 0x14740c6879b0f3e 0x26c45d488a70cfe 0x231c49588e512de) (w 0x9bc707868d0e1e 0x22c4037828d043a 0x20ac04a834b016e 0x1d3c72d879a839b)) (q (w 0x19fc363818d051b 0x1c3c463892b17c6 0x239411988a685b3 0x22c438782d9118e) (w 0xfc42b98c1685b3 0x382433a867107c2 0x2f8c36385310e9e 0x1d743878e0f1232)))))) (q (q (q (q (q (w 0x9bc03781bb0102 0x2043ae81cd05b2 0x2541a580b700de 0x2dc0a28e971056) (w 0x2541a5806f0aa2 0x3e3445340b79056 0x63410f823311fe 0x2f8c41080750f46)) (q (w 0x1c3c2ac88e512de 0x8ce387892a839b 0x1db4472821f11fd 0x9be0a681790e1e) (w 0x208403a821f1555 0x1564472896f11fe 0x73420c82d98e1e 0x6ec040823304de))) (q (q (w 0x22c430285c900de 0x2541a580b70c12 0x96c16c41cd9056 0x22c40dc81cd0466) (w 0xd2c05b85c90c12 0x2de415806f012a 0x2c0a0e6c60508d1 0x163450c872b0b92)) (q (w 0xd2c45881cd0762 0x6ec04a80810eba 0x874037882b016e 0x18cc653409584ce) (w 0x2dd41d881cd8b1a 0x1634040875d012a 0x6e403781bb016e 0x2dec483406f80de)))) (q (q (q (w 0x2eec0b68432812b 0x13843ae8471179a 0x1bc2d3826d072a 0xe5479180951e46) (w 0x3c8c483409580de 0x2eec0b6863e816f 0x14f45d28bcd1e52 0x1d743378b510cea)) (q (w 0x2e1c04a826d0102 0x2060378395111a 0x16440ddcf230865 0x20603784e10102) (w 0x20405bcb7b016d 0x6ea040c06f072a 0x9f212dc06f09c2 0x9b43ae8395016e))) (q (q (w 0x2e1451d426f80de 0x96c2c8816d1d1e 0x2dc440888d04de 0x25404086010c12) (w 0x1d74037826d072a 0x13cc009849480df 0x256707899e8103 0x15ea05bc70f1269)) (q (w 0x37ba12dc45908b6 0x4c00b84bf08ae 0x9be2988df712f2 0x75213ec6331a25) (w 0x1d461c41d58c5e 0x15fc2df863c85b3 0x5cc22b430f8b02 0xf644e9434b82f6))))) (q (q (q (q (w 0xc8c1e88e5286fb 0x3b241c443938486 0x18e45aa43b1869e 0xd4c503842087c3) (w 0xfb61c38385060a 0x1582217c76b0e9d 0x33b221ecf9d0bfe 0x5cc07d4441827a)) (q (w 0x15ea224c54d06aa 0x147411044578e16 0x11a631890008443 0x11c63ea88470d75) (w 0x6b225fc3cb0359 0xf3421344e7879a 0x15ce38a897489ef 0x18fe34785bf9302))) (q (q (w 0x5f2225cb650895 0x1d84391465581de 0x199611f8b348cb7 0x6340a680fd10cd) (w 0x39641b146f78316 0x1d761ce8b7a8dfb 0x244c3ae8719120d 0x1a3c486475d915a)) (q (w 0x18aa3aec9130eba 0x332c2bf462b9062 0x162c2a2816d161e 0x1e6636386808edb) (w 0x46a3d3c6071a89 0x2843ae411b8212 0x32a427f82128ebb 0x1c5448c482b8b02)))) (q (q (q (w 0x192430b857a9063 0x14646e0484788fa 0x223630b8c2e9103 0x1252456c4950b05) (w 0x189c32448cf89e6 0x120e773848291a7 0xcac5638d630855 0x317473948fd8486)) (q (w 0x9ec63883709207 0x2dea13dc2770022 0x2e7c605490f872a 0x20920c0c0fd0302) (w 0x1ad439849178e2a 0x24be3698c908d6b 0x2092424c8491519 0xcac61048319062))) (q (q (w 0x134c33749358486 0x30240f2867493a7 0x54347883093b7 0x19ba418c0110016) (w 0x10b2503c62f0be6 0x36e251cc32f047e 0x180c2204a3b847e 0x5e420c83888883)) (q (w 0x20c405089569487 0x2e00a800b0022 0x2eaa008c5371679 0x163c2bd401582f2) (w 0x20c638789568143 0x28fe2c88167147d 0x38243a78f4b07cd 0x2a6e2cb8f30951b))))))) (q (q (q (q (q (q (w 0x36ca35ac5e30d69 0x1dda555c45b08b2 0x20c2081c1030226 0x16242b248318d1e) (w 0x20c64188916956b 0x192248bc0751c49 0x20c44094b038bb2 0x209438a88129063)) (q (w 0x2dd65d78278904b 0xbc434082e916d1 0x6a617081a896d3 0x2dee31b82551add) (w 0x349a5c3c6331a4d 0x171400b4b8f8c5e 0x2e4633b848d0e1a 0xece1b383b30d01))) (q (q (w 0x2e766ce85490771 0xec64898eb70761 0x1d43cf832b189d 0x1a344b58c67135e) (w 0x287c4c54b9f8d22 0x1ef473e8272943f 0x5443b787770f62 0x6340c58047004a)) (q (w 0xcac03a8b4b0576 0x54609a8564804b 0x12423b7c13706dd 0x125c5bb47b180f6) (w 0x1cdc530895c8f7b 0xdd25d0c3d3046a 0x91459a4bdf9702 0xca4116842c966b)))) (q (q (q (w 0x149c2988be2980f 0x30be2ec89b6982f 0xe846ed867d1a69 0x1c2c5ef4c4f8b46) (w 0x168c1d0876f18af 0x110c33387688edf 0x1524409869b19ae 0x19f46d844438b46)) (q (w 0x313c1d082970886 0x168c5e4876f1bb6 0xe8649b89810f2e 0x26d2221c291126d) (w 0x1c644c7476f8d1e 0x19f42b28545189f 0x313a638c36b18cf 0x268c6388c918b12))) (q (q (w 0xe123b7c9b50ede 0xd9440982af1eda 0xd96095813f06d2 0x268c1b28391144d) (w 0x2c0415d43659922 0x144c2ee8652944f 0x31ae03a8c6a9603 0x146449581550456)) (q (w 0x268c34a89971362 0x32441b288ff0436 0x16244b78997131e 0xd96463859f0b36) (w 0x268a62bcc5706dd 0x185c63646958d2a 0x204c4d880fd1a5a 0xa5c34d8bdf16ee))))) (q (q (q (q (w 0x2f7e50a898f0a8a 0x24d47bb8a931289 0x24ac5bb80750a32 0x1a6c4d84c71936a) (w 0x3f45e38c711923 0xd3c36e836f1026 0x24ac463827f17be 0x1dbc55b8a1506ca)) (q (w 0x26d449b83a10886 0x4f462b4ab79302 0x8dc4a288e5073e 0xd944638ab70486) (w 0x24dc1d084430ede 0x21fa55bc981136a 0x2f221cfc39f0ec6 0x8d44728603027a))) (q (q (w 0x2dda5e4c39f128a 0x1fb43e182bb00ea 0x204c5e384030856 0xcac4a2892b0dba) (w 0x285443f875f1362 0x9fc1c889451256 0x2adc4cb839f1792 0x231c221876f06ca)) (q (w 0x26044da89370742 0xcac1e68dd286cb 0x1d544a289b1136e 0x29921cfc7630ebe) (w 0x26dc4d883cd0656 0x33d434d83a1928a 0xe82221c59b0e46 0x110c3b1875f0eaa)))) (q (q (q (w 0xe414c82ed05d2 0x24ac1ab827f01fa 0xbb603a839e85d3 0x23941cfc2351f6d) (w 0x251433e85690c06 0x1d417482ed0e46 0x2ddc2cd892b04fe 0xf6452842e9918e)) (q (w 0xe864ae8ade85db 0x2f8a221c69d1361 0x18342bf8d1709f6 0x62c472814d0bf6) (w 0x1dbe2a28243073e 0x26c428c88471589 0x20d43b789450cb6 0x1d42e4879b1002))) (q (q (w 0x387c5c0476f8a8a 0xf3453f47c384fe 0xe7c472860f136e 0x1dbc51587c2873f) (w 0x25bc495827f0a8a 0xba44cb88c70f7a 0x17241cf476f936a 0x33a42b68a92873f)) (q (w 0xa6434782cd1346 0x297a423c3971256 0x3ed46748381049a 0x1a3c14a89a31d76) (w 0x211c1cb892b1232 0x29fc1df83d911ca 0x1f0c391870b13be 0x9fc515839f128a)))))) (q (q (q (q (q (w 0x24ac03a85c906ae 0x265c46387bd12de 0x1dbc4c789b505d2 0x26c423f8ac4852b) (w 0x1864329439f8cb6 0x2c4c08081570ee2 0x2514121818d0316 0x1e6c4008835073e)) (q (w 0x26ac3b7898f052a 0x24ac03a85c912b6 0x265c46387bd12de 0x25120abc9b505d2) (w 0xe43858935108e 0x19f42b4856101fa 0xd5c495807504fe 0xa5646382e9132e))) (q (q (w 0x263c2a2867d0ac1 0x55e0ab89b5052a 0x2b8214ac03d1ef1 0x3242174c243079a) (w 0x26d4350896f02ae 0x39427c80da82af 0xcd45b2439f84c6 0x1624791898e88ff)) (q (w 0xbb20abc9b502ae 0x3f409888e50bc2 0x319c4d142ed84fe 0x26dc17685a30d1e) (w 0x1d8c6be42ed9ba2 0xbb44cb4619874a 0x347447f42ed8c32 0x1fc44f48165128a)))) (q (q (q (w 0x183c47283cb0742 0x251437687690e5a 0xe8610e85c90c82 0xe844d887190d29) (w 0x6842a28d7d131e 0xf414a8565034a 0xe862d18135005e 0x2e043858cb516d9)) (q (w 0xe8434789190512 0x18662d1892b05da 0x28ac3f5895d1921 0x4c447283cb06c6) (w 0x8744a2892b01fa 0x1a56176827f0c32 0xcac47283cb1f51 0x18644d882890262))) (q (q (w 0x1a542d1827f0d36 0xbb449589450742 0x186631c8d728743 0x1a5628d89eb1669) (w 0xa521d0c39d0741 0xa5609a802f176a 0x9542b08b551afd 0xa641448fa90cce)) (q (w 0xf344d8832b052a 0xe744db875f0cfa 0xd5c13f84e11f7a 0xbb44a285a31256) (w 0x13da144c3a1132e 0xa240ab42958656 0x2ad20abc6a3136a 0xa262a2803d0072))))) (q (q (q (q (w 0x26044da815706c9 0x3a1c1a982d482af 0xd96389898e85db 0x119c2f9843b17c5) (w 0x383a1d0c5870a8a 0x1c740ab443b98de 0x1444616818688cf 0xd7c7e944f7846e)) (q (w 0x26046df80fd04fe 0x204c24584f68a23 0x24dc09e812b11ca 0x14441d089971c3e) (w 0x21ac3d1878313d2 0x161c13f846710da 0xe407e8aad08da 0x3a7a1d0c9811b7e))) (q (q (w 0x23fc4a282bb13aa 0x87410f82350f92 0x24642338f7d10da 0x25bc03a815704fe) (w 0xdac49588e50742 0xa44149813d06d2 0x119a1b5c0fd1302 0xdac49b84f79a4a)) (q (w 0xdae07e827f118e 0x3f41b584f70f2d 0x162c5c0436b84fe 0x13de4c0836b0a8a) (w 0x15fc2dc84fb1f39 0x26c2288c5451902 0x24641a546679946 0x15141b58565007a)))) (q (q (q (w 0x14042c047239302 0x144470744fd89fa 0x15942b1803d0e46 0xdac4c085451232) (w 0x30c58e403d82ae 0x18342fd8be30c76 0x239447f88a7128a 0x8dc11582410486)) (q (w 0x265c27b88c7043a 0x19f4605803d0b0a 0x26a2391c36b1302 0x12840c5802701d2) (w 0x11f403a8f7d150e 0x185c34f85831256 0x2a8c32685131362 0x1f2440389e90ca6))) (q (q (w 0x119c436886b0f46 0x25bc2a2827f12b6 0x55c27b88c70742 0x172401e8585132e) (w 0xdac4c0867d1816 0x1d463440278e46 0x24ac38e85190c2e 0x1a3434989b10cce)) (q (w 0x3a401389a281d3 0xe844b785450e46 0x265c0ab84f7118e 0x9e4c0803d0b0a) (w 0x3a21b5c71102ad 0x268c0bc88ff0456 0x16144cb802706d6 0x25bc27b88c7007a)))))))))) (q (q (q (q (q (q (w 0x26042a281570742 0x18342fd800c804f 0x3a62468b5a807b 0xdae2a2862f0af9) (w 0x7121d0c5ff1e01 0x1adc39b44678b7a 0x9c1b243db87b6 0x924177402782ae)) (q (w 0x7ac4f181f082af 0xd96261829e85df 0x3762261c3951b75 0xec0f844f78262) (w 0x1c04340847b006e 0x18bc6b946678e9a 0x14943af866a8cfb 0x1c8e31c8f9c8a4b))) (q (q (w 0x23920a8c46f02a1 0x1334229446f8262 0x155c60d806500ea 0x207c085818d03a6) (w 0x114e08787a10f02 0xe601c80f308b1 0xa622abc6351c2d 0x1a3c4d04737937e)) (q (w 0x1dbe1168d208ebf 0x18523cbc1610afd 0x24da3dec4b30976 0x121400647c38e2a) (w 0x3bc6df4847986a 0x24662398d2290ff 0x19ac0c784f30b01 0x34120c7c63316a2)))) (q (q (q (w 0x24c249ac4b70c0e 0x6723e1c7c30d1e 0xc5406749a9825a 0x26fe2068a629357) (w 0x321a4f1c6d91ded 0x5c412d49eb8a66 0x50212dcc8102ee 0x19e46854141800e)) (q (w 0x29962f38ba094c7 0x2e4a538c22914e1 0x124c67b4a7f82f2 0x17645408648950f) (w 0x2ad65948aa29503 0x1e52391c63b0e45 0xc9437d479582f2 0x2dcc23f81a6956f))) (q (q (w 0x1c342e286b0834f 0x104c7c443b98772 0xcdc5e68d4a8827 0x15f42e0870c866f) (w 0x1c32079c0ef01e6 0x15942dd851101ee 0x19dc2a280f30ac6 0x3e742b240f78012)) (q (w 0x14460bc858288ff 0x1dc2282c5051355 0x8524d5c06d00ce 0x84a562c179049a) (w 0x15142bd4adf817a 0x1d6c19b4ae18b12 0x18a41158650866f 0x2ca603f84aa963b))))) (q (q (q (q (w 0x2efa59ac08b198d 0x12cc6c54b5b89fa 0x20f666e883c96e7 0x2c623580b109c9) (w 0x124222fc45f15fd 0x92c00a4aff80ee 0x18942858648802b 0x2e8614782c29727)) (q (w 0x2ed61aa81730709 0x15fa5dfc13517a1 0x29e25e4c54500a6 0x15fc2be847d0c2e) (w 0x2f3630e87a894f3 0x34b468b80ef08b1 0x18a468f4bd195c2 0x2de3e180b697bf))) (q (q (w 0x5023e1c0530921 0x1fe414f4141801e 0x2f8e05e80e0853f 0xcd44a58b651591) (w 0x306e23c8c0a9593 0x318205bc0b7126d 0x15142c48cf917a2 0x30b62858c96926f)) (q (w 0x158a54cca991069 0xc4c3574c359c02 0x24096893498af 0x137423d493584c2) (w 0x4bc45b4037806e 0xe0226ec92d11aa 0x59c4eb492d8e0a 0xebc171841093af)))) (q (q (q (w 0x15fc2538cb0875f 0x14b43d844119a2a 0x252c20a8e828a5b 0x1b4471044158496) (w 0x319e1958d650572 0x2302169c2d30311 0x3a52634c8af0442 0xc8c638c14f02a6)) (q (w 0x1fcc3d1842d0316 0x8a438e887110da 0x53c0a987709933 0x99430185988ee3) (w 0x17c425785ea8b33 0x153e2a78a54895f 0x26ba2f5c3130711 0x250c461892714ca))) (q (q (w 0x260a2f8c97d11c2 0x26da52ac9970e2e 0x341c38e4a658e1e 0x1b1c3584c9b80ea) (w 0x26c2653c4b7076e 0x32b64d78ca98e1e 0x32b2658c3690891 0x2a5a656c68d0d1e)) (q (w 0x11dc3cc4a978a96 0x6e23ccc297001a 0x3f0465cc2331936 0xefc4e688e09977) (w 0x109c10e823511f6 0x20243f9842b14e2 0x25ac19580750942 0x250c4da88c3124e)))))) (q (q (q (q (q (w 0x273622e80371976 0xcac5388a671c7d 0x230c493896b11f6 0x2242533c943136a) (w 0x142419584e5015a 0x3d0265dcc0d1c7e 0x8844434cc78a62 0x32ec4474ccb915e)) (q (w 0x332c57a84a30a3a 0x24e43b788ee9977 0x331c65d8897123a 0x1fcc3e4880710ae) (w 0x1c74436886b10d2 0x704308842f14ce 0x3adc16a877d0622 0xa4c1b383690dd2))) (q (q (w 0xedc4e6868104fe 0x1c3436380990806 0x5c1c5838f0712 0x20c45da81730a9a) (w 0xd3c33b8a970f32 0x2c349868f0d22 0x124c344847d0d1a 0x28e2188ccad091a)) (q (w 0x2bf21b3ca3b1832 0xd9c49c836987d6 0x1e8c3e48e7b04fe 0x247438e886d0fe6) (w 0x128a1dbc34f116e 0x147433f89cd9846 0x22bc57a89cc9833 0xede1db851d1832)))) (q (q (q (w 0x9fc1b483671285 0x1fcc3d187c90576 0xcb428e84a31012 0x230c493896b1f5e) (w 0x3bba1b3c34f076e 0xda61a78bb50dbe 0x1c321dbc139007d 0x5cc2a68389194e)) (q (w 0x1a046a683b71062 0x11743e482bb04fe 0xcac38e8c9b10da 0x223c44888870cfe) (w 0x26c1b388971146 0x1a3c348834f0cee 0xe2c249847d0d26 0x1a34005868906d2))) (q (q (w 0x1c340da86b08137 0x5cc2a681270efa 0x25120dac34f0cee 0x2736438877d8e1e) (w 0x25ac4a188fd1329 0x8744e688c3124e 0x3adc0e289c91b2a 0x71605684b70806)) (q (w 0x272406b80d9062d 0xf8c26f81c51852 0x1a041df83f515aa 0x11dc09c83b706e6) (w 0x2b40da8459052e 0x19dc1b4838b0136 0x1a4c3478691069e 0x1a24343847d0016))))) (q (q (q (q (w 0x26ca04dc4b70926 0x21cc46240d78be2 0x87438e8db510c6 0xf4c75c40d98d66) (w 0x3640c388c51166 0x22da06cc0fd043a 0x36479982d31996 0x1e8c3e4880710ae)) (q (w 0x1c74436886b10d2 0xdcc07e802d01ae 0x1acc6a686cb09aa 0xa5c23b86810766) (w 0x5cc2bc84590e1a 0xe041c4838b029a 0x1a3c348834f0cee 0x1a24346800b0d26))) (q (q (w 0x32b4188809b0926 0x22dc634888681b3 0x1c3c5b1892a836b 0x3ccc0da88eb1806) (w 0x21b43e480fd005a 0x21a442b886b100e 0x2d641b941c58e3a 0x15dc3358271038a)) (q (w 0x1d9c2a6856f08b6 0x329c06b8eb70e1a 0x353436584df09aa 0xd3c33b86b30cf6) (w 0x2c349868f0d22 0xc4404d84930d1a 0x1a0204dc0d9195a 0x1c320e2c29708ee)))) (q (q (q (w 0x714418854d193a 0x124c1a786770136 0x26e06c8311096e 0xa4c36580b305e9) (w 0x10c45da8eef15a6 0xd3c1c584171d76 0x2c06c809b0167 0x3584340409b8d12)) (q (w 0xa5c59d88b50076 0xd3c33b8bb51dde 0x366344868d0016 0x228c4a18ecb1df5) (w 0x33ba0e2c8c312d6 0x22cc49c8891100e 0x71438e887110d6 0x38d20e2c21d04b2))) (q (q (w 0x22dc49c88d515c6 0x1fcc3d18807093a 0x9c638e886d10d6 0x2384765832b1095) (w 0x230c493896b1286 0x19c4284827105a7 0xd3c5aa83f5038a 0x7162018767077e)) (q (w 0x224c4458af51931 0x228c4478891110e 0x7ac1328367112e 0x16bc0e28eb70802) (w 0x3f8c00583790afa 0xe2c3bf0716 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25994340227052891329839108),(5,163),(6,119860593524869),(8,68010194889099754821902481),(9,119860593524871),(10,67103315863271821324558481),(11,119860593524883),(12,702641815212294172),(16,1315075283132653581),(18,3300891424410898137691506626188913539752919065),(19,11073994836),(27,116561655931021),(28,7342610376390283010182),(30,995412629462950021),(34,86441664369572614550798343),(45,7969822193993922060423),(48,69823804943402543954854023),(53,10330415394599735599109),(55,16980385985),(64,8486484173537817460935),(72,65289410679057909309161617),(73,64987179224159200287596694),(74,16644882534),(77,69823399137572364247015576),(78,1080987069898621072),(80,9187491980683735875782),(81,5071174386037148789159835049631894),(88,71334740861516989435453573),(89,532376181683642209031819673762),(91,1474612),(92,66800826099900788803485832),(93,8191075032088661450767),(100,67103020796438582157107350),(101,7600927857560291246223),(102,571993285661066193087746924678),(107,41875712499081854620463583428963401836),(108,76170849999869775246196917),(116,8523409190731657134287),(118,2031779),(121,68312389455026564260602003),(123,69823546729544850930417811),(124,16643981415),(127,168797668190788820784223236571619326476292),(129,14942245541958624911366),(133,10330361346456203501573),(141,14647097636781151133702),(142,20771337599837721755763337266649415684),(143,46528578005512307081399403127746134020),(160,810733705035423879),(162,954862087519273109),(165,1711436583582441549),(168,7969952822025367265413),(171,8191345248066774179987),(173,37480722203628425615786028),(174,9150301217023463555192),(177,9150598491985956544632),(192,6653175108602654943965477024768021),(193,2213847997219260760072),(199,633893310309008311802536599705),(211,77378373727300121684844689),(212,124257968726189),(213,38387564232372776082063408),(214,4685909879624235917343),(218,61151141169391593414573376895668322328),(219,66196437058138960729112723),(220,10201538584),(221,2031830),(222,16644882552),(225,4503234731298638596562915014361230),(226,2102864860788475247216232907420718447209136927792057861733265518747091206141708748008720114941956),(230,9445746393866841956512),(234,9445872500154771898583),(241,62870636581021727692275848),(243,77380144848943670346965168),(256,117660630065216),(257,67405731727066671241920652),(259,557121078272726585324201902213),(260,114859759342597481028755488),(269,117658348167263),(272,61151141169391593414429231465720258577),(275,77379554481079565960872095),(281,11275280424),(301,69823657410009289765150852),(311,626465669999504546960073957460),(312,2230335886289547767385331951042343551902449724),(313,1315079681447600132),(314,1324114368627269638),(316,1071983718196265132),(317,959367887847710748),(318,77379554463065167384281233),(323,1315075283132653572),(324,1121514519010779269),(325,16644243480),(326,84936484700433901674733588),(330,96718677764131257546350633),(332,810742502202318980),(335,1787975236655292420),(344,1035923583082487942),(354,1000352270494138392211066626080),(355,1139547610023649464),(356,314470926191611300160465256496),(357,38085074311363110877102110),(361,41210124826672878120181412424571330620),(362,102266259734690),(363,96725429056282854917668884),(364,13023730101353877544982),(365,990910129816248341),(370,9335178533710866424028),(372,309514328670786163637647212552),(374,7121271970452378763414),(375,5111711971772587458231506138464396),(376,8744747577974843482260),(384,38085258972461381533925406),(391,67707815860246259181011094),(392,9335092951022684397749),(397,11806488200064071442464),(399,3568263527607189246879915393821370851401130001),(411,1139543209829343394),(412,8892168410377017901201),(421,968382232652865668),(422,8855301951524279926928),(434,1459212464192790532),(437,8302021240249378316438),(446,1387177408263856153),(447,3394583733124747919368),(457,309514328670750137590145556488),(463,62569032400989367489888392),(464,77380144799408472895103136),(467,833250051756654632),(470,1878035133500973082),(471,105016045478050),(472,74960079312172097733689464),(474,981889732597473426),(476,1135031365005623451),(477,1711436585461260333),(483,1711436584052023325),(487,11806208965891655467037),(493,14020088508101261893661),(495,77378373727300121617735825),(496,8228234263403240612013),(499,1139514621251829917),(502,55617118610874642581405846),(511,1135012671898681519),(520,8486475169637499846793),(521,106115422797974),(522,477898356109135971996419629198),(535,626472622134718654160500687036),(537,16644751446),(540,636366469308216617326641070216),(541,7969961829221199306873),(542,68010121106633660036661453),(544,1013428127954018461),(545,13489913968),(546,1531276106215890964),(548,118207835963539),(549,633883637795502612615481524381),(551,77380587377133458239512721),(552,633901772789642016570379354272),(553,1062180362136924143384868921369),(554,12027736550504854511622),(555,999917878962077875),(556,896305396087570564),(557,950348591616016516),(559,1531277205324800073),(561,75264118773201901591314632),(562,13503584176538181550126),(563,995397782834733202),(564,77380587521267887567216724),(567,959350843269693468),(568,37480722275684918933962796),(573,954875284611965060),(575,8043753310768959438996),(577,279807697917532493240246599712),(584,62870046294216368882516103),(586,1035941177416278150),(596,702645111263600673),(599,12839492374438441811996),(600,15053020595190753755202),(602,923326993851793540),(604,932334193106534532),(606,986377388634980484),(607,4685909879623765975069),(609,65289927228424369822941319),(610,7464233777429254097189286195888156),(613,1639371844329447468),(615,12752191651),(622,7379368705414207340568),(624,139104932864153),(627,4686035998006323879967),(629,1657386792527716400),(631,1657386791655301168),(635,8302007727800892760217),(638,1076479072627450006),(642,131402243891334),(648,999917328870719647),(651,12987016787981436035104),(658,75264524615086170844102863),(662,61964864567030737729060999),(672,123314344747336099095494722),(673,1153060607123431581),(679,1017935026518900883),(683,37388918914301631638082117830479757444),(686,3394583752918306299933),(694,31133418915280303409061913),(696,977399330800861350),(697,126458065313876),(716,9445746392766927315089),(725,977365239832690760),(731,1878052727834763290),(735,15436775508),(757,1076458179221831830),(758,2515281263158786803703400460992540),(780,986407080079646870),(783,12147957893),(789,2150173131189928875084353894891550),(790,2555846082063747991168796903096350),(799,16711843924),(810,7895918115861831000198),(813,136905372664001),(818,11806208974137992618001),(819,42041622560122124155982251498614816925),(830,1013430327178879126),(831,900803498021822473),(842,240188175608732311526922518545),(854,1135039063399170220),(855,131957436039342),(856,138555311210682),(858,1711436585461522509),(860,1639371844329504812),(861,1639378441399271468),(871,968391031027835033),(878,136901815607429),(879,828761849185149061),(880,8892371093253319286929),(881,5192923329041194462796328870584482),(883,131957436235950),(884,105015844151461),(885,131407076245678),(891,84631596590082113220583432),(894,93095995991450509312958484),(913,1004420928699408543),(917,1013428127551529110),(923,445709195115306919975552450692),(925,9482765988852080984242),(926,9482765988851342614706),(928,4686035998005518393373),(937,1157564208629350464),(942,1335320),(943,138555176222822),(950,8486470664937689784454),(951,11806208975237504294929),(952,14647012049144898576388),(953,563000535318700052),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,12885893184),(959,229252201357332),(960,3514653),(961,3547445),(962,1387155418501259289),(963,262466260059102798556430442500),(964,3350797),(965,3481873),(966,3547409),(967,1769972931565568044),(968,626464157218677831915835392145),(969,3350805),(970,1121514517668708511),(971,7969961829224420679827),(972,9335070434673412186245),(974,3449113),(976,3514649),(977,3547417),(978,1008928926910234782),(979,68010268680581851062206621),(980,262470492037476332793191841836),(981,3547421),(982,3383583),(983,3318049),(984,62871558931741709610090631),(985,3252517),(987,3350821),(988,3186983),(989,3252519),(990,1135030266232430748),(991,1842028325774876678),(992,163281033789460),(993,62871485144765414771884167),(994,3481897),(996,3547433),(997,14352044320389790793794),(998,19647332235236435579551764),(999,1783483730447679532),(1000,89471357796387604540751878),(1001,1819512527466643500),(1002,1842030525603495980),(1003,154485410668564),(1004,3121461),(1006,1391665616876118045),(1007,101167217877149),(1008,14942340130748496445506),(1010,19647332181198188725927944),(1011,36558070220434978329843901458767986772),(1017,3547457),(1018,3187055),(1020,3252549),(1021,3318085),(1025,1661872247864344584),(1026,3481929),(1027,3514697),(1029,1860038329325281306),(1030,3318109),(1031,14610298737421724516418),(1032,1134987379439861884),(1033,80273342496894),(1034,963850593599782998),(1036,229254349103124),(1037,3449173),(1039,3514709),(1041,3416445),(1042,126453636186244),(1043,684627416702812184),(1044,262463237744553761983627837444),(1045,4503229787093308596941964618891398),(1046,1008886589873487968),(1048,9798992004),(1049,657604719426961424),(1053,29319845686888028388589600),(1054,571986635831251618766458634385),(1058,968380035106226335),(1059,8043748802220925706402),(1060,1032556849055537519418724229180),(1061,180758892994059742028555821076),(1062,1117012568181407864),(1063,311994441502579288907440308268),(1067,3481969),(1068,279803768023152502811975254024),(1071,3136239255646682480669),(1074,3022969),(1075,828761847910023316),(1079,1116976830361927800),(1080,544971293200973856),(1082,77380144799411771899838671),(1087,968391031363133587),(1088,106390084321065883868069917),(1094,972895731105652807),(1098,106389641527147772022104089),(1110,569519521387309359252768997510),(1112,810733705034899477),(1114,846777897163571333),(1125,12101573072442572177416),(1127,1035942826683719814),(1129,12986944727638283509791),(1139,711649014467035166),(1141,864777999537676313),(1142,12349366422),(1152,29319845686892426971840520),(1153,2576128492272046993798201755557932),(1157,15089819494550180372486),(1159,118210453332121),(1160,968375086901174407),(1162,626465669888815059372287918226),(1163,84627943648308485461057558),(1164,1013428677710028948),(1174,138001461477542),(1175,38387564200849226951163935),(1177,8855247886883912065045),(1178,8301958157964865118341),(1179,9187478468785342161058),(1188,1153058408234655928),(1189,869296994543485073),(1190,123314603042287727034376258),(1192,1130522268155822230),(1195,1116972980930379896),(1196,12986944727639021322271),(1198,11806425149670160670752),(1212,981901280825409620),(1229,477901681466873220910678270105),(1234,1657456611449118793),(1236,65287897924442826694787205),(1237,14647043593583743614985),(1238,7969961819876021706900),(1244,2892057),(1245,29319919527889374464344072),(1246,104465954152598),(1247,38388006873149807557607455),(1248,14056855885013754445856),(1249,4612172460519766851616),(1250,131401304367238),(1251,1153060609606951132),(1252,544759509646406076895413289100),(1253,3383679),(1255,16644735060),(1256,968391031363379333),(1257,77379554490087315038904480),(1258,869299742987010207),(1259,65289927228437564365152392),(1260,8117540287063797440665),(1261,42540427871886548373969314170944069781),(1262,176475173322772),(1263,1157494381789249600),(1264,3416405),(1265,172884213875458018691234231915361341915180),(1266,3579091739247865626644),(1267,83570937364504),(1268,3514721),(1269,72845344585069535083765900),(1270,1445708813008764960),(1271,262470492295739760873408970758),(1272,11400380605617169367072),(1273,15827743316089871400992),(1274,15348127970173423058976),(1275,828761849185280148),(1276,62870599741582824055120008),(1277,1040449724912705683),(1278,9187491976835109216406),(1279,1013428127148531847),(1280,38387453479834795660148768),(1281,9334908288592877338778),(1282,725165861937610782),(1283,77379554476576516559511712),(1284,67101249760377172994998414),(1285,66498484090646673965162650),(1286,75566055071188231870718099),(1287,1153060609002799292),(1288,11806208975238309601309),(1289,846777897163399315),(1290,959370087072440467),(1291,7933005284632488460420),(1292,77379554481080116186833097),(1293,990910129817165977),(1294,1153060607526084765),(1295,16644751480),(1296,1139531116677685405),(1297,5699797850618992513014803787415577),(1298,9335025395928627650708),(1299,14508622630536774728990728),(1300,3023129),(1301,3416373),(1302,9445872508950931939516),(1303,9445872508949925167261),(1304,24181209932196912868540424),(1305,2793781),(1306,29319845709414272392757277),(1307,139100368904345),(1308,11806425149670160539665),(1309,10330469437794794242065),(1310,544971293200973872),(1311,1013428126947205273),(1312,116010826121366),(1313,968380034703474847),(1314,57429880105953286979477646),(1315,77380587521269540660576461),(1316,968373436358566035),(1317,671105070129446965),(1318,563000534983155732),(1319,4612100396326712680473),(1320,4612100382582011887636),(1321,1711436584387518493),(1322,15034138720),(1323,972894631594893460),(1324,176475643224084),(1325,64987179116064012466552977),(1326,136901614051380),(1327,7121289990348647751840),(1328,3121473),(1329,9445872493556225548445),(1330,16912449657),(1331,5030532815755966576412156826099748),(1332,9150454357554480742416),(1333,1017933926738911410),(1334,544758907139085310978716827701),(1335,711652310518341665),(1336,11806488200064138469401),(1337,11806488217657465503775),(1338,3449161),(1339,2892105),(1340,4381532852079793514974106658013192),(1341,7268431542941894909960),(1342,1139514621721690274),(1343,1013431976379195551),(1344,4612122919273994256444),(1345,4612122918174146920480),(1346,101167217803412),(1347,1040450275608535175),(1348,1531277205727518788),(1349,869295895300423853),(1350,5192923327529852774855759541543062),(1351,12987079838376621506589),(1352,1139511872942481555),(1353,106115690905630),(1354,1139511872942481541),(1355,1139534965237276850),(1356,1589824000480419869),(1357,140754200223897),(1358,3579091735397427044381),(1359,2398355985748044546068),(1360,1531274456545533977),(1361,12987016787981905764384),(1362,4612122919274463854624),(1363,4612172442924828983328),(1364,65287897906426778783719557),(1365,65289927088808932613865604),(1366,120960709206217),(1367,34155733495824480477544465),(1368,58033088484009311853781017),(1369,9445602263833815408807),(1370,279803768724151291762180300820),(1371,13577312604387119833129),(1372,549697972062271710891632468118),(1373,1261090910939324436),(1374,1711436584052170821),(1375,277331515939624790701357154348),(1376,9334881263145949888674),(1377,1950085029682266120),(1378,67103315957862806662127770),(1379,99136086609449551411879961),(1380,4462608011159476633745091311313036),(1381,136901345706132),(1382,12986944727088862855199),(1383,194069977014292),(1384,1261096408027660296),(1385,869298644079460514),(1386,851279847053607069),(1387,4612194975767178092576),(1388,34156213124710336557350944),(1389,34156139337732942207516704),(1390,1589814653826416708),(1391,67101286662872519467475079),(1392,1121518367436087494),(1394,10330559504839942021139),(1395,7379454324941129851014),(1396,198092471764557110219083251720),(1397,279803768023161519357078741012),(1398,900799097895395409),(1399,66497856775238581711151237),(1400,136901815607460),(1401,1139548159443697837),(1402,756683907134595081),(1403,29319845686869884097691656),(1404,136901949825174),(1405,864776896871931929),(1406,106115490029732),(1407,62870046294220767264604295),(1408,12987070831176427577376),(1409,12987070831177568526416),(1410,154487558414356),(1411,2629913),(1412,1445673074249875476),(1413,3579091735397427052573),(1414,117658214195228),(1415,122060220833945),(1416,1445673074249875464),(1417,10330415389651463372805),(1418,66498779238544706425299091),(1419,62870636653085369849487502),(1420,72845455256526777146785932),(1421,154489773064252),(1422,12987079838375883300889),(1423,990910679572709509),(1424,1013430876733325513),(1425,7748348669620493910163),(1426,117108659953811),(1427,16913186940),(1428,65289669010057028514816135),(1429,235299515310100),(1430,66499000599473590939918484),(1431,68725181423645),(1432,3579091739247865233428),(1433,113260906021007),(1434,7785431311701242953865),(1435,7084252354570109820981),(1436,9187451414198470516872),(1437,828761849185075333),(1438,68010194889103605864071327),(1439,68010194893611054185111712),(1440,19647258394216945212899348),(1441,972895731307806868),(1442,11806479192864883712025),(1443,113260906135695),(1444,22064667280066536146149396),(1445,10920801280799883444249),(1446,1531292598487195668),(1447,1153058408905760952),(1448,9445746396616225054880),(1449,8855301951524280008862),(1450,105565935476894),(1451,1121520016703365304),(1453,4503229787095042780060267526144145),(1454,1013430327178879174),(1455,118761685827731),(1456,74961592143371466978656376),(1457,900799093062967305),(1458,869298643609600157),(1459,109413756452999),(1460,68312426258419626032734356),(1461,569517707998579925212902785177),(1462,69521019982594984262156422),(1463,7933059319581075726472),(1464,65288783476258500376731781),(1465,123160269267102),(1466,69822771831168721529200812),(1467,16711139400),(1468,77379554463065167451390111),(1469,8301967165713808564359),(1470,77380144799408473029337248),(1471,77379554476576516559077533),(1472,972894631594598548),(1473,1071983720074371111),(1474,7969822190145161576581),(1475,8302007728900404797575),(1476,571994796929120273702052946068),(1477,8707854109071897624645),(1478,1657456062095818800),(1479,8302021240249378291847),(1480,571993285661201328016884719763),(1481,12987079838376689000521),(1482,846777897163235461),(1483,846776247694557221),(1484,8855473099851636269140),(1485,7969952822025031950489),(1486,8338887690853832376467),(1487,5030609546274748725490140601114649),(1488,6789194547778630762632),(1489,65289669037080275546341511),(1490,77380587521266241387331744),(1491,1040432680938946695),(1492,1080943083862237225),(1493,549697367230418014353709252753),(1494,864792295672823956),(1495,131403989008559),(1496,101167217893526),(1497,1080943079768596521),(1498,118209849376915),(1499,101167016493119),(1500,8191183127276483240086),(1501,9445602261634188050582),(1502,8855301943827497287845),(1503,7969952822022145908869),(1504,136904298922177),(1505,6494006103054195196039),(1506,954848893111279751),(1507,136901949825159),(1508,7969961830870466764935),(1509,9335065929974743187604),(1510,17614238573113873849913672600012554271),(1511,1878069769794920477),(1512,75263823593770421912248452),(1513,8855301925678172479529),(1514,9445872497405992829141),(1515,2031703),(1516,544971293200875552),(1517,9298059818841827450941),(1518,138004548583588),(1519,12987079838376688607257),(1520,9150589481488032718968),(1521,62870636594538024132509831),(1522,186931808477204),(1523,53199119357155448965939336),(1524,106115624247446),(1525,10330505466592283009046),(1526,990910129817329812),(1527,7969961827575153287318),(1528,9150553421901131186296),(1529,36558131129541748269041708643156959240),(1530,103366241058964),(1531,1040453574143418569),(1532,106115490029716),(1533,208915598762076),(1534,1711436584052072507),(1535,10330559509787811454981),(1536,139101174407316),(1537,544953148775759880),(1538,139101174407332),(1539,11806208974137992667153),(1540,1153060606586691772),(1541,990910129817288852),(1542,12101424440460527869977),(1543,11806488233050628382752),(1544,108312969494662),(1545,10330505466592283009044),(1546,11806479192865621934111),(1547,1013429776952729726),(1549,990910129816895621),(1550,1040449725718405270),(1551,14508622630532926236950536),(1552,14508622630536774728974344),(1554,8117535783463230546077),(1555,544971293066657824),(1556,968378385436033183),(1557,972895723387936791),(1558,12986944720490987782175),(1559,1134976381840236629),(1560,623989487689483388551901184148),(1561,72845418376549429549342860),(1562,66498779337617298539855896),(1563,140754200232117),(1564,1589788262325731336),(1565,14905446628855839596585),(1566,29319919527915765965029384),(1567,29319919473868721810046984),(1568,9150287690829337731133),(1569,972895731106521223),(1570,122060287959187),(1571,9335169515514481582200),(1572,76473265944715673285705885),(1573,24181209923189713613799432),(1574,117110941851805),(1575,14362329191),(1576,77380144655278989489987729),(1577,999917878961684551),(1578,62870636594536924620898437),(1579,131957436039359),(1580,2398355975300804935697),(1581,38388006895682649101434911),(1582,122408425186410819356295234),(1583,119688342092277903713206338),(1584,1121517267924459668),(1585,59543175707753136844439560),(1586,15532302638996890222600),(1587,61150491971345420812094130642745630728),(1589,240188780329932554224498057238),(1590,279803768797938268057018507284),(1591,8523368657784918950023),(1592,2150098845719631791801134525636612),(1593,72845455265533976401526924),(1594,7859209291242790887558),(1595,13614134027244725207072),(1596,8523395679932774949014),(1597,7969961829225025052831),(1598,69521167678161807784345734),(1599,999917878962102407),(1600,69823657410009289765077124),(1601,66498484090639526938181777),(1602,62870636662092569238446220),(1603,72845455265533977341075596),(1604,64382089111547529435299997),(1605,7895909072374262341653),(1606,53198639737299335484866695),(1607,38387453479834794720493599),(1608,16711139440),(1609,131957436063918),(1610,7674638256168252850309),(1611,12986944721041146249247),(1613,4464440867097980248089),(1615,1153058408234393753),(1616,12987016787982040137801),(1617,4464621025928227135520),(1618,12986944728737324933137),(1619,138004615766207),(1620,16107118704),(1621,557139212270719285252192338054),(1622,1892464),(1623,7342691439533838475398),(1624,7932933217143047274643),(1625,1013428127752511641),(1626,7969822200040766210183),(1627,999917878962176153),(1628,6198790622435122659396),(1630,65288783381671362860032133),(1631,57430433512784046031290513),(1632,139104932790465),(1633,3579091735396017741844),(1634,7969961822626411495577),(1636,4169450602750603173905),(1638,569517707998579934010404946054),(1639,8486475169636828758163),(1640,7969822189595405721735),(1641,115457101755155197461012511),(1642,34156213124709237045723168),(1643,7969822190145161560199),(1644,9335178522162772713645),(1645,4503205020737253030085446568378502),(1647,55616491367525793297211525),(1648,52896666541324006669254792),(1649,959367887847833733),(1650,972895731307823254),(1651,1013430876733251732),(1653,477902286077402023408285507729),(1656,69823768085953089964859545),(1657,1657439569421647920),(1658,9445872506202488479932),(1659,972895731307823239),(1660,990910679573217413),(1661,1022430378534166662),(1662,12986944727638283100185),(1663,7268863942938726662278),(1664,8117540287063193264261),(1665,76473450434700800018342033),(1668,1387155418836803613),(1669,9445872506201683009693),(1670,65289115531152180200521876),(1672,544758906216522944908151144581),(1674,972895731106570390),(1675,1121518367436087446),(1676,1153058408234492057),(1677,972894631594926228),(1682,207261498900500),(1683,999917878962176135),(1684,8302007728900203028615),(1685,8191327264457945768071),(1686,1121518367436087431),(1687,8523395679382683246727),(1688,972895731106242695),(1689,77380587521269540660175005),(1691,8191322758109539254407),(1692,9335025395928627650713),(1693,1139528917520195737),(1694,12986944727638283100177),(1695,1387177408263856148),(1697,1130525566757953671),(1699,11806488200064943775769),(1700,990910679572709523),(1702,138554573168781),(1703,117111478493331),(1704,4868370108225374207125945769525407),(1707,9445872495206566863053),(1708,65289669010057028514816133),(1709,2398355981898344538132),(1710,1153058408301502617),(1711,13577312605486161862673),(1712,1135039063399170237),(1714,13577312605486631624745),(1715,9187469458837173674137),(1716,62871706577752443885592712),(1717,11806353092076257116189),(1718,534855084371945943980223701127),(1720,97867676172351),(1721,999919528296767638),(1722,67),(1723,65289410679057909309161607),(1724,8301940157860208124039),(1725,1139543211977179324),(1728,67102725648525156399890567),(1729,1040432680939102358),(1730,7859141737249454194841),(1731,7969880750134456926341),(1732,7969961814927749488775),(1734,3407993),(1735,1139548160517439581),(1736,32040297616812779986280454),(1737,96718677692073663508422681),(1738,8301958157414907936913),(1739,131957436039345),(1740,1121513417351659677),(1741,17614238560735380151456110419145769004),(1742,959366236768223379),(1743,1013429776953188487),(1744,999917878961823879),(1745,77380587633858430155210914),(1747,4503234731599910820776388678795406),(1748,1013431976379072665),(1749,1017926228882333860),(1750,38386973855492673059938324),(1751,12987079838376688615455),(1754,544953148775776276),(1755,3579091735395950632980),(1758,950360688592978068),(1759,118211795820692),(1761,1531292599292960788),(1762,12986944727637813633041),(1763,999917328870719511),(1764,959382182840967316),(1765,14228070484),(1766,9335178538108174434461),(1767,1121515609998917656),(1768,1139547609218162841),(1770,4612122914324513988628),(1771,1139534415213011092),(1774,1040432680536367254),(1775,16644882519),(1776,968358042658701438),(1777,954862087519248519),(1778,1080973868241920017),(1779,12544348980005004877844),(1780,9335178530961348853917),(1781,77380144799411770892746909),(1782,1657386790648406055),(1783,1139534415213011140),(1784,999917878961578119),(1785,1040455223679312073),(1786,68010268423848631332905102),(1787,1013429776952729733),(1788,1153060609606779053),(1789,10330469432297236119560),(1790,10330568530181138620424),(1791,1585320401457225760),(1792,977398225181523992),(1793,136903425572948),(1794,9150292209824074612856),(1795,2515281262251981731506388558430236),(1796,1153060608667254963),(1797,136354944974960),(1798,25692072022796618007052313),(1799,1884281),(1800,99517547618454),(1801,67103352950413652806238343),(1802,968389931314954393),(1804,864795044384989340),(1805,8744770122914773704864),(1806,990909029500002437),(1809,7969822190145161552008),(1810,10330559516384411435016),(1811,1697870804890583048),(1812,309519165997544756919495245870),(1813,1139534415213011077),(1814,8191327264456402321558),(1815,64986551926768805078007944),(1816,15089914069593136472110),(1817,4612122914324849532953),(1819,11806353092076257017881),(1820,1711436585126027349),(1821,968378385838686361),(1822,8191322751510926114975),(1823,10920801280799883427865),(1824,38219686411668413205998678092641648788),(1825,1035941177416278183),(1826,279808000370424893023302664236),(1827,1072075721021279122924192833544),(1828,762648444787387575371703951380),(1829,1878047777884643353),(1830,65289853441461269392728214),(1831,10330505479785952739345),(1832,65288783381669163635449991),(1834,279803768724151286813908172808),(1835,1035941177416278159),(1837,229260858400788),(1838,106397573627091220791820296),(1839,12101424440460393652249),(1840,68010268698602296885616785),(1841,11806425149670295044137),(1842,10920711204958843764741),(1843,1711436585125765173),(1844,517249969098023311461261407400700556984364),(1845,633901773564495342406030581917),(1846,12986944723789992796192),(1847,42540326459839134726127979782523256977),(1848,1477232909882040388),(1851,990910679572783237),(1852,65289853477490066143232133),(1855,69520835587228885514125462),(1858,1139510219982995480),(1859,869295895099048086),(1860,11363487112520941248532),(1861,14093884491595489198127),(1862,59847953106111429574983815),(1863,7969862722541807911060),(1864,14610330271413866733609),(1865,119688268305299409180672066),(1868,11363433064927097757716),(1869,2662693),(1870,13577312604387119996969),(1872,855785095411523719),(1873,1035947774888738918),(1874,101167217795220),(1875,77380587633858429484122274),(1877,138001461330070),(1878,59243416400319521383055493),(1879,14905446628856040955950),(1880,13577312604384972365863),(1881,17614096554156082120668584884350394414),(1882,279803768797938281253037219872),(1883,105014904504479),(1884,6678405983748827086872),(1885,106115691282594),(1886,702630817612669013),(1887,1008893737839919200),(1888,15089819494548301324294),(1889,76473450434700800018735264),(1891,9445872513898667016349),(1892,1116980128896811128),(1894,702645113209921557),(1895,828761848111349908),(1896,15436070999),(1897,954848893044170887),(1898,9150598490336890331256),(1899,76473450434699700238286993),(1900,9150598493085333971064),(1901,76473450434699699634307231),(1902,9150346253019401756792),(1903,9445872497402972487837),(1904,55617266207344130883035289),(1905,3023169),(1906,1013431426018943123),(1908,34154847944035745501708305),(1909,74959267587872811111186552),(1910,74961702832839809687953528),(1911,7342632901535245418628),(1912,126456723136576),(1913,15436611648),(1914,126458870620256),(1916,12987016787981905371153),(1917,34154847921514998585786385),(1918,5030394144708872336056133819244564),(1919,801736952080752790),(1921,25691887514808089223266312),(1922,1878047778220187677),(1923,1265558228897800221),(1924,828760199112368275),(1925,9335169517714511872120),(1926,614065412020169065424677675039),(1927,9335174024058354057312),(1928,702630816807034901),(1929,15975119076206586167301),(1930,12101573059248096878609),(1931,12101501001654058950673),(1932,16711139415),(1933,15680241429890661425200),(1934,10330613552982870097937),(1935,2039895),(1936,6862963503626974257287),(1937,87),(1939,13422485576),(1941,41210530509533317509903960959219826808),(1942,8264843959344669401113),(1943,67101729398244386517729422),(1945,4868293345967529398097962876371080),(1946,66498779238544706290983045),(1947,19646815640836177815306257),(1948,1153060609606656157),(1949,16710819912),(1950,131956831289431),(1951,240188780329932567419241570324),(1953,77380439947315850935247001),(1954,126454441107486),(1955,7084410015749225414812),(1956,13577871053489693007913),(1957,1040429382202810518),(1958,99136086609449551411879943),(1959,1000352269977598010409617891360),(1960,9445872500151751557277),(1961,1139523419156750481),(1962,8523265057948509159574),(1963,29319919473864323226796049),(1964,1004404982089474194),(1965,2398355985748044677140),(1966,1000352270494138392211066683424),(1967,77379554490089513994674333),(1968,77379554490089513927573649),(1969,8194407950801318875095517702299680),(1971,15089945617330784911409),(1972,124807321944214),(1973,75566055071195379099197599),(1975,1153060608063275196),(1976,9150296695276122152985),(1977,12986944719391476154397),(1981,5192923322692747408753945948192913),(1982,4464440851152645595156),(1983,42540427911501233245253872567243161745),(1984,122105418783588687511167017),(1985,515041393876433066745964642444),(1987,1157564208629399648),(1989,67103020796430335752716433),(1990,68009715161141307633746065),(1992,38385793119739175386734612),(1993,1139534415614607388),(1994,74961259836229473207877752),(1995,68010121088617062100770900),(1996,8523413689382341042342),(1997,10920801290145732263953),(1998,119861063303365),(2000,1000352270494106844473351020576),(2002,7674732831760427630725),(2003,119687567112829833253822501),(2005,990912329042010308),(2006,65894242622850078675615876),(2007,9150485859658302169097),(2008,77380587593335930254500013),(2009,990909030104375449),(2013,6641530511650326749316),(2014,140754200207513),(2015,1040435979876712583),(2016,13422764104),(2017,711654511488016417),(2018,99143871076905710380458054),(2019,15089733919008555704326),(2020,126454038781976),(2021,1000292125659633111393510998048),(2022,15435874391),(2023,68010268698602297355346065),(2026,1040435979473903751),(2027,15033376864),(2028,1062973771169046661),(2029,21103644591356310488466182758950354988),(2030,702640713217089569),(2031,1072075721021279122924192866312),(2033,107),(2034,991339),(2036,136904298913985),(2037,8117549295912521187534),(2038,74961665934851361511899288),(2039,10330559516384881221654),(2040,968378385436033177),(2041,101167217819798),(2042,569517707998579934007720591494),(2043,117661972242516),(2044,2150158270771006118226982751887364),(2045,1753209),(2046,126458199482454),(2049,869299193432580246),(2050,42540326459839134726127979782456148113),(2051,711647910324084761),(2052,896320791397974151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127413285191245 0x24e218bcaf500ea 0x22f21b3c91d12ba 0x142428c83170cd6) (w 0x201c1b3849d0942 0x1c74436886b0fe6 0x2c444ae4317843a 0x250c1d9c07506d3)) (q (w 0xc5c461892712d6 0xd9a18bc1eb043a 0x6d4475818b15ea 0x1f24403885701be) (w 0x21a428487f30f46 0x1c74138886d10d6 0xb3417180cf05a6 0x5342ba83170802))) (q (q (w 0x1d9c0e283891852 0x17142dd85c1077e 0xc401d870d06e6 0x29ac2a5845d006e) (w 0x6c14b800d0d02 0x1a34348834f0cee 0x1a2423e86930d1e 0xe2c656848d0926)) (q (w 0x716188809b01b2 0x15345c88cb10d01 0x19dc0e2883108f6 0x3642498691069e) (w 0x19c20e2c3110136 0x9c6284849b15a2 0x233418bc5e70e61 0x9c460643679252)))) (q (q (q (w 0x201c43687a31972 0x1cca1dbc71d10d6 0x10064b6893917b6 0xc5e46283171d71) (w 0x208c1b38401076e 0x16bc38e876710c6 0xe242a783e101ae 0x153400b812701e6)) (q (w 0x3ce07e834f02e6 0x142413880e51139 0x30345638c9b043a 0x100411083171efa) (w 0x208c403885706ce 0x21a43b387a30f92 0x1704436886310d6 0x35c386871d0b76))) (q (q (w 0x3409c802d0a96 0xdcc07e80f308b2 0x35343568d6105ce 0xe2c0e286b30cf6) (w 0xd3c33b809b01b2 0x2c349868f0d22 0x124c344847d0d1a 0x26e1888cad091a)) (q (w 0x187c1c78bb51061 0x9cc74d836481af 0x38fc606802905ba 0x1fcc3e48807084e) (w 0x326c38e886d10d6 0xe2449d84030656 0xd5c5da81730716 0x1ccc4bf40f3869e))))) (q (q (q (q (w 0x16c4139879905ba 0x1fdc3fe87cb0f6e 0x30341b285150a1a 0x208c40386b31c7e) (w 0x218c43586810f92 0x326c38e845d10da 0x251c1ab86770656 0x36200dc2970036)) (q (w 0xe2c60283810166 0x116414b801b1276 0x257c45c897d01e6 0x32b406b809b123e) (w 0xd3c249848d1fc6 0x2c349868f0d22 0x5f200dc68908fa 0xe045b383850832))) (q (q (w 0x3bba04dc34f0716 0xd3c30f838f1e12 0x1d411a8c028167 0x22ec49e896111b2) (w 0x287c06bc7131242 0x22ea06cc0fd0272 0xb4c38980d71916 0x21b43e48e3e81e7)) (q (w 0x1c7449088bb12c2 0x2e7c47d417d8e26 0x262c46189271286 0x50a0e2c6930d1e) (w 0x3cc1df837301b2 0x6cc3188df481b3 0x262c64d89608287 0x6ea138c9211176)))) (q (q (q (w 0x26ba00dc01b0d1e 0x5bc22c43118e26 0xa4c75b838900ba 0xc4218bc34f052e) (w 0x2b4a188c68d0d1e 0x26c50a8381082e 0x262204dc34f0716 0x287a188c68d0622)) (q (w 0x6321b3c68f0e26 0x8d408f43b79446 0x9d47ae8003008e 0x9cc17f846505ba) (w 0x1fd43db87930dea 0x1ff43fd86b30f72 0x14341b286810fee 0x38fc606827f0052))) (q (q (w 0x1f2440388571696 0x21ac43487f30f46 0x1d422e871d10da 0x262c4b082710656) (w 0xd9c49088bb130e 0x1a441ab86770d06 0x154423e86930d1e 0x2c34480b30036)) (q (w 0x8044a140038622 0x2cc347809b0006 0xe00d800b0d12 0x3f642dd84df0019) (w 0xc5c0e040299836 0x329c2b386810c1a 0xe245c885c508e6 0x11640b98d9d173a)))))) (q (q (q (q (q (w 0x151463a870d0052 0x6c0018493091a 0x2c1a786770d12 0x159c30586b08007) (w 0x6e2e2854508e6 0x1b24600860f085d 0x9e435881c107f6 0x6c00b85010c76)) (q (w 0x2d7c2c185c50b0a 0x1a340b98d9d173a 0x151438680030d1e 0x358200dc677069e) (w 0x3f641b9873f09be 0x315a014cc1b052e 0x160c34583890a02 0xa204dc17b055e))) (q (q (w 0x4ac00d4029827e 0x1c3404d80291062 0x1a341a786770a8a 0xfdc1b9401b8006) (w 0xaac2f540298526 0x2c1a782d504f2 0x2dd4569409b8006 0xe2c5fc89f707ba)) (q (w 0x2ce001800b069e 0x1bd208fc2931b55 0xa4c57e42718656 0x6ea139cebb15a6) (w 0x232200dc68f0036 0x1df44a142758452 0xb760b48ba684f3 0xe2c7df8baf04e5)))) (q (q (q (w 0xabc345800b069e 0x9ca188c0030cee 0xe2c00589bd1762 0x2b4c1f48b74862f) (w 0x3bc41888b507ba 0xe2c0598311062e 0x2ce001800b069e 0x1122077c68d1951)) (q (w 0x2b52188c54d0772 0xdcc34583890626 0x2d1413f829b11b2 0x263445d817d1696) (w 0xcac389834f0622 0x1c7443687c90fe6 0x23cc03a8dfa862f 0x5cc0b783659176))) (q (q (w 0x1e8c3898317029a 0x2eb218bc71d10da 0x19dc18b838f02be 0xc00586930d22) (w 0x20c218bc0ef0166 0xd3c30f838f05ba 0x20c40bd817c85bb 0xd3c1b88b3b04fe)) (q (w 0x3f540bd836482fb 0xfd47994365829a 0x6d206cc89b01b2 0x5e42828fa511d6) (w 0xc44ae821d01b2 0xdcc34083bf006e 0x1acc1b28831052e 0x1b446b286f50a12))))) (q (q (q (q (w 0x5f41bd83790d16 0xc348834f0cee 0xcac38980b30036 0x1f2411087a30fe6) (w 0x21ac403868f10da 0x1a3438e886910ae 0xc5c16e869301de 0x22a42f3884881b3)) (q (w 0xaac5a58ad5118a 0x109c20183890536 0xd3c33b8373077e 0x5f6411832b0016) (w 0x6d63458c570711 0x20c4031829b00c2 0x9fc14b82bb056a 0xc346834f0cee))) (q (q (w 0xf8c1fa809a80c3 0x364030817c856b 0x1fcc3e4831705ba 0xcac38e886d10c6) (w 0xad41b940d981de 0x1861a7806102fb 0xdcc18bc3bf12b9 0x20c447782970452)) (q (w 0x2354030817b02f2 0x21b43f987c9168a 0xd3c16e88b70e3a 0x1c4c34889610656) (w 0x3644b0896d0622 0x3bc348834f0cee 0x19dc18840618e26 0x1a4c11940d9869e)))) (q (q (q (w 0xc5462a406180c2 0x5d456a88310612 0x1424478868b06e6 0x8a444c829b04fe) (w 0x38fc63388d7043a 0x2d140c582211696 0x1e8c3e4880710ae 0x21b443588690fe6)) (q (w 0xb7445c80750e3a 0x2c347834f0cee 0x1a444af80030d1a 0x1a4c00d891f0656) (w 0x5cc7fb4311829a 0x5f2188c01b0622 0x2d1471f88d704fe 0x1c7443687f30f92))) (q (q (w 0xc445d6838f1172 0x247c4af897f0656 0x6c348834f00c2 0x18634980ef0166) (w 0x26dc0ad84450ea1 0x1bd421382df1bce 0x1a2c1c486d10806 0x319c14d850d0a2a)) (q (w 0xd3c03a8b4b1c7e 0x21b43e487f30656 0x21844e5886313c2 0x35d438e886910ae) (w 0x1bd46f3842682fb 0x1a2c1c486d10806 0x2d3475c82af05bf 0x3f41a7817d118a))))))) (q (q (q (q (q (q (w 0x278443687f30656 0x1c74434885710c6 0xb720becdcb1f82 0x5f411943118246) (w 0x6c00186910cee 0x184188869301de 0x8a40bc88e881df 0x22bc3898db51242)) (q (w 0x5e44b0417d829a 0x624114807511de 0x21b43d1814d1b6a 0x2d3475c43158e3a) (w 0xc5445d88c502f6 0x1c4c38e886313c2 0x389c38e436581fa 0xd944af88b900ea))) (q (q (w 0xc44077814d02fa 0x1a4c348806101fa 0x4e441840618036 0x2cc3be40ef824e) (w 0xc445d6406180c2 0x5f2188c38f02fb 0x1a3c30f838f10de 0x1c0c051417d8166)) (q (w 0x6bc1b980fb0526 0x28e005834f056a 0x26bc4be8c4101e5 0x9fc0e240f39286) (w 0x3cc15a80a306e6 0x6c348834f01b2 0x184349817d1366 0x28e34680b30d1e)))) (q (q (q (w 0x20c415783b114cd 0x1a4413f82970526 0x1a4c0be868d135e 0xb4a06cc0b30d1e) (w 0x3641b983bf056a 0x25f4348834f0146 0x5f434689af0036 0x2cc34780610d26)) (q (w 0x29c41148b108147 0x58c101900481e7 0x90c4518995014e 0x5e47648369047e) (w 0x26d43b380f311f6 0x1a2c1698ad50dca 0x2a141b9837b077e 0xc005834f0cee))) (q (q (w 0x25f434689af0656 0x1d405989430036 0x1a4c493817d1186 0x1a44347806112d6) (w 0x3dc207dc0a3029a 0x9fc14b8a271d92 0xcac051814d01f6 0x2cc4a1868d135e)) (q (w 0x249c0be88c300ea 0x1a3c030896b0d26 0xdc34040a38d22 0x15437a80dd0d66) (w 0x3bc3688265009e 0x9fc470868b132a 0x228c14d85090a32 0x2d2c6338e3f168a))))) (q (q (q (q (w 0x201442b87f10442 0x6243cf87a10f8a 0x26bc1958677029a 0x3f44b5892700ea) (w 0x2d2c14d82de80ab 0x27843e288570fe2 0xd3c3cd879f0f42 0x3ee07e89af0656)) (q (w 0x12cc070847b0351 0xec43578c930156 0x3bc15780bd0d16 0x23ec4708f4b0272) (w 0x87411482351146 0x15407d818d1c9e 0x230c03a80a301fa 0x25ac4a189b302fa))) (q (q (w 0x19dc030897d124e 0x1a3c3468691069e 0x2cc00d80030d26 0x1b24259866680ab) (w 0x26541d886090d5e 0x874114824311f6 0xd3c1c4831307f2 0x28e03a83b680c3)) (q (w 0x36415780610d15 0x2384524813901de 0x28c114823511f6 0xc1a7867701fa) (w 0x26bc4b58693124e 0x262c05989430d1a 0x5f446180551e46 0x186348801b0d1e)))) (q (q (q (w 0xdcc386854d01b1 0xa404d83e50e4e 0x262c1a7867700c2 0xa634780551e46) (w 0x5e447d80f31369 0x262c03a8029029a 0x5f4791832b1186 0x249c4b589af1286)) (q (w 0x1a4c347868d0d22 0xdec56040298166 0x280c16a40618556 0xde40df86810d92) (w 0xdcc1b680ef0076 0x18434586e514fa 0x5e441882970f32 0xd3c33b8a9702f6))) (q (q (w 0xee02a80030016 0x22ea030cf230629 0xfe45cb40d99e46 0x258446c832b1c7e) (w 0x3f4791810f1312 0xfe430487e681f7 0x23c446b897302ea 0x87411a82431132)) (q (w 0x9403a82211bfa 0x251c4af897b12e2 0xd5c03080fd01f6 0x21b43e487a3069e) (w 0x21a442b886b100e 0x2482030c0d90e3a 0x804030810f9e46 0x1a0c16e803b00c3)))))) (q (q (q (q (q (w 0x1a4c347868d0d22 0xa402a80b30036 0x5cc0af80608077 0x1a3434886830076) (w 0x2cc00d86930d1e 0x1a2a01dc02900aa 0xa6c7a586091aa2 0x235c4b980618a12)) (q (w 0x90c6338b4b11e2 0xcac6fe821d046a 0x25ec4b8802500ea 0x96341894712be) (w 0x319c47980611305 0x87411482431696 0x28c19580d700ea 0x3c8c07d898912c2))) (q (q (w 0xd5c2d680d9004a 0x21b43e487a3069e 0x80438e886910ae 0x2cc1884025821e) (w 0x302408f40618076 0x18cc04d801707ee 0x160c2d787270cb2 0x2a5c2a68b5f0e1a)) (q (w 0xa401d8061004a 0x1a4c001801b0166 0x154348868d0d1e 0x6d2051c677069e) (w 0x2a5c3cc8831055e 0xa401d8061004a 0x1a4c001801b0166 0x154348868d0d1e)))) (q (q (q (w 0x35e0518677069e 0x1c3c4a282711361 0x1d24331874c81f7 0x1acc07d8232821f) (w 0x1b443728a7d021e 0x215c2c187030016 0x18cc2c0871d10d2 0xec030802501ae)) (q (w 0x1a3c00d80b300aa 0xc33b86910d1a 0x2f4a07dc0290d26 0x47e33f82b91766) (w 0x37e061852701bd 0x246c4578e4f111d 0x6fc06f811f123a 0x3bc019802d077a))) (q (q (w 0xddc04d834901fa 0xa5c45a86c906e6 0xabc53e8831021e 0x3ec345829b0556) (w 0x1c7443687a30f92 0x18cc2c185810e06 0x1840128a970016 0x6c05980290076)) (q (w 0x1a3434786930006 0x19dc1a780550d22 0xdca019c0d70146 0x20c4309829701de) (w 0xaac1578a7d1d4e 0x16bc4a884fd0d16 0x35c25980330ed6 0x1840128a970016))))) (q (q (q (q (w 0x6c05980290076 0x1a3434786930006 0x19dc1a780550d22 0x17442db40038146) (w 0x962d08e788037 0x1ce417d84c70f51 0x8245fe842d0852 0xdbc1a888308053)) (q (w 0x366a019c375052e 0x37fc32686510b9a 0x15638788fe8077 0x24446c184950afd) (w 0x26e33e8df680c3 0x28e12a85a91671 0x392059c1b1042d 0x1d5c68c40d79592))) (q (q (w 0x3ee31a8a7e81bf 0x400a01cc2770071 0x974577410f882e 0x5f612c8f8c823f) (w 0x2e3a0dac58d1431 0x96400841bf8a96 0x7162a687968023 0x9ca100c58506d5)) (q (w 0x17e45ea4209882e 0x9ce3ad8e6a84e3 0x11c2137c52704dd 0x16440c742778d52) (w 0xa4e0b484c2831f 0x2b1215ac43b1ff5 0x3a9476742d38832 0xb7e1258baa85bb)))) (q (q (q (w 0x10e217dc75b0dc5 0x98c5644311872a 0xd461948f36862b 0xfb21b2c24b0fcd) (w 0x3454720436791da 0xdae122869486d3 0x882014cbfb0051 0x18c47af42218566)) (q (w 0x34418436d8bee 0xdee0d981af06e7 0x39b21d8c5b30e69 0x5cc45643b78a26) (w 0xfe40f843b9801e 0x2b429643bd8c12 0xf8638a896487bb 0x35221f1c75919e9))) (q (q (w 0x274c5bc43e58252 0x14c2ab43e98c6a 0x164412a8b850346 0x31ca1f6c167147e) (w 0x14c475143f78a76 0x10c679189848803 0x182433a8b7f04dd 0x1d5404a443984ca)) (q (w 0x3c8c4c28b7f0877 0x149c200444584ca 0x100421d86748803 0x10061328609088a) (w 0x2614200858f0129 0xc4c37344019e46 0x5dc24782190a0e 0x3bc05383bc8627)))))))) (q (q (q (q (q (q (q (w 0x10ee1328a491062 0x19b2222c1af1be9 0x276a22cc5270c66 0x31843198ea31aae) (w 0x18244868def126e 0x10c42c7875503aa 0x19ac04080a088cb 0x11c67518633036a)) (q (w 0x37343a787030d8e 0x163c0ea860903ca 0x3d6a24dc7550862 0x24c419784c3881a) (w 0xfcc1fc899d127e 0x2e9429788f7077e 0x19bc75186351346 0x3f424d867516a2))) (q (q (w 0x754200889f0c12 0x126e218858f0eaa 0x27240f580f5199d 0x3d62c786350cbe) (w 0x3d46a184950141 0x135c29587470e06 0x1d540ea860909aa 0x268a050c4b30b1e)) (q (w 0x93c08a88f71f22 0x3d0c33a88bf043a 0x10c43aa858f0c12 0x24c41f9893f077e) (w 0x3d6232897507f2 0x1c4197814d01e5 0x25944ce858111ee 0x13cc4d188bf1a66)))) (q (q (q (w 0x63c31981b50a4a 0x24fc07a80a11d46 0x100444f860907e6 0xb1c2c7875503aa) (w 0x11c2038c49b0862 0x1d3c38186c70b1e 0x163c0ea80711b9a 0x1c621886090eaa)) (q (w 0x350c2bd852b0929 0x28638184b30cd6 0xe22038c0710129 0x22c4d4409582f6) (w 0x3ce38a875e8117 0x1c544d040f5936e 0x6cc2fb85c6836b 0x151c2f98b208803))) (q (q (w 0x11962ca8c788863 0x2042238c3290fc9 0x3bba24dc16b02c2 0x131e1a781330246) (w 0x135e0b585951aed 0x137e53280f51365 0x261227ec60f1849 0x1d44dd45058006)) (q (w 0x24613480908a5b 0x15622a3c4750ad1 0xd0c19c41038206 0xf4c2f0883a8673) (w 0x2ac58c454f847a 0x12343198da88aaf 0x14642f08cfc8adf 0x62c0a98ec08aef))))) (q (q (q (q (w 0x12c440789ab031a 0x2b341db8c2d15ca 0x16de0968aa88af3 0x15e2014c0290ca5) (w 0x1adc55b45798456 0x41e08388288b77 0x14122e2c4ff1cad 0x34fa282c98b0e22)) (q (w 0x27c41ae45c78232 0x2af22f5c1190796 0x1b4c56c45f18992 0x6fc5c380128cc7) (w 0x19ee2c28a068ccf 0x19fe115862318d5 0x321a343c5db12fd 0x304125821703ba))) (q (q (w 0x1ab63ac8a468d2b 0x2cb2358c38f1759 0x32fc5b246b78bf6 0x2d92365c24b03ba) (w 0x1b0427246e38836 0x275405946e78a66 0x2da399c94b067e 0x31bc41840038006)) (q (w 0x1cfe09288308e73 0x1d1e2a28bcb1c56 0x36123adc16b18dd 0x28d23afc34f071e) (w 0x1a6c4b447938bb2 0x1c544ce47978d42 0x4ec09488308f33 0x192e54c864a8253)))) (q (q (q (w 0x2c123dbc1151ba9 0x18c420047b9822a 0x1f2e1e2835c8803 0x27ec2448b291061) (w 0x1fc41847e58b2a 0x2d0a3f3c08b033a 0xd5441847f599fe 0x30740128b6b1886)) (q (w 0x962ca816d0a8a 0x2daa3fbc6291539 0x20c41aa89fb0a9a 0x165426b8093170a) (w 0x26f405b409382da 0xe2e1c580b689af 0x1fee0bd81731061 0x1ff64638e251301))) (q (q (w 0x2362408c7131ff9 0x13c1c348298e26 0x313405b483b80a2 0x6de1aa81b69093) (w 0x21862ec85e111ad 0x12e2437c7131305 0x1a347074873805a 0x1e3c3f1840e911f)) (q (w 0x257422987f0881f 0x1e3e5678aa288a7 0x3e823f1c3c10f09 0x752448c31b1d5e) (w 0x32449c7550b1e 0x2c2471b447788ee 0x3cd458a8830912f 0x22be3d18aba915b)))))) (q (q (q (q (q (w 0x2022459c5310ce9 0x1cc1228f171c8e 0x22de0bb8c6e916b 0x19b21e8c3d10fa9) (w 0x26e31a81790136 0x34ca2cdc59b1781 0x1fec39c48bb8c6a 0x31ac4468a308e73)) (q (w 0x223603a8a79029a 0x1ce441882af1481 0x18a44f68a72918b 0x19fe0aa867e919b) (w 0x7a2474c4191d41 0x17dc006446788ce 0x8a47c848eb8c0e 0x243656a81f091fb))) (q (q (w 0x1ea2488c6290a59 0x1dc22d414b8296 0x3e7248dc19d0b6e 0x16242b0491d8c5e) (w 0xf4c1d9491f8a8a 0xf42a343b3846a 0xcbc7ab43d3801a 0x24861dd8e688a8f)) (q (w 0x248e640816b1061 0x32023fac7f5016d 0x2fba491c92302c2 0x94457f492982ce) (w 0x233611888cc9263 0x3eb249cc6111391 0x4c1b9400d801a 0x24ee30b8ae086e7)))) (q (q (q (w 0x181c77285f706e5 0xdce00b83729307 0xdca459c2651165 0x9944598b7f04fa) (w 0x7ac053853c84fb 0x22824c3c00706f6 0x1b64714498d9bca 0x167c2c489609353)) (q (w 0xbe417f84828b3f 0x17f4308837285f3 0x17f61e08a9e8907 0x17e62fc860b06e5) (w 0x26aa295c52b06e5 0x3be2305c18b0202 0xf824dccf1d1372 0x26f64b789bb8d1e))) (q (q (w 0x27264b2871512dd 0x26c44e6c68f0f31 0x276e38a894493a7 0x3bc24f6c68f1f91) (w 0x1a3c2b949f18d1e 0x211c31d8b5a9407 0x1a3c38a8924940f 0x285630388b2924b)) (q (w 0x3daa50cc3391929 0x2da511c54b0c72 0x249449543eb87d6 0x1ef42dc8462924b) (w 0x17e47ce891e88c7 0x24ae23c8b428f7b 0x35a2518c1671a19 0x306a520c263068a))))) (q (q (q (q (w 0x3fb42c04a478276 0x29ae0988dc894cf 0x18340568bc31159 0x2494119892694e7) (w 0x249624289288467 0x35b2012c3950049 0x11f47e24485890a 0x36c02988ce9253)) (q (w 0x29e62e280ab162e 0x2da53fc03d1835 0x4f405b44418882 0x14963198524952f) (w 0x31f2356c52f0d59 0x32dc716858100be 0x26ac589405f82da 0x2a761e687d69357))) (q (q (w 0x2da097c12f016d 0x246c1b44aa995f2 0x2aee28c8adc956f 0x36a55ec39d1969) (w 0x2da1d7c217075e 0x4f448646dd8dba 0x1444381874c827b 0xb5a486c5ad0ece)) (q (w 0xf9a16bc235021a 0x25e451780ad190e 0x14ec3ac8edb06da 0x71c7c98259120a) (w 0x25c43aa8bd692f3 0x273a560ca2106da 0x1ec407749cf8eaa 0x107c75b87910156)))) (q (q (q (w 0x71c7c98259120a 0x2b264e78670958b 0x96431a8a2104de 0x3e5a137c1c71f26) (w 0x24c42d64acf8a62 0xdcc4ba80ad0d1e 0x2b4656786370e2a 0x3e4c12c8acf1592)) (q (w 0x9be1378981038e 0x9bc50e86691581 0x3bc1b2426f816e 0x5f40a1837286cb) (w 0x14dc1ee8ac502ea 0xfe41b280bd04de 0x71c7c98259016e 0xc0c1d48ea084df))) (q (q (w 0x1e44182833513f2 0x169c03d814701c6 0x96448285a50a6e 0x9bc1ab81c71f26) (w 0x1ee05e8007001e 0x19c431a8ad11301 0x3e4c12c8ac1139e 0x50a03dc07b038e)) (q (w 0x2f403d8acf02ea 0xb406083ae80f7 0x3734053898707ce 0x11a4506897d1062) (w 0x195c567837b0e4a 0x14c433485270a6e 0x71c7c98259120a 0x2b2203dc07b12f2))))))) (q (q (q (q (q (q (w 0x1ec0e38f9304b2 0x38e791897080f7 0x1ee03d826f8c6a 0x19b45678a2101c5) (w 0x9647c9807b04de 0x1454252407b838e 0xfd405b40e38be2 0xc161b880b684df)) (q (w 0x2da1b2c36f016d 0x4dc05b436f8722 0xdc61ba80b6826f 0x2da0a3c357028d) (w 0xd5c0a441398272 0x49e09380b68293 0x2da091c123016d 0x4cc05b412b8256))) (q (q (w 0x4fe09f80b68267 0x2da1bac38d016d 0xd3c05b437b871e 0xe361ab83fc869f) (w 0x2da148c291016d 0xd5c1d44297852e 0xa661ab8298871f 0x2da1c8c3f9016d)) (q (w 0x2bc405b43a993b2 0xfd643380b6875f 0x2da1fcca95016d 0x2b2c05b43fd95aa) (w 0x14565ca80b688d3 0x2da2d2cb9b016d 0x27dc05b45a78d9e 0x195e53e80b68be3)))) (q (q (q (w 0x2da367cbad016d 0x2dc405b48679762 0x25c659d80b6920b 0x2da4bcca49016d) (w 0x301405b49cf97d2 0x27de5fa80b693b3 0x2da4fccc89016d 0x1f7c05b4a0d978e)) (q (w 0x1b7e36f80b68fbf 0xffa50ecc9f016d 0x274405b43ff86ae 0x292654280b693a3) (w 0x2da50dca1b016d 0x150c05b4a7d9b32 0x2a161ab8de28a87 0x2da0a2c3570289))) (q (q (w 0x187c05b4a959c22 0x2b061ab8e188c3f 0x2da562ce85016d 0xb7405b4a37946e) (w 0x22c61ab88b085bb 0x24ca564ceb9016d 0x284c05b493386ae 0x2b2e77080b69427)) (q (w 0x3d1a548ca91016d 0x1bdc05b4acf86ae 0x2b4661b80b68def 0x3eea13dc27b016d) (w 0xd5c48a4ad386ae 0xbbe1ab82ee922b 0x2da39bc3570e6d 0x3bc05b42098412))))) (q (q (q (q (w 0x5061ab814081df 0x2da019c033016d 0xef405b435799c6 0x2b567f980b6877b) (w 0x2da27ec4fd016d 0x10ec05b4add9b7a 0x131e26380b68877 0x2da3afc75f016d)) (q (w 0x1ac405b45058a0a 0x2b866ae80b68d63 0x2da545ca8b016d 0x7c2ad40b7827a) (w 0x4f6701897c803f 0x112a571ca8519ad 0x6a4223444b9776 0x2bbe33b8f5507de))) (q (q (w 0x2bc615c8b830945 0xd8a57ac12d1d59 0x1c544c24af98502 0x5d40b7881495fb) (w 0x17ec306837295ff 0xcbc28e81aa8bf7 0x16c15f82b09613 0x257215fc1a3070a)) (q (w 0x14842954b1194b2 0x14ae04380dc8a43 0x58c5bf8eed0ce9 0x3faa0e6c1cd0b1a) (w 0x25aa589c5850a8a 0xf0c1e84b199826 0x12246ac87e48787 0x34405d842a87a3)))) (q (q (q (w 0x346269884c8177 0x270452947e58b72 0x34047ca49c18bc2 0x2c7e09a8b1e9643) (w 0x230a594caad12dd 0x2cb64da88fb11fa 0x2ce63ae8aab104d 0x17cc00b887f0e55)) (q (w 0x21ca00bcaad0bfe 0x11b452b84ab1be2 0x148442386330a8a 0x17cc2c6800b06e6) (w 0x5e00b8aad0bfe 0x20c22f9c24f1bd5 0x1af41f14873835e 0x345433e8f9c87c7))) (q (q (w 0x21fe2a285851bde 0x1a2a13cc68f04f1 0x20a44704b3b98ae 0x2d0e1128dae9053) (w 0x25c29880af1f05 0x34540678061109a 0x9b42c8867d0346 0xb3c166854d1226)) (q (w 0xe544ab83551d0e 0x36dc470406182da 0x18a474780fd1c0a 0x26d40f98061132a) (w 0x34458b4b4d82da 0x2c5a068c2cd019e 0x12342c184f50a06 0x6dc05581f101a2)))))) (q (q (q (q (q (w 0x15340b68197012e 0x38140cd40d192ae 0x1fdc47083ef01a2 0x7cc0308995136a) (w 0xb345da82b1169a 0xe544ab83551d0e 0x381478640d182da 0x34419f80970336)) (q (w 0x265431483951d0e 0x26d424b81f300c2 0x3460b6895706aa 0x360c0dbc715133d) (w 0xd544da839501a2 0x2382068c16d12ae 0x34410e825f1616 0x26d403089950c52))) (q (q (w 0x192a030c1f3092e 0x26d42ed851b0c52 0x9a4451821d01a3 0x9b44ca825f11c2) (w 0x1dc06888a28a07 0x71c11281490336 0x34600783950aa2 0x7a423d82f30d01)) (q (w 0x160c7ac8b730e6e 0x125c2a8819700a6 0x65e2c8800f03e6 0x17242ec8af31365) (w 0xbce314822f1662 0x160c7ac87e503dd 0x36c072839f00b2 0xbcc4518a690156)))) (q (q (q (w 0xfbc0cb819b01fa 0xe1475d87050e12 0x7cc2098571070e 0x16444ca800f02da) (w 0x244c1ca80610526 0x228c5348be6832f 0xabc0db42f3859e 0x265406888e1032e)) (q (w 0x18428182930b22 0x2e82068c9b502da 0xa8c76e82ed06ce 0x18400780d1021e) (w 0x5b41ca81f31226 0xfbc23381f080c3 0x316c4da40d1859e 0xefc1f989b30bb2))) (q (q (w 0x3aec176838714be 0x228c015822f01a2 0x7cc7028cdf0336 0x1c00483951226) (w 0x176c6d689b48013 0x244708119044a 0xe545c28591132a 0x26281806102da)) (q (w 0x1862bf86590b05 0x265eb80091315 0x3465be8f0b0ce9 0x1fc2ca816b0339) (w 0x263c3478afc821f 0x8be62e803a832f 0x1c544c2868f0865 0xd9e0cb898a85db))))) (q (q (q (q (w 0x263a1cfc23b0f25 0x1b4c6b242ed85da 0xc6c1e78fda8827 0x14121e7c23d1ad6) (w 0x6f2219c3670e36 0x151435086911022 0x140e11e8b1088cf 0x2caa2b8c4d30c29)) (q (w 0x23ec112862313e6 0x5762f083d902ba 0x377a281c3d90a05 0xf643bf464b8d22) (w 0x188463b86f88cb3 0x8ec19689b50da6 0x26bc4cf88a311c2 0x8ee1b38927132a))) (q (q (w 0x17fc6cf8ba306e5 0x1fc7d9846d0862 0x119c0a88d4f1062 0x16405c44318b42) (w 0x16e42b846218956 0x12142c084ab0bf2 0x1fc2d0816b0916 0x10c43488811090b)) (q (w 0x16840a88d4f1062 0x11b42338a6b1f66 0x1a4435281bc8917 0x188c4fa45718916) (w 0x26cc47d8659044a 0x2b7c2dcc99511c2 0x140c0ae894304d2 0xdcc3f289b30b7a)))) (q (q (q (w 0x14242e485f90a7e 0x23844d7899509a6 0x148c11d415d924e 0x169428486a102ba) (w 0x1a442e48a5701fa 0x10c4242848b06ce 0x16840a88d4f1062 0x11b42338a6b1f66)) (q (w 0x147c69e415d8ae2 0x188432c88a3106a 0x1fc2e480fd04a6 0x228c13486208477) (w 0x250c11d85b90a3e 0x249c2fc89b30a06 0x121c4ca89af11c2 0x15c40ae84ab0d42))) (q (q (w 0x10c4242848b06ce 0x16946a7883100fe 0x3f40a88a6b08da 0x3ecc2e485a114ae) (w 0x237203fc69d08ce 0x174804415d8e22 0x8ee001881080bb 0x10c64c580031bbd)) (q (w 0x26d4233c691036d 0x1bec5148f1c890b 0x1bea243c32d0a3e 0x1fec4e7448b82b6) (w 0x140e095883089a7 0x267a291cdbf13a2 0xc4cf453f8d22 0x161c62185228ae3))))))))) (q (q (q (q (q (q (q (q (w 0x192c4c585238a8a 0x16963f883168b43 0x1dea27bc54509ed 0x183464140438086) (w 0x16f60bb8d368b73 0x183c1f982631e69 0x188e08a8e4e8c43 0x7c2205c40b1d15)) (q (w 0x2c0a325c0a70272 0x1dac70447098a32 0x1a3c21783e71e96 0x1dee2c88cb68e6f) (w 0x1e4e03b816b0335 0x3f3a3fbc30b0d15 0x6fc24a48118b22 0x202493c58f16ba))) (q (q (w 0x1c0c2bd866b0142 0x2865148d5e8103 0x249e34784bb124d 0x262e2a681730b05) (w 0x15624e8c9e11541 0xe443a749f38236 0x14c440849f58eb2 0x28a63028a2c9023)) (q (w 0x8ca516c6371ec1 0x1a3c75143a38746 0x18bc4264a57909a 0x18cc074808094bf) (w 0x1b4c5844a6b8e06 0x15ec0c985829543 0x1ac3bb88908327 0x29fe09d8a7e8af7)))) (q (q (q (w 0x2b7e0bd82a91dfd 0x3982349c6930465 0x30b45e64b038b1a 0x1cc238403b8076) (w 0x11c614d82a50466 0x15c028865d03c5 0x5ec5a983850b02 0x2d9c34d858f169e)) (q (w 0x10a0f1c36f069e 0x76252849d003a 0x10e430868711c5 0x8ca252c7010e91) (w 0x12ec30942918522 0x3c6c3cf44bb8966 0x2bac5a4818d0d0a 0x184e121832b00ea))) (q (q (w 0x2aa4418816f0ca9 0x9447c54655941a 0x21b43f9802884a3 0x21ac4f488631046) (w 0x197638a89968053 0x82426946859322 0x136c26a84aa89a7 0x136e38788e48957)) (q (w 0x273a343c70b06c9 0x243c0b688618412 0x243e0288ad491c7 0x2632219c8e30865) (w 0x94c71748e395da 0x273e75d89ce931b 0x2bb64af85db11a9 0x15fa584c16d1529))))) (q (q (q (q (w 0x244c4b585ab142e 0x255a585c95702d6 0x39425a6c16102d6 0x1a1c2bf4b5184d2) (w 0x15fe0b581a100a6 0x41e1ed83c7020d 0x8ca1e3c7150279 0x1a3c77a43db8d46)) (q (w 0x2d4e31f897c8d0f 0x8ca5acc7190865 0x2f5c219407d80fa 0x1a3c7e6843296b7) (w 0x2392219cb5916b6 0x2d6e46e8b598e2a 0x2e144184b5d8d1e 0x5b41498ccf16d7))) (q (q (w 0xe9434786a116e3 0x1c6c78f83670b2e 0x2dd631489c096e7 0x235447788e312de) (w 0x1e5c376843312c6 0x97c12982690d42 0x1e5e5b9821d04da 0xe7e472839f114d)) (q (w 0x165c1d2868f16e1 0x14641cf88d584be 0x1c6c78f83670866 0x26c21cfc797092e) (w 0x3c7c1b385970cb6 0x20c21cfc39f0e36 0x1a3c6678b8516a2 0x2dc61348597074a)))) (q (q (q (w 0x23945b88cbd1bc1 0x3c7c1b38597074a 0x9a43cb84970e36 0x9a62198b2f073e) (w 0x34641cfc763132d 0x1c6c78f836704d2 0x1a3c0b08cce84d3 0x1c5413441618b2e)) (q (w 0x1d8e34d868f133a 0x23dc51880fd13c9 0x165c1d2868f0e2a 0x9a438d8f1f06ce) (w 0x1e5c3b185190bb2 0xe94347805e8ec7 0x1d8c30b86a30b2e 0x17e38d8f1f06ce))) (q (q (w 0x1d0438a88d511b9 0xd9c347843300be 0x1e5c24b871b1e3e 0x2d5c4c8405f84d2) (w 0x9a402f87150d1e 0xe9438d8f1f06ce 0xd9c06f80f280bf 0x26dc02f871b1e46)) (q (w 0x1c6c791836701be 0x10444eb405f80be 0x165c1d2868f02ce 0x2efc24d841081e7) (w 0x34c418842698a8a 0x126e2a2816d0eda 0x25fc1d282691292 0x1a3c2cb80df00be)))))) (q (q (q (q (q (w 0x9a4352802484d3 0x2c9c02f80df12fe 0x17c31f40df9ba2 0x126a06fc0df00bf) (w 0x1a3c0b680250822 0x17c2a28d190b46 0x9438b8366804b 0x3ca012c71b0d46)) (q (w 0x10f452b40f38a8a 0x10f6149876c84d3 0x3b42079c0f300bd 0x378224dc68f004a) (w 0x10462a28411177e 0x178432786591069 0x3f0c30b80fd11c6 0x2d440d08a1711ca))) (q (q (w 0x204c6728e4d1a2e 0x5fc3ae84331bc2 0xe7c3b080f301be 0x942088b6f1a32) (w 0xd9c1d2868f0b46 0x3ce02f871b0936 0x346c12f84630c29 0x4d40a88cf9034a)) (q (w 0x15145ab80df0e5a 0x1c6c24d83670822 0x17c2d183a5004a 0x26ca012c0f30d1e) (w 0xe1c4e084171b46 0x228c4ca851b0622 0x170415a88e11616 0x345430b863d0f4a)))) (q (q (q (w 0x942198d271a62 0x9b47268b510ad6 0x2aac0b581a3043a 0x275c5b7817f0eba) (w 0x37e1ca8e3a80bf 0x10b420383230fa9 0x3ce18d8e310852 0x86410a80bd1dd5)) (q (w 0xc461a082f482a3 0x133c1c082a107f9 0x23ea150c375069e 0x228a1a0c8f30e26) (w 0x23ca1cfc89b0e26 0x22aa1d2c8f70e32 0x22a2203c2350446 0x22f213ac40704ea))) (q (q (w 0x101e53788f50452 0x1046416823d0031 0x118e11e82311191 0x126e2548f2d1179) (w 0x48c00c822311cd 0x88c1a044a98266 0xd062d485911052 0x239c11c80831115)) (q (w 0x20c44444cf9192 0x133c111822d0032 0x67c66b81a502be 0x16c1c24019843a) (w 0x6409b84a91da6 0xdec10e834f0682 0x640b2890e8033 0x8ec50f405b86f6))))) (q (q (q (q (w 0xfb402d80a3034b 0xdec10e8b7b1af2 0x16e00c817f0eba 0x1ac409981231061) (w 0x108c00c816500b6 0x16e09786b08033 0x20c2051c0190846 0xd060af81690c3e)) (q (w 0xdec1a789051061 0x28c0b4815f0322 0xd040cd40a3843a 0x64097821d0146) (w 0x8c4473401986f6 0x5a40af861f105a 0x236a051c01902ca 0x2b2c7ee889d0472))) (q (q (w 0x66c041802f152a 0x1d741bd821d0266 0x4ce051801902fe 0x646051837b05b9) (w 0x29542cb87111329 0x10445d38cd11322 0x8e444e81910246 0xd3c47a805b11b6)) (q (w 0x28c00c842306f6 0x2e9c0ae41918266 0x576097837b069e 0x57447085971619) (w 0x3f74472841119a2 0xdec097812308c6 0x8f409980a30032 0x28c21181910d62)))) (q (q (q (w 0x8c402d88da8247 0x6405181230446 0x25c441340198846 0x8a400c81b880b7) (w 0x48e38a88f68147 0x3ada02ac0a300a9 0x81c0f440a38fbe 0x1b7a097c0a70a2a)) (q (w 0x1442484133869e 0x2ac509881502bb 0xe144338eb707fa 0x241c0998aff09ae) (w 0x50a099c34f0e26 0x3c8c40a8aff017a 0x19bc3b38a9107f2 0xdcc4c185ad0c62))) (q (q (w 0x149c298853b0a6e 0x1c6c10e839f0266 0x640dc823f00aa 0x2d8c15b41338846) (w 0x21b401a87c901b6 0xc0c2b3871d08b6 0x339c573829b061a 0xa841c08c110466)) (q (w 0xd9420f827f02ea 0x27e4592830507ea 0x4cc3018a9704f6 0x6410e834f0372) (w 0x135a099c055038e 0x5e447681918146 0x4ce02a8133040f 0x9ee44382431139))))))) (q (q (q (q (q (q (w 0xa8611f82451179 0x640998207080d 0x6e4121886e840f 0x4ce00c8133040e) (w 0x20b41d786e91785 0x4e409383fd0156 0xe144338eb7083a 0x24244ca8aa905ba)) (q (w 0x28c5544207869e 0x81c121875d1186 0x9ec2038133043a 0xe02103c0190542) (w 0x3adc1fe802f19c2 0x17c41b28305014e 0x1d745648827060b 0xc121a0c1c7069e))) (q (q (w 0x90c4848ebf0272 0x81c0ba816f0682 0xd3c20382a104f6 0x261a103c019043a) (w 0x149c29885371306 0x4e40538c9507ee 0x5d418188310182 0xd3c20f838102de)) (q (w 0x20c409c812e84f7 0x2c0b7817507fa 0x8a4461412f84f6 0x1c5447f427b91f6) (w 0x8a434782a191ee 0x874103812f04f6 0x9ea182c0190266 0x4bc18288c713da)))) (q (q (q (w 0x87400c8133040e 0x5bc564805a825f 0x221c11688ab02ea 0x4bc0e38019069e) (w 0x5bc36f883280b7 0x16c11f900702ea 0x28a02dc34f025e 0x401c4518aa911da)) (q (w 0x4be02d8133047e 0x2aa411680a31155 0x4bc3ae88c3110e 0x28e02d81330032) (w 0x230c097c9ed118d 0xd060998019060b 0x2ac75b81e30749 0x15c1518bbd01b6))) (q (q (w 0x874211883100a2 0xebc09381390d1e 0xe14433869b07fa 0xd3c55482dd11da) (w 0x8a4051805b040e 0x2b424840a38682 0x3adc16f883b1db2 0x14ec48980bd0aae)) (q (w 0x23ec489819081b7 0x16c1a082290146 0x8d4461405b8266 0x3f2446340a391c2) (w 0x64638a88dc8267 0x2e9c099823516b5 0x16c13a8175069e 0x8d426d41e38032))))) (q (q (q (q (w 0x640dc805b040f 0x27f43518b6c85bb 0x364347875d02f2 0x28c0f1849b04ea) (w 0x36600c805b05ba 0x2d720c8c68f0321 0xb7405180d9046a 0x28a02dc01900b6)) (q (w 0x6402d836f040e 0x340c00886a681b3 0x78e31a836f06ea 0xdbc05180d90371) (w 0x27d206cc01900b6 0xa2a103c6090d86 0xa2e02d836f0032 0x1b44063848f0a0d))) (q (q (w 0x1bd41b980ef0a12 0x1acc36682f11d3a 0x1c216eca210656 0x1f0a178c7150006) (w 0x229c60b843b0156 0x1c0c28882f11442 0x18d4145823f043a 0x219416e42f181b2)) (q (w 0x8cc10e82f11bd2 0x16c304839106ea 0x243216ec0d90c6a 0x2f40298b1705ce) (w 0x2ac338866d0922 0x228c76a843b1606 0x18d42208a2105ba 0xdbc00c821d0846)))) (q (q (q (w 0x18241c8828b047e 0x69402d80d9040e 0x78a0d2c05b06de 0x1c4c4c488a10006) (w 0x16c1b781a5135e 0x81c304828b047e 0xd443941a581b2 0x3bc1de89f703da)) (q (w 0x2ae20f1c6090722 0x5d40dd863515be 0x8740d2834f03c6 0x2c06c805b06de) (w 0x1864006857c834b 0x27fc395858d0f4e 0x2ac0f5400d8c6a 0x12f46558139002a))) (q (q (w 0x25e40bc85f70366 0x23ac32541398c6a 0x39461980bd0132 0x14ec1a1826f0aae) (w 0x3431a80150156 0x228a006c17912f2 0x340ddc8a70e1e 0xdbc00c821d01da)) (q (w 0x8fc06c805b06ea 0x9bc325400d8516 0x255a0a8c15105be 0x321c1fe864b02ba) (w 0x58c0a88ed9015a 0x14ec1a7838902fa 0x82c0b181ee82a3 0x2ac1a185571866)))))) (q (q (q (q (q (w 0x14ec20f8eb707fa 0x192c764815082bb 0x2b476c415182ba 0xff434a80c107ee) (w 0x2cc50c41e38a76 0x3b640be80c31d92 0x2ce29d860702c6 0x5440d7812703d9)) (q (w 0x228c0ae81e30166 0x85c1bc82128167 0x3adc05a80b6824f 0x3fec0594151883e) (w 0x36402d836f043a 0x3b4006828b047e 0xe22006c05b06de 0x80c10680e10606))) (q (q (w 0x2b46ca8151016e 0xd3c338836d06e6 0x180c5168a970016 0x6943b380d9043a) (w 0x3402d836f0846 0x18c405e81268167 0x261c1b988310366 0x166451680b30a62)) (q (w 0x8743018a97164a 0xdbc006876701b2 0x2ce21181a500b6 0x39bc09380bd0271) (w 0x2de1b781b30c62 0x22cc29882270b59 0xdbc4c180b706e6 0xb844fb40b78016)))) (q (q (q (w 0x76c2d680e1002a 0x49c33981e103be 0x18dc0618a2d0a4e 0x36400c821d016e) (w 0x69400687670016 0x2cc02d836f0846 0x1ec404384b88167 0x49c0d781df01ba)) (q (w 0x14dc31b80c3145a 0x83429584b4810f 0xf7407781eb035e 0x260c1b98671015a) (w 0x2cc29b836d010e 0x1d9c00580d9043a 0x69402d836f001a 0x16c1b781bb0846))) (q (q (w 0x2652006c28b047e 0x16c1b7800d1fae 0x9ea006c28b0486 0x16c1b7800d00aa) (w 0xc707400d8032 0x1563ac8a288033 0x38c43d4894d192d 0x1d3202dc2310792)) (q (w 0x12dc49c408797ba 0x2de2ca89248167 0x34aa06cc7291445 0x5e457f40ed8c76) (w 0x4e627a87e4824f 0x16da0a8c68f1e1d 0x97466f415d84ba 0x6ee12583dc834b))))) (q (q (q (q (w 0xf4a0edc16f1645 0x14cc52041df8276 0x78e0418af483c3 0x69a0f5c2591459) (w 0x15341dc41a784c6 0x81e1bd84c68407 0x248a105c59d0e8d 0x1aac427420d8016)) (q (w 0x89e2ca83d0842f 0x22b2137c6a9157d 0x934399428b8496 0xb8637186ca85bb) (w 0x35a173c6db1351 0x1fec46240d784ae 0xc0e12e891a85e3 0xbe21a0c51f0a8d))) (q (q (w 0x92c53942f985fa 0xc4e06383128687 0x7a1b2c243112d 0xf642ae401f8226) (w 0xdb619488b48227 0x8ca19dc33b0465 0xcc4119433d867a 0xde634f82328663)) (q (w 0x8ca1c8c6970465 0xe6c119439f8d32 0xcce19982328737 0x8ca160c2c10465) (w 0x224119408f811e 0x21604282328113 0x8ca03cc0790465 0xdd411943998732)))) (q (q (q (w 0xaf615e823286eb 0x8ca153c2a70465 0xa3c11942a5854a 0x2360468232851f) (w 0x8ca151c2a30465 0xacc15842338586 0xa6615982988563 0xd22161c2b3068d)) (q (w 0xacc35343478566 0x25e15980968693 0xe3a04cc2b30131 0x1bb411042b38566) (w 0xe3e2e689588443 0xe964ab868f1049 0x218c41183b10051 0x21ac4f4865309d2))) (q (q (w 0xcf404280e48053 0x1f743c240a98152 0x1c941f98ec68763 0x22fc012893e8773) (w 0xcac42c43bd8d1e 0x39c420589b487a3 0x272c53a880f0f9e 0x1a442888550236)) (q (w 0x26bc28c83d11d3a 0xa6404386b30d7a 0x47c0f880370156 0x35d41b688a304ba) (w 0x23844f08a89134e 0x25f42eb85c91e0a 0x14647a4411f81fa 0x108c4ca89af085e)))))))) (q (q (q (q (q (q (q (w 0xf4e3a98a0e87a3 0xf764d983cd1659 0x2c821fbc63314bd 0x183c2c38a251886) (w 0x4ec2b343f98a8a 0x311c4be854508ea 0x163c292413b8966 0x102e18a8be287fb)) (q (w 0x382199c3331909 0x20c2026c0e5009a 0x1a02208cb250816 0xa6220ec4e3006a) (w 0x13941758035806a 0xbae29786bf0d02 0x20c2217c02d0131 0x10ee71181a302d2))) (q (q (w 0x10ee21d883b1061 0x20c2220c50d101d 0x2e1414984638242 0x5b41ca825f135a) (w 0x123e03e805e88eb 0x15146728d151cfd 0x126e04781a28923 0x68c0cf8d8908c5)) (q (w 0x118e5c2819f82da 0xd7a13cc279127d 0xf4680435f8202 0x12460b68490807b) (w 0x1c2c2a48abd0749 0x12d623c85a68953 0x2b4a25bcccd19c9 0x11f449d44b999f2)))) (q (q (q (w 0x1c6c4805e897b 0x94202fc545072a 0xe8c24744c78c76 0x2e021d1c0070a8a) (w 0x123e09b875f0952 0xe921d4c7450751 0x11a2254ceef19ee 0x12da09fc13f0512)) (q (w 0x13c5e442898a8a 0xe0c18582b0809f 0xc2e1aa8173176a 0xe92247c61f091d) (w 0x8640d781b11e42 0x57c1d244b7842a 0xa44524415f82d2 0xa4603c8c8c82d3))) (q (q (w 0x160a0f3c4f303cd 0x17d41b944cf89ea 0x18cc43a44d78c0a 0x3ec416186fe89b7) (w 0xbac1bc42c38dd6 0x24642b081370e0e 0x1bfa175c59d1f3a 0xdca271c52f0d8a)) (q (w 0x16145be867b0742 0x2ac19e82f48743 0x22441844e5851e 0x26944b3407d80fa) (w 0xa8c0bd8ad48113 0x3d9c25842a386ea 0x4242a9801c89d3 0x29c04280dc803b))))) (q (q (q (q (w 0x17640148aa489e7 0x234a014c71d079a 0x15340ed45158a16 0x149603888dc83b7) (w 0xc9e193806d18e1 0x325a295c0890af1 0x13a421645378a1e 0x3d3c204840500b6)) (q (w 0x1fcc28b85370fc2 0x27a45668d7510da 0x148459e405b90d6 0x16e118805a8a6f) (w 0x1bea272c6c909c9 0x52e71c84eb0296 0xdca275c3590ab1 0xcf407245478a5e))) (q (q (w 0x3a322a4c24b0156 0x124c153807902ee 0x2f647c0887082ef 0x102461d8fca854f) (w 0x30b43f082a7080a 0x8c44b48acd076e 0x21ac4f48d7500b6 0x46c1ae42a78e3a)) (q (w 0x159e2408f4c8abb 0xaea2bcc30d0561 0x27cc3d48069063a 0x35d428a861d101e) (w 0xd7407e80b28577 0x974641451586aa 0xf141ac82ba8b33 0x14642dd87351b86)))) (q (q (q (w 0x21b43e486b50e12 0x27a4431882313c2 0x1c74434885710d6 0x3a41b942bb8bb2) (w 0xfac07780328b3b 0x16bc6298ac68067 0xfae25686ba81df 0x15e221dcb850875)) (q (w 0x34215405780ae 0x30b43f04579852a 0x27ba1dbcacd076e 0xf3451e45a780d2) (w 0x10141db87d28b53 0x16b61e28734876f 0x3fe201dc4050075 0x1e8c5f58c2d1602))) (q (q (w 0x27a4115838f10da 0x21b403a8f1310d6 0x15fc3fa45b78456 0x162c50d81370e8a) (w 0x1e404288308aff 0x17065238830810b 0x8342f8c1351255 0x17de69785c08beb)) (q (w 0x181603a8e471ef9 0xf0a30aca790a21 0x30ec613842b0812 0x305461684b10fc2) (w 0x2c0443687f3071e 0xe3e38e886b13d2 0x302a1e1c1351061 0xf3459b461d9f3a)))))) (q (q (q (q (q (w 0x18de3498e0e8c63 0x204a325cebd1301 0xbd2339c121025a 0xfcc4cd80b50d9a) (w 0x6bc03e40b58016 0x22aa33dc98d03da 0x18ec00a469582f2 0x104e28c84128d2f)) (q (w 0x1b24510869706e5 0x34c47fa46978d8e 0x1a5e00586968d33 0x23fc3598be50e6d) (w 0x19044a282a71d3a 0x21a442b886313c2 0x25bc4d885190e3a 0x9fc692469f8016))) (q (q (w 0xcfc36480ab05ea 0x1a7c1f983951eaa 0x215c11088a702da 0x21ac40389b110d2) (w 0x21b43e4871b12de 0x1a2a17ac00b0e3a 0x12340cd825106ee 0x2bc424180630c76)) (q (w 0x23fc35986d10e6e 0xa9c1958e9d1aca 0x21b43e48641128a 0x21a442b886b100e) (w 0x25bc4d885190e3a 0x66e005825d02da 0x7c42a683550e75 0x6943c980ab1026)))) (q (q (q (w 0xfcc1ca8f55034e 0x97417a80fd0336 0x884453867702da 0x201c4d8886910ae) (w 0x1f2438d896f10d6 0x66e005871d10da 0x1a04002827f06bd 0x12422e84610d2e)) (q (w 0x245c5638e5f11fe 0x229c0cd88c70a56 0x1e8c6ba871b0442 0x201c43687830f92) (w 0x21a442b886b13d2 0x14642b58fe30e3a 0x66e33b896f1362 0x6966b283010529))) (q (q (w 0x112c1ca80ef118d 0x5e40d289451526 0x194c30b88ff043a 0x1c242dd85ad0576) (w 0x1c6c4db87650bb2 0x208c43687f30c82 0x21ac4f4880710c6 0x18dc38e886910ae)) (q (w 0x25bc4d885191fc6 0x383c31b819b0016 0x25443448eaa81df 0x10641f986970e9a) (w 0x1c0c1fd87488337 0x3be38780ee834b 0x33620d3c00b1519 0x3d5442284470e0a))))) (q (q (q (q (w 0x2062128c00b0832 0x1c3c431864b1e22 0xdca077c71d01de 0x84431d81dd13d6) (w 0xfec20f80c1002a 0x2884125817907ce 0x18ec79741dd8016 0x5e429480c30aae)) (q (w 0x3ba153c00b0496 0x3cc2a040ef911e 0x12c215dc6250c8a 0x186c289864701e6) (w 0x2da401a808685eb 0x1d340f88701006e 0xe243858192806b 0x107c10c830d0b8a))) (q (q (w 0x169c251419382da 0x9fc0f14301893a 0x104025845b056e 0x155422e89ef0932) (w 0xc0423e85831316 0x5b430b861b05ea 0x18ec0e141e38016 0x16640f68373035e)) (q (w 0xb440608a0502ce 0xc060058a210f22 0x59c18084c70905 0xc360778dca8603) (w 0x20e442b82770df5 0x14642eb85d9076e 0x230a13bc409080a 0x1a521afc39b0732)))) (q (q (q (w 0x1b4c164437782da 0x1e7400f818c8593 0x1fac3f6877113c2 0x203c2748f4f06ca) (w 0x45412185fd0fc2 0x28ac1428360803f 0x10b45a087eb0ee2 0x203c27487a91c62)) (q (w 0x90c08a850f129a 0xd8672587ea850b 0x3b7a1b2c7050e99 0x371c625439b8ed6) (w 0x2134370848d1f5e 0xede4b58a2117c2 0x228c7d7851b17e5 0x2aec328441f92d6))) (q (q (w 0x22bc67244998a32 0x1264328847d107e 0x1d6c0db44998a32 0x4943ad83a4893b) (w 0x2ab414444a38a8a 0x30d20a0cad30282 0x12c646182898262 0x182c3e644c78ad6)) (q (w 0x53c4d5877089d3 0x27a4616880f09d2 0x364c3f687f10f3a 0x131a0a7c243079a) (w 0x1a4c0db44c78a8a 0x2602294c9b509d3 0xf6c294452b8bb2 0xb541a983828aab))))))) (q (q (q (q (w 0x31c22abc00b1d6e 0x189c3d18c6b00d6 0xec3d4883f0a16 0x53c20284090486) (w 0x53e14083928077 0x140208c1b0749 0x2fac0c680fd0202 0x25542b5879d00d6)) (q (w 0xc8c117404180ea 0x303c21688910636 0x2c9402087ed106e 0x90c4da84e711f6) (w 0x25ac4aa89a7079a 0x12142a2856b0962 0xea035c97d11c2 0x1d4174828112b6))) (q (q (w 0x139c7f1896f09ce 0x1d454e818c845f 0x318407e822f11de 0x53c01d422f8486) (w 0x251c4af88f100ea 0x247a01dc22f12ee 0x53e00589370e46 0x4f438a85c90a56)) (q (w 0x1734035803b029e 0x15542ec85e10bba 0x177403586a10b92 0x17242aa85d90bc2) (w 0x237409888be8077 0x8be23788c6829f 0x1c8c45581311191 0x247c630822f09ce)))) (q (q (w 0xec5a9800b126e 0x17642f085dd00d6 0x20fa01dc5550b92 0x30ec466406b9c8e) (w 0x381c2f7850b101a 0x13242898c3e85d3 0x1a2c1558ede8637 0x108c34686770ed6)) (q (w 0x1234005899f0c82 0xba42d8863d0a02 0x7cc0d683c10636 0x90c4aa89a70c82) (w 0x26d44cf88e10aa2 0x172401d89b30c2e 0x6b62aa896b00ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1892404),(2,25994340227052891329839108),(4,614076595801589187452196003871),(5,163),(6,4362502177),(8,8302025743298309906577),(9,119860593524871),(10,67103315863271821324558481),(11,123709488275657),(12,991284),(13,15385147559110341468186),(14,8296317644669966025715525330837525),(15,10323037385189537887314687580033055724582859956249),(16,1315075283132653581),(18,16711688345),(19,11073994836),(20,309521583406439603813541650464),(25,869295893689450548),(26,344404972012520439876437936699615713075241),(27,116561655931021),(28,896314743211597958),(29,64984375030790033368424501),(30,7969952819826344042629),(32,38458527424158211045831335391512132834218817601561),(33,1135023664799686749),(34,86441664369572614550798343),(38,7674638256168252833927),(39,972895731307323527),(42,1139543211977056444),(43,126455045546025),(45,933440945686727480072011685919),(46,109414159106183),(47,7969961830873352577159),(48,9482639882014462361750),(53,874005314735618278940332957704),(55,16980385985),(56,1139537164662710374),(60,79723788034088),(61,76472860080309007312625748),(62,84122438541352),(63,14295834777),(64,42540387319448252842171766540045312200),(66,80274080735272),(67,9335115471768526487716),(68,1657456617690325089),(69,65289410570969868984828037),(70,110510113595432),(71,84122371432488),(72,65289410719603500095029393),(73,968384433152589977),(74,968378385436033159),(75,7379346223155702169641),(76,7379382251952721133609),(77,557139516568461730043227414661),(78,1080987069898621072),(80,10367579136660699881489),(81,9150287705672744706081),(84,7674624745369370665000),(88,71334740861516989435453573),(89,626459623230327427493937692812),(90,5131957243477439614120051053142169),(91,968387732828315801),(92,66800826099900788803485832),(93,3568489495869432145972232978303389259463270408),(100,67103020796438582157107350),(101,7600927857560291246223),(102,571993285661066193087746924678),(104,42540427928838137373727211241558245496),(107,4462645154196358469107155039518856),(108,990912328974688415),(109,337600155542941747465321259437520655016056),(111,968380035508781209),(113,114860054490514206059208712),(116,8523409190731657134287),(118,972895730904850567),(119,64987585124560023428177973),(121,1012731670886960647221872500768),(122,16913473660),(123,69823546729544850930417811),(124,16643981415),(125,123709488275615),(127,168797668190788820784223236571619326476292),(129,122416283436329225825755142),(131,4237311747681774469810101278292298413587349508),(133,10330361346456203501573),(135,7933005263191407755399),(137,4612100396326914007069),(141,14647097636781151133702),(142,20771337599837721755763337266649415684),(143,11512965616791938781019794518075354079581344929581572174115015561176186901),(145,126454441435166),(147,87421308928086),(148,117108525670534),(149,117107988783156),(151,16711352344),(153,15436283928),(155,117108257234996),(156,1117015317967151224),(157,626472621212241802047096029268),(158,116556286443604),(159,1121514519010517044),(160,38219767543784219306581906967927750709),(161,68010157743385838343037070),(162,954848893111279669),(163,7822104116319625445429),(164,7822122130718134927413),(165,4237642504136405632161615868210908651648827436),(167,8486461622547485261848),(168,1139547605190885472),(171,8191345248066774179987),(173,37480722203628425615786028),(174,7969700589106730508421),(175,84122774044792),(176,1121514518138265747),(177,9150598491985956544632),(180,101165002293288),(187,8523364123394603802664),(190,8301967182756440096913),(192,6653175108602654943965477024768021),(193,2213847997219260760072),(199,77379554481079565893968025),(200,136899667681308),(201,4665503919204469241527874037735577),(203,16711860310),(205,42041521148075315229246574872363188369),(207,65289927187891973445066884),(210,9445872506201548628125),(211,633901773380108981305433366678),(212,124257968726189),(213,38387564232372776082063408),(214,185596003978419091053046212806722165150090712511119385),(218,138553901179004),(219,136354877923448),(220,10201538584),(221,7564070381167729320071),(222,16644882552),(223,1013430327178879111),(225,4503234731298638596562915014361230),(226,972895730300821651),(230,633900261816934025358023565432),(234,9445872500154771898583),(237,968361341596369043),(238,76473450389646657709121681),(239,8043753310768690602117),(240,8892253987565024190600),(241,629983153593400689164280538988678522885286239975166037369842301823665294562107410),(243,9445818463005751959728),(245,9445746396615620681873),(256,1013430327111753878),(257,8486502191234996043923),(259,896305396557455412),(260,106115691200564),(261,9335065929424986906758),(262,8523395679932774555780),(267,38085258954455229361668140),(269,117658348167263),(272,911223011752837728389030027281),(275,8523364150336397279385),(279,959348642702131224),(281,6789194543930004275240),(285,14362288180),(296,42041521148075012186112427717809135766),(301,69823657410009289765150852),(308,557138912105542943020329926758),(311,33853944744784538091667500),(312,1153060607526371541),(313,76473450380641657678979229),(314,711654513232584737),(315,10323037385190036347800724500741089309864677867551),(316,12885737536),(317,9150296712871999447073),(318,77379554481080116186423441),(322,84566322259472694372942767884441747489040233012650009),(323,1315075283132653572),(324,544758000333801460179369902104),(325,66498779238544156535169158),(326,84936484700433901674733588),(327,11611185192),(328,53198639737299335484858408),(329,7969961819876021706887),(330,96718677764131257546350633),(331,11074052148),(332,774709854475821097),(335,1787975236655292420),(336,15436333086),(337,118206560108584),(338,15503515688),(339,8892299031258013606033),(344,1035923583015108649),(345,9150449853403419287593),(346,972892978300379257),(349,435582533303409925842719967248893776142377),(350,12416507944),(351,569517706854737671956068507798),(352,12416589864),(353,2854839791215024343043939154267191047443578921),(354,1000352270494138392211066626080),(355,1139547610023649464),(356,314470925933356883128531533872),(357,38085074311363110877102110),(361,8191322748760469250202),(362,102266259734690),(363,96725429056282854917644313),(364,13023730101353877544982),(365,990910129816248341),(366,549703714644382320567417708686),(367,67101729398243836627697809),(368,477901982886594815883943747725),(370,9335178533710866424028),(371,314474553079813667132507963450),(373,596755109130455909655239041177),(374,1753174),(375,5111711971772292256281481385705525),(376,8523368657783174086788),(377,5030515478852723785504544193970192),(378,3568292112821534112499934936021202642653323305),(380,34155733401262083918848032),(381,626470506366834265832541364386),(384,344401482180499782848202372521805352534046),(385,4381522934052627903213456376086673),(386,10201530392),(389,8486470648991214256169),(390,7933054824775393484853),(391,67707815860246259181011094),(392,72846488364282292471103628),(393,4868347824397788202099940894433415),(394,544751954487240799467821211788),(395,11806767449630455439392),(399,3568263527607189246879915393821370851401130001),(403,153825243599987664419887988331581316194313),(408,106114751782952),(409,62870599701049876713406504),(411,1139543209829343394),(412,1085469776657268881),(413,106114751766568),(414,97318390079528),(416,4169401061503622676497),(417,527424421120595743921331740817),(419,8855301943827497320489),(420,1117024664419893289),(421,968382232652865668),(422,8855301951524279926928),(423,1466420),(424,2398261396959851085841),(427,959367887646138420),(431,101712878960664),(432,1445702213657075737),(434,1139540462862303411),(435,14362280022),(436,4665489063924366819391797042790548),(437,29319845655362830996938769),(438,240182433026621697452956360721),(439,16711622708),(440,846777896022474804),(441,14631420108),(442,12415565864),(443,118207633670168),(444,1974312),(445,12416393268),(446,1387177408263856153),(447,3394583733124747919368),(453,12953526324),(454,7084401006900166230069),(455,20771641868173959839391464044267569183),(456,16175128616),(460,12416393256),(461,5132063720527172474995259718516893),(463,15503794216),(464,9445818456958974992544),(465,65289927318514504312086568),(466,80273342496888),(467,833250051756654632),(468,636377652720728908618011975732),(470,1878035133500973082),(471,136901815468084),(472,3579051189256885346329),(473,309519164669266573278274854934),(474,981889732597473426),(475,1551071085004625694432476439980497886239325411108546936857),(476,1153060607526183069),(477,1711436585461260333),(478,136896043286552),(481,959350843269857414),(483,116556756353108),(487,3568292112821534100119627774984186879459794973),(488,500937685973619976815002565263085600776233),(489,9335137989766125912128),(493,2039848),(494,623996739030503505968629194772),(495,77378373727300121617735825),(496,126457260007496),(497,1139543211977121980),(498,990910679572783251),(499,1139514621251829917),(500,77379554463065167250063519),(501,1639378441399296044),(502,557138005042184789482498416793),(506,828749752678121524),(507,9150598493086072537208),(508,76473708644076886600949880),(510,9187564039927376830671),(511,1135012671898640437),(512,9224385467181551575197),(515,1008893188150665249),(517,36557989103176568615828316027817656455),(519,32038895686787773401235486),(520,299483877805032712614996692024806098436228),(521,911162256478240731553243602985),(522,477898356109135971996419629198),(526,1017926228882071685),(527,337596666116700528635621361922212821729305),(535,7379382258549992243241),(536,136353804124212),(537,12953264180),(540,633901772974213054940499288148),(541,65289004850688287699026066),(542,569517707998593444808884486297),(544,980482667179540403122501918786),(545,13489913968),(546,557140118928181498678174949518),(548,118207835963539),(549,633883637795502606018277515414),(551,77380587377133458239512721),(552,633901772789642016570379354272),(553,2292140091871939281655592816713753),(554,12027736550504854511622),(555,999917878962077875),(556,68010194893611054184792209),(557,950348591616016516),(559,1531277205324800073),(561,65289927187891973445066902),(562,8523395679382079217814),(563,136352931766392),(564,136900204724276),(568,69821627624063964916482065),(570,972895729965310105),(571,119860593467525),(573,954875284611965060),(575,8043753310768959438996),(577,139103053660317),(578,16644644984),(579,34156139337704900969791505),(581,61147003104698635621975339866022871084),(583,9187451443335125729332),(584,569517707998593444808683356313),(586,1035941177416278150),(588,294039692342510601393043689219457718362132),(589,65288783381669163635449896),(590,614083549412853598063955009656),(593,571993588077164179517206462584),(594,1153060608667312316),(596,4381532852987742623118745482068088),(597,8744729581171271843976),(599,12839492374438441811996),(602,968391028141760564),(603,36889930966756450204000665196936855672),(604,4462664967283387007182228157538357),(605,1008927826794635420),(606,1121514519010205767),(607,4685909879623765975069),(609,38385793119739176460476436),(610,7464233777429254097189286195888156),(611,74961518351890469444583448),(613,1639371844329447468),(615,7933045822529713258646),(617,968380033629454388),(619,139103322218702),(621,77380144799410672119767247),(622,7379368705414207340568),(623,2064508),(624,139104932864153),(625,77380144857960215316136109),(626,9334899273145271853096),(627,4686035998006323879967),(628,136347965653032),(629,12544200348021551439909),(631,1657386791655301168),(633,62870046285209169761968168),(635,8302007728900605714585),(638,9335020892328060756020),(641,959348643239854132),(642,136353803845684),(648,999917328870719647),(650,51180409794958506420517256488817229877),(651,12987016787981436035104),(656,123709689569481),(657,118211795820596),(658,1139537164662259740),(660,16643981352),(662,240188780772654411993527296020),(667,68010194902618253036880031),(671,136352931709030),(672,123314344747336099095494722),(673,1153060607123234868),(675,1085491219885859022),(676,62870525909568882736169000),(679,4612122911576070422557),(682,983080),(683,828758000491815062),(686,119997251173943606910558214),(691,99136086636484343516962823),(694,31133418915280303409061913),(695,1040455223410811033),(696,136347495743540),(697,126458065313876),(699,106390084321065883868045337),(700,96718677764131257546309673),(701,3568500369119495685656052648375407914512433158),(703,77682818931132251730288692),(716,66498484090637877402304657),(717,136904298897601),(718,69823768099481484590203084),(719,1121515618521759816),(720,1117009819066105908),(722,15791264169551718588448),(724,4612230989720588820528),(725,977365239832690760),(731,62642404865037224442543075635033792537),(732,64382863906313925882445969),(734,8191322758109539328135),(735,15436775508),(736,8117535783460613013638),(738,126457260597391),(739,1387177410411536413),(757,25692072022792769380810781),(758,2515281263158786803703400460992540),(760,972895731307454597),(761,77380144799411770892738717),(762,8523395679932775047321),(763,4685786330319831714912349996687506),(764,139103053717710),(765,121510330744989),(770,8782582961935974879009421356433433),(777,279805582297348167637781389332),(778,313096668005384477856171734203377827160209),(780,986407080079646870),(782,8117549295362765340820),(783,10268745780),(784,9335011874131072393349),(785,84627943648315083336130577),(789,2150173131189928875084353894891550),(790,2555846082063747991168796903096350),(792,864776898751209525),(795,991272),(799,16711843924),(805,954848891366023261),(810,75263528333241715897958452),(811,1139514621251829812),(812,1878069767647240212),(813,136905372664001),(814,15033229408),(817,314470925933356883129001181216),(818,11806208974137992618001),(819,8302007728900404772999),(825,707149264137011326),(829,299484209807783142037889015695074405810216),(830,1013430327178879126),(831,29319661219451688064376857),(834,15436873824),(835,136904231084128),(841,1892392),(843,9335119972616891506833),(844,569517707998579934008257536150),(854,9335137992517187469517),(855,131957436039342),(858,1711436585461522509),(859,66196547783641049131622548),(860,1639371844329504812),(871,864792293592432692),(878,136901815214132),(880,8892371093253319286929),(881,7121303503895436451997),(883,76473450412173454421926028),(885,131407076245678),(891,84631596490944097546346504),(894,93095995991450509312958484),(913,1004420928699408543),(923,344405636951083934969029613263178094059670),(924,8523368657784918917252),(926,9482765988851342614706),(927,959350843269759108),(937,1157564208629350464),(941,8523368657784918974599),(950,8486470664937689784454),(951,11806208975237504294929),(952,14647012049144898576388),(953,563000535318700052),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1013431976379170969),(958,12885893184),(959,229252201357332),(960,3514653),(961,3547445),(963,262466260059102798556430442500),(964,3350797),(965,3481873),(966,3547409),(967,34155733486841473699938324),(968,626464157218677831915835392145),(970,1121514517668708511),(972,131956831412336),(974,3449113),(976,3514649),(977,3547417),(978,1008928926910234782),(980,262470492037476332793191841836),(981,3547421),(982,3383583),(983,3318049),(985,3252517),(987,4612122914324513988633),(988,1265562078530674713),(989,3252519),(990,9335174017465445949646),(991,1842028325774876678),(992,163281033789460),(994,3481897),(996,3547433),(997,1387177408666705940),(999,1783483730447679532),(1000,89471357796387604540751878),(1001,1819512527466643500),(1003,154485410668564),(1004,3121461),(1007,101166680875060),(1008,14942340130748496445506),(1009,11363577191111498047513),(1011,534850851397385166723711402130),(1017,3547457),(1019,8781690634857772212399),(1020,3252549),(1021,14429642884),(1022,84632629477127711229132808),(1025,1661872247864344584),(1026,3481929),(1027,3514697),(1029,1860038329325281306),(1032,68010268698601747398205585),(1036,229254349103124),(1037,3449173),(1039,3514709),(1041,3416445),(1045,4503229787093308596941964618891398),(1048,9798992004),(1054,571986635831251618766458634385),(1058,968380035106226335),(1059,8043748802220925706402),(1060,117110941655092),(1061,180758892994059742028555821076),(1062,1117012568181407864),(1067,3481969),(1071,3136239255646682480669),(1072,106113744945204),(1075,101166815035444),(1087,1139534415213011094),(1088,106390084321065883868069917),(1094,4381532852077838083537249342062617),(1095,1974393),(1097,1139547610023682263),(1098,106389641527147772022104089),(1112,702645110458195989),(1115,8523368657784919023751),(1117,77380587521266242058182813),(1125,12101573072442572177416),(1126,4685909887870908629023),(1127,1035942826683719814),(1140,869295894293635207),(1150,38385793119739175319576596),(1152,29319845686892426971840520),(1153,2576128492272046993798201755557932),(1157,15089819494550180372486),(1160,2576106207839370768051042945015828),(1162,626465669888815046177879900213),(1163,84627943648308485461057558),(1164,1013428677710028948),(1166,8302039254097997709509),(1167,1121517267924459716),(1168,517249969199440316075822910370519823327278),(1171,1121520016971981000),(1172,99143871594821866819780681),(1173,972895731307413637),(1174,138001461477542),(1175,38387564200849226951163935),(1176,7674561691126296838279),(1177,8855121764102300934165),(1178,8301958157964865118341),(1179,9187478468785342161058),(1189,869296994543485073),(1190,123314603042287727034376258),(1192,1130522268155822230),(1195,1116972980930379896),(1198,11806425149670160670752),(1208,828760197904244788),(1222,64986884076248522906828936),(1229,477901681466873220910678270105),(1244,34155733486817281222803473),(1245,136902620471368),(1246,16711745608),(1247,38388006873149807557607455),(1249,4612172460519766851616),(1250,131401304367238),(1251,1153060609606951132),(1252,15436677192),(1253,3383679),(1254,136905304825968),(1255,869289296955359284),(1256,1878051627853062169),(1257,16712073328),(1258,869299742987010207),(1260,139101174267956),(1261,12885745728),(1262,176475173322772),(1263,1157494381789249600),(1264,3416405),(1265,172884213875458018691234231915361341915180),(1267,83570937364504),(1268,3514721),(1272,136902083600448),(1273,119998431797099967476572166),(1277,1040449724912705683),(1280,38387453479834795660148768),(1281,136903425777748),(1283,36225844417990132628495784935043547281),(1284,67101249760377172994998414),(1285,66498484090646673965162650),(1286,136901949448244),(1288,11806208975238309601309),(1290,9445746394416463192209),(1291,7933005284632488460420),(1293,990910129816936500),(1294,1153058408234164276),(1295,16644751480),(1296,1139531116677685405),(1298,9335025395928627650708),(1299,14508622630536774728990728),(1301,3416373),(1303,9445872508949925167261),(1305,2793781),(1306,29319845709414272392757277),(1307,139098758258740),(1308,11806425149670160539665),(1309,10330469437794794242065),(1311,1013428126947205273),(1313,968380034703474847),(1314,57429880105953286979477646),(1317,671105070129446965),(1318,563000534983155732),(1319,4612100396326712680473),(1320,4612100382582011887636),(1321,1711436584387518493),(1324,176475643224084),(1325,64987179116064012466552977),(1326,136901614051380),(1328,3121473),(1329,9445872493556225548445),(1330,16912449657),(1331,5030592245946530154435173256724630),(1332,9150454357554480742416),(1333,5192918372444743792047299422183624),(1334,544758907139085310978716827701),(1336,11806488200064138469401),(1338,3449161),(1339,2892105),(1341,7268431542941894909960),(1342,1121513416210751540),(1343,968391031698727045),(1344,4612122919273994256444),(1345,4612122918174146920480),(1346,954848892909838389),(1347,1040450275608535175),(1349,869295895099056180),(1351,12987079838376621506589),(1353,106115690905630),(1355,117108525670452),(1356,1589824000480419869),(1357,140754200223897),(1359,2398355985748044546068),(1360,314470925933343360784240459793),(1361,12987016787981905764384),(1362,4612122919274463854624),(1363,4612172442924828983328),(1364,136901949571124),(1365,65289927088808932613865604),(1366,120960709206217),(1367,34155733495824480477544465),(1368,58033088484009311853781017),(1369,9445602263833815408807),(1370,279803768724151291762180300820),(1371,2564879737523100621890319929604553411610689681),(1372,549697972062271710891632468118),(1376,864795044049289269),(1377,1950085029682266120),(1378,1139479978447175704),(1379,99136086609449551411879961),(1382,12986944727088862855199),(1383,7084410015748688412725),(1384,140754200231988),(1385,5756068781163868618805),(1386,101166211055668),(1387,4612194975767178092576),(1388,34156213124710336557350944),(1389,34156139337732942207516704),(1390,950360687451996212),(1391,968371788164882567),(1392,1153058408301273140),(1393,534854176828846334940351094837),(1394,10330559504839942021139),(1396,198092471764557110219083251720),(1397,279803768023161519357078741012),(1398,7822320292946741272648),(1399,4685721949276617124904845429678230),(1400,54504352009753514187713982967000145928),(1401,1139548159443697837),(1403,29319845686869884097691656),(1404,11363464594522804396052),(1405,864776896871931929),(1406,126458199531606),(1408,12987070831176427577376),(1410,154487558414356),(1411,2629913),(1412,118209245290548),(1415,122060220833945),(1416,34154552751087973879250964),(1417,8302025744948517314766),(1418,66498779238544706425299091),(1419,62870636653085369849487502),(1420,693321382779867144933582512148),(1421,154489773064252),(1422,12987079838375883300889),(1423,990910679572750469),(1426,117108659953811),(1428,990910129816715336),(1429,235299515310100),(1430,614066017663774060303509528596),(1431,68725181423645),(1432,3579091739247865233428),(1433,113260906021007),(1434,7785431311701242953865),(1436,7969961794035753451544),(1437,72544072590566583067730086),(1438,68010194889103605864071327),(1439,68010194893611054185111712),(1440,19647258394216945212899348),(1441,12987079838376688607261),(1442,11806479192864883712025),(1443,113260906135695),(1444,22064667280066536146149396),(1445,10920801280799883444249),(1446,9150553418602596302968),(1447,1153058408905760952),(1449,14228062292),(1450,105565935476894),(1452,10469826588),(1453,15436316700),(1455,118761685827731),(1456,74961592143371466978656376),(1458,869298643609600157),(1459,109413756452999),(1461,65288783381669163635458182),(1466,314474552489378214395135647773),(1467,16711139400),(1470,77380144799408473029337248),(1474,7969822190145161576581),(1476,571994796929120273702052946068),(1477,8707854109071897624645),(1478,1657456062095818800),(1481,12987079838376689000521),(1484,8855473099851636269140),(1490,77380587521266241387331744),(1492,1080943083862237225),(1497,1080943079768596521),(1498,118209849376915),(1499,101167016493119),(1500,8191183127276483240086),(1504,136904298922177),(1506,954848893111279751),(1509,9335065929974743187604),(1511,1878069769794920477),(1512,75263823593770421912248452),(1516,544971293200875552),(1518,138004548583588),(1519,12987079838376688607257),(1520,9150589481488032718968),(1522,186931808477204),(1525,10330505466592283009046),(1526,990910129817329812),(1528,9150553421901131186296),(1531,1040453574143418569),(1535,10330559509787811454981),(1539,11806208974137992667153),(1541,990910129817288852),(1545,10330505466592283009044),(1547,1013429776952729726),(1549,990910129816895621),(1550,1040449725718405270),(1551,14508622630532926236950536),(1552,14508622630536774728974344),(1555,544971293066657824),(1556,968378385436033183),(1557,972895723387936791),(1559,1134976381840236629),(1560,623989487689483388551901184148),(1562,66498779337617298539855896),(1564,1589788262325731336),(1566,29319919527915765965029384),(1569,972895731106521223),(1570,122060287959187),(1571,9335169515514481582200),(1572,76473265944715673285705885),(1575,14362329191),(1576,77380144655278989489987729),(1580,2398355975300804935697),(1581,38388006895682649101434911),(1583,119688342092277903713206338),(1584,1121517267924459668),(1585,59543175707753136844439560),(1586,15532302638996890222600),(1589,240188780329932554224498057238),(1590,279803768797938268057018507284),(1591,8523368657784918950023),(1597,7969961829225025052831),(1599,999917878962102407),(1600,69823657410009289765077124),(1603,72845455265533977341075596),(1607,38387453479834794720493599),(1608,16711139440),(1613,4464440867097980248089),(1616,12987016787982040137801),(1617,4464621025928227135520),(1618,12986944728737324933137),(1620,16107118704),(1623,7342691439533838475398),(1625,1013428127752511641),(1627,999917878962176153),(1632,139104932790465),(1633,3579091735396017741844),(1634,7969961822626411495577),(1636,4169450602750603173905),(1641,115457101755155197461012511),(1642,34156213124709237045723168),(1645,4503205020737253030085446568378502),(1650,972895731307823254),(1653,477902286077402023408285507729),(1656,69823768085953089964859545),(1657,1657439569421647920),(1659,972895731307823239),(1660,990910679573217413),(1661,1022430378534166662),(1668,1387155418836803613),(1669,9445872506201683009693),(1672,544758906216522944908151144581),(1674,972895731106570390),(1675,1121518367436087446),(1683,999917878962176135),(1684,8302007728900203028615),(1686,1121518367436087431),(1687,8523395679382683246727),(1688,972895731106242695),(1692,9335025395928627650713),(1693,1139528917520195737),(1697,1130525566757953671),(1699,11806488200064943775769),(1709,2398355981898344538132),(1711,13577312605486161862673),(1714,13577312605486631624745),(1715,9187469458837173674137),(1717,11806353092076257116189),(1720,97867676172351),(1721,999919528296767638),(1722,67),(1725,1139543211977179324),(1728,67102725648525156399890567),(1731,7969880750134456926341),(1734,3407993),(1735,1139548160517439581),(1736,32040297616812779986280454),(1739,131957436039345),(1744,999917878961823879),(1745,77380587633858430155210914),(1747,4503234731599910820776388678795406),(1748,1013431976379072665),(1750,38386973855492673059938324),(1762,12986944727637813633041),(1765,14228070484),(1766,9335178538108174434461),(1767,1121515609998917656),(1771,1139534415213011092),(1774,1040432680536367254),(1780,9335178530961348853917),(1782,1657386790648406055),(1783,1139534415213011140),(1785,1040455223679312073),(1788,1153060609606779053),(1791,1585320401457225760),(1792,977398225181523992),(1794,9150292209824074612856),(1795,2515281262251981731506388558430236),(1796,1153060608667254963),(1797,136354944974960),(1798,25692072022796618007052313),(1799,1884281),(1801,67103352950413652806238343),(1802,968389931314954393),(1805,8744770122914773704864),(1806,990909029500002437),(1813,1139534415213011077),(1814,8191327264456402321558),(1816,15089914069593136472110),(1817,4612122914324849532953),(1819,11806353092076257017881),(1822,8191322751510926114975),(1823,10920801280799883427865),(1825,1035941177416278183),(1826,279808000370424893023302664236),(1827,1072075721021279122924192833544),(1828,762648444787387575371703951380),(1834,279803768724151286813908172808),(1837,229260858400788),(1838,106397573627091220791820296),(1839,12101424440460393652249),(1841,11806425149670295044137),(1842,10920711204958843764741),(1843,1711436585125765173),(1851,990910679572783237),(1859,869295895099048086),(1860,11363487112520941248532),(1862,59847953106111429574983815),(1863,7969862722541807911060),(1864,14610330271413866733609),(1865,119688268305299409180672066),(1868,11363433064927097757716),(1879,14905446628856040955950),(1880,13577312604384972365863),(1881,17614096554156082120668584884350394414),(1882,279803768797938281253037219872),(1883,105014904504479),(1889,76473450434700800018735264),(1894,702645113209921557),(1898,9150598490336890331256),(1899,76473450434699700238286993),(1903,9445872497402972487837),(1905,3023169),(1906,1013431426018943123),(1908,34154847944035745501708305),(1911,7342632901535245418628),(1912,126456723136576),(1913,15436611648),(1914,126458870620256),(1917,34154847921514998585786385),(1918,5030394144708872336056133819244564),(1921,25691887514808089223266312),(1923,1265558228897800221),(1925,9335169517714511872120),(1928,702630816807034901),(1930,12101573059248096878609),(1932,16711139415),(1934,10330613552982870097937),(1935,2039895),(1939,13422485576),(1941,41210530509533317509903960959219826808),(1948,1153060609606656157),(1949,16710819912),(1950,131956831289431),(1951,240188780329932567419241570324),(1953,77380439947315850935247001),(1954,126454441107486),(1957,1040429382202810518),(1960,9445872500151751557277),(1961,1139523419156750481),(1962,8523265057948509159574),(1964,1004404982089474194),(1965,2398355985748044677140),(1969,8194407950801318875095517702299680),(1972,124807321944214),(1975,1153060608063275196),(1977,12986944719391476154397),(1981,5192923322692747408753945948192913),(1982,4464440851152645595156),(1983,42540427911501233245253872567243161745),(1987,1157564208629399648),(1989,67103020796430335752716433),(1992,38385793119739175386734612),(1996,8523413689382341042342),(1997,10920801290145732263953),(1998,119861063303365),(2003,119687567112829833253822501),(2005,990912329042010308),(2007,9150485859658302169097),(2014,140754200207513),(2016,13422764104),(2019,15089733919008555704326),(2020,126454038781976),(2026,1040435979473903751),(2027,15033376864),(2031,1072075721021279122924192866312),(2033,107),(2034,991339),(2036,136904298913985),(2037,8117549295912521187534),(2039,10330559516384881221654),(2040,968378385436033177),(2045,1753209),(2051,711647910324084761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac1218eb51c15 0x31b437389ae85d3 0x2b42dc80fd0abe 0x32bc672431b8496) (w 0x16e40f78561116e 0x107c12580ad0636 0x4ec5f882e9077e 0x25ac0d688fb17c2)) (q (w 0x23842a285510486 0xec4d98617133e 0x121400585c90aaa 0xcac28c88cc8277) (w 0x25ac4da8e0b035b 0x15544cf813b17ee 0x397c7ef88088647 0xcac28c8c0b08ba))) (q (q (w 0x1d412189af0252 0x96c1df831a8727 0x1b841b98a7f05d2 0x28841c98243083e) (w 0x2fdc4b585451a5e 0x13241db42e98016 0x190c3128e070982 0x26d41c982e90c36)) (q (w 0x25ac19188fb1a5e 0x17244cf813b17ee 0x90c4aa89a70aaa 0xec4d985450aa2) (w 0x1e8c2bd413b91c2 0x3e409d42e98fe6 0xcac28c86628277 0x1fc44ae89ae8637)))) (q (q (q (w 0x1d40c687a10d1a 0x4341e5824312d6 0x161c25c8c1c8647 0x15140bf832317da) (w 0x172409d81bd038e 0xefc1e8413b8aaa 0x1fc434689af12ba 0x2c643cf87a110ae)) (q (w 0x454121864112d6 0x7ec7578b408647 0x189c3f0801f0812 0xc8a0fdc1150486) (w 0x4ec4be899f0d22 0x17242aa803b1366 0x7bc0d783a48277 0x1b0405681bb0162))) (q (q (w 0x14e4510824b109a 0x4ee07c813a8163 0x1bec6b286d502b5 0x1fbc51588571d32) (w 0xcac28c895d0fd6 0x32da0adc23d0796 0x26d425f88fb0e46 0x26cc69d88e10a8a)) (q (w 0x25f42a28e010ac2 0x230c01d85c90ad6 0x47c41a43238276 0xefc1e483c106b2) (w 0x14642a88eb50ca2 0x230c191855312d6 0xec4d985550276 0x59c3638736823f))))) (q (q (q (q (w 0x1b943fb43938016 0x21340ab81c3091a 0xb44060839317c2 0x19dc51081670f22) (w 0x1a472341578016 0x150400e890b1012 0x23ec118811f0c4e 0x154c1b688a302ae)) (q (w 0x190421185c901fa 0xec4d98955134e 0x176c470813b1186 0x14642aa83230656) (w 0xf4200ec9af12d6 0x19441df883910ae 0x26bc28c86411d6a 0x215c744848a80d3))) (q (q (w 0xcac3f587ef1456 0x10ac2048e30823f 0x189c2a0811f12ba 0x269c2e4823100d2) (w 0xcac2eb85cb12aa 0x70e4d989af0a32 0x26d415d8625023d 0x175c2e58955134e)) (q (w 0xab41cd42bb935e 0x381424980771d1a 0x1a412288a302ae 0x70c47d81670576) (w 0x17244b58519003a 0x26cc2aa86410846 0x238409d88c30076 0x2c4d783230bb6)))) (q (q (q (w 0xa6200ec99f0a7e 0x1a3400e406987f6 0x296a00ec0f9133e 0x391456c413b84ba) (w 0x147c1a083c90782 0x215c36a8d6482af 0x23da0e1c7ef023e 0x53c4d184bf0e46)) (q (w 0x318430b80fd1e7e 0x14643478937123e 0x6b44d1414f8016 0x2ada156c68f133a) (w 0x97415688f702ce 0xdb42cb8161113e 0x3f408a8553117e 0x1a3c2ed88dd12ca))) (q (q (w 0x1efc2a042ad8016 0x3cfc27682f90096 0xcac1218aeb1692 0xe74231404b8a32) (w 0x9240b382bb8b2e 0x268c0d682f991ee 0x2374156804b117e 0x25940a7813d0bb6)) (q (w 0x253c4cc85550b92 0x1a8400e868f133a 0x12e00e869b003a 0x28847a98a0706e5) (w 0x31845a9413d8016 0x53e00e85c901fa 0x26c411786131651 0x1c540e3898118c2)))))) (q (q (q (q (q (w 0x11b44b7422f8b92 0x177c2e7891f02b6 0x2394325895b1362 0x53c11787150b92) (w 0x12c00e803b0aaa 0x56e0b682ba829f 0xdb4117c8a704ba 0x45446386a112de)) (q (w 0x3c4212ec7150aa6 0xa1212ec25d0e2a 0x143c00f8409080a 0x1b542028eb2803f) (w 0x2b6471b895d0dae 0xcac0fd801f0386 0x215c277401f8486 0x28ec0ab879f0c5a))) (q (q (w 0x23fc0bc813d114e 0x184c00f896f0b26 0x15ac7f1832b0486 0x9da00fc95b118e) (w 0x70c4ae842b0792 0x9245bb88ff0a32 0x172c0ad8fe3043a 0x7c4ad832b0bae)) (q (w 0x172c2eb825d136e 0x176c5ac87151362 0x7401d8555029e 0x7600e869b0096) (w 0x16246308cf90281 0x264200fc68f0a8a 0x13ec67b403b80e2 0x12e2c482710f7a)))) (q (q (q (w 0x1b4c2038c8f11e9 0x1d544c987230656 0x12c3aa89970c2e 0x24dc48f8c610252) (w 0x12e005868f0076 0x2e646b28ee301e5 0x257c4c0851d047e 0x1d5421c86a11132)) (q (w 0x25ec4b988b90b1e 0x12e347804b12ee 0xf6c0258d670c7d 0x1cb4257882f0d36) (w 0x12e0e3801d0b92 0x22f447e872311e9 0x130a079c997079a 0x18cc48e413d879a))) (q (q (w 0x247c49b80f30283 0x3d40058c6101fa 0x359c5a940f396a6 0x742e4804b01e6) (w 0x1a3c32e803a8097 0x286050862281e7 0x3ca0a7c3fb09c9 0x1b1c1b940f3803a)) (q (w 0xefc6e6874f14d6 0x2d2c3e7829d0aba 0xa0451587c50fc6 0x188c1a8879b0f3e) (w 0x1a847a8896905ee 0x22844a98bb31126 0x2c3aa858f04fa 0x3f8c49988c102af))))) (q (q (q (q (w 0x1a8405088ee83f7 0x401c500840d1116 0x22ac2068aa084bb 0x1b4c12e888713ce) (w 0x1d2c3f9831684bb 0x14846b2808110ba 0x19bc335821d0a12 0x9c430b825c84e3)) (q (w 0x22ec449868f0da6 0x1d542c7827d1766 0xa3431141fb83f6 0xdcc4538b770d8e) (w 0x1d5408a88930c66 0x1e6c72d874a84bb 0x2ddc29086230102 0x45412e866b114e))) (q (q (w 0x9f4449868f118e 0x7ec040c7550b1e 0x2e940348bdc83f7 0x24d43638f3909a2) (w 0x9847a1818f06e6 0x22ec44982c703f6 0x3cc1ed858f0eaa 0x742e4803b0d36)) (q (w 0x199201dc04b0d1e 0x3ce3118069960e 0xc2a034c0691475 0x52007c68f001e) (w 0x92c2a586390c2a 0x1f5c311418f8016 0x92e343899683f7 0x1c7c716425d803a)))) (q (q (q (w 0x16042908b3f1c86 0x19bc34781790cfa 0x9c631a858f0cda 0x9de293853106e5) (w 0x23f2138c24f04e1 0x1c5445f88f7022a 0xa1613883cd0d1e 0x23fc4d882291621)) (q (w 0x9c41e688c7022a 0x3d42e4869b050a 0xee12e804b0076 0x97401d826102b5) (w 0x12e2068e0c8077 0x2d4a01dc03b07b5 0xce4271415b803e 0xb0c39382d50dd6))) (q (q (w 0x14bc02a82e51582 0x1a3c1fe83730d82 0x97600588930eaa 0x233c02e8adf1b45) (w 0x160429087030e16 0x18d40bc866b0afa 0x224c3aa858f0d1e 0x9744e6405d8016)) (q (w 0x3d6a12ec5c90846 0x23dc46e840d0796 0x974195868f0e2a 0x9762e4805d1162) (w 0x60e1e580750305 0x97447288c716ee 0x172407a805d04ea 0x64202ec24b1162))))))) (q (q (q (q (q (q (w 0x1742f388e50bce 0x742e4815b07b6 0x50448f405d8076 0x1c544ba8141926e) (w 0x56e005824b0d1e 0x92c0ad81411301 0x54407a41418016 0x1a3c38a88dd0bce)) (q (w 0x179c27080f482b7 0x504125815b11ca 0x742e4803b00ba 0x1d640f283a08077) (w 0xe9202ecdd707c6 0x39dc13483e5037e 0x172438a899f01d2 0x26544be85850a8a))) (q (q (w 0x158a074c01d0076 0x3a44da41418252 0x11cc33340e98076 0xca41b0842482b7) (w 0x28bc50a83bf1146 0x23ec13d884d081a 0x230c45d81d509b6 0x3b0c1b941918eb2)) (q (w 0x1d6431a824f0be6 0x6fc13d8f02837f 0x35ec4e383bf0e4a 0x6442c6896b00ea) (w 0xde43ac88c3022a 0x115c14d8c288323 0x316423e8b490806 0x25ac4518ee9047e)))) (q (q (q (w 0x288433685211daa 0xcac4618635049e 0xcac2628cd2837f 0x215c58c853f03cb) (w 0x1fb43f789cb0f3a 0x23ec13d8a710fd2 0x4540e38955037e 0x26bc195872d1186)) (q (w 0x744ca80e90322 0xd220dfc03b0b92 0x1a24030425d8d06 0x3d441b28703070a) (w 0x2ee41fd86c915e6 0x108c15981791bba 0x186005824f0c6a 0x9c62158b071631))) (q (q (w 0x64412e8061133d 0x9ec206827080c3 0x1634030c06111f6 0x230c08a832b037e) (w 0x26540748191135e 0x6fe01d85c9003a 0x1e2c3f881790175 0x20c205dc79f0f42)) (q (w 0x9762798bf1088a 0x9d613280c30626 0x6c40a380a905a9 0xf9c3c881ef035e) (w 0x9d41b980ad0666 0x2c1328a211daa 0x9d601d81b684cb 0x976127863504b9))))) (q (q (q (q (w 0x6c4042854905a9 0xdcc05681ef035e 0x97406080c307ce 0x288412781771daa) (w 0x147405d40858016 0x3ebc11f832f0c46 0x18d412780851146 0x9d2042c96b135e)) (q (w 0x38f205dc1bf0d26 0x36c15382b1092a 0x18d40bc8bb90022 0x14d459e4011849e) (w 0x228c346801081b7 0x93c06d896b01e6 0x230c00e89950b92 0x2ec4d983cd01d2))) (q (q (w 0x2cb401d84230566 0x3a41e688c3022a 0x4601d80bb1366 0x2f424a86890709) (w 0x10040a185110e0a 0x228c76a81eb0a96 0x19c40e6896b01e6 0xf3431a824f02f2)) (q (w 0x1a4413840f39366 0x23ec0de827b081a 0x26bc3b3832b01e6 0x108c2e482b30022) (w 0x3a408a801d132a 0x4601d80bb1186 0x152405480791061 0x2c15380150406)))) (q (q (q (w 0x1e612786350a76 0xf3408a81fb1145 0x93c06d807912d6 0x442e4801d132a) (w 0x230c07480bb1366 0x2cb400883910076 0x3a41e688c3022a 0x1e601d80bb1366)) (q (w 0x5419e8693031d 0x25ac77d88a31daa 0x18d412781cd0ce2 0x45400e89950b92) (w 0x26cc1e688c301d2 0x1e43b389af0022 0x2c211803b0176 0x23ec13d804a8023))) (q (q (w 0x2ec4d983cd0022 0x4601d88c301d2 0x10b40c383270319 0x12e3f5879b0852) (w 0x4601d80111369 0x1d341f38f4b0325 0x32dc381870b0ece 0x14bc70d800b02ce)) (q (w 0x19f4290837307da 0x59c337866d167e 0x16442118635147e 0xfda03cc00b04c2) (w 0x1d64068866f0a5e 0x1c54346899e8177 0x1dea06dc9b501a3 0xec06d40e98a96)))))) (q (q (q (q (q (w 0x25ac23e84a081e7 0x67409d8b5f00c6 0x3f42a98a750166 0x9847318f5b0fda) (w 0x2d344da88fb081a 0xfdc0568079126a 0x9f43b38d3b12fa 0x265421185910b92)) (q (w 0x26bc1958011003a 0x1320a1c03b01e6 0x381416782d1068e 0x7bc0f880f11eb2) (w 0x9842118143077e 0x3cc2e4801100f2 0xfdc056862f1daa 0x3c601d801d132a))) (q (q (w 0x23c0d182c101c9 0x164476a80ad01e2 0x24d45a6862f04c2 0x26542e4807907ee) (w 0x23e01d8011003a 0xd6c1d6811b1f4d 0x37a2078ca2b1eb6 0x39c36387390e06)) (q (w 0xefc7b1877902b2 0x16d40fe804501e2 0x1cb469d85ed12fa 0x71c4aa89a70ad6) (w 0x24d4260859102fe 0x1b6436d87eb07ee 0x2804369899f0f5a 0x1dbc3f4822d065e)))) (q (q (q (w 0x23ec206808f1146 0x26bc2e4801100f2 0x26544da861701e6 0x25a073c03b003a) (w 0x67433b868b00a6 0x73407e896b08e2 0x39c4d98767027a 0x280436886d3133e)) (q (w 0x185c13085910846 0x24d45a689b5081a 0x1e447d822d07ee 0x172400e89950022) (w 0x26bc04788a3065e 0x67a047c03b01e6 0x23c073c17f06be 0x9842c883f7126a))) (q (q (w 0x744ca801100f2 0x3b52047c03b0b92 0x119429e40e981d2 0x83449a816d0ade) (w 0x272c42b81e5133e 0x228c3b787e90fde 0x10343b3872d01d2 0x23ec0e389550846)) (q (w 0x19b407989af00f2 0x1644130808f0cde 0x7401d89950022 0x23e01d89b50b92) (w 0xd7c0b68b8501cd 0x98404780e782fe 0xec4ca80110b22 0x2d545674011803a))))) (q (q (q (q (w 0x3a647e88fa811f 0x4341e58635136a 0x25f2078c8e11186 0x744ca85e701f6) (w 0x3ce01d801111c2 0x16344be8f071631 0x28c00e89950b0a 0x4447088c3021a)) (q (w 0x136c1b9411b8076 0x4f63ac86ad03aa 0x15f43f6814d18c9 0xf2c07988fb1a8e) (w 0x3c4461810d0146 0x25f42a2801d132a 0xec00888e10bce 0x5c4b58075136a))) (q (q (w 0x4f44d985e712fa 0x3c446188e10236 0xec00e89950022 0x3cc1ee411b8b92) (w 0x46c1bc40f39366 0x230c0868b188237 0x70c4cf414391c2 0x25f42d88df30bca)) (q (w 0x14240a180170a6e 0x3c408689550cda 0x1e742e4801d132a 0x230c051895d0fda) (w 0x23841e5811b135e 0x964396803b0022 0x744ca80691146 0x23841e588c3021a)))) (q (q (q (w 0x25f20a1c03b0022 0x50c07441599a12 0x2384461810d0796 0x25aa0a1c03b0022) (w 0x33ca0bbc58d1096 0x2a9c3e5866b05ce 0x50c4d987670baa 0x1fbc515885702ee)) (q (w 0x2554211895d0fd6 0x230c08680a30796 0x265400880f111c2 0x26bc19585c9003a) (w 0xec4da803b0236 0x3b5477e896a8287 0xfa0bbc66d0a6e 0x211c235808d083a))) (q (q (w 0x188c13f896b142e 0x1fb4515879d06c6 0x9644518a390fd6 0x15f433e870702ee) (w 0x5140bc8c450b02 0x4341e580fb12fa 0x2c07888e11186 0x2454706897c807f)) (q (w 0xfc47d840d188a 0x238446180a30796 0x744ca801101e2 0x46c4d781430b92) (w 0x3e4447d403f8076 0x43401f80f2811b 0xec00888e11186 0x1d2c6fc838c807f)))))))) (q (q (q (q (q (q (q (w 0x19c476a872501b2 0xaf461440d984b2 0x1444054870b0aae 0x2f42e28203074a) (w 0x100c10c817d0182 0x5e44ca8259153e 0x108c06c86690d26 0x23841e589950b1a)) (q (w 0x3bec4d988a301d2 0x16344be896b0bce 0x28c1e5803f0b0a 0x3c447088c3021a) (w 0x172400e89950022 0x50c01d811b135e 0x25f201fc03b136a 0xfdc317863305d6))) (q (q (w 0xb0a054c591027a 0x17aa06cc4230d1a 0xe4437586ff0632 0x2b0405480d90d82) (w 0x23ec3608055081a 0xfdc10e826b0cbe 0x2ec3ac86330c6a 0x16444708423027a)) (q (w 0x2a6135849a80ab 0x23ec20682231ab5 0x375c4be40bb8c6a 0x82a06cc0fd0232) (w 0x16444be8545093a 0x215c36c8d5e81d3 0xe644ae87ef023e 0x3b544b583ed1146)))) (q (q (q (w 0x19b429b8b3f0a12 0x2c2c8895504aa 0x26bc33e83cb011a 0x3b52046c5910b02) (w 0x8e433688a30cfa 0x17940b6808d043a 0x36405d80e90ba6 0x23842e4872d00aa)) (q (w 0x265401f85910022 0x47202ac01d0076 0x7fc022875109e2 0x7243f487ad1396) (w 0x2a7c5088105022e 0x18d447d8223081a 0x269c00e89950c2e 0x17a401f817f0796))) (q (q (w 0x4447080551366 0x25f401f8b0f0076 0x238402a89b30bce 0x9a2008c03b0022) (w 0x1644319862f0e2a 0x444da401d8a8a 0x1d5c53140118076 0x172448f801f13e2)) (q (w 0x8ac636403b8022 0x15d4283403f8c52 0xc2404e863b0432 0x11347bd8373060e) (w 0x9343a7841b0d8e 0x2c1f983b91dbe 0x22243598486808b 0xe5c3ca844f1c12))))) (q (q (q (q (w 0x2734022800b0eae 0x1562c987570b92 0x105c3a58ab31259 0x2361f98edf072e) (w 0x366005875711be 0x2c3ab85c90119 0x2bb401f88c881d3 0x164c02a80d901d2)) (q (w 0xf1c2ed81151982 0x1a6c01d89f10b92 0x23202ac3db0022 0x22a4046c00b0eae) (w 0x172402a88b90bb6 0x1a1c008803b13e2 0x1a3c0088ef08077 0x23dc01f896480ab))) (q (q (w 0x310c47487990e2a 0x34c407e868f072e 0x16242e48c610252 0x3f242e4801f0a8a) (w 0x3bd434d80550d1e 0x112a02ac3db0d1e 0x2c20c8179049a 0x26842ec897481b3)) (q (w 0x2be2074c68f0e2a 0x3a434340f387ae 0x7a01dc03b00aa 0x192a00fc91f14c6) (w 0x251400f85c9011a 0x4439689df0b92 0x1562c4865a803f 0x26c44b7822b0931)))) (q (q (q (w 0x1624556872311fe 0x247c22e89370c2e 0x1540058c6101fa 0x30bc4c040558b92) (w 0x7c463894500aa 0xec4cb803b0022 0x12341558f98803f 0x1b1c4268715133e)) (q (w 0x3dbc68583b91dbe 0x2c2e4894307e6 0x133c17d403b8022 0x11e47ce834b03ce) (w 0xcdc4e38e490e4a 0x442e483d30d7a 0x23ea02ac00b0a8a 0xfc23e86170a22))) (q (q (w 0x1544d78ac718da 0x1e6c3cf8a2b100a 0x12144b58075031a 0x4342a280111286) (w 0x265401d88e1046e 0x397201dc01f1186 0x1e7c41b8e07100a 0x634020861b0c4a)) (q (w 0x25544d385c918da 0x15601f80750aa2 0x2b7c02882f31891 0xa2c1b28095017a) (w 0x15412088a30d2e 0x23ec20c824d164a 0x26bc39685c9007e 0x444a183f3038e)))))) (q (q (q (q (q (w 0x15600583f912d6 0x1c8c30e85bd0749 0x2c7447d8a21164a 0x117446588051072) (w 0x15407e8c0b1836 0x146403a85450b92 0x26544d783f912d6 0x4401d87531186)) (q (w 0x20144944055803e 0x317c3cf85110ff2 0x31b40c688fb0c2e 0x25ac03a8519007e) (w 0x15444aa89a7090a 0x43411b808d8a8a 0x23842ef88c311c2 0xec3a989af00aa))) (q (q (w 0xee00f89950022 0x156126841b0899 0x2564ea8be1096d 0x26d400f803b09d1) (w 0x7c274403b803e 0x11f44028ac681d3 0x16bc58c85810f3e 0x119c461899512d6)) (q (w 0x191431488fb02f2 0x25f446181150c2e 0x265401d89af01d2 0x3e2c4264105803e) (w 0x288420c817917c2 0x119c4b5411784c6 0x26bc08a8c6d0237 0x16bc0cd8698823b)))) (q (q (q (w 0x1d347a98a430e06 0x5e434b811706ca 0xfcc08e822b11f6 0x25f408a8aaf1146) (w 0x4144ca88c3135e 0x444a185c901d2 0xec4be85db11c2 0x17241e9801f132a)) (q (w 0x25f42ed88e107e6 0x7c4a189950076 0xee00f89b50022 0x6bc58a86e30429) (w 0x3a6005824d02e2 0x151438a85f7133d 0x185c31488fb01d2 0x17644be85e111c2))) (q (q (w 0x250c4ca803b1366 0x3a62e48011003e 0x15406281d90421 0x1a2c60586af1b2e) (w 0xabc249863b0e46 0x1c544cf8d2f0cee 0x9342a285c90b82 0x25f42f088e1164a)) (q (w 0x444a184190bb2 0x318c605405582f2 0x25ac07e80750a32 0x23ec1158485011a) (w 0x17742e480e900aa 0x26bc4d985d912fa 0x230c01d876509d2 0x144201dc01f132a))))) (q (q (q (q (w 0x2b420540559b02 0x236005824d0a66 0x26d400f80d10075 0x33e45b0401f803e) (w 0x25f42c285450b92 0x1bc4d988e10bce 0xee00f80111286 0x31631786331625)) (q (w 0x26cc2f3897d0b92 0xec008894300de 0x4a201dc01f11c2 0x15142b180e99a4e) (w 0x51c79541058b0a 0x13ba063c3ef018e 0x47631584ed1006 0xa0451587cb0f51))) (q (q (w 0x45448b8c1f0f36 0x2014578411f80ea 0x1b6c4f1413d8f8a 0x1f2417e8b4a8287) (w 0x1be40d5885d081e 0x1f6c1dd87cb0286 0x147408e813d10f2 0x269c45189c5065a)) (q (w 0x178c2e8811512aa 0xb406b411d80ea 0x5f476a83ef1e56 0x1c08e8015014e) (w 0x26cc32085c90ad6 0x5e420c821900de 0x250c16981b304ce 0x1e00588fb0022)))) (q (q (q (w 0x1c25b80c70749 0x5e41698219035e 0x26bc2e488fb0832 0x250c01d82670a52) (w 0x25f4461801f0022 0x399c0a140078016 0x1e6c19286ef1046 0x3a4c3b88917023e)) (q (w 0x178c2e886db0db2 0x7c421f8aee814f 0xc6005802d0062 0x1eec063c7c10fa1) (w 0x29c74980010506 0x603a81150db2 0x1bcc053c72f06b9 0x1e7c51580d790ae))) (q (q (w 0x35a08ec1150f36 0x1d4444288830f06 0x245c58c81f903ee 0x35e24b8115023a) (w 0x1ea449087d90f95 0x47618e83250de2 0x28ac42b80a70de9 0x29e08a879b0f3e)) (q (w 0x54c3b88283018d 0x1eec08e80a7122e 0x406b850d1d26 0x269c03a80070003) (w 0x1a0c4d7852912aa 0x178c2e888c3022a 0x250c03789b312fa 0x25aa003c01f0022))))))) (q (q (q (q (q (q (w 0x19dc08280070d22 0x26d401d85c9036e 0x1c540004007803e 0x4544aa89a700ea) (w 0x130408d897d0ba2 0x18d41fb80c511f6 0x14a446185c9000e 0x250c03789b3135e)) (q (w 0x36c4da801f0022 0x3bcc00f8fe90003 0x6000868f0022 0x30d467c83a30e7d) (w 0x15ac4be85451c02 0x10dc25b400782fe 0xc4c1b980b50676 0x2c510816704be))) (q (q (w 0xcec1988c48803f 0xee00586c7016a 0x282416e81d70521 0x213400f84f9013a) (w 0xfcc228803b17c2 0x4b4510816704be 0x2f8200fc00b1c0a 0x12dc624803b8d8e)) (q (w 0xa3c4cd89d50662 0x59c33d812d003e 0x238412f83f3074e 0x26542e480070bb6) (w 0x2c00080111286 0x7c00488fa803f 0x17244d980070d26 0x16ac2ca80111286)))) (q (q (q (w 0x238423a80010ad6 0x444a180070bb6 0x1e4ca85c90002 0x33e4092805f0749) (w 0x25f42a28e01186a 0x40bf85c90ad6 0xdca00fc0111286 0x1b2416a8be10192)) (q (w 0x7b401a81b10d8e 0xfcc2e484350332 0x59c008894304be 0x2c00085951442) (w 0x12dc01d8086813b 0xee00581a90532 0x1a2c404829b1585 0x228c6cb80731e2a))) (q (q (w 0x11ec26889310966 0xc6401d845d006e 0x250c12f83f3088e 0x19dc0b385c90022) (w 0x3814249812d135e 0x83c505403b8002 0x2bcc3818d2f17c2 0x1724702803b13aa)) (q (w 0x444a1825f07e6 0x25201dc00b0002 0xd401586c70d92 0xfcc2e4898d03e2) (w 0x59c008894304be 0x27401d800b0002 0x15ac2ca85ab008a 0x400889430b92))))) (q (q (q (q (w 0x381438188b68057 0x1a4436380350e9a 0xac688825b17c2 0x17240b380f9133e) (w 0x238412f83f30aa2 0x2654003801f0bb6 0x26cc00080111286 0x2400040078016)) (q (w 0x16ac47d80111286 0x7c00380010ad6 0x176c470800108ea 0x265400f80111286) (w 0x7e5a68d14800f 0x380467c85611f3a 0x1c9447085db12fa 0xf4c4e383f30e06))) (q (q (w 0x250c0bf85c90ad6 0x44d980070ea6 0xa22003c9950022 0x17844be88e10a8a) (w 0x15ac4ca80070bb2 0x1e000817f0b92 0x164409a84a30879 0x179c4be801704da)) (q (w 0x250c000806f1366 0x151461a80070022 0x17242b585e712fa 0x403789b302fe) (w 0x5e00380111286 0x164400b847511c1 0x444a18001000e 0xef401289da800f)))) (q (q (q (w 0x1c541de401782fe 0x400b80068057 0x146c57b40018022 0x1e4b588a31f5e) (w 0x35ac3268f731205 0x28ac3f8883f05ae 0x90c3cd87a10f46 0x36b447d40118796)) (q (w 0x11655a896a8077 0x238411b810d090a 0x14a44ca88c30002 0xb6c4804095935e) (w 0x25ac28c8075008a 0x104426a8364813b 0x45c1a180ad1486 0xa2c5f880bd082a))) (q (q (w 0x90447d88a30c42 0x183c04e821d0456 0x2654461800107e6 0x3a4204ec00b0a52) (w 0x29d471f80e3053e 0xf141ac87c91046 0x44441f8835106e 0x11455189011506)) (q (w 0x25ac28c8075134e 0x30c2fd8314814f 0x2d6005841501aa 0x18ec31c81390c39) (w 0x30400a80e101fa 0x2d941f782e1149a 0x106405a844d077e 0x90447d88a302f2)))))) (q (q (q (q (q (w 0x1d94053821d0456 0x14a4000809d1366 0x265404a8551135e 0x256242800b1186) (w 0x73a04ec9d112f9 0x3ac41080a50f56 0x253400285590f12 0x145c547865300ca)) (q (w 0x20d45ff8fef031a 0xec41ea809d0f36 0x25f411b81151372 0x15ac00089a712aa) (w 0x1454c8b42800b 0x26bc4da897d0002 0x3d4c08b4005932a 0x11401d80659146))) (q (q (w 0x44be81151372 0x144708995135e 0x230c2948943012a 0x2b1c6158648813b) (w 0x1e6c4008835122e 0x16bc40c80a58a32 0x23ec03280a792d6 0x4544dc809d0456)) (q (w 0x26544d7800112fa 0x250c04a800511c2 0x29a032c8c30a52 0x25f42948001022a) (w 0xac204ec9951186 0xd4c05e8a430d22 0x11344a58415066a 0x2c13181790832)))) (q (q (q (w 0x23ec1158dac814f 0x1edc1df809d014e 0x26d403289b30eca 0x25f408a89b91146) (w 0x23844ca89af0002 0x14a44a18095000a 0x1ac44a40059186 0x90c4b5804500ea)) (q (w 0x26bc00284850656 0x446189950a52 0x1161e58452800b 0x250c12b81791efd) (w 0x2f7c008875311f6 0x196441f89b51366 0x63430b879b0f46 0x25ac00380750a5a))) (q (q (w 0x14a44aa89a70002 0x4344ca8237000a 0x1e242800b1186 0x8ac488401191c2) (w 0x2c13988fb136a 0x1cc4580826e80cb 0x28ac411883f01e6 0x186c312879b0f46)) (q (w 0x1ae03a852d031a 0x23204ac41918a1 0xe9402a8be10c1a 0xa9c0bc841914fe) (w 0x2361268545164a 0x228a04ec0011499 0x29e120808d811a 0x1bb44aa89b500d6))))) (q (q (q (q (w 0x444b580651366 0x230c4ca8529000a 0x1ac4da40c18002 0x26cc06088fb0456) (w 0x2554000896b00ca 0x1bb429489951186 0x20c2032c011000a 0x2c946218c7b007a)) (q (w 0x19201ec5870a8a 0x26d2032c943090a 0x20fc329850b05ea 0x6343d087a30fe2) (w 0x44b580750a5a 0x12141218955134e 0x14a44ca88c300ca 0x86427f858280cb))) (q (q (w 0x1adc3068be106e6 0x2a0c41b83bf0082 0x25ac2a280010ca6 0x1ae0bc8b2503e6) (w 0x1064035851b0119 0x26cc126896b01fa 0x29c005894304e6 0xfcc1e9406b9286)) (q (w 0x115424f408d8c1e 0x1ae425685130e2a 0x3f1c42187ff0996 0x29d45f581530ee2) (w 0x20fc41b83d70f46 0x18a45ef8c5b1386 0x26d411580750222 0x1ac47d808d1366)))) (q (q (q (w 0x2554000856b12d6 0x2f7a035c9430dda 0x1aa046c22b1872 0xbd2035c995090a) (w 0x20dc32686531726 0x26d459280410fda 0x25544d380010c1e 0x1060f9896b0486)) (q (w 0x21f428587f305e9 0xf3439a8a83154a 0x402089b3136a 0x25ac1218955134e) (w 0x20fc0a982e88083 0x26d41218bdf011a 0x25ac03a804111f6 0x1064aa89a70002))) (q (q (w 0x26cc01e84e711f5 0x1042c38a25136a 0x19407e810100d6 0x265446185450022) (w 0x2c62008c0050a52 0x10608a803d960a 0x250c3a983f30129 0x6c418882d480cb)) (q (w 0x10bc04c81e9005e 0x2b435f804d190e 0x2c1a281e10a66 0xa9c30c8372805f) (w 0x2c1448b814d005e 0x1944d987b7077e 0x8ac12088fb1146 0x25ac2d78041043a))))))))) (q (q (q (q (q (q (q (q (w 0x265400285290002 0x230c008897d022a 0xbe4a1800711c2 0xbe017869d0009) (w 0x2c2020c2430081 0x774032c2a7188e 0x2062034c0691146 0x228a035c1150002)) (q (w 0xefc3cd8f1d00ca 0x26cc000804100d2 0xec03581151c66 0x23840178243136a) (w 0x444be8115000e 0x26544618001000a 0x43404e40058a52 0x1bc4d983d91186))) (q (q (w 0x412003c8e1000a 0x1c0028603018a 0x4600087b8800f 0x144438580570711) (w 0x154066402f8b8a 0x29ec0d4403b8432 0xc1c5348ab90a3a 0xb4c0d884190432)) (q (w 0x4f2020c00b0cee 0x156440e8857171a 0x39202ac32d0a3a 0x3b540b183a50062) (w 0x5f400a80ab017a 0x10422680551146 0x6bc0d9802f0cee 0x18d420c82d30432)))) (q (q (q (w 0xc6005826712d6 0x1d44398880b05cd 0x205c40f89cb10f6 0x7e40fb81f50ab2) (w 0x245c0a6803111f6 0x1d44aa80111632 0xefc59788e1135e 0x4544b58a4d078a)) (q (w 0x1c4be80011186 0x26d4002806f1366 0xf9a003c9430a52 0x2c32b40118016) (w 0x106005845a8063 0x33aa02ac00b108d 0x2c1ef40578016 0x1a60058c8080cb))) (q (q (w 0x3ada035c00b19e1 0x2c227408d8016 0x26600582de812b 0x5204ec00b1ea9) (w 0x2c12d40158016 0x2c600580f6814f 0x82205ec00b17a1 0x2c59a40c18016)) (q (w 0x3260058aaa818f 0x3bba066c00b126d 0x2c19c40d58016 0x38e005820681af) (w 0x285a072c00b0605 0x2c4e740eb8016 0x3e6005886081ef 0x12a2080c00b09a5))))) (q (q (q (q (w 0x2c20541058016 0x446597897c8017 0x26d40688485000d 0x38ac569887e800f) (w 0x28cc08140d19bae 0x20643f582c506ba 0x1e6c0c68067136a 0x4068897d1032)) (q (w 0x25ac0028955134e 0x230c08680a3135e 0x34600388e10796 0x1f3c3d9802114a1) (w 0x2d1421483210756 0x1e043f581d103a6 0x26cc595877f15ae 0x26bc4d3800101a2))) (q (q (w 0xf2c461810d0146 0x3a2010c00711c2 0x15142c28dd7018a 0x346002860912fa) (w 0x23ec0a786350029 0x206477d804b1146 0x144aa89a70002 0x564618115000e)) (q (w 0x99436980a11145 0x230c31a8085133e 0x14010860912d6 0x12e4d780070aa2) (w 0x1ed4162828713b9 0x2b94033806d0eee 0x2c141e48115031a 0x400a804b11f6)))) (q (q (q (w 0x26bc0038955134e 0x8406888c3022a 0x26d4025827b12d6 0x56010800701a2) (w 0x29b2025ca4f12f9 0x151400383cd0002 0x12c00286030b0a 0x8400a89b30097)) (q (w 0xde446180070002 0x26fc07d88fa802b 0xf2c05180050002 0x864da800711c2) (w 0x2d8201ec03d12f9 0x15140038e2b01e2 0x26ca036c0050b0a 0x43401e806d0042))) (q (q (w 0x1c00088e10146 0x182010c8c3002a 0x230c06889b5022a 0xcac00280210c12) (w 0x5600a8007135e 0x1744be81911369 0x1c0028609002a 0x402540058042)) (q (w 0x26cc01080071186 0x13343c34005800a 0x7440e983ab0046 0xc843f587810852) (w 0x44c5e78b2b065e 0x269c4d78ad710be 0x12003c9b30796 0x17e47f54005890a)))))) (q (q (q (q (q (w 0x562a28d150c32 0x18f458f80b10749 0x31bc68a857d0bf2 0x15ac0bf8e010a8a) (w 0x5b402f80150eda 0x140bf897d1c02 0x13645f040218ad6 0x20f4223803b0352)) (q (w 0x27415583f115e6 0x211438284191ed2 0xbe01782188047 0x385406f8023036d) (w 0xe5447d82530832 0x25ac002800902da 0x864a189b50042 0x18641ae80fd1861))) (q (q (w 0x21f43c183d902ce 0x26544d988e114a6 0x140bf8e010a8a 0x8945ba40238ad6) (w 0xf401188fa807b 0x26544b585191366 0x26cc470811111c2 0x864d78021136a)) (q (w 0xc3c6c384f5044d 0x16540b682f108ca 0x82011c9fb0912 0x2a644be4021890a) (w 0x42b58e010ca6 0x17d201ec00502fe 0x25f44f4864f0c2e 0x10b401e8a350fe2)))) (q (q (q (w 0x14640de85290656 0x26bc002800112d6 0x8447083cb047a 0x28ac0ac403d932a) (w 0x8f44ae87eb00fe 0xf40de839f0796 0x238400289950042 0xfdc1064021935e)) (q (w 0x25f407e85f11232 0x142c885c706ba 0x1cd443e878307b2 0x1bc4d983d9037a) (w 0x8ca01ec0011286 0xd3424981a10072 0xe1c1c28cc500fa 0xa9403580a9176a))) (q (q (w 0x16440de816d0732 0x8401e8423000a 0x74587403991c2 0x369c017401d800a) (w 0x31140b6867d04aa 0xbe6d485c50b22 0x28ac36384770df9 0x228c11c842d0fd6)) (q (w 0x1dec10688110e0e 0xcac1e580bb1e16 0x19f42b78373135e 0x464002859102da) (w 0x23ea025c01d12fa 0x1c10e822307d2 0x25f408c804b0ece 0xdcc2118001003a))))) (q (q (q (q (w 0x16440b6867d0ade 0xe40de89b5000a 0x1e01088e1007a 0x1a00ec3950125) (w 0xc02003c1bd0d1a 0x7cc1f980570332 0xda42a680e48043 0x20d472388188073)) (q (w 0xca41228dc5107e 0x11d44a1403d80e6 0x9842c880e68097 0x1862c88d2880bb) (w 0x176003805d0009 0x8401d861117c1 0xd4c16683ef04a2 0x21146ee8e150eca))) (q (q (w 0x6f41ca80d90832 0x14003894304be 0x2600489428043 0x2447d81670041) (w 0x25ac002858b12fa 0x131c68a85fa8013 0x862a2817f02ce 0x14003800908e9)) (q (w 0x69404c40099286 0x120c246863b0b06 0x4f201dc697034e 0x371466a88390da2) (w 0xcac28c8073048a 0x1c3b5803a80d7 0x19dc03588a30846 0x40de8995135e)))) (q (q (q (w 0x78a01dc00502ce 0x1fcc3e4881b14ea 0x2a0443e88770c4a 0x1dcc08489b50e6a) (w 0x255401d89b3079a 0x25f428c8007134e 0x19dc03588a30b16 0x6f44ca89af000a)) (q (w 0x6b44da403b8002 0x26bc4ca803b11f6 0x184434b81a68077 0x59c0ae806917c2) (w 0x1a60028007037a 0x1ac1df86b30949 0x1a4451836b1992 0x1a600081bd135e))) (q (q (w 0x228c30b815d014d 0x26cc1e6836b1502 0x844be876b00d2 0x1c002800102ce) (w 0x108c4d78519037a 0xfaa010c03b132a 0xf243ba82171082 0x25742028409079a)) (q (w 0x2b6c41f87f30856 0x14640d6865319aa 0x23ec01dc2310656 0x44d780090042) (w 0x25ac0de8683134e 0x2606d8529132a 0x25f2010c48d02c5 0x24003859109ee))))))) (q (q (q (q (q (q (w 0x8451f4069800a 0x6f4003800500f2 0x1cd453082948043 0x12a035c3cd081a) (w 0x1400380090b22 0x17602e80088097 0x1b60de856f0009 0x1c2c3838b3b1fe1)) (q (w 0x381439c8493055e 0x153439e40738242 0x134428a80b30cea 0x1fac3408a2b006e) (w 0xefc1fd8e630532 0x98433b86c7006a 0x10340348551135e 0x24d403988fb136a))) (q (q (w 0x1b40b6867d109a 0x12c010805d0c12 0x1c0de80090b22 0x1ac4da4005800a) (w 0x23ec02e80051366 0x44d7804b0042 0x1624280db0012 0x1e08a82430f1d)) (q (w 0x2ba2004c3db0009 0x86240815300ce 0x22243ab83970129 0x8dc01f8afb1192) (w 0x1d5c3908064806b 0x1a3c49f88f7113e 0x1d5c1cb80d8806f 0xd438a80368097)))) (q (q (q (w 0x39544dc803f000e 0x1624501811500ea 0xe5c1a98056806b 0xefc20c80378f2a) (w 0x268447b889f149a 0x1c5408a868f127e 0x1c01f89b9006a 0x3f242c48a03022a)) (q (w 0x1e6434783e10d1e 0x1a3c2c78ef50d1e 0xefc5498036800f 0x12c4db88ff0f6e) (w 0x8ac11b88ff11ca 0x251478e818d114e 0x45403a8613160a 0x265c4d8896f1302))) (q (q (w 0x2400388c71346 0x163c2c4868f0002 0x1c544d84007800a 0x2b1c25e8648806b) (w 0x1e7c3d18805107e 0x29dc32440378a32 0x345c23e8617158e 0xa8201fc51919ca)) (q (w 0x185c696883102e2 0x24ac2b2845d187a 0xfc0a6818901fa 0x1a3c01b888d0456) (w 0xde2a2851900ea 0xdc31f89d10149 0xd601a899c806f 0x24099868f006e))))) (q (q (q (q (w 0x1c002868f0002 0xdc4dd8004806f 0x292a01bc03712de 0x25d201fc92b0c62) (w 0x2602025c93f149e 0x31405e40579562 0x92c5e58e2b0c02 0x17fc1b9405d8a8a)) (q (w 0x23da032c633018a 0x19e49f89a300d6 0x180c7f4803f0ff5 0x249c03280cd1a2e) (w 0x402e80f50496 0xfe0028037000e 0x3fa449f82350089 0x1a3c038897511ba))) (q (q (w 0x11600280010e2a 0x20202ec2350305 0x251402e88e50c12 0x1144c08cc1022a) (w 0x8d41bf4045800a 0x18240ab405d822a 0x3fa44a0805d11be 0x1144ce897b022a)) (q (w 0x92c03a868f1fc6 0x1c01b8009007e 0x12a022c0050002 0x2f0402b868f0e2a) (w 0x4125804501ea 0xfc0028037000e 0x2724002868f0266 0x1d32003c0050d1e)))) (q (q (q (w 0x1c140478fab0cf2 0x34e400a87bd0bf2 0x339468a876916ce 0xe743b68fbd0922) (w 0x1a3c2cb854502da 0x8f451a4015804a 0xec17c88dc806f 0x317a01dcfe30d1e)) (q (w 0x159c324845f13e6 0x216c4f08a7513d2 0x1464209885310aa 0xfc11788e4807f) (w 0x18fc01b803b007a 0x146400b80151fc6 0x5634786851aea 0x18d412a82bb005d))) (q (q (w 0x54407a816d00ce 0x9632080250d1e 0x2c4201bc065161d 0xf3410e82611e22) (w 0xaec5718b6a8077 0x3d401b863f0076 0x1c540b6839d09c2 0x249c0b08597004a)) (q (w 0x1c0048015002e 0x144e98001000a 0x12000c005137a 0x1434d80010d42) (w 0x289a002ca1f0003 0x28ac1be4007829a 0x102004c18d0f36 0xf0a00ac0770106)))))) (q (q (q (q (q (w 0x1340674017824a 0xffc17180ab162e 0x10ea012c1f105de 0x106474780cb148a) (w 0x65a01dc165072a 0x600280011e3e 0x8dc08680750011 0x263478f3c800b)) (q (w 0x65a01ec7190779 0x166c49f403f8e32 0x10634789910d1e 0x268a022c70f0001) (w 0x2025c0450d26 0x299c28840578c6e 0x6041ae405d82f2 0xc3405a844d077e))) (q (q (w 0x17430b8ca10b92 0x1e0c24b871b02f2 0x11f428c89e910da 0x1c744358807158e) (w 0x19620c821d0002 0x4342d984ed1c0d 0x328c5518e5d022a 0x1d44f48d751efa)) (q (w 0x1c744358807158e 0x3bc4c040678002 0x135400540698002 0xdcc7ea80ad06ca) (w 0x288431d860f0516 0x229c02e806907e6 0x263c4728a9311fe 0x87411b822b0482)))) (q (q (q (w 0x1c6c4db80670e26 0x201c563847d092e 0x268c000871d10d6 0x329403288a68017) (w 0x1c6c02e86170ca2 0x11f428c89e9092e 0x1c744358807158e 0x23fc7fd800100ae)) (q (w 0x142db876511ca 0x1144a2800b0e5a 0x215c0448d750e36 0x15c24b871d10d2) (w 0x1144d840058002 0x32a2002c0050017 0x1412186050656 0x402b871d10da))) (q (q (w 0x47eb80010e22 0x2262002c0010372 0x17646b88f100f6 0x196002806f04f1) (w 0x534033c47d19c9 0x3f422e81891936 0x1d42c28dd71bde 0xefc22e808680d7)) (q (w 0x1bd4731855b0d66 0x2f946c882ff05fa 0x45448b87e3008e 0x1e0c3d187f300ba) (w 0x215c7f1886313c2 0xa0413f8b4b10d2 0x8a411a87c91c7e 0x21b41958605047e))))) (q (q (q (q (w 0x2bca023c0010e3a 0x37741c283fb0e0a 0x11e45c4801080bb 0x5d4093828b0252) (w 0x2364479889b00ba 0x1494023860100d6 0xa6c11a8229047e 0xcac1598b4b0c0a)) (q (w 0x1e8c38d80650846 0x1c7402b886d0f92 0x45328001000a 0x11740338c9a808f) (w 0x167446e405d8ad2 0x80402e86030bfe 0x5346e585850a8a 0x62c07e8115021a))) (q (q (w 0x1c7443687a31efa 0x50202ec0750002 0x23fc10f88e50c06 0x1144d180fb150e) (w 0x12c02e85850a8a 0xa541234065800a 0x19e3e982cb0f5e 0x19e033832d0295)) (q (w 0x19c18e8eb11695 0x1fcc1ae85590e5e 0x218c41189e10f92 0x2cbc6ba886910ae) (w 0x1e0c08a87cb01e6 0x19e000871d10da 0x1f3c6c88e650ee1 0x1dc4220406d82a6)))) (q (q (q (w 0x38fc5a582831bda 0x7d400d806d063a 0x3cc3e5806703f2 0x26043fe81150d6a) (w 0x190402e8065008a 0x1e0c3e487a3000a 0x215c431882310da 0x35d4023871d10d2)) (q (w 0x3fec02580750002 0x160008fe50002 0x1200dcdd71301 0x438980010e22) (w 0x11446340058016 0x3bc4c74005800a 0x2e0008981132e 0x14387868d1345))) (q (q (w 0x1600087110002 0x11e0b983551d0d 0x1144d1869112dd 0x383c0004005800a) (w 0x438880048097 0x2df42a38674800b 0x26da02ecf8703aa 0x11240754065965e)) (q (w 0x18f43d285c31c3a 0x77c59c4067961e 0x76c064406d964a 0x5b4124808b021e) (w 0x13c68a806c80df 0x25ba027c6190a8a 0x34544db8067071e 0x35d42a28ce51a72)))))))) (q (q (w 0x3f8c002816d00ae 0x44cb88ff0462 0x19446ff831e80cf 0x152036c2311aea) (w 0x16046b987e10982 0x2b3403686170c4e 0x102420283c91d5e 0x2f6461387f313d2)) (q (w 0x1c74194886d10d6 0x1a44c0813b114e 0x5b402b8d7500ce 0x23fc1188fe3000a) (w 0x2ac001132e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,1892404),(2,1245237),(3,45638720762550705541292040),(4,136905304703063),(5,8265096218102500868149),(6,4362502177),(7,1121514517064474665),(8,139100905914525),(9,119860593524871),(10,950343643813781641),(11,117108257235078),(12,991284),(13,9335065929420624609364),(14,968384433756569753),(15,614083549412853627751976960120),(16,255039829302549396206492221447),(17,69823731192474289870979225),(18,2810193378061855483884851159863434742393307189),(19,11073994836),(20,309521583406439603813541650464),(21,136897721008152),(23,4665511348960878608002533823815721),(24,139100905914420),(25,869295893689450548),(26,16108011632),(27,1013429777355939993),(28,38219686411665389194155528105957163153),(29,65289595187031043453690000),(30,136895036653592),(31,16711860327),(32,1121513412049502272),(33,1135023664799686749),(34,1040437),(35,968380035106177171),(37,1884213),(38,7674638256168252833927),(39,534855084593117699137313251352),(42,4543794606300538141803064882372661),(43,434216),(45,933440945686727480072011685919),(46,5132046384833003064162206983635040),(47,7969961830873352577159),(48,1013428127551135879),(50,1134976381034602525),(52,7933054824775729029173),(53,5679701154692356533732161484038169),(55,65289927264452617354551444),(68,1657456617690325089),(70,12819202207),(72,65289410719603500095029393),(75,7379346223155702169641),(77,557139516568461730043227414661),(91,968387732828315801),(92,66800826099900788803485832),(96,12953575476),(99,950370032562618505),(106,896317492863058052),(107,132503634845841),(109,16644972664),(113,109411675840564),(114,534853873601235722806479700113),(117,968384434159108228),(118,972895730904850567),(123,106114416033844),(124,12953239604),(125,123709488275615),(127,168797668190788820784223236571619326476292),(128,118210453078068),(130,534855084593230300672601129080),(131,4237311747681774469810101278292298413587349508),(133,10330361346456203501573),(145,126454441435166),(147,87421308928086),(149,117107988783156),(151,16711352344),(153,15436283928),(155,117108257234996),(159,1121514519010517044),(164,7822122130718134927413),(173,68010047315153765571010695),(174,7969700589106730508421),(175,84122774044792),(180,101165002293288),(203,16711860310),(207,65289927187891973445066884),(214,38387564173814435047350303),(218,138553901179004),(219,136354877923448),(220,10201538584),(221,7564070381167729320071),(226,972895730300821651),(269,117658348167263),(272,911223011752837728389030027281),(285,14362288180),(315,123709689569425),(329,7969961819876021706887),(331,11074052148),(336,15436333086),(337,118206560108584),(344,1035923583015108649),(346,972892978300379257),(351,569517706854737671956068507798),(356,314470925933356883128531533872),(364,13023730101353877544982),(374,1753174),(386,10201530392),(389,8486470648991214256169),(390,7933054824775393484853),(391,67707815860246259181011094),(397,2576145825246059586588930526748704),(419,8855301943827497320489),(423,1466420),(427,959367887646138420),(434,1139540462862303411),(435,14362280022),(439,16711622708),(440,846777896022474804),(441,14631420108),(442,12415565864),(443,118207633670168),(445,12416393268),(453,12953526324),(468,636377652720728908618011975732),(471,136901815468084),(473,309519164669266573278274854934),(474,981889732597473426),(487,3568292112821534100119627774984186879459794973),(493,2039848),(506,828749752678121524),(521,911162256478240731553243602985),(536,136353804124212),(537,12953264180),(541,65289004850688287699026066),(545,13489913968),(548,118207835963539),(556,68010194893611054184792209),(564,136900204724276),(575,8043753310768959438996),(583,9187451443335125729332),(597,8744729581171271843976),(602,968391028141760564),(605,1008927826794635420),(619,139103322218702),(622,7379368705414207340568),(623,2064508),(629,12544200348021551439909),(638,9335020892328060756020),(641,959348643239854132),(642,136353803845684),(657,118211795820596),(673,1153060607123234868),(679,4612122911576070422557),(694,31133418915280303409061913),(695,1040455223410811033),(696,136347495743540),(697,126458065313876),(699,106390084321065883868045337),(700,96718677764131257546309673),(703,77682818931132251730288692),(716,66498484090637877402304657),(719,1121515618521759816),(720,1117009819066105908),(722,15791264169551718588448),(724,4612230989720588820528),(735,15436775508),(764,139103053717710),(777,279805582297348167637781389332),(780,986407080079646870),(783,10268745780),(805,954848891366023261),(810,75263528333241715897958452),(825,707149264137011326),(830,1013430327178879126),(831,29319661219451688064376857),(834,15436873824),(871,864792293592432692),(878,136901815214132),(891,84631596490944097546346504),(941,8523368657784918974599),(957,1013431976379170969),(958,12885893184),(966,3547409),(970,1121514517668708511),(974,3449113),(976,3514649),(977,3547417),(978,1008928926910234782),(994,3481897),(996,3547433),(1007,101166680875060),(1011,534850851397385166723711402130),(1017,3547457),(1021,14429642884),(1027,3514697),(1036,229254349103124),(1041,3416445),(1045,4503229787093308596941964618891398),(1048,9798992004),(1058,968380035106226335),(1060,117110941655092),(1067,3481969),(1075,101166815035444),(1088,106390084321065883868069917),(1095,1974393),(1125,12101573072442572177416),(1152,29319845686892426971840520),(1175,38387564200849226951163935),(1192,1130522268155822230),(1195,1116972980930379896),(1198,11806425149670160670752),(1208,828760197904244788),(1246,16711745608),(1260,139101174267956),(1264,3416405),(1268,3514721),(1286,136901949448244),(1290,9445746394416463192209),(1293,990910129816936500),(1294,1153058408234164276),(1295,16644751480),(1307,139098758258740),(1311,1013428126947205273),(1324,176475643224084),(1325,64987179116064012466552977),(1326,136901614051380),(1330,16912449657),(1336,11806488200064138469401),(1342,1121513416210751540),(1346,954848892909838389),(1349,869295895099056180),(1355,117108525670452),(1357,140754200223897),(1361,12987016787981905764384),(1364,136901949571124),(1378,1139479978447175704),(1379,99136086609449551411879961),(1384,140754200231988),(1386,101166211055668),(1389,34156139337732942207516704),(1390,950360687451996212),(1392,1153058408301273140),(1406,126458199531606),(1412,118209245290548),(1415,122060220833945),(1421,154489773064252),(1431,68725181423645),(1432,3579091739247865233428),(1433,113260906021007),(1436,7969961794035753451544),(1439,68010194893611054185111712),(1443,113260906135695),(1445,10920801280799883444249),(1447,1153058408905760952),(1453,15436316700),(1455,118761685827731),(1474,7969822190145161576581),(1477,8707854109071897624645),(1492,1080943083862237225),(1498,118209849376915),(1499,101167016493119),(1506,954848893111279751),(1525,10330505466592283009046),(1539,11806208974137992667153),(1545,10330505466592283009044),(1547,1013429776952729726),(1552,14508622630536774728974344),(1555,544971293066657824),(1556,968378385436033183),(1570,122060287959187),(1575,14362329191),(1581,38388006895682649101434911),(1589,240188780329932554224498057238),(1599,999917878962102407),(1608,16711139440),(1617,4464621025928227135520),(1625,1013428127752511641),(1633,3579091735396017741844),(1642,34156213124709237045723168),(1645,4503205020737253030085446568378502),(1661,1022430378534166662),(1672,544758906216522944908151144581),(1674,972895731106570390),(1697,1130525566757953671),(1720,97867676172351),(1722,67),(1734,3407993),(1735,1139548160517439581),(1744,999917878961823879),(1748,1013431976379072665),(1767,1121515609998917656),(1771,1139534415213011092),(1780,9335178530961348853917),(1783,1139534415213011140),(1799,1884281),(1801,67103352950413652806238343),(1802,968389931314954393),(1805,8744770122914773704864),(1813,1139534415213011077),(1894,702645113209921557),(1899,76473450434699700238286993),(1906,1013431426018943123),(1912,126456723136576),(1913,15436611648),(1914,126458870620256),(1928,702630816807034901),(1932,16711139415),(1939,13422485576),(1949,16710819912),(1954,126454441107486),(1957,1040429382202810518),(1977,12986944719391476154397),(1982,4464440851152645595156),(1997,10920801290145732263953),(2016,13422764104),(2027,15033376864),(2033,107),(2036,136904298913985),(2045,1753209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c3c68a87a50ac5 0x19e002816d0a8a 0x464036c8191b19 0x19c038c9810c96) (w 0x44cb805511ca 0x1c7402d844280ab 0x1409880691302 0x447f89971fc6)) (q (w 0xad400b405b80aa 0x140b680010a8a 0x2604325806c80cf 0x3f402d806d80ce) (w 0x156000899700aa 0x1bc0ce804f0015 0x140b6817f0492 0x1142b5894500aa))) (q (q (w 0x151468a847e809f 0x2394038800502da 0x15430c8997009e 0x5b40228001128a) (w 0x363c4db404f800a 0x309c0148b31077e 0x185c4538329048a 0x31fc4a884ab0376)) (q (w 0x26040758373032a 0x4b4076819f00d2 0x19cc12481310242 0x186400080571aea) (w 0x1b407e800502da 0x265c02a804f01fa 0xa60008045128a 0xe0c39382a90841)))) (q (q (q (w 0x13e1b2874d070a 0x162c2ca870f0015 0x42b580050052 0x11642cc83728053) (w 0x15600282610b22 0x25b44bf84eb1f35 0x34442e48609114a 0x98402b83bf079a)) (q (w 0x14bc3b3405b800a 0x2cfc337866d06e6 0x28fc2c880010e36 0x2d7a034c635000a) (w 0x5b40ce87e7094e 0x1b600282610b22 0x1474436878d01a5 0x8b4036896f0e3a))) (q (q (w 0x26c45d4809f114e 0x182402e81f100aa 0x15c1df83cd136e 0x674031867d0c82) (w 0x14130859102da 0xa2038c00111fe 0x1d0c5c5406d80da 0x11f402a80250942)) (q (w 0x2d7c77280ad142a 0x1dc2b78b3906e6 0x229c60b815d0072 0x21ac3f98807180e) (w 0x1b44b7871d10da 0x15c0bf88ff00e2 0x674031867d0002 0xa4130859102da))))) (q (q (q (q (w 0x109a012c045000a 0xae402d829b1ae2 0xca43f987c913c2 0x1c74453886d10c6) (w 0x3114385883101ca 0x18d4659806f00a6 0x1140128a3f01f6 0x15c0b6819d00c6)) (q (w 0xa413085910002 0x29646034025800a 0xd4c6b8403980ae 0x2d1c18c80d70b52) (w 0x285406e804d0ece 0xe44538c17015a 0x3f438d89b7079a 0x654000804511fe))) (q (q (w 0x19f40098261033e 0xa4030859102d6 0x94090812d1062 0x12ac6f44053800a) (w 0x88202ac0eb12a2 0x21a43e4880710ae 0x25bc38e886d10d6 0x1c6c01c83bf00aa)) (q (w 0x190402e89b100ae 0x19f4009860704c2 0x14030859102d6 0x37a202ac0011062) (w 0x254400883470d9a 0x3740268059017e 0x1544538c17015a 0x4c303805300ba)))) (q (q (q (w 0x23fc0cf867d032a 0x16443208057008a 0xa403080fd04c2 0x484096883102d6) (w 0x1a2008c005004a 0x181c70d81d91bd2 0x1646a180130426 0x4451f86350cfa)) (q (w 0x4b4418806102d6 0x164413080250242 0x1c32008c0050052 0xd542a6863319f6) (w 0x702009cb5f188a 0x2602009c0130e4e 0x19f44728b2f006e 0x96002859102da))) (q (q (w 0x6e07e8f110035 0x20c41880130891 0x19f452d819d00ee 0x14135859102da) (w 0x172476b89b08027 0x218c3f9881912ba 0x19c4c0871d10da 0xe4453826b0026)) (q (w 0x88c01289b70036 0x11447f88e50796 0xa42c8800100ae 0x336a009c011000a) (w 0xbc1da856f1e96 0x384c00a80c71056 0x311412a8057033a 0x1c2c2c881670cfa)))))) (q (q (q (q (q (w 0x5600286350ef6 0x86461484ff1665 0x6e622882b076a 0x2e406184d700c9) (w 0x6c016809b182e 0x26043858a850292 0x31143bd80150cfa 0x18d402288e501f6)) (q (w 0x4c51f816704aa 0x1401485910022 0x72008c0010efa 0x4e008800504da) (w 0xe5400980230095 0xea009c011000a 0x94c05b83950122 0x142ca801302ce))) (q (q (w 0x5c2b140138022 0x2c3c02f8d150f4a 0xc340b6858b0a8a 0x4400080050c82) (w 0x3f5c00040158026 0x2bc0704015802a 0x123419f8b4706e6 0x2d7c1858047176a)) (q (w 0xa4c04b883104ee 0x164433e8b850346 0x4c02b801504da 0x140b68011072a) (w 0x162c022800a802b 0xe5442283550876 0x3854659816d04a6 0x1400a80110832)))) (q (q (q (w 0x47fd856b0026 0x12340e288308003 0x286c2fc8e0f0eb6 0x162c2a284b509be) (w 0x29742bf40058002 0x1400f8001143a 0x151450d84b50bf2 0x1600084df0b16)) (q (w 0x123a005c0010476 0xdc2008c0010b46 0x2b840138add0752 0x1c5c50f85a314ba) (w 0x41b381370aa2 0x1626f80050016 0xd5c281400b8372 0xd3c1ba82a302d2))) (q (q (w 0x1c6c28280138002 0x148a00ac0010e26 0x3fa00bcfc10002 0x328c551804909da) (w 0x42c7b98f7d17d6 0x117427e88e5046e 0x1c3c4d88ac71196 0x1d4532888f0112)) (q (w 0x21b43d184971aea 0x215c43589e9100e 0x5c005871d10d2 0x265a00dc001002a) (w 0x1e8c00d870f00d6 0x5c005871d10da 0x2e7fd801514ca 0x4fc00ac00f0209))))) (q (q (q (q (w 0xf6c00bc34f06de 0x400589b30b12 0x4ac0ad89568037 0x375c71585851bde) (w 0x14182401d932a 0x2c06d40058016 0x72c3f983ce803f 0x186c66a885d0bbe)) (q (w 0xc6c36984130c4a 0x146419582430c26 0x1dac2a188e10ae2 0x250c3208955134e) (w 0x42d0896b135e 0x2c00d801f136a 0x2c00e80050026 0x16000801b0a8a))) (q (q (w 0x2c0028589002d 0x402002c0010026 0x4e00089d9052e 0xa002c01b000a) (w 0x1421840178002 0x6da005c0010016 0x1401f40038006 0x1438b81968037)) (q (w 0x6c00540058016 0x2c34780051346 0x2e0008018800b 0x11c1ab817b1061) (w 0x23441c58a8b01ee 0x66000834f11b2 0x26d4000800b0005 0x2e35080038016)))) (q (q (q (w 0xa00dc2d91101 0x541ed401d8d36 0x1c6c2a88dcf06ce 0xc1b7834f06ae) (w 0xf6c001401f8002 0x167c00a89608047 0x41b7834f0e36 0xd3c38d8014804b)) (q (w 0x2b42013c00106de 0x1904002872d0ed2 0x42118003003a 0x1b3c13f80068053) (w 0x184c07e8469000f 0x16244c289890656 0x1a3c211800d0052 0x74005802500ea))) (q (q (w 0xc1b7834f06ae 0xa6000801f0046 0x49c11b821b18d5 0x212407c8019029a) (w 0x9c4c4893d0a32 0x740058025003e 0xdbc1a783570046 0x9e00080290006)) (q (w 0x640a682370035 0x262449e884901f2 0x9401480270b12 0xd3c1ab8005003e) (w 0xdbc00e800b0046 0x23e200cc0010006 0x6200dc99d0ada 0x4ba00fc00b1e4e))))))) (q (q (q (q (q (q (w 0x96001871b0022 0xdbc53e8a97000d 0x153c5ad80078002 0x1d4004832b0a32) (w 0x108c006801f004a 0x643478023000a 0x7e0008003003a 0xa012cf3b0005)) (q (w 0x1a3c7794027807a 0x19fc2bb88c88053 0x6c3e3851913d2 0xa6c0b7827f056e) (w 0x19541c0883108d2 0x212406080f9141a 0x9401380750052 0x7400c856b003e))) (q (q (w 0x1c6c008868f000a 0xc1b7834f06ae 0x5200cc0010046 0xdbc1a7871b0b12) (w 0xd5c01181970002 0x4001836f069e 0x1c5c1d988e4802b 0xa6c5db401b82aa)) (q (w 0x1f143f88b4b0af2 0x3d1437b879f0f42 0x4bc03a80070036 0x34211868f137a) (w 0xd3c00a80090656 0x4400e836f0016 0x8c00280030e36 0x1c6402040058002)))) (q (q (q (w 0xc00c8005002a 0x11840838558800b 0x20d441189e11202 0x1e28c85d90ca6) (w 0xeba004c001069d 0x4554400b8002 0x5600083f48023 0xc200cc0010db9)) (q (w 0x4433401b8002 0x960008970803f 0x1f7a013c0011419 0x430f40298002) (w 0xbe0008ac4805b 0x302018c001146d 0x426e40378002 0xee00086ce8073))) (q (q (w 0x38a01ec00115a9 0x41bd403f8002 0x116000836e8083 0x3e2023c0010865) (w 0x400640498002 0x12e0008b08801b 0xca026c0010201 0x142df40018002)) (q (w 0x142b94033802e 0x1fec01d4053802e 0x36a201dc009004a 0x24016804101aa) (w 0x2f14014808c8083 0xd202ac0051156 0x2f1200ec017003a 0x7c04682b10052))))) (q (q (q (q (w 0x5e400a8011007a 0x1140118017000a 0x10433082be802b 0x24016815f0096) (w 0x176c0174029802e 0x12ec027402f932e 0x20c400d830f0d66 0x165c025803f15b6)) (q (w 0x1464016815f0062 0x25bc4cb88c7005e 0x1c6c019800d000a 0x8c01d832b001e) (w 0xc00e80450d42 0xc446e401b8846 0x5c01c831b117e 0xec350800d0046))) (q (q (w 0x108c0018045003a 0xcc00686291986 0xc022803b01fa 0x5c00d8ef50846) (w 0x2a6c099402d83e6 0x7437684230ed2 0xb60168003002e 0x5c49781ad12c9)) (q (w 0x7419580030d42 0x184c4b7402f8046 0x1a8400b802f1346 0x11400e803b01fa) (w 0x1a1401184230006 0x23ba016c02d002e 0x6c47a88f70592 0x36843b48617040a)))) (q (q (q (w 0x1442cb8a9b0346 0x7c20182b100aa 0xcac1bb8011007a 0x7437684230076) (w 0x11435080170046 0x23ba008c02d0006 0x5447a88f70c26 0x5c016801102fe)) (q (w 0xec07e86a10046 0x108c0018045003a 0x1e7460989648023 0x1a8453887ed0e2a) (w 0x4cc211803b01fa 0x3c2c78b4f0052 0xc02280110e36 0x3400e80230656))) (q (q (w 0x1694005401b802e 0x30840c6827f0f42 0x4cc00d896f00ea 0x1a8400b832b001a) (w 0x108c00e803b01fa 0x442c78b4f0052 0x1c6c0228023001e 0xa400a82a10006)) (q (w 0x3c008858f169e 0x5c001871b008a 0x1c5c176400b8046 0x2c627400d8016) (w 0x3400b89a3001a 0x251402388c68017 0x10c62d400d8016 0x5c0058ef0801f)))))) (q (q (q (q (w 0xaa008c00b128a 0x6d2005c0030016 0x4400b81970026 0x8ac00740158006) (w 0x2c6c0c2400f8e5a 0x258c10f85e700ea 0xefc07e800f11b6 0x1a840268019004a)) (q (w 0x1140118009000a 0xc0088049029a 0x114000801715fa 0xc0088037004e) (w 0x48c00a80530016 0x3fa457e400b802e 0x4400180170016 0x2c3ca8afc8017))) (q (q (w 0x240018011002e 0x2c64880028017 0x2c0028980801f 0x36005800c800b) (w 0x14641158021000d 0x239476689b700ea 0x268c4ad88ff132e 0x11c350801312de)) (q (w 0x241c082b105ee 0x2c7f18023002e 0x9c022800f0002 0x140018011006e) (w 0x6005898f001a 0xc0088fe9131d 0x1e544c740058016 0x2400580050002)))) (w 0x1c5c000c0110006 0x478c8002800b 0xa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h91 h114 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,Z751,Z1550,Z2367⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,Z894,Z1775,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z462,Z3992,Z462,Z462⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z576,(R Z4123 u127 127),Z576,Z576⟩,(R (R u91 Z1389 91) u123 123),(R Z2221 u123 123),Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,Z779,(R Z1603 u127 127),Z2388⟩,⟨⟨Z261,Z3914,Z261,Z261⟩,(R u91 Z967 91),(R (R Z1842 u44 44) u52 52),(R u116 (R u114 Z2687 114) 116)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,Z1191,Z2042,(R u116 Z3098 116)⟩,⟨⟨Z615,Z4152,Z615,Z615⟩,Z1436,Z2264,Z3437⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,Z795,Z1646,Z2435⟩,⟨⟨Z334,Z3936,Z334,Z334⟩,(R u116 Z1033 116),Z1905,Z2793⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,Z1223,Z2062,Z3193⟩,⟨(R Z668 u69 69),Z1501,(R u101 Z2316 101),Z3509⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,Z816,Z1727,Z2471⟩,⟨⟨Z403,Z3958,Z403,Z403⟩,(R u85 Z1103 85),(R u101 Z1940 101),Z2838⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,(R (R Z1313 u25 25) u58 58),(R Z2164 u122 122),Z3308⟩,⟨Z707,Z1530,Z2345,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R u65 Z21 65),(R u65 Z21 65)⟩,Z763,Z1561,Z2371⟩,⟨⟨Z181,Z3896,Z181,Z181⟩,(R Z908 u50 50),Z1799,(R u116 Z2630 116)⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,(R u85 Z1159 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4129,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R u91 Z1393 91) u123 123),Z2252,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,Z783,(R (R Z1629 u28 28) u64 64),Z2392⟩,⟨⟨Z285,Z3918,Z285,Z285⟩,(R u91 Z979 91),(R u116 Z1860 116),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,Z1199,Z2047,(R u121 Z3150 121)⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,Z1446,Z2268,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,Z804,Z1654,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u114 Z2797 114)⟩,⟨⟨Z510,Z4082,Z510,Z510⟩,Z1230,(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z678,Z1511,Z2329,Z3515⟩⟩,⟨⟨⟨Z151,Z3862,Z151,Z151⟩,Z820,(R u114 Z1750 114),Z2478⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R Z2856 u127 127)⟩,⟨⟨(R u91 Z546 91),Z4110,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1328,(R Z2169 u122 122),(R Z3314 u127 127)⟩,⟨Z718,Z1537,Z2349,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,Z771,(R Z1579 u27 27),Z2375⟩,⟨⟨Z185,Z3903,Z185,Z185⟩,(R u114 Z924 114),Z1810,(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨Z473,Z4011,Z473,Z473⟩,(R u85 Z1169 85),Z2020,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z600,Z4134,Z600,Z600⟩,(R u91 Z1424 91),Z2256,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z787,Z1634,Z2412⟩,⟨⟨Z291,Z3923,Z291,Z291⟩,Z985,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,Z1213,Z2052,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z647,(R Z4164 u127 127),Z647,Z647⟩,(R u85 Z1481 85),Z2276,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,Z808,Z1658,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z378,Z3946,Z378,Z378⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,(R u121 Z1271 121),Z2117,(R (R Z3235 u61 61) u64 64)⟩,⟨Z694,Z1515,Z2335,Z3522⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z826,(R u114 Z1754 114),Z2485⟩,⟨⟨(R u65 Z437 65),Z3970,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1111 85),(R u37 Z1974 37),Z2875⟩,⟨⟨Z551,Z4114,Z551,Z551⟩,(R Z1338 u122 122),Z2200,Z3321⟩,⟨Z723,Z1541,Z2355,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z775,(R u91 Z1585 91),Z2383⟩,⟨⟨Z191,Z3907,Z191,Z191⟩,Z930,Z1822,(R u116 Z2683 116)⟩,⟨⟨Z478,(R Z4016 u127 127),Z478,Z478⟩,Z1182,Z2028,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z607,Z4148,Z607,Z607⟩,(R u91 Z1428 91),Z2260,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,Z791,Z1642,Z2421⟩,⟨⟨(R Z298 u69 69),Z3929,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1894 101),(R Z2776 u50 50)⟩,⟨⟨Z502,Z4067,Z502,Z502⟩,Z1218,Z2056,(R (R Z3184 u58 58) u64 64)⟩,⟨Z660,(R u85 Z1490 85),(R u101 Z2304 101),Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,(R u101 (R u65 Z1698 65) 101),Z2467⟩,⟨⟨Z396,Z3951,Z396,Z396⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2814⟩,⟨⟨(R Z536 u27 27),Z4100,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1305,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3304⟩,⟨Z703,Z1519,Z2341,Z3566⟩⟩,⟨⟨⟨Z173,Z3877,Z173,Z173⟩,(R u85 (R u65 Z868 65) 85),(R u114 Z1758 114),(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨(R u65 Z449 65),Z3977,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u91 Z557 91),Z4119,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1373 91),Z2211,Z3326⟩,⟨Z731,Z1545,Z2361,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,Z757,Z1553,Z2368⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,Z897,Z1791,Z2594⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨(R Z586 u28 28),Z4124,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R u91 Z1390 91) u123 123),(R Z2222 u123 123),Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,Z780,Z1606,Z2389⟩,⟨⟨Z262,Z3915,Z262,Z262⟩,(R u91 Z970 91),(R (R Z1843 u44 44) u52 52),(R u116 (R u114 Z2688 114) 116)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,Z1193,Z2044,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z616,(R Z4153 u127 127),Z616,Z616⟩,Z1437,Z2265,Z3439⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,Z796,Z1648,Z2437⟩,⟨⟨Z335,Z3937,Z335,Z335⟩,Z1036,(R u37 Z1906 37),Z2794⟩,⟨⟨Z507,Z4076,Z507,Z507⟩,Z1224,Z2063,Z3199⟩,⟨(R Z669 u69 69),Z1504,(R u101 Z2317 101),Z3510⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,Z817,(R Z1735 u50 50),Z2473⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2842⟩,⟨⟨Z543,Z4105,Z543,Z543⟩,(R (R Z1314 u28 28) u58 58),(R Z2166 u122 122),Z3309⟩,⟨Z708,Z1532,Z2346,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,Z764,Z1562,Z2372⟩,⟨⟨Z182,Z3897,Z182,Z182⟩,Z920,Z1800,(R Z2646 u123 123)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,(R u85 Z1166 85),Z2016,(R u121 Z2944 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4130,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1421 91),Z2253,Z3395⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,Z784,(R (R Z1631 u28 28) u64 64),Z2404⟩,⟨⟨Z287,Z3919,Z287,Z287⟩,(R u91 Z980 91),Z1866,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z495,(R Z4033 u127 127),Z495,Z495⟩,Z1200,Z2048,(R Z3155 u127 127)⟩,⟨⟨Z622,(R Z4160 u127 127),Z622,Z622⟩,(R u21 Z1461 21),Z2269,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,Z805,Z1655,(R Z2457 u44 44)⟩,⟨⟨(R Z348 u69 69),Z3942,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u114 Z2798 114)⟩,⟨⟨Z511,Z4084,Z511,Z511⟩,Z1231,(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨Z690,Z1512,Z2330,Z3517⟩⟩,⟨⟨⟨Z155,Z3863,Z155,Z155⟩,Z821,Z1751,Z2482⟩,⟨⟨(R u1 Z417 1),Z3966,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R Z2858 u127 127)⟩,⟨⟨Z547,Z4111,Z547,Z547⟩,Z1331,Z2170,(R Z3315 u127 127)⟩,⟨Z719,Z1538,Z2352,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,Z772,(R u91 Z1580 91),Z2377⟩,⟨⟨Z187,Z3904,Z187,Z187⟩,(R u114 Z927 114),Z1811,(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨Z474,Z4012,Z474,Z474⟩,(R u85 Z1170 85),Z2022,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z601,Z4137,Z601,Z601⟩,(R u91 Z1425 91),Z2257,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,Z788,Z1635,Z2413⟩,⟨⟨Z292,Z3925,Z292,Z292⟩,Z989,(R u101 Z1889 101),Z2753⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,Z1214,Z2053,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z648,Z4165,Z648,Z648⟩,(R u85 Z1482 85),(R u37 Z2278 37),Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,Z809,(R u37 (R u1 Z1666 1) 37),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z379,Z3948,Z379,Z379⟩,(R u85 Z1069 85),(R u101 Z1933 101),Z2811⟩,⟨⟨Z517,Z4095,Z517,Z517⟩,(R u121 (R u91 Z1274 91) 121),Z2135,Z3301⟩,⟨Z697,Z1516,Z2336,Z3524⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R u21 (R u1 Z836 1) 21),(R u114 Z1755 114),Z2486⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4115,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1339 u122 122),Z2203,Z3322⟩,⟨Z724,Z1542,Z2356,Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,Z776,Z1587,Z2385⟩,⟨⟨Z192,Z3908,Z192,Z192⟩,Z936,Z1831,(R u116 (R u114 Z2684 114) 116)⟩,⟨⟨Z479,Z4019,Z479,Z479⟩,Z1187,Z2029,Z3052⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,(R u91 Z1429 91),Z2261,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,Z792,Z1643,Z2426⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1895 101),(R Z2778 u50 50)⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1219,Z2057,Z3187⟩,⟨Z663,(R u85 Z1493 85),(R u101 Z2310 101),Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,Z813,(R u101 (R u65 Z1703 65) 101),Z2468⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2815⟩,⟨⟨(R Z538 u27 27),(R Z4101 u127 127),(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3305⟩,⟨Z704,Z1520,Z2342,Z3568⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,(R u85 (R u65 Z873 65) 85),Z1760,(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u91 Z558 91),Z4120,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1375 91),(R Z2217 u123 123),Z3327⟩,⟨Z743,Z1546,Z2362,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3656,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z760,Z1556,Z2369⟩,⟨⟨Z179,Z3886,Z179,Z179⟩,Z900,Z1796,Z2613⟩,⟨⟨Z465,Z3996,Z465,Z465⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨(R Z587 u44 44),Z4126,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R u91 Z1391 91) u123 123),Z2250,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,Z781,(R Z1627 u28 28),Z2390⟩,⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z971 91),(R (R Z1844 u44 44) u52 52),(R u116 Z2693 116)⟩,⟨⟨Z489,Z4027,Z489,Z489⟩,Z1195,Z2045,(R u121 Z3137 121)⟩,⟨⟨Z617,Z4154,Z617,Z617⟩,Z1439,Z2266,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,Z797,Z1651,Z2439⟩,⟨⟨Z343,Z3938,Z343,Z343⟩,(R u21 Z1044 21),(R u37 Z1907 37),Z2795⟩,⟨⟨Z508,(R Z4078 u127 127),Z508,Z508⟩,Z1228,(R u121 Z2093 121),Z3200⟩,⟨(R Z670 u69 69),Z1507,(R u101 Z2322 101),Z3512⟩⟩,⟨⟨⟨Z149,Z3860,Z149,Z149⟩,Z818,(R Z1737 u50 50),Z2474⟩,⟨⟨Z405,(R Z3960 u127 127),Z405,Z405⟩,(R u85 Z1105 85),Z1957,Z2851⟩,⟨⟨(R u91 Z544 91),Z4107,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1322,(R Z2167 u122 122),(R Z3311 u127 127)⟩,⟨Z709,Z1533,Z2347,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z765,Z1563,Z2373⟩,⟨⟨Z183,Z3899,Z183,Z183⟩,Z921,Z1808,(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨Z471,Z4004,Z471,Z471⟩,(R u85 Z1167 85),Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4131,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1422 91),Z2254,Z3399⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,Z785,(R (R Z1632 u28 28) u64 64),Z2408⟩,⟨⟨Z288,Z3921,Z288,Z288⟩,Z981,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,Z1201,Z2050,Z3158⟩,⟨⟨(R Z643 u5 5),(R Z4161 u127 127),(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1470 u25 25) u61 61),Z2273,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z806,Z1656,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3943,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1912 37),Z2799⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1232,(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨Z691,Z1513,Z2332,Z3519⟩⟩,⟨⟨⟨Z156,Z3864,Z156,Z156⟩,Z822,(R u114 Z1752 114),Z2483⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3968,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1109 85),(R u37 Z1969 37),Z2859⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1336 u122 122),(R (R Z2192 u41 41) u44 44),Z3317⟩,⟨Z720,Z1539,Z2353,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z773,Z1582,Z2379⟩,⟨⟨Z189,Z3905,Z189,Z189⟩,(R u114 Z928 114),Z1814,(R u116 Z2678 116)⟩,⟨⟨Z475,Z4014,Z475,Z475⟩,(R u85 Z1171 85),Z2023,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,(R u91 Z1426 91),Z2258,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z789,Z1639,Z2415⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1890 101),Z2767⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,Z1216,Z2054,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z650,(R Z4166 u127 127),Z650,Z650⟩,(R u85 Z1487 85),(R u37 Z2285 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),Z2465⟩,⟨⟨Z382,Z3949,Z382,Z382⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2812⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3302⟩,⟨Z700,Z1517,Z2339,Z3525⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u21 (R u1 Z842 1) 21),Z1756,Z2487⟩,⟨⟨(R u65 Z443 65),Z3972,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1128,(R u101 Z1986 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4117,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1340 u122 122),Z2205,Z3323⟩,⟨Z725,Z1543,Z2358,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,Z777,(R u91 Z1591 91),Z2386⟩,⟨⟨Z193,Z3909,Z193,Z193⟩,Z946,(R (R Z1839 u44 44) u52 52),(R u116 (R u114 Z2685 114) 116)⟩,⟨⟨Z481,Z4022,Z481,Z481⟩,Z1189,Z2030,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,(R u91 Z1430 91),Z2262,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,Z793,Z1644,(R Z2432 u127 127)⟩,⟨⟨Z331,Z3931,Z331,Z331⟩,(R u116 Z1024 116),(R u101 Z1898 101),(R u114 Z2790 114)⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1220,Z2060,Z3188⟩,⟨(R Z665 u69 69),Z1496,(R u101 Z2311 101),Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1712,Z2469⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R u21 Z1081 21),(R u101 Z1938 101),Z2829⟩,⟨⟨Z539,(R Z4102 u127 127),Z539,Z539⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2142 u41 41) u58 58),Z3306⟩,⟨Z705,Z1527,Z2343,Z3569⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,(R u85 (R u65 Z875 65) 85),Z1765,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u116 Z2897 116)⟩,⟨⟨Z560,Z4121,Z560,Z560⟩,(R u91 Z1379 91),(R Z2219 u123 123),Z3328⟩,⟨Z747,Z1547,Z2365,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R u65 Z19 65),(R u65 Z19 65)⟩,Z761,Z1557,Z2370⟩,⟨⟨Z180,Z3895,Z180,Z180⟩,(R Z906 u50 50),Z1798,(R u116 Z2626 116)⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,(R u85 Z1158 85),Z2009,(R u121 Z2942 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4127,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R u91 Z1392 91) u123 123),Z2251,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,Z782,(R (R Z1628 u28 28) u64 64),Z2391⟩,⟨⟨Z284,(R Z3917 u127 127),Z284,Z284⟩,Z972,(R u116 Z1854 116),(R u116 Z2698 116)⟩,⟨⟨Z491,Z4031,Z491,Z491⟩,Z1197,Z2046,(R u121 Z3138 121)⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,Z1440,Z2267,Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z801,Z1653,Z2444⟩,⟨⟨Z344,(R Z3939 u127 127),Z344,Z344⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u114 Z2796 114)⟩,⟨⟨Z509,Z4081,Z509,Z509⟩,Z1229,(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨Z671,Z1510,Z2325,Z3514⟩⟩,⟨⟨⟨Z150,Z3861,Z150,Z150⟩,Z819,Z1749,Z2477⟩,⟨⟨Z406,Z3962,Z406,Z406⟩,(R u85 Z1106 85),Z1958,(R Z2854 u127 127)⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,Z1325,(R Z2168 u122 122),(R Z3312 u127 127)⟩,⟨Z715,Z1536,Z2348,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,Z766,(R Z1574 u27 27),Z2374⟩,⟨⟨Z184,Z3900,Z184,Z184⟩,(R u114 Z922 114),Z1809,(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,(R u85 Z1168 85),Z2019,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z597,(R Z4132 u127 127),Z597,Z597⟩,(R u91 Z1423 91),Z2255,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z786,Z1633,Z2409⟩,⟨⟨Z289,Z3922,Z289,Z289⟩,(R u91 Z982 91),(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1202,Z2051,Z3178⟩,⟨⟨Z645,Z4162,Z645,Z645⟩,(R u85 Z1475 85),Z2275,Z3473⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,Z807,Z1657,(R Z2459 u64 64)⟩,⟨⟨(R Z352 u69 69),Z3944,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2803⟩,⟨⟨Z513,Z4089,Z513,Z513⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨Z693,Z1514,Z2333,Z3521⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z823,Z1753,Z2484⟩,⟨⟨(R u65 Z434 65),Z3969,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2863⟩,⟨⟨(R u91 Z550 91),(R Z4113 u127 127),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1337 u122 122),Z2198,Z3318⟩,⟨Z721,Z1540,Z2354,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z774,(R u91 Z1584 91),Z2382⟩,⟨⟨Z190,Z3906,Z190,Z190⟩,(R u114 Z929 114),Z1818,(R u116 Z2680 116)⟩,⟨⟨Z476,(R Z4015 u127 127),Z476,Z476⟩,Z1180,Z2025,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z606,(R Z4140 u127 127),Z606,Z606⟩,(R u91 Z1427 91),Z2259,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,Z790,Z1641,Z2417⟩,⟨⟨(R Z296 u69 69),Z3928,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1891 101),Z2768⟩,⟨⟨Z501,(R Z4049 u127 127),Z501,Z501⟩,Z1217,Z2055,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z651,(R Z4167 u127 127),Z651,Z651⟩,(R u85 Z1488 85),(R (R Z2299 u41 41) u61 61),Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,Z811,(R u101 (R u65 Z1692 65) 101),Z2466⟩,⟨⟨Z384,Z3950,Z384,Z384⟩,(R u21 Z1077 21),(R u101 Z1935 101),Z2813⟩,⟨⟨Z521,Z4098,Z521,Z521⟩,Z1288,(R (R Z2139 u41 41) u44 44),Z3303⟩,⟨Z702,Z1518,Z2340,Z3564⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,(R u85 (R u65 Z862 65) 85),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z446 65),Z3974,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,(R u101 Z1987 101),(R Z2882 u52 52)⟩,⟨⟨Z556,Z4118,Z556,Z556⟩,(R u91 Z1372 91),Z2207,Z3325⟩,⟨Z730,Z1544,Z2359,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,Z778,(R u91 Z1596 91),Z2387⟩,⟨⟨Z247,Z3911,Z247,Z247⟩,(R Z962 u27 27),(R Z1840 u44 44),(R u116 (R u114 Z2686 114) 116)⟩,⟨⟨Z484,Z4023,Z484,Z484⟩,Z1190,Z2031,(R u116 Z3096 116)⟩,⟨⟨Z614,Z4151,Z614,Z614⟩,Z1433,Z2263,Z3436⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,Z794,Z1645,(R Z2434 u127 127)⟩,⟨⟨Z332,Z3933,Z332,Z332⟩,(R u116 Z1025 116),(R u101 (R Z1904 u69 69) 101),(R u114 Z2791 114)⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,Z1222,Z2061,Z3192⟩,⟨(R Z666 u69 69),Z1500,(R u101 Z2313 101),Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,Z1723,Z2470⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,(R u21 Z1083 21),(R u101 Z1939 101),Z2832⟩,⟨⟨(R u91 Z541 91),Z4103,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2158,Z3307⟩,⟨Z706,Z1529,Z2344,Z3570⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,Z883,Z1773,(R u114 Z2586 114)⟩,⟨⟨Z460,(R Z3980 u127 127),Z460,Z460⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2909⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,(R u91 Z1384 91),(R Z2220 u123 123),Z3331⟩,⟨Z748,Z1548,Z2366,Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
