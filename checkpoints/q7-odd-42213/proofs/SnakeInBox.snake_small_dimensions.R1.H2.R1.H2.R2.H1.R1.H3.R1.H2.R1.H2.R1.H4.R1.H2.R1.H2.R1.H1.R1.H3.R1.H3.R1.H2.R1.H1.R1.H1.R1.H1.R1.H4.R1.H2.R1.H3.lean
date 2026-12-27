import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1863549 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 66528037642343) (lf 141838207991812) (lf 141838207991812)) (node (lf 10920940892388331913224) (lf 141304224686305) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 56630687899719) (lf 86871887822876) (lf 56630687899719) (lf 56630687899719)) (lf 123709622509721)) (node (node (lf 46732801187861) (lf 1639378441399271468) (lf 46732801187861) (lf 46732801187861)) (node (lf 12617973941) (lf 3309867) (lf 12617973941) (lf 12617973941)) (node (lf 7315628109) (lf 2031736) (lf 7315628109) (lf 7315628109)) (lf 68725987057741)) (node (node (lf 1261025489527685140) (lf 991319) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973658265) (lf 3391829) (lf 101716973658265) (lf 101716973658265)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (lf 53332690001951)) (node (node (lf 35736342749209) (lf 1153060609606779068) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 3424633) (lf 1564735) (lf 1564735)) (lf 186922681532436) (lf 8302034753247350751392))) (node (node (node (lf 1122313) (lf 62129453998121) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 9482761497348356702400) (lf 7315267629) (lf 7315267629)) (node (lf 117661570236615) (lf 123155772080156) (lf 117661570236615) (lf 117661570236615)) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 138554573168844) (lf 117110136348821) (lf 117110136348821)) (node (lf 1556664) (lf 3522869) (lf 1556664) (lf 1556664)) (node (lf 15906480325) (lf 116560312827956) (lf 15906480325) (lf 15906480325)) (lf 123709890978005)) (node (node (lf 119307280507029) (lf 140754200363224) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723839311931) (lf 3408225) (lf 68723839311931) (lf 68723839311931)) (lf 123709085556937) (lf 15101321435)) (node (node (lf 35736342732825) (lf 140754267521214) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564831) (lf 3539321) (lf 1564831) (lf 1564831)) (lf 1761367) (lf 15906709701))) (node (node (node (lf 109962438312073) (lf 15638257865) (lf 109962438312073) (lf 109962438312073)) (node (lf 35737416605737) (lf 3277079) (lf 35737416605737) (lf 35737416605737)) (node (lf 12101532530700077023240) (lf 1474612) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 136903761928345)) (node (node (lf 1237015) (lf 131957436235982) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 3522881) (lf 12416622761) (lf 12416622761)) (node (lf 1695823) (lf 126457259802696) (lf 1695823) (lf 1695823)) (lf 123709890928845)) (node (node (lf 103914654638229) (lf 16980599003) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 3539297) (lf 68723839311901) (lf 68723839311901)) (lf 8855378520966094717072) (lf 14967070935)) (node (node (lf 123705863954577) (lf 17249050873) (lf 123705863954577) (lf 123705863954577)) (node (lf 1441187619047604256) (lf 3441021) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 999917878962176150) (lf 15839592644))) (node (node (node (lf 1220629) (lf 16712081641) (lf 1220629) (lf 1220629)) (node (lf 131954281685160) (lf 3490073) (lf 131954281685160) (lf 131954281685160)) (node (lf 1794253) (lf 1753174) (lf 1794253) (lf 1794253)) (lf 1810525)) (node (node (lf 14429659287) (lf 13577312604388730732592) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 3490121) (lf 16711688377) (lf 16711688377)) (node (lf 14027448519) (lf 126458065109076) (lf 14027448519) (lf 14027448519)) (lf 139103322218653)) (node (node (lf 105014166282395) (lf 208915598770236) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 3457393) (lf 139100905971869) (lf 139100905971869)) (lf 1744981) (lf 1585320401457348640)) (node (node (lf 123708011454621) (lf 17249018081) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295834821) (lf 98966247473176) (lf 14295834821) (lf 14295834821)) (lf 136903762043093) (lf 15973810407)))) (node (node (node (node (lf 1409359877) (lf 62129454243913) (lf 1409359877) (lf 1409359877)) (node (lf 127555161366664) (lf 141304224555201) (lf 127555161366664) (lf 127555161366664)) (node (lf 118211393167559) (lf 1277980) (lf 118211393167559) (lf 118211393167559)) (lf 136903762043081)) (node (node (lf 99516339658901) (lf 16980517101) (lf 99516339658901) (lf 99516339658901)) (node (lf 12349513876) (lf 3391797) (lf 12349513876) (lf 12349513876)) (node (lf 14027432133) (lf 2064508) (lf 14027432133) (lf 14027432133)) (lf 68725987057693)) (node (node (lf 1261021641035644936) (lf 843863) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136901614280873) (lf 3424597) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 53332689936415)) (node (node (lf 53328528793625) (lf 1153060608667254972) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356244511) (lf 3449251) (lf 35738356244511) (lf 35738356244511)) (lf 990910679573217476) (lf 9445746397716005191840))) (node (node (node (lf 40133852274697) (lf 66527500509225) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 3260675) (lf 1450033) (lf 1450033)) (node (lf 126457663258823) (lf 1294366) (lf 126457663258823) (lf 126457663258823)) (lf 136904298930377)) (node (node (lf 98966516727957) (lf 1957999) (lf 98966516727957) (lf 98966516727957)) (node (lf 1507478) (lf 3408193) (lf 1507478) (lf 1507478)) (node (lf 13758931085) (lf 117660629778496) (lf 13758931085) (lf 13758931085)) (lf 139103322218715)) (node (node (lf 10604478619) (lf 140754200363192) (lf 10604478619) (lf 10604478619)) (node (lf 35738221977645) (lf 3473761) (lf 35738221977645) (lf 35738221977645)) (lf 123709085556881) (lf 123710025162959)) (node (node (lf 35736342700049) (lf 140754267390142) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 3219847) (lf 1581121) (lf 1581121)) (lf 52232641372183) (lf 1933544))) (node (node (node (lf 112710479126669) (lf 15638257833) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 3408153) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912455614661) (lf 1572928) (lf 114912455614661) (lf 114912455614661)) (lf 8265118743802991411352)) (node (node (lf 47830836387863) (lf 1974385) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 3547567) (lf 16711622837) (lf 16711622837)) (node (lf 6376005711) (lf 131954818023496) (lf 6376005711) (lf 6376005711)) (lf 139103322218709)) (node (node (lf 8117414157133615890572) (lf 2072701) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138589) (lf 3309933) (lf 106115557138589) (lf 106115557138589)) (lf 14430150867) (lf 14967038159)) (node (node (lf 123708011454623) (lf 17249050865) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187618913386528) (lf 1179664) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 999917878962077846) (lf 1892455))) (node (node (node (lf 29139004497941) (lf 16712016073) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 3522841) (lf 1482805) (lf 1482805)) (node (lf 1794255) (lf 1835104) (lf 1794255) (lf 1794255)) (lf 53332555767885)) (node (node (lf 14429708439) (lf 2056403) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 3539273) (lf 16711622825) (lf 16711622825)) (node (lf 14966989007) (lf 131955623329876) (lf 14966989007) (lf 14966989007)) (lf 139103053652125)) (node (node (lf 1318945) (lf 208915598639164) (lf 1318945) (lf 1318945)) (node (lf 105565801316508) (lf 3482023) (lf 105565801316508) (lf 105565801316508)) (lf 186923151433796) (lf 1585320401457250336)) (node (node (lf 123705863905425) (lf 17248952545) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295867589) (lf 109961363914776) (lf 14295867589) (lf 14295867589)) (lf 119311441764505) (lf 15571148998)))) (node (node (node (node (lf 2483200005) (lf 66528037642313) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237576) (lf 141303956250849) (lf 127555698237576) (lf 127555698237576)) (node (lf 127008023060679) (lf 98966515908636) (lf 127008023060679) (lf 127008023060679)) (lf 123709622493385)) (node (node (lf 117108525703317) (lf 139104396091597) (lf 117108525703317) (lf 117108525703317)) (node (lf 12617949332) (lf 3424565) (lf 12617949332) (lf 12617949332)) (node (lf 15906513101) (lf 109962437656616) (lf 15906513101) (lf 15906513101)) (lf 68725718556749)) (node (node (lf 1261025489527685128) (lf 2039929) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1548349) (lf 3211615) (lf 1548349) (lf 1548349)) (lf 62128917192777) (lf 12913148743045081579550)) (node (node (lf 35736342749201) (lf 17249034479) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953575583) (lf 3473785) (lf 12953575583) (lf 12953575583)) (lf 990910679573217428) (lf 9445746397715736690848))) (node (node (node (lf 40134926082057) (lf 16175145191) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 3416479) (lf 35737416622121) (lf 35737416622121)) (node (lf 1646665) (lf 109961766567966) (lf 1646665) (lf 1646665)) (lf 123709622395033)) (node (node (lf 116558702772373) (lf 16175194343) (lf 116558702772373) (lf 116558702772373)) (node (lf 1556630) (lf 3440961) (lf 1556630) (lf 1556630)) (node (lf 15906611405) (lf 116561655005256) (lf 15906611405) (lf 15906611405)) (lf 123709890977949)) (node (node (lf 88521223397525) (lf 140754200232120) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221977629) (lf 3490145) (lf 35738221977629) (lf 35738221977629)) (lf 123709085524113) (lf 15101321431)) (node (node (lf 53330676293657) (lf 140753462083774) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047702576) (lf 3391869) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 119311441748167) (lf 1900740))) (node (node (node (lf 7674638256168252833928) (lf 136905372803303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 3424537) (lf 62126769446953) (lf 62126769446953)) (node (lf 181425459019852) (lf 1638472) (lf 181425459019852) (lf 181425459019852)) (lf 6376104027)) (node (node (lf 10256777031044682629126) (lf 13577312605488510992464) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526441) (lf 3424585) (lf 12953526441) (lf 12953526441)) (node (lf 6375989319) (lf 136352864600136) (lf 6375989319) (lf 6375989319)) (lf 123709890928797)) (node (node (lf 52231030431767) (lf 68726792364093) (lf 52231030431767) (lf 52231030431767)) (node (lf 139101174472885) (lf 3285391) (lf 139101174472885) (lf 139101174472885)) (lf 14698586323) (lf 14967038111)) (node (node (lf 123705863938201) (lf 17249050849) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 85772107743256) (lf 1613893) (lf 1613893)) (lf 123709622509781) (lf 131407277777095))) (node (node (node (lf 46731190542357) (lf 16712016041) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 3457321) (lf 33538661720085) (lf 33538661720085)) (node (lf 14631420108) (lf 1884262) (lf 14631420108) (lf 14631420108)) (lf 68725987057749)) (node (node (lf 117658348617879) (lf 2048210) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622809) (lf 3195211) (lf 16711622809) (lf 16711622809)) (node (lf 16040730831) (lf 136353669906516) (lf 16040730831) (lf 16040730831)) (lf 1826911)) (node (node (lf 18144022470681) (lf 1153060609606910172) (lf 18144022470681) (lf 18144022470681)) (node (lf 138551351550132) (lf 3539313) (lf 138551351550132) (lf 138551351550132)) (lf 1531274456545656852) (lf 1585320401323032608)) (node (node (lf 123708011454609) (lf 17248821441) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561924391109) (lf 123155503644696) (lf 116561924391109) (lf 116561924391109)) (lf 123709622509769) (lf 15973802182)))) (node (node (node (node (lf 4765048839) (lf 66528037642281) (lf 4765048839) (lf 4765048839)) (node (lf 163831125229612) (lf 141303956119745) (lf 163831125229612) (lf 163831125229612)) (node (lf 127008023109831) (lf 116558702215196) (lf 127008023109831) (lf 127008023109831)) (lf 136904298930389)) (node (node (lf 117110136316053) (lf 16980484301) (lf 117110136316053) (lf 117110136316053)) (node (lf 103366442524820) (lf 3506485) (lf 103366442524820) (lf 103366442524820)) (node (lf 14832738501) (lf 131952670539816) (lf 14832738501) (lf 14832738501)) (lf 68725718556701)) (node (node (lf 1261025489527668744) (lf 25233924200) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738222026805) (lf 3318163) (lf 35738222026805) (lf 35738222026805)) (lf 62127843385361) (lf 123710025195735)) (node (node (lf 53330676293663) (lf 140754267521246) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581247) (lf 3506553) (lf 1581247) (lf 1581247)) (lf 990910679573102740) (lf 9445746396616225063072))) (node (node (node (lf 92919001391241) (lf 16712016103) (lf 92919001391241) (lf 92919001391241)) (node (lf 62126769446959) (lf 3547567) (lf 62126769446959) (lf 62126769446959)) (node (lf 12101532530700077023300) (lf 1376296) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 136904298930329)) (node (node (lf 116560313385109) (lf 16040911055) (lf 116560313385109) (lf 116560313385109)) (node (lf 12953526453) (lf 3506497) (lf 12953526453) (lf 12953526453)) (node (lf 15906480269) (lf 123158724870216) (lf 15906480269) (lf 15906480269)) (lf 139103053766869)) (node (node (lf 103914654638235) (lf 2072827) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 3514795) (lf 68723839311925) (lf 68723839311925)) (lf 132506252353681) (lf 15101321375)) (node (node (lf 123705863954589) (lf 137454927200446) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047702560) (lf 3416479) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 999917878962176198) (lf 1933508))) (node (node (node (lf 1543675923) (lf 136904835915945) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 3473689) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695949) (lf 1736788) (lf 1695949) (lf 1695949)) (lf 9224371956933029675162)) (node (node (lf 118208171548823) (lf 13577312605488242360368) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 3457353) (lf 12953526425) (lf 12953526425)) (node (lf 7449862223) (lf 117661971955796) (lf 7449862223) (lf 7449862223)) (lf 123709890863261)) (node (node (lf 88521357615255) (lf 208915598770268) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 3441009) (lf 139101174472861) (lf 139101174472861)) (lf 14698602707) (lf 1843297)) (node (node (lf 123705863938193) (lf 17249018097) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 1245208) (lf 117111747322053) (lf 117111747322053)) (lf 119311441764553) (lf 130857454854342))) (node (node (node (lf 46732801155093) (lf 1941613) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328817643540) (lf 3522857) (lf 169328817643540) (lf 169328817643540)) (node (lf 7315529805) (lf 1966192) (lf 7315529805) (lf 7315529805)) (lf 53332555767837)) (node (node (lf 1253401) (lf 991335) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 3293515) (lf 106115288703129) (lf 106115288703129)) (node (lf 16040714439) (lf 136353804124246) (lf 16040714439) (lf 16040714439)) (lf 53332690034719)) (node (node (lf 35736342749213) (lf 1153060609606910140) (lf 35736342749213) (lf 35736342749213)) (node (lf 138551351550108) (lf 3408249) (lf 138551351550108) (lf 138551351550108)) (lf 186923151433748) (lf 9445746397716005191888)) (node (node (lf 10920940892388331929608) (lf 141304224751841) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 136349643374616) (lf 1630279) (lf 1630279)) (lf 136904298930391) (lf 1908841)))))
set_option maxRecDepth 65536 in
private def p1863549 : Prog := (q (q (q (q (q (q (q (q (w 0xbb21a1c01f013d 0x88c12e42ed85de 0x12a1a3c251068b 0x8ec0b2404d809a) (w 0xdc0b8434984ba 0x6440c7832e8697 0xd040c68334869b 0x62c17e418d869a)) (q (w 0x6360c682ff05f6 0xaf2155c2ef0555 0x93c13042fd85d6 0x73c13e81e285ff) (w 0x9c4124407380e6 0xa9617182a4866b 0x7ea1a0c2ef0581 0xb3c166434d820a))) (q (q (w 0xaae15582a2859b 0x58a161c2e30585 0x93c12f40f781ee 0xbfe13a82fe84bf) (w 0x9e1828027060d 0x45415082c7057d 0x54c0b24307810e 0xd4606c8260869f)) (q (w 0xd2a1a9c0e101e1 0x9419441d583aa 0xa8a012c0270046 0x894131402785de) (w 0xb3c15342258376 0xab417182e0854f 0xca6128819685c3 0x79a043c2a1010d)))) (q (q (q (w 0x6e41a842a18372 0xc6401b830a8697 0x96c15282f0806f 0xaae155809e854b) (w 0x3ca1a8c1290451 0x3e40f642ab8556 0xad617182b486ab 0x9621abc24f04cd)) (q (w 0xb040ad4259843e 0x3d40f6415b851a 0xd6e0a281dc86b3 0xae21aec1790491) (w 0xa3c14d42b9859e 0xc1600e83048537 0x574161c2c305e1 0x7b410f80f504ae))) (q (q (w 0xa941a1415d83d6 0xa3c14f42a5819e 0x5141048110853f 0xaa21afc00d05e3) (w 0x2cc051428f851e 0xa34160815e8553 0xb6c16c428d8592 0xa4a164c2cb0583)) (q (w 0xada151c2a305de 0xc1215bc29705b6 0xadc02342d9803e 0xc1605980a085df) (w 0xbbe00682ef05e1 0xa72178c3410525 0x67c0ec429d85b6 0x57c1788040833f))))) (q (q (q (q (w 0xa56171829485b7 0xd8602082e3855a 0xd8e01880190081 0x5c21b2c24f04d1) (w 0xa9c04f436782a6 0xadc02242a78532 0xda607c8162856f 0x71408a82fd0589)) (q (w 0xd861b080f285fb 0x69c0af82c304b5 0x1fe006807e8587 0x9320afc1a702bd) (w 0x83c0fd41a7830e 0x39c0e6826a86d7 0xdbe0e7826a86db 0x2a21b8c0390155))) (q (q (w 0x5d41b3437381ce 0xdb613e836c86eb 0xac21bbc21f03dd 0xa1c12642b18566) (w 0xace10c824a850f 0x57a1bcc1b302c9 0x7a412e415f8042 0x82c103833286f7)) (q (w 0x614580008667 0x452145c2bd0229 0xb3c14c4115857e 0xa2e175828a8533) (w 0x452000c2d50001 0xb840774115858e 0xafe11681f8857b 0x9aa163c06d06b5)))) (q (q (q (w 0x414842cf849e 0xb4c1104001806a 0xa340ec4035822a 0x4b609682608443) (w 0xb3a146c1370469 0x4140b7429181d2 0x96e064825a820b 0x282169c29b05d1)) (q (w 0x91a06ac0af01aa 0xb5602282d385a6 0x3ba175c0c501dd 0x2921bec0c901c6) (w 0xb84123437f8032 0x47c12b42e181e6 0x2340488086823f 0x2461718046811b))) (q (q (w 0x4160bb81530209 0x71210ac215057d 0x5e40b241c5832a 0x9dc1ae425782a6) (w 0x97e138825e85c7 0x29a1c0c0290605 0x4b412f40a781a6 0x4b6004808281a7)) (q (w 0x7d60fa813f0215 0x93212fc2cd05cd 0xe160c7838384fe 0x7c20b3c1b302cd) (w 0x97c0ed4387843e 0x57e1a0815e8713 0xc9a1c5c0f506ed 0x9dc1594327840a)))))) (q (q (q (q (q (w 0xace0a9816284ef 0xd3a0c2c18506d1 0x6cc131434f82ea 0xe3600d804086d3) (w 0x99a1c7c21b0491 0x5ec0ea4267845a 0x8404f41d582a6 0xd2e127834a8723)) (q (w 0xb3a0bcc17902e1 0x19c0ec439384e2 0xe56107824883b3 0x9221cbc1830491) (w 0x7aa142c17f050a 0x3f40f642238446 0x1be03781e28733 0xd240b381e90491))) (q (q (w 0x5260a481e082cf 0x972194c1c70651 0x51c11b43498476 0xad41564147812e) (w 0xe7604a82368737 0xaca178c2f10085 0x55c0b840f981f2 0xace127836c82e3)) (q (w 0x9321a9c3530159 0x6cc0b1436d84e2 0xe8607480ac873f 0x2921d1c0b10145) (w 0x33c07740d981b2 0x2cc01480a2874b 0xea61028246874f 0xca60d581570651)))) (q (q (q (w 0x5ca02ec05d0719 0x3da0b9c0390302 0x7340b940f78362 0xe36169804082e7) (w 0x4221d5c21d0495 0x4260fd81f9027e 0xeaa140c2810689 0x2f41c243458176)) (q (w 0x4ee09d81e6870b 0x5921d5c0bb0495 0x4bc1144165836a 0x5e60a98178825f) (w 0xd3207cc17701f1 0x6bc1a341778426 0x34e12780d2868f 0x34a1d6c27f0491))) (q (q (w 0x61c1d640d384e2 0xebe10c8222875b 0xd5a08fc1a5023d 0x4a413141a584ea) (w 0x936059824c8253 0x78a131c2650479 0x9c41ab413b8276 0xd5e0ba839e84cb)) (q (w 0x8d411b80890069 0x22613a8290806b 0x8da148c17f0705 0x49c0944383828a) (w 0x4a601c8366824f 0xe421b3c0b10141 0x6740ec4391819a 0xec610681f883b3))))) (q (q (q (q (w 0x2b21abc15306ad 0x3c21d9c0e10062 0x27407943b580da 0x24604880f2813b) (w 0xe921dbc0c5013d 0x4d408743a580da 0xaf412341338266 0x2260e78088857b)) (q (w 0xc321a5c2750695 0x14040430d8112 0x39c18940038006 0xec21dcc0ad000b) (w 0x39c13543b1845a 0x2de05b837284d7 0xc721ddc0950471 0x7b21d8c31f0762))) (q (q (w 0x32c04343bd8426 0x8417c4087818e 0xaf2063c2d905ea 0xf405540c98192) (w 0xc4415483208197 0xb26164823685b3 0xb6217cc2710689 0x90419043458032)) (q (w 0xf06121831c877f 0x7c2178c2f102c1 0x3d40ad41f18452 0x7b41a881ea8787) (w 0xf1e15882dc878b 0x3c2198c2430661 0x3d41c343c7878e 0x2c04b8090870f)))) (q (q (q (w 0x18402043c980d6 0xa8e15183428797 0xf2a037c1cf00dd 0x50416741cf8066) (w 0xdaa0a0c24f04d2 0x62c1c7426981fe 0xc4c05c83728317 0x7fc1114343877e)) (q (w 0xc96199832486d7 0xdae103836b063d 0xdca072c0e50151 0x1b411043cb816a) (w 0xebc1904221803e 0x92405e8192875f 0x6e417f41938496 0xbfe11883648497))) (q (q (w 0x93c13080c50555 0x1b411081990686 0x3a418542218686 0x7060e081bd0726) (w 0x8861a180950442 0x86c124819105ed 0xc5418f82210323 0x6641db82608443)) (q (w 0x18414982db004e 0xc6a013c1cf0066 0x93c01341cf8316 0xd0c0e7832f061a) (w 0xcbc1c282fa804f 0x884013818d071e 0xcc2013c271075e 0x5640c88193041e))))))) (q (q (q (q (q (q (w 0x9720c8c1d702d2 0x6420ddc2270376 0x86c18a4191803e 0x7c0c8818d0492) (w 0xc441878271004e 0x5641078192804f 0x75c0c6c10d02d2 0x1b417741918782)) (q (w 0x1a415180468327 0x88600681cf819a 0x93c0dd820f0731 0xcc1ac82f08377) (w 0x97618082f5001a 0x22412e822105ed 0x83c0dd818d031e 0xd0c0868159072a))) (q (q (w 0x31c0c783088113 0x22401083950376 0x860c8810d02b2 0xf02044c14105fd) (w 0x242010c30f0042 0x82048c00d00d2 0x86013831104e2 0x4a2013c0fd03dd)) (q (w 0x2bc1b940c782f6 0x4a613f81a6815f 0xb6405580490195 0x26c1b680a901d2) (w 0xbe401081690166 0x1ac00580468043 0x10603480408017 0x12617b801d0605)))) (q (q (q (w 0xc92010c0210641 0xc3a074c333064e 0x48c07e414186d6 0x90401041138226) (w 0x64a0bdc3170043 0xb240ed418d84d2 0x64605c8128831f 0x3410582d3008d)) (q (w 0x1041d980ee8377 0x394065404180d2 0x39609e81fc8197 0xe2207dc0fb0239) (w 0x20209ec3a9028a 0xa741578081813a 0x27602282970532 0x82e0068209012a))) (q (q (w 0x206158829f0101 0xb441af816b03b5 0x25410580810576 0x824006814500da) (w 0xea412f82c68103 0x6bc0aa81628417 0x6be113811c82c7 0x442065c0b90195)) (q (w 0x8ec1cf4221856e 0x61c0d98166844f 0x9441bd816282cf 0x9840f4822682c7) (w 0xe7a0f4c1b306d2 0x6cc07d81af0692 0x2860508310835f 0x64a113c25f048d))))) (q (q (q (q (w 0xabc1a940818102 0x5ba0c9c0950532 0xa1a11dc15302ea 0xe0a12ec17f0172) (w 0xe405642098412 0x12e027804a84bf 0x542027c26100ae 0x61408c811b068e)) (q (w 0x13c0b840578356 0x6ac0f182510652 0x15e0aa8056809f 0xa040a84185867a) (w 0x84027833e82a3 0x78c03881df030a 0x46c0a842698356 0x46612881ab0232))) (q (q (w 0x1c40ef82690316 0xdba038c1ab03c6 0x9440d581e300b2 0x164194831880b3) (w 0xc6202cc0710482 0xcaa038c021009e 0x1340cb411b8482 0x6ac128815506f2)) (q (w 0xaf407082ce809b 0x134196833b040a 0x53c1288261018a 0x16408c807d0236) (w 0x6ac0f181df00b6 0xde203ec071009e 0x90c19c41198056 0x13419b833d072a)))) (q (q (q (w 0x6ac0f1804f00fa 0x65a026c07100b2 0x98402c81e30096 0x612025c2510356) (w 0x55c0c583370482 0x1340a680570096 0x12e03881ab03be 0xc62026c1c904d5)) (q (w 0x15e190804f8482 0x13614182510099 0xc5c12081910641 0x1c6081816e80b3) (w 0x1f60a981750231 0x1e4093813b0239 0xd5c03e81b301ae 0xa0c18c831702ea))) (q (q (w 0x13602c804d01aa 0x13401082b30631 0x72c0be8070809b 0x13605b804c80b3) (w 0x12a038c17b0631 0x41c0fb404b838e 0xa41a7407d845e 0xac414d804081ab)) (q (w 0x7600e824705d2 0xc62020c0bd04ed 0x3416a40d7869a 0x4660d6811c8207) (w 0x1c6094829100e1 0xf1205ec0bd06e1 0xc8208dc253041e 0x90c18c40418082)))))) (q (q (q (q (q (w 0xd42093c321017a 0x4a60f681eb066a 0xbda044c2710111 0x2541874127824e) (w 0x6241078334829f 0x46c1918021062e 0xc640208127063a 0x10617b8321017a)) (q (w 0xa8205ec1530479 0xc6c18182750302 0xe0c1c8805b0286 0x22c18880f1046e) (w 0x3c04280830182 0xa3c15882410632 0xb040a382f305d2 0x792007c20505ca))) (q (q (w 0x73413a80838302 0x8240a1805b0636 0xc3c04a839d01e2 0xb9415882c1001e) (w 0x814120831905d2 0x306070825e801f 0x2f418b83a9001e 0x8ac116824f063e)) (q (w 0xc8c120831903f2 0x6dc08c400f862a 0x3d41de830e8233 0x344076815b012a) (w 0x3b60cc81190606 0x7840a5811303e1 0x7340c0807b01da 0x7ec060810704a6)))) (q (q (q (w 0xbcc17482b105be 0xea417282c1028e 0x7e4115831f062e 0x8d41c3810e80f7) (w 0xae4160831b028a 0x91c17382e500f6 0xafc18f81fb01fe 0xc7c10281f90456)) (q (w 0x8141d8407b857e 0x4b418740ed862a 0xe0c1ce81110116 0xb0417382b9028a) (w 0x734063408b85ca 0xc5404580c78636 0x3b415f831f0752 0x7e407f822b00f6))) (q (q (w 0xc74007831503f6 0x292007c313009e 0x33c0688311004a 0x84c1874025818a) (w 0x23608a808d00f7 0xaf205ec24f0179 0x9406380ed80ce 0x75418580bd0646)) (q (w 0x9606083170626 0xc2a060c0c1009d 0x13c0b480370742 0x8e41c5810e806f) (w 0xc3c18f8095028a 0xae40ff8213041a 0x31e17282c105ce 0x33c18880230149))))) (q (q (q (q (w 0x692087c303018a 0x74408e4111839a 0xc7c1398267044a 0x19c076813d018a) (w 0x41c12781110636 0xddc1dd40ed83fa 0x44c18f8213061e 0x78c0f0827b0286)) (q (w 0x7340c080750232 0xb3416081d90636 0xc8c12382e705ca 0x7f408381ff01da) (w 0x34415e407582b2 0xc6c113819e81db 0x17c07683230222 0x1d60ff80750606))) (q (q (w 0x44418d80c7048d 0x7fc0fe80ff0626 0x47c04640c7862a 0x70c12d80f103ba) (w 0x19e0ce8067037e 0x236076810f0579 0x52c08e803902e1 0xc0c179811903c2)) (q (w 0x23402d805f00ca 0xb34033831b0302 0xb7c17382b105da 0x31c191824705d2) (w 0x30401b8075037a 0x13c0fe8107004a 0x7fc18a831d0626 0xe7403d4025801e)))) (q (q (q (w 0x5cc18f831b028a 0x91c17282c1045a 0xc54189822b03fe 0xc74007802503ea) (w 0x90406b400f809e 0x3c18e80258422 0xde10880d6801f 0xe60e881d30239)) (q (w 0x3a02dc1b70291 0x3e17b8041047e 0x10600780b705ed 0x17e13e81cd0105) (w 0x19606280cf0141 0xb141be82410389 0x4c41458035060e 0x23c09082130462))) (q (q (w 0xe0c11a830f0126 0xb9415882c1073a 0x4f41d4819505d2 0x1b40ff822b0416) (w 0xc7c0a280eb001e 0x5ac0038000806b 0xc1af8055002e 0x3c4022804700fe)) (q (w 0xac414d829f056a 0xe740c782dd05ae 0x874187800d012a 0x7fc11580350642) (w 0x514075800f00da 0xf1c1c14001863e 0x2410e80848007 0x2ec05580310442)))))))) (q (q (q (q (q (q (q (w 0x3c2003c0eb001e 0x1b404a835f0736 0xa24127826e8013 0x3840de822b04da) (w 0xc1c07182fc802f 0x8c4109808a806b 0x9bc01a8131026a 0x6540de8233049e)) (q (w 0xc3c070806d027a 0xe0c0478093073a 0xb9416082350242 0x82c0a28205048e) (w 0xd612080eb001e 0xa24136800103d5 0x5c11a821f006a 0x5140eb823301c2))) (q (q (w 0xb04036813d037a 0x3ac007824705ca 0xc1a00bc321040a 0x3240d08255051a) (w 0xb040ca806d057a 0xed4047809305ca 0x3c12382e90562 0xd9c188403581d6)) (q (w 0x1160628115010e 0x4dc099838b0469 0x2f418b4047828a 0xc6402380450336) (w 0xc3c01a83230482 0xb041da8095011e 0xb940ca82b10572 0x4f410582e905ce)))) (q (q (q (w 0x51410282bd048e 0xd6075800f00da 0xeac001c14f0005 0x9c4075800f00da) (w 0x8cc132822b0002 0x80c01a8321037a 0x241874001863a 0x7e40fe821701fe)) (q (w 0xa004c0eb001e 0x3c03681ff042e 0x5b411e400381d6 0x1160fd824f066a) (w 0x4004822b0006 0xd419081c10632 0xc02281088003 0x11608680090456))) (q (q (w 0x8d408b821f004d 0x434119822b0462 0x34a023c31d0406 0x11c132803905d6) (w 0xc741218319017a 0xb2c15882c1008a 0x51400081db05a2 0xc84075800f00da)) (q (w 0x53c1da4001806a 0xe6075800f0186 0xc4401c806501dd 0x1b416882b1074a) (w 0xd419080eb001e 0xc3a01cc0010646 0x5140808081000e 0x80c01a832100da))))) (q (q (q (q (w 0x95a003c0eb001e 0x1c18c817906c6 0xc841d282ad052a 0x76c0de8199006a) (w 0xd6c0ce8317028a 0x3ac007806d0072 0xc42003c0010646 0x68c1818007074e)) (q (w 0xe41ad819d062e 0xc8c075800f00da 0x1e01a83210002 0x4241ae815304c5) (w 0xc74004822b0006 0xd6c0ce8317000e 0xc8400083230072 0x3c036810d006a))) (q (q (w 0x98c1ae400181d6 0xc74107815303f2 0xc3c00f818c8007 0x2a405980bb0622) (w 0xc7407080eb001e 0x400b8003062e 0xc10781088007 0x400b810d063a)) (q (w 0x25404e83608007 0x2ec018830f001a 0x3ac00780a9015a 0x3ac007806d019e) (w 0x5c04483230406 0x7cc119800101c2 0x2cc05440038006 0x38400b80030622)))) (q (q (q (w 0x18c08140018002 0xc2c190830f01d2 0xec17b80b9016a 0x2b412f80a90062) (w 0x4189810d0466 0x2a405c80568007 0x1400083130006 0xe0405240018002)) (q (w 0x36418840038622 0xfc00c801f0092 0x8fc01b831c800b 0xc8400083150482) (w 0x2612c81ee800f 0xf1200bc23f0639 0x8cc12980358436 0xde0038001062a))) (q (q (w 0x8418c81830251 0x8cc10d8355062e 0x1c1918001062a 0xe5c18c4001806e) (w 0x86c1aa83170042 0x33c1828310800f 0x97418d4037818a 0x10401f80cb0002)) (q (w 0x37c01680a48073 0x9a022c00f007e 0x1dc029812f0026 0x2440cc82f30606) (w 0x33c00f82a50792 0x8cc18880dd005e 0xc8c01f80010636 0xc5418b8313012a)))))) (q (q (q (q (q (w 0x48c00a4013801e 0x52013c0fd0256 0x7bc114812f024a 0xf2200ac077004e) (w 0xc541898245068a 0x11400a82f30136 0xfc008830f0026 0xf1410e8099001e)) (q (w 0x418d80350072 0xc4c19180370466 0x34400140138072 0x10a001c0c5019e) (w 0x1840198193013a 0x95c185803d0632 0xc4c04a81b500de 0xc440c3830f001a))) (q (q (w 0xd418a81ff0166 0x87401c800f007e 0x4c0d38233078a 0xbe000831b04f2) (w 0xbc181801b0121 0xc3c04a80b30622 0xd418a83c5043a 0xc8c001800f0466)) (q (w 0x4c0d380390626 0xbe000831b04f2 0xae01f824d0055 0x1bc18580610555) (w 0xac01481b50622 0x3c13c802f0032 0xf1410e830f012a 0x418d81870466)))) (q (q (q (w 0xc4c19180130006 0x14409d40038072 0x58c0b381af01b6 0x9fc05983ad03d2) (w 0x1c401c81b3030e 0x4e000831b0006 0xc4c1888005039d 0x92410e830f001a)) (q (w 0xc5c010831902fe 0x9fc00383150026 0x3c00180010636 0x92c18140298072) (w 0x418d80290057 0x49408e402f8006 0x9c09d81e703de 0xa9c005402780ee))) (q (q (w 0xbc062802705e6 0x4401483030372 0x1c10e83150132 0xfc18982330622) (w 0x12c01c800f000a 0x8418c817f0492 0xc6c13f8013062e 0x5fc12680030002)) (q (w 0x4c18b80210632 0x418d800304fe 0x29405e802c8007 0x90418c82e1018a) (w 0x3ac0078069007e 0xc19082010606 0x90405e8318800b 0xb41d140078642))))) (q (q (q (q (w 0x1404a830f000e 0x3ac0078003007e 0x2c40a0801c800b 0xfc18b802d0146) (w 0x3ac00780030642 0x90418c80bd0606 0x3ea003c0030642 0xd5c02581e900fa)) (q (w 0x314052802d02ea 0xfc002831d000e 0x418d80eb001e 0xc19082410632) (w 0x140268312800b 0xc6c13a80010636 0x2bc06f40058002 0xc1df4007800a))) (q (q (w 0x6a402c811c8017 0xc6c0ba80f701f2 0xc3a009c1530002 0x4c18a81bb06ce) (w 0xc4c001832100d2 0x1c057800f06fe 0x4e181800b0632 0xdfc00982c3062d)) (q (w 0x1c057831301a2 0x1618180050646 0xc5c0b080f50011 0x91c16f834105da) (w 0xe82003c0030642 0x4400a40098076 0x3ca008c3a30132 0x7ba009c09700d6)))) (q (q (q (w 0x78411481990786 0x440be814d00b6 0x73400982f300ee 0xb7c15880070032) (w 0x8cc075824705d2 0xfc00280010636 0xc1908253062e 0x1c0578312800f)) (q (w 0x184004830a800f 0xe341d980f08013 0xd9c18780950012 0xba415880af0626) (w 0xc840528019048e 0x1e00380c50006 0xc6c003834b0645 0xc3a003c0050002))) (q (q (w 0x81c18e831502ee 0xc1908201040a 0x2fc01180a68013 0x352008c2f7001e) (w 0xc6c0048007036a 0x13c00280110002 0x472002c0030642 0x392003c1b10352)) (q (w 0x9419040118272 0x4408c40138006 0x7340c0805f03c6 0xee2008c07904fa) (w 0x7c00680430062 0x57c181801105ee 0xea417482df0536 0x4c18a83cb061e))))))) (q (q (q (q (w 0xc4400183210646 0x3ac0058319000a 0xacc00b80010636 0xc190800b0632) (w 0xc8a006c0010636 0x31406780cd0056 0x91c174828f013e 0x34189800f003e)) (q (w 0xc440018321062e 0x2c18c8009000a 0xc0a006c0010636 0x27c00c801b02ca) (w 0x2412382e9051e 0x54c000831b02ea 0x33c0018321001e 0x3405e83230626))) (q (q (w 0x14188800b0632 0x3e073826c8013 0x54c08280590462 0x3a008c27d039a) (w 0x9f40e6810b027e 0x1e402e8302801f 0x1c03981e30616 0xba414d800f020e)) (q (w 0x8cc00883150752 0x8ec0ba80050622 0x340e683750062 0xc190800b0632) (w 0x418d800904fa 0xe18f80018082 0x8fc000c0010761 0x1e10c8284800b)))) (q (q (w 0xa000c2430001 0xaa41884009842a 0x1600283208017 0xc62003c003000e) (w 0x2a000c0070002 0x1040ae8019003e 0x418d8317033a 0x600182230646)) (w 0xb8c18c80090781 0x86400080030432 0x50006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1863549 : (runProg 5 (evenMask 217) (s1863549,get4 s1863549 0) p1863549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  intro h28 h44 h59 h64 h81 h91 h114 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1863549 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2652,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z1015 u28 28),Z3304,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1773,Z3940,Z1773,Z1773⟩,Z2256⟩,⟨⟨Z478,(R (R Z2778 u50 50) u53 53),Z478,Z478⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3524,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u37 Z1913 37),(R u81 Z4012 81),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2343⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R u59 (R u57 Z3002 57) 59),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1434,Z3708,Z1434,Z1434⟩,⟨(R u101 Z1998 101),Z4138,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2389⟩,⟨⟨Z783,(R Z3207 u122 122),Z783,Z783⟩,⟨Z1553,Z3860,Z1553,Z1553⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2483⟩⟩,⟨⟨⟨Z141,Z2666,Z141,Z141⟩,⟨(R u21 Z1080 21),Z3316,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3952,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2265⟩,⟨⟨Z504,(R (R Z2803 u86 86) u117 117),Z504,Z504⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z3570,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R u101 Z1937 101),Z4039,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2356⟩,⟨⟨Z595,(R (R Z3099 u122 122) u123 123),Z595,Z595⟩,⟨Z1504,Z3759,Z1504,Z1504⟩,Z2048,(R u127 Z2411 127)⟩,⟨⟨Z789,(R u127 (R Z3259 u123 123) 127),Z789,Z789⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3864,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2170,(R u114 Z2579 114)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u114 Z2676 114),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1193,Z3427,Z1193,Z1193⟩,⟨(R Z1843 u44 44),(R u81 Z3984 81),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2269⟩,⟨⟨Z512,(R (R Z2855 u87 87) u117 117),Z512,Z512⟩,⟨(R u91 Z1422 91),Z3619,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z1958,Z4107,Z1958,Z1958⟩,Z2366⟩,⟨⟨Z709,(R u121 Z3137 121),Z709,Z709⟩,⟨Z1516,Z3764,Z1516,Z1516⟩,Z2060,(R u127 Z2420 127)⟩,⟨⟨Z812,(R u127 Z3291 127),Z812,Z812⟩,⟨(R (R Z1631 u28 28) u64 64),Z3876,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R Z2219 u123 123),(R (R u114 (R Z2593 u82 82) 114) u122 122)⟩⟩,⟨⟨⟨Z459,(R u114 Z2684 114),Z459,Z459⟩,⟨(R (R Z1230 u86 86) u87 87),Z3437,(R (R Z1230 u86 86) u87 87),(R (R Z1230 u86 86) u87 87)⟩,⟨(R u101 Z1891 101),(R u81 Z3998 81),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2329⟩,⟨⟨(R u91 Z548 91),(R Z2885 u64 64),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),Z3658,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z1985 101),Z4117,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2371⟩,⟨⟨Z753,(R (R (R Z3180 u58 58) u61 61) u64 64),Z753,Z753⟩,⟨Z1545,Z3829,Z1545,Z1545⟩,Z2117,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z819,(R u127 Z3296 127),Z819,Z819⟩,⟨(R u114 Z1752 114),Z3923,(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2252,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1038 u82 82) u83 83),Z3306,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1796,(R u81 Z3942 81),Z1796,Z1796⟩,Z2257⟩,⟨⟨Z497,(R u114 Z2790 114),Z497,Z497⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3564,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1932 101),(R u81 Z4014 81),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2345⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R u59 (R u57 Z3013 57) 59),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1435,Z3710,Z1435,Z1435⟩,Z2011,Z2391⟩,⟨⟨Z784,(R Z3210 u122 122),Z784,Z784⟩,⟨Z1556,Z3861,Z1556,Z1556⟩,(R Z2164 u122 122),Z2484⟩⟩,⟨⟨⟨Z159,Z2667,Z159,Z159⟩,⟨Z1182,Z3323,Z1182,Z1182⟩,⟨(R (R Z1814 u67 67) u97 97),(R u81 Z3962 81),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2266⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2806,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z3615,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u101 Z1938 101),Z4069,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2358⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R (R Z3100 u122 122) u123 123),(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1511,Z3761,Z1511,Z1511⟩,Z2052,Z2413⟩,⟨⟨Z794,(R u127 (R Z3260 u123 123) 127),Z794,Z794⟩,⟨Z1606,Z3868,Z1606,Z1606⟩,Z2188,(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨⟨Z288,(R u114 Z2677 114),Z288,Z288⟩,⟨Z1197,Z3433,Z1197,Z1197⟩,⟨Z1845,(R u81 Z3988 81),Z1845,Z1845⟩,Z2271⟩,⟨⟨Z519,Z2859,Z519,Z519⟩,⟨(R u91 Z1424 91),Z3620,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z1960 37),Z4110,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2367⟩,⟨⟨Z723,Z3158,Z723,Z723⟩,⟨Z1538,Z3816,Z1538,Z1538⟩,(R u121 Z2093 121),(R u127 Z2425 127)⟩,⟨⟨Z813,(R u127 Z3292 127),Z813,Z813⟩,⟨(R (R Z1632 u28 28) u64 64),(R u81 Z3899 81),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2221 u123 123),Z2594⟩⟩,⟨⟨⟨Z471,(R u114 Z2687 114),Z471,Z471⟩,⟨Z1288,Z3439,Z1288,Z1288⟩,⟨(R u101 Z1895 101),(R u81 Z4000 81),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2340⟩,⟨⟨(R u91 Z557 91),(R u121 Z2940 121),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z3660,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z1986 101),Z4120,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2375⟩,⟨⟨Z777,(R (R (R Z3181 u58 58) u61 61) u64 64),Z777,Z777⟩,⟨(R (R Z1547 u86 86) u93 93),Z3830,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z821,(R u127 Z3298 127),Z821,Z821⟩,⟨(R u114 Z1755 114),Z3928,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2253,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2664,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1039 u82 82) u83 83),Z3307,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1799,Z3944,Z1799,Z1799⟩,Z2260⟩,⟨⟨Z498,Z2793,Z498,Z498⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3566,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1934 101),Z4022,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2346⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3052,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1500,Z3752,Z1500,Z1500⟩,Z2028,(R Z2408 u63 63)⟩,⟨⟨Z785,(R u127 Z3239 127),Z785,Z785⟩,⟨(R u91 Z1585 91),Z3862,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2166 u122 122),Z2486⟩⟩,⟨⟨⟨Z161,(R u114 Z2674 114),Z161,Z161⟩,⟨Z1187,Z3331,Z1187,Z1187⟩,⟨Z1818,Z3969,Z1818,Z1818⟩,Z2267⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u127 Z2837 127),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z3616,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u101 Z1939 101),Z4103,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2359⟩,⟨⟨Z698,(R (R Z3101 u122 122) u123 123),Z698,Z698⟩,⟨Z1512,Z3762,Z1512,Z1512⟩,Z2055,(R u127 Z2414 127)⟩,⟨⟨Z796,(R u127 (R Z3262 u123 123) 127),Z796,Z796⟩,⟨(R (R Z1628 u28 28) u64 64),Z3874,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2198,(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨⟨Z405,Z2678,Z405,Z405⟩,⟨Z1200,Z3434,Z1200,Z1200⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u81 Z3994 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u37 Z2278 37)⟩,⟨⟨(R Z538 u27 27),(R Z2880 u64 64),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1425 91),Z3654,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z1969 37),Z4111,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2368⟩,⟨⟨Z743,Z3178,Z743,Z743⟩,⟨Z1539,Z3823,Z1539,Z1539⟩,(R u121 Z2096 121),(R u127 Z2427 127)⟩,⟨⟨Z816,(R u127 Z3293 127),Z816,Z816⟩,⟨Z1712,Z3918,Z1712,Z1712⟩,Z2250,Z2626⟩⟩,⟨⟨⟨Z472,(R u114 Z2688 114),Z472,Z472⟩,⟨Z1305,Z3512,Z1305,Z1305⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u81 Z4004 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2341⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u91 Z1430 91),Z3663,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z1987 101),Z4121,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2382⟩,⟨⟨Z778,(R Z3205 u122 122),Z778,Z778⟩,⟨(R (R Z1548 u86 86) u93 93),Z3832,(R (R Z1548 u86 86) u93 93),(R (R Z1548 u86 86) u93 93)⟩,(R (R Z2139 u41 41) u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z823,(R u127 Z3300 127),Z823,Z823⟩,⟨(R (R Z1760 u66 66) u97 97),Z3931,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2254,(R (R (R Z2646 u83 83) u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3309,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1808,Z3950,Z1808,Z1808⟩,Z2261⟩,⟨⟨Z501,(R u114 Z2796 114),Z501,Z501⟩,⟨(R (R Z1340 u82 82) u122 122),Z3569,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R u101 Z1936 101),Z4030,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2348⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1501,Z3756,Z1501,Z1501⟩,Z2030,Z2409⟩,⟨⟨Z787,(R u127 (R Z3258 u123 123) 127),Z787,Z787⟩,⟨(R u127 (R u91 Z1586 91) 127),Z3863,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R Z2169 u122 122),Z2487⟩⟩,⟨⟨⟨Z184,(R u114 Z2675 114),Z184,Z184⟩,⟨Z1191,Z3339,Z1191,Z1191⟩,⟨(R Z1839 u44 44),(R u81 Z3982 81),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2268⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u127 Z2849 127),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u91 Z1421 91),Z3618,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z1941 101),Z4105,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2361⟩,⟨⟨Z700,(R u127 (R u121 Z3132 121) 127),Z700,Z700⟩,⟨Z1513,Z3763,Z1513,Z1513⟩,Z2057,(R u127 Z2418 127)⟩,⟨⟨Z807,(R u127 (R Z3263 u123 123) 127),Z807,Z807⟩,⟨(R (R Z1629 u28 28) u64 64),Z3875,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2217 u123 123),(R (R u114 (R (R Z2592 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z2682,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,Z3436,Z1202,Z1202⟩,⟨(R u101 Z1889 101),(R u81 Z3996 81),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2325⟩,⟨⟨Z545,(R Z2884 u64 64),Z545,Z545⟩,⟨(R u91 Z1426 91),Z3656,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z1972 37),Z4114,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2370⟩,⟨⟨Z751,(R (R (R Z3179 u58 58) u61 61) u64 64),Z751,Z751⟩,⟨Z1542,Z3828,Z1542,Z1542⟩,(R u121 Z2102 121),Z2435⟩,⟨⟨Z818,(R u127 Z3295 127),Z818,Z818⟩,⟨Z1749,(R u81 Z3921 81),Z1749,Z1749⟩,Z2251,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨Z475,Z2753,Z475,Z475⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3515,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u37 Z1908 37),(R u81 Z4010 81),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2342⟩,⟨⟨Z565,(R u59 (R u57 Z3001 57) 59),Z565,Z565⟩,⟨Z1432,Z3668,Z1432,Z1432⟩,⟨(R u101 Z1996 101),Z4130,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2386⟩,⟨⟨Z780,(R Z3206 u122 122),Z780,Z780⟩,⟨(R (R Z1550 u86 86) u93 93),Z3859,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2482⟩,⟨⟨(R Z1014 u28 28),Z3302,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1765,Z3937,Z1765,Z1765⟩,Z2255,Z2647⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1863549 ok1863549)
