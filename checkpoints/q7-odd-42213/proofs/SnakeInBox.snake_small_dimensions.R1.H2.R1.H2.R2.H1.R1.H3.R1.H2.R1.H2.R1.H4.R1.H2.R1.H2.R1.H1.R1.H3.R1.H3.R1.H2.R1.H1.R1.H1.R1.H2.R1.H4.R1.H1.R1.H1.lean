import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2544160 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490077) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 16644571200) (lf 15100813457) (lf 15100813457)) (lf 9371810785588751483038) (lf 141302345490593)) (node (node (lf 11342585993) (lf 3227993) (lf 11342585993) (lf 11342585993)) (node (lf 1044931881915957384) (lf 139654889193596) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 110514274869385) (lf 876643)) (node (node (lf 1243008891726479364) (lf 105562780467216) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 132503030833321) (lf 53331750363153) (lf 974931)) (node (node (lf 981886983818403986) (lf 15033720928) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 1810525) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 2031811) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9445602264933595480224) (lf 129757943185604)) (node (node (lf 918828892453707908) (lf 3424615) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 1925327) (lf 132507057627309)) (node (node (lf 12147925125) (lf 98966515908636) (lf 12147925125) (lf 12147925125)) (lf 12282405043) (lf 123709085524113) (lf 8389566517)) (node (node (lf 8117288054694580748428) (lf 105564391079976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 15101304989) (lf 141304358904033))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1543626759) (lf 1543626759)) (node (lf 56628540153895) (lf 14362173526) (lf 56628540153895) (lf 56628540153895)) (lf 1646789) (lf 1071984270166999206)) (node (node (lf 783713206245908614) (lf 3408241) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228243471) (lf 15906611405) (lf 132507192058063)) (node (node (lf 12282159239) (lf 10940039198) (lf 12282159239) (lf 12282159239)) (lf 99517749035156) (lf 14765670596) (lf 8523833435)) (node (node (lf 8191075032088930599054) (lf 13087703092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823350956091) (lf 69825364451415) (lf 9482770504547611443392))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 16644882534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 118210990497927) (lf 136904835915977)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 13893165199) (lf 13577312605488242360368)) (node (node (lf 10067542152) (lf 11274616867) (lf 10067542152) (lf 10067542152)) (lf 4228358203) (lf 122060220711062) (lf 141304224653533)) (node (node (lf 10625756950164884652048) (lf 123157516910646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200686117051) (lf 122610245099679) (lf 3490055)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 13423370312) (lf 1335331) (lf 1335331)) (lf 11806208975238779502624) (lf 1013431976714698912)) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 1044949476249747652) (lf 1925347)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 132505178595529) (lf 1007667)) (node (node (lf 51129505521685) (lf 1335403) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311901) (lf 68725987057741) (lf 1153061709118554334))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 17047249022) (lf 99517145063557) (lf 99517145063557)) (lf 565315) (lf 129757942939812)) (node (node (lf 25840603750407) (lf 3178857) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 47832446984211) (lf 13087506460) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 8855378520966094717072) (lf 7986798679)) (node (node (lf 18144022454295) (lf 117659019165736) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472877) (lf 14832738461) (lf 141304224751841))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 88858040197222780681601030) (lf 138552827412566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13758931077) (lf 62129454243913)) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 1695823) (lf 140203773452495)) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 14765555860) (lf 16980598971)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 35738356146207) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 40134925950981) (lf 3244363) (lf 40134925950981) (lf 40134925950981)) (node (lf 10920688686960707141640) (lf 16108052592) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486173319) (lf 16175145129)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 8781650092566125265038) (lf 141303419314353)) (node (node (lf 17044376608787) (lf 12214255651) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 1794139) (lf 1153060609606910140)) (node (node (lf 123705863954589) (lf 16644489270) (lf 123705863954589) (lf 123705863954589)) (lf 106115691307167) (lf 140202699579551) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 811043) (lf 15033983072) (lf 811043) (lf 811043)) (lf 1441187619047604256) (lf 1859683)) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (lf 1433763) (lf 1044949476249747592) (lf 68727060930605)) (node (node (lf 12147990677) (lf 131951059927056) (lf 12147990677) (lf 12147990677)) (lf 8855301943827497287824) (lf 132505178595473) (lf 111830139851395718072385586)) (node (node (lf 85837127663781805736230924) (lf 2031651) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 15101305051) (lf 1148555359906676926))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 13422649416) (lf 11611185285) (lf 11611185285)) (lf 1614019) (lf 108203214782563847118798918)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 7315496973) (lf 62129856897071)) (node (node (lf 47832446984199) (lf 126454307012636) (lf 47832446984199) (lf 47832446984199)) (lf 11363464594523139899412) (lf 1761491) (lf 17181909224)) (node (node (lf 86441664369572614550798350) (lf 15771959336) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971869) (lf 1826911) (lf 141304224555201))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 15772418144) (lf 100616656707719) (lf 100616656707719)) (lf 56630687899719) (lf 1621357445551800392)) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 7449731087) (lf 9372026984762365821102)) (node (node (lf 118209782210711) (lf 117658348077086) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 5839052823) (lf 2072701)) (node (node (lf 35736342749201) (lf 16644472884) (lf 35736342749201) (lf 35736342749201)) (lf 69823216705591) (lf 123710025195679) (lf 3293443))) (node (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940892388331913224) (lf 16913358972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8486466154191170060422) (lf 136905372803273)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 62128917192783) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 1597475) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 14832853203) (lf 2089087)) (node (node (lf 123705863954577) (lf 13087801408) (lf 123705863954577) (lf 123705863954577)) (lf 140200551866551) (lf 1843297) (lf 3490067)))) (node (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1859747) (lf 1925315) (lf 1859747) (lf 1859747)) (lf 141300197728417) (lf 15906709701)) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (lf 1925307) (lf 1679555) (lf 16175177933)) (node (node (lf 1482901) (lf 86871887822876) (lf 1482901) (lf 1482901)) (lf 3959857203) (lf 132506252353741) (lf 1859795)) (node (node (lf 121508719730843) (lf 17046683683) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472891) (lf 14832853149) (lf 141304359002305))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 138551887888456) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 108203214782563297027211302)) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (lf 4228259887) (lf 15906513101) (lf 69826438291503)) (node (node (lf 14429642899) (lf 16644276252) (lf 14429642899) (lf 14429642899)) (lf 93091568025196665124454420) (lf 14430134419) (lf 2056315)) (node (node (lf 122608365609119) (lf 139649252048936) (lf 122608365609119) (lf 122608365609119)) (lf 9298023808194401632412) (lf 53332690001951) (lf 141303419248833))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 139653010145376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687883271) (lf 15638257865)) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 16040730831) (lf 62129856946225)) (node (node (lf 10805764233) (lf 131951999451166) (lf 10805764233) (lf 10805764233)) (lf 104465887019158) (lf 118211661586583) (lf 14020088513050675216444)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672799) (lf 140202833862863) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 7047094345) (lf 9150666052579047833768)) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 44535388905489) (lf 1007733)) (node (node (lf 120407060603027) (lf 13423108168) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 16846151899) (lf 14093884496544902529086)) (node (node (lf 15100813469) (lf 126456722931776) (lf 15100813469) (lf 15100813469)) (lf 140200551833759) (lf 6510223393) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3522845) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 138551351017536) (lf 15101075617) (lf 15101075617)) (lf 9371810785588483047582) (lf 141302345474257)) (node (node (lf 13490069641) (lf 3277145) (lf 13490069641) (lf 13490069641)) (lf 1044931881915941000) (lf 128107132035271) (lf 1007723)) (node (node (lf 10537312403) (lf 9664225296) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 62127843385361) (lf 974899)) (node (node (lf 981886983952621714) (lf 15435874339) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 68725987057755) (lf 141304358985919))) (node (node (node (lf 2483200005) (lf 3506473) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 16912449603) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1153027620231053472) (lf 129757943185572)) (node (node (lf 17043571204103) (lf 3457383) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 1794243) (lf 16980484301)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 132505178546321) (lf 8523800679)) (node (node (lf 8117414157133615939732) (lf 11274838056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 139103322218701) (lf 141304358904001))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 56627600613383) (lf 15772336214) (lf 56627600613383) (lf 56627600613383)) (lf 13490495621) (lf 1044962122311188646)) (node (node (lf 927837190414786694) (lf 3441009) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 14832738445) (lf 140203907735759)) (node (node (lf 14429642887) (lf 92369580261406) (lf 14429642887) (lf 14429642887)) (lf 846776247694688404) (lf 14765670548) (lf 8523833403)) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 52232909938719) (lf 9482761497348356702400))) (node (node (node (lf 22541129293831) (lf 3490121) (lf 22541129293831) (lf 22541129293831)) (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 127007083520135) (lf 136904835915945)) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 16040845519) (lf 13577312604388730732592)) (node (node (lf 10738647176) (lf 11275624488) (lf 10738647176) (lf 10738647176)) (lf 4094124083) (lf 999917328870719638) (lf 141304224522429)) (node (node (lf 10805829789) (lf 126456051843126) (lf 10805829789) (lf 10805829789)) (lf 106115691372719) (lf 140202699612319) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (lf 1441187619047702576) (lf 1153045214564941984)) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 936859236700815496) (lf 2056427)) (node (node (lf 10537312403) (lf 123154966773776) (lf 10537312403) (lf 10537312403)) (lf 132503030800529) (lf 114912858284177) (lf 811091)) (node (node (lf 33537050976269) (lf 1925283) (lf 33537050976269) (lf 33537050976269)) (lf 33538661785629) (lf 53332555702301) (lf 1153061709118554302))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 12148088997) (lf 117661166649416) (lf 12148088997) (lf 12148088997)) (lf 581699) (lf 1892455)) (node (node (lf 9961593105863934074886) (lf 3260777) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992677) (lf 6241787981) (lf 1957999)) (node (node (lf 30238650327047) (lf 109961632350236) (lf 30238650327047) (lf 30238650327047)) (lf 12550824083) (lf 8855446076609906966672) (lf 7986798647)) (node (node (lf 34636696870935) (lf 123156577386536) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472861) (lf 16980353181) (lf 141304224751809))) (node (node (node (lf 79187223900077411688054791) (lf 3391803) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13758931077) (lf 62129454243881)) (node (node (lf 82209907429036952849072136) (lf 3359091) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226791) (lf 6376005711) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 10603749406) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 1761367) (lf 17114816731)) (node (node (lf 18144022470673) (lf 12080472116) (lf 18144022470673) (lf 18144022470673)) (lf 69823350956079) (lf 69825364353055) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 2031723) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127008023044231) (lf 16712016073)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 32437673631771) (lf 12215148598) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 6376104027) (lf 1153060609606779068)) (node (node (lf 10805829777) (lf 138550679928886) (lf 10805829777) (lf 10805829777)) (lf 140200686117039) (lf 140202699514015) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 15435874371) (lf 1351843) (lf 1351843)) (lf 1441187618913386528) (lf 13060772241828601151522)) (node (node (lf 95118293082253) (lf 3473761) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 1044949476249731208) (lf 13429734148749316948012)) (node (node (lf 1286293) (lf 16644177936) (lf 1286293) (lf 1286293)) (lf 8855301943827363070096) (lf 123709085556937) (lf 2056419)) (node (node (lf 88521223397525) (lf 2031779) (lf 88521223397525) (lf 88521223397525)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 141304359002361))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 15772221512) (lf 12148056197) (lf 12148056197)) (lf 1630403) (lf 108203214782563847118798886)) (node (node (lf 113809185431687) (lf 3162479) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 100344827939109294114897932) (lf 69826572574799)) (node (node (lf 10256777031044682629126) (lf 10469859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363716799950764785700) (lf 1794259) (lf 2097401)) (node (node (lf 86441664369572614550765582) (lf 131952670539816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905906333) (lf 69825498701915) (lf 141303956250849))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 47833655336967) (lf 1621357445551554600)) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 100949364644900102929432590) (lf 9372022478413690945710)) (node (node (lf 118209782145159) (lf 123155906297886) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730988573316399126) (lf 52232641470487) (lf 68726792364093)) (node (node (lf 53328528793617) (lf 138550545711156) (lf 53328528793617) (lf 53328528793617)) (lf 69823216705567) (lf 123710025162959) (lf 3326211))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 17046683755) (lf 128104447402121) (lf 128104447402121)) (lf 8486466157489704943750) (lf 136905372803241)) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 53331750412305) (lf 9445818464106941382832)) (node (node (lf 102815008792731) (lf 1335363) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 16846135515) (lf 69827243663455)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866527) (lf 6510338141) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3375401) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (lf 869299194305052832) (lf 15906709669)) (node (node (lf 774704907479523460) (lf 3309923) (lf 774704907479523460) (lf 774704907479523460)) (lf 1053944579064430754) (lf 1794253) (lf 16175177901)) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 123709085556881) (lf 1859763)) (node (node (lf 121508719763613) (lf 17046986878) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 139103053766813) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 25841275035655) (lf 139651399532616) (lf 25841275035655) (lf 25841275035655)) (lf 13758963909) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 3309935) (lf 96217938911367) (lf 96217938911367)) (lf 7449485359) (lf 14832738501) (lf 110620845065368920025317422)) (node (node (lf 10671546503) (lf 138548935098396) (lf 10671546503) (lf 10671546503)) (lf 11363716799950764670996) (lf 14698569875) (lf 8523849851)) (node (node (lf 122606218043535) (lf 100067638165556) (lf 122606218043535) (lf 122606218043535)) (lf 9298010295745849426076) (lf 69825498701903) (lf 9482770506747171700960))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 15435915366) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 118211393167559) (lf 15638257833)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 14027448463) (lf 62129722499121)) (node (node (lf 87970997764232) (lf 16644292638) (lf 87970997764232) (lf 87970997764232)) (lf 100617260679318) (lf 122060220809414) (lf 14020088513050138345532)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 69823216607263) (lf 123710025097375) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 3539287) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 139654083887216) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436416009) (lf 1925227)) (node (node (lf 29139004465171) (lf 10939924496) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 62128917192781) (lf 958563)) (node (node (lf 837756402579759250) (lf 14362001443) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 14967070875) (lf 14093884496544902398014)) (node (node (lf 123705863938193) (lf 12885778496) (lf 123705863938193) (lf 123705863938193)) (lf 140200551768223) (lf 12986944728738600452128) (lf 3162395))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359007) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (lf 9371806279240076607646) (lf 141302345474209)) (node (node (lf 13490266249) (lf 3293529) (lf 13490266249) (lf 13490266249)) (lf 385069) (lf 128106595147913) (lf 1941739)) (node (node (lf 12147925139) (lf 13087408144) (lf 12147925139) (lf 12147925139)) (lf 132504104607917) (lf 62128917192721) (lf 1007715)) (node (node (lf 1286173) (lf 15436374118) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 53332555816989) (lf 141304358887647))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 16913031292) (lf 95119098552453) (lf 95119098552453)) (lf 1153027620096835744) (lf 127558517031076)) (node (node (lf 25840603766799) (lf 3506535) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 1925339) (lf 16980484269)) (node (node (lf 30238650327059) (lf 105563585773596) (lf 30238650327059) (lf 30238650327059)) (lf 12148170899) (lf 132506252353681) (lf 8523800663)) (node (node (lf 8117414157133615890572) (lf 13087604776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 123709890863261) (lf 141304358772929))) (node (node (node (lf 4764852231) (lf 3473719) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 13490495621) (lf 1071983720075411622)) (node (node (lf 927837191354310790) (lf 3457393) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 15906480269) (lf 140203907735727)) (node (node (lf 14429905047) (lf 98966650126366) (lf 14429905047) (lf 14429905047)) (lf 103366241058964) (lf 14094467220) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 117659824472116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356211743) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 40134925950983) (lf 3162443) (lf 40134925950983) (lf 40134925950983)) (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 127008023109831) (lf 16712081641)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672361) (lf 14966972559) (lf 141303419347121)) (node (node (lf 10738630792) (lf 12080021539) (lf 10738630792) (lf 10738630792)) (lf 94905178124558541550665754) (lf 6510272585) (lf 139104127525053)) (node (node (lf 88521357631633) (lf 15772074038) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372703) (lf 140202699579599) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (lf 1441187619047702560) (lf 1153045214564843680)) (node (node (lf 9887797121271134789636) (lf 3318163) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417379) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 12147925139) (lf 126453501706256) (lf 12147925139) (lf 12147925139)) (lf 132504104607889) (lf 132506252353743) (lf 811059)) (node (node (lf 85837127663781805736280084) (lf 16107044899) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 68725987057693) (lf 1153061709118423230))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 123158724870216) (lf 11342749829) (lf 11342749829)) (lf 680003) (lf 61029942616103)) (node (node (lf 9961593105864873598982) (lf 3178861) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 7315529805) (lf 69826572574823)) (node (node (lf 47830836371463) (lf 117658213859356) (lf 47830836371463) (lf 47830836371463)) (lf 6863008549520194945170) (lf 1728595) (lf 7986667575)) (node (node (lf 52228882882575) (lf 126455112319016) (lf 52228882882575) (lf 52228882882575)) (lf 103915996946589) (lf 139103053652125) (lf 141304224686305))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 1613957) (lf 57731273269289)) (node (node (lf 82209907429036952849055752) (lf 3391859) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11745419407) (lf 7449747535) (lf 140203773255855)) (node (node (lf 100615985488007) (lf 13087522846) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578646) (lf 6376054855) (lf 17114816699)) (node (node (lf 35736342749213) (lf 15772057652) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956063) (lf 123710025195735) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940888539839889416) (lf 2031851) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7896134315035445444742) (lf 16712016041)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 53331750412361) (lf 9445818464107210014896)) (node (node (lf 50029859676187) (lf 12885426211) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (node (lf 12953329823) (lf 139650191573046) (lf 12953329823) (lf 12953329823)) (lf 140200686117023) (lf 9371954918371161129118) (lf 3457297)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 15436636262) (lf 1368227) (lf 1368227)) (lf 141300197744801) (lf 1892579)) (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (lf 1466419) (lf 132505178579145) (lf 2056403)) (node (node (lf 103914654638235) (lf 16912449571) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187765) (lf 123709890977949) (lf 141304359002353))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 131954818023496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1728707) (lf 108203214755541699262988326)) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 14027432133) (lf 69826572574767)) (node (node (lf 10671546515) (lf 15771861020) (lf 10671546515) (lf 10671546515)) (lf 11363716799950764785684) (lf 1728659) (lf 2040040)) (node (node (lf 88521357615255) (lf 16644374568) (lf 88521357615255) (lf 88521357615255)) (lf 7084401006900703232156) (lf 53332690034719) (lf 141303956250817))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 16644833376) (lf 127005875364007) (lf 127005875364007)) (lf 56629748359175) (lf 16175145191)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 14027448519) (lf 1974385)) (node (node (lf 7896026205551422750854) (lf 126454441230366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 52232641372183) (lf 14020088513050675347548)) (node (node (lf 53330676293663) (lf 139650057355316) (lf 53330676293663) (lf 53330676293663)) (lf 34638307647519) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3424599) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289445) (lf 17047576702) (lf 128104984289445) (lf 128104984289445)) (lf 1646665) (lf 132506789159081)) (node (node (lf 14161240211) (lf 85771570872336) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 120407194837147) (lf 1597603) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 14832853147) (lf 69826975227999)) (node (node (lf 10805813393) (lf 117660629778496) (lf 10805813393) (lf 10805813393)) (lf 105015642808479) (lf 6510338081) (lf 3227925)))) (node (node (node (node (lf 872488965) (lf 3408169) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 16107724912) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620231151792) (lf 15637979301)) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 1695939) (lf 139104396091597)) (node (node (lf 10537312389) (lf 10940022812) (lf 10537312389) (lf 10537312389)) (lf 3959873587) (lf 132505178579089) (lf 1728691)) (node (node (lf 121506572181645) (lf 98967321215016) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021045) (lf 15101305037) (lf 141304358969569))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1543577607) (lf 1543577607)) (node (lf 56628003282983) (lf 123159664394326) (lf 56628003282983) (lf 56628003282983)) (lf 13758963909) (lf 131407143297191)) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 12282224791) (lf 139648446742556) (lf 12282224791) (lf 12282224791)) (lf 103366241173668) (lf 14832787605) (lf 8389615707)) (node (node (lf 122608365592727) (lf 105565196386356) (lf 122608365592727) (lf 122608365592727)) (lf 1564735) (lf 53332689936415) (lf 9482770506747171700928))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 15772467302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 113812943986823) (lf 136905372803303)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 87970997764232) (lf 138549069316126) (lf 87970997764232) (lf 87970997764232)) (lf 104465886920854) (lf 122060220809366) (lf 114852565098911132447113276)) (node (node (lf 53330676293649) (lf 109963377180726) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405495) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 11342520453) (lf 3178841) (lf 11342520453) (lf 11342520453)) (node (lf 8560081976655523119240) (lf 16913465468) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754491495030974873608) (lf 893035)) (node (node (lf 29139004465157) (lf 92368640737296) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 53331750395921) (lf 958515)) (node (node (lf 981871590655615122) (lf 14362632278) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 14698569883) (lf 14093884496544365527102)) (node (node (lf 123708011454621) (lf 15772155968) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751548590) (lf 141302345490653) (lf 3244315))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 13422362691) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 1153045214564942032)) (node (node (lf 7379454313395251101828) (lf 3342681) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 368675) (lf 128106595131529) (lf 1958123)) (node (node (lf 1220755) (lf 109960827043856) (lf 1220755) (lf 1220755)) (lf 132503030833297) (lf 123709085573321) (lf 1007699)) (node (node (lf 51129237069845) (lf 1925155) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311917) (lf 68725718605853) (lf 141304358756543))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 11611218085) (lf 17046683715) (lf 11611218085) (lf 11611218085)) (lf 1597507) (lf 129757540286628)) (node (node (lf 43432789811215) (lf 3539303) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 47830836371475) (lf 10469531676) (lf 47830836371475) (lf 47830836371475)) (lf 12550856883) (lf 8855446076609906966728) (lf 8523800631)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 16980353229) (lf 141304224751857))) (node (node (node (lf 2617434119) (lf 3506487) (lf 2617434119) (lf 2617434119)) (node (lf 56628540137479) (lf 16644751446) (lf 56628540137479) (lf 56628540137479)) (lf 1679557) (lf 1908841)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 8707854109071898083468) (lf 132507191861423)) (node (node (lf 100615985488019) (lf 100066161770526) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 120960373522580) (lf 16980599003)) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956087) (lf 52232641437727) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 3195211) (lf 40133315338245) (lf 40133315338245)) (node (lf 22542605918217) (lf 16107044971) (lf 22542605918217) (lf 22542605918217)) (lf 118211393151111) (lf 16175145161)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 16040714383) (lf 141303419314385)) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 23086153800) (lf 1153060609606910172)) (node (node (lf 106113677910173) (lf 131953610063926) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117047) (lf 122609976598687) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (lf 11806208975238779502624) (lf 1153045214430625952)) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 1044945627757707400) (lf 68727060930637)) (node (node (lf 10537312389) (lf 15771762704) (lf 10537312389) (lf 10537312389)) (lf 8855301943827497320592) (lf 123709085573265) (lf 679987)) (node (node (lf 85837127663780156267462668) (lf 16107462768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723570810909) (lf 68725718491165) (lf 1153061708313116862))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 126457259802696) (lf 12148121765) (lf 12148121765)) (lf 811075) (lf 61029808365607)) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 7315628109) (lf 62129856897103)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 5839151123) (lf 17181909224)) (node (node (lf 86441664369572614550798358) (lf 11275165736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 9298167940976811278492) (lf 141304224686273))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 15033262176) (lf 96218610196615) (lf 96218610196615)) (lf 1630279) (lf 62129453998121)) (node (node (lf 114910844690577) (lf 3473779) (lf 114910844690577) (lf 114910844690577)) (lf 16040452263) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 118208171532423) (lf 109961766567966) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 6376054807) (lf 9372081034554964132026)) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148511) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 9731907719) (lf 3457357) (lf 9731907719) (lf 9731907719)) (node (lf 10920940892388331929608) (lf 16912449643) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (lf 62125695639569) (lf 62127843434569) (lf 8892402629997261095088)) (node (node (lf 10404369013426366930962) (lf 12886237248) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845856923) (lf 14967087323) (lf 1153060608667254972)) (node (node (lf 15100813471) (lf 12885450816) (lf 15100813471) (lf 15100813471)) (lf 105015911309471) (lf 9371950412022486253726) (lf 3490065)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 141300197728433) (lf 15638225093)) (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (lf 1532067) (lf 1695949) (lf 16980517101)) (node (node (lf 1220741) (lf 139647641436176) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 114912724066449) (lf 2056371)) (node (node (lf 121506840682651) (lf 16912769148) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187741) (lf 16980353243) (lf 141304359002337))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 16644636744) (lf 1368103) (lf 1368103)) (lf 1859779) (lf 108203214782563847118569510)) (node (node (lf 113810124972175) (lf 3244399) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 14832771277) (lf 69826438291535)) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (lf 11363716796102272647188) (lf 14698602707) (lf 17181909224)) (node (node (lf 105014166282391) (lf 138549740404776) (lf 105014166282391) (lf 105014166282391)) (lf 9298023808194401697964) (lf 69825498701911) (lf 141303956119745))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (lf 56630687948871) (lf 16712016103)) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 14966989007) (lf 62129856946257)) (node (node (lf 10805764245) (lf 15771877406) (lf 10805764245) (lf 10805764245)) (lf 104465887019174) (lf 103367511432038389123694614) (lf 14020088513050675347516)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672815) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 13490004103) (lf 3473751) (lf 13490004103) (lf 13490004103)) (node (lf 128104984289417) (lf 16644964464) (lf 128104984289417) (lf 128104984289417)) (lf 5436416071) (lf 136904835670185)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 62127843418185) (lf 974965)) (node (node (lf 102814874558611) (lf 13422362659) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 14967070931) (lf 14093884496544902529118)) (node (node (lf 12953329821) (lf 123158187999296) (lf 12953329821) (lf 12953329821)) (lf 140200551833775) (lf 6510321697) (lf 3277077)))) (node (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 2031683) (lf 29139809902597) (lf 29139809902597)) (lf 1153027620231151776) (lf 15906414757)) (node (node (lf 918828892453732493) (lf 3408231) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315267629) (lf 1794255) (lf 139104396091565)) (node (node (lf 12147990677) (lf 92369446043676) (lf 12147990677) (lf 12147990677)) (lf 3691405331) (lf 132506252353737) (lf 137454121795762)) (node (node (lf 6936696433977169445004) (lf 100066832859176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 16980386013) (lf 141304358969537))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 30239321546759) (lf 126458199326806) (lf 30239321546759) (lf 30239321546759)) (lf 112713432342661) (lf 1071984270166999238)) (node (node (lf 113811198828687) (lf 3375473) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 13758931085) (lf 140203907735783)) (node (node (lf 14429708439) (lf 10603487262) (lf 14429708439) (lf 14429708439)) (lf 103366241173652) (lf 14161584277) (lf 8389615675)) (node (node (lf 7010483411371519295630) (lf 12080144436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356244535) (lf 69825498701855) (lf 9482770506746634698944))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 131956831289446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 10738647188) (lf 139648580960286) (lf 10738647188) (lf 10738647188)) (lf 855784546461073558) (lf 118211594469526) (lf 14020088509751603462204)) (node (node (lf 10625612834976808796176) (lf 117659958689846) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691405471) (lf 140202699612375) (lf 3383707))) (node (node (node (lf 13490004101) (lf 3211609) (lf 13490004101) (lf 13490004101)) (node (lf 1044928033423917192) (lf 17047683198) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128106595147973) (lf 909419)) (node (node (lf 10182836931262867980292) (lf 100065222246416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 97318390276241) (lf 62128917192777) (lf 1007735)) (node (node (lf 981886983952629915) (lf 15033172003) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 9224371956933029675162) (lf 14093884494345342271550)) (node (node (lf 12953329809) (lf 131954281152576) (lf 12953329809) (lf 12953329809)) (lf 9371810785588751548574) (lf 141302345490641) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a0e0e683c50819 0xe043b685ab1271 0xc841ac4a8586e6 0x2a261148344950f) (w 0xf64545c73b0ef5 0xfac14d4a8d8e4e 0x1c1c3bd43e187c2 0x1e9430743eb8e02)) (q (w 0x27625f809c8e03 0x156a547c3a3067d 0x23a44394a918bca 0x2a4e474883e90e7) (w 0x236a54ac5bf1519 0x2a664488a9791ba 0xa241eb82390695 0x1f34406882b0442))) (q (q (w 0x143e287cb0f8e 0x1c6c3204a9b8e4e 0x2a7e3568778953b 0x1d9a550c7150f11) (w 0x2a963a38aa38d2e 0x64e0c980e902f5 0x6840d283690305 0x1dec384834c954f)) (q (w 0x1f6c47688471553 0x1f6643a88790fb2 0x1d448982eb1369 0x1c542a14aab80de) (w 0xd32557c767155b 0x1d9a558c12f062e 0x4fc2ae4ab38e8a 0x2ade47488e6956b)))) (q (q (q (w 0x17243ac877b11b2 0x6255cc73b0e4a 0x158255dc1350276 0x151255ec5d308b6) (w 0x2b060908abf8886 0x1d54561ca971181 0xc9c0c04ac58dba 0x1e4c5594ac78652)) (q (w 0x1eac3d489f69593 0x295c3db8a029597 0x7bc0b14acb9596 0xf7c1f4829a959b) (w 0xfa60f6816287bf 0x150a3ffc8dd0ffd 0x23744294acf8232 0x1e7c3c98a0295a3))) (q (q (w 0x2a043d58a0495a7 0x235c4334ad395a6 0x80c0f6895295ab 0x1daa56cc16315af) (w 0x23a44474adb8e8a 0x232c3884add91ce 0x1e9430548cb8fbe 0x2b860f7815c95bf)) (q (w 0x20da571c7930e5d 0x17a42ae483791a6 0x27144a289d50a62 0x2b6656c89f695cb) (w 0x2b6410181ef1291 0x1e645004ad982c6 0x2b4e5698a7d14fe 0xd72573ca931065))))) (q (q (q (q (w 0xfe41ac4ae987f2 0x26843368a0095d7 0x2bbe34b862095db 0x2252578c66f0c41) (w 0x2b4441a4895912e 0x2bd644a85fa95e7 0x22442fd4af791e2 0x2bee22f855e95f3)) (q (w 0x150257ec5d70ab9 0x1d143b44aff8876 0x2c0e23085609603 0xf1c3bd4b058bd2) (w 0x2c264748850960f 0x2142585c1f71231 0x19c439b4b0d9526 0x2c4608c8920961f))) (q (q (w 0x1522589c2fd0535 0x78c0e04b158876 0x2c663b08620962f 0xcc619d86fd0661) (w 0x22fa19dc1191339 0x2c7644e8b1b91d2 0x274258fc6770e69 0x1a5c3b74b218232)) (q (w 0x2c9658684109647 0x274a3edc7db1001 0x4644ea48018232 0x20bc446886a964f) (w 0xcfa594c289092a 0x2cb60868b2b864a 0x20c2597c4610031 0x150a418c2890faa)))) (q (q (q (w 0x9441ae4b318a62 0x2cd63928a7e9667 0x2a3255ac5e91569 0x57256ec5fb15ba) (w 0x44c5884b3783c6 0x2ce62d585429623 0x2cee24784b50921 0x20d259ec2a30535)) (q (w 0x288400c4b3f91ba 0x1a743b74a219326 0xfc414d4b418b5a 0x2c2658488e687e3) (w 0x10cc5974b438822 0x28f410189f4965f 0x2d1e38e855e968b 0x2d260fc81e312a5))) (q (q (w 0x2d2e109821504fd 0x15825a6c1f902b9 0x23a444e4b4f8bae 0x2d4e3a0877a96a3) (w 0x263a5aac71d06b5 0x181a5abcb4b0cea 0x20bc1444b598b46 0x7bc2ee860c905f)) (q (w 0x239e58d88e696b7 0x5e629d81790afd 0x14ee3918b09153d 0x25064a0894d0031) (w 0x253609f81430272 0x25f45068abb12a1 0xd6c4b54abb929a 0x6258dc215042e)))))) (q (q (q (q (q (w 0xa025aec141026e 0x27b25afc6750612 0x10325aeca2916ba 0x20dc46f4b61961a) (w 0xcc45b2c75916c7 0x2da62c6875896cf 0x151258ac5a91629 0x20c0ae4b6b8882)) (q (w 0x2dbe0ec85fa96db 0x2cc25b8c08302c5 0x11342a24b738b02 0x2a0c586834896eb) (w 0x2a4c46c4b77878a 0x2dee2fb875896f3 0x23a442888d9081a 0xf1c393834b107e))) (q (q (w 0x2de41a54b7d8e76 0x1cec1e387270eb2 0x2dfe223854096f3 0xd2a5c0c3c70695) (w 0x2e0e39383c716c2 0x1034568cad111b5 0x20d446e881c970b 0x2e260878164970f)) (q (w 0x2e2e40f88d310a9 0x2df61c1872116f9 0x18925c6c63b0e69 0x2d941994b8f8882) (w 0x2d96390838f0b1a 0x22d25bfc5a716fd 0x2b5635d849515aa 0x188a5c8c1830345)))) (q (q (q (w 0xe242094b938436 0x21d64698874972b 0x1e2242fc8d310bd 0x234c4214b978e8a) (w 0x1dec1a5884391da 0x20ac46887ca9733 0xabc3544b9b800a 0xa6a5cec6210c4a)) (q (w 0x234c40f43af875e 0x151a461c8c3103f 0xe741d74b9f8b02 0x1f5c46d8758873b) (w 0x1f7c41f834e875f 0x2e8618b83328fbf 0x2e025d1c3210681 0x1a8c3104b818e4e))) (q (q (w 0x2e9e18b834a974b 0xecc14d4ba98e4e 0xdac1fe439f873e 0x1f4a1d9c1c50382) (w 0xc9407b43fd8faa 0xfbc155829a8fa7 0xc845438341067e 0x21e644b88788fab)) (q (w 0xa6a084c1091655 0xf1c5d44b2b864e 0x2eae1e38b989753 0x2e625d6c73b0eb1) (w 0x1cec39385bf07b2 0x2ec61ee841e975f 0x10325d9cb850eb1 0x2ede19a8bb595e6))))) (q (q (q (q (w 0x2ee637982a90dd5 0xa6a558c72d1561 0x2b443ab4bbb8e9a 0x2ef61c187210826) (w 0x218a5dfc6910ead 0x1b643ab4863912e 0x2f0e18b8b829783 0x1f2e3e687cb0009)) (q (w 0x1a4a3e6c1730385 0x125443287c7115a 0x9545958358978b 0xc8419e4255842a) (w 0x2f1e19089cc9657 0x2122412c7dd1049 0x2f2e1a58bc98fba 0x20f25e6c3bd0ef1))) (q (q (w 0x2e6c144483d8fba 0x2f3e1178b2a9737 0xd2a415c82b0511 0x21a424a4bd18e1a) (w 0x2f4e1ca829a90d3 0xe6e1d6839b0535 0x23125eacad10ebd 0x2f5e44988c5918e)) (q (w 0x2f663c9879b14f1 0x2f6454087a714f5 0x1b8c3ee88c897b3 0xaac19f47dd90b6) (w 0x2186463886097b7 0x241a5eec0f30659 0x6925efc4ff0a0a 0x1a943114be1811e)))) (q (q (q (w 0x2f96384877a97c7 0x1f163e387c50009 0x2eea3e3c8c71041 0xf141a848218d16) (w 0x1d143c54bbb8e5a 0xd44381834897cf 0xd4618b834e8693 0x2fa607c85810a85)) (q (w 0x129a5f5c4ff1385 0x15142a184bb0b2e 0x2fb6219846d0a62 0x2ae25f7c44d0c49) (w 0x1bf45d94bf187b2 0x2fce39d8b83078e 0x2e9a5fac3f90f21 0x1c243ac4bf796c2))) (q (q (w 0x236c5fdc33517f3 0x1fea3ebc7d7106a 0xc1c06b47fb91aa 0x20d62268548860f) (w 0x151a46dc4410a81 0x1c7a5fec33501f2 0x3da5ffc5350652 0x1e42600c10b02e2)) (q (w 0x20ec5fd4c0387e6 0x149a471c72111c6 0x7d406880d9012a 0x301603c80d297f7) (w 0x206a5d5c7271755 0x20fe41f8c0791d2 0x2e9a604c1c902bd 0x2ed41994c0b878a))))))) (q (q (q (q (q (q (w 0x303e298855c981b 0xdbe1b7836d0e3d 0x1d5a608c317175d 0x3012609c691071a) (w 0xda41db4c15811e 0x300e3a68c02876f 0x104a60bc2f1081d 0xe3c4924c1985d6)) (q (w 0x2f4e1d08bd29837 0xd0260ec2ab0771 0x239c36f4c1f8466 0x2b9c19a4c218eee) (w 0x1044586834895cf 0x230e461826e9847 0x1dea612c5310a89 0xd62613c5c9079a))) (q (q (w 0x12e43764c29827a 0x19ac39b4c2b8de6 0x30be3358734985b 0x108c20f82f717a5) (w 0x30ce35687769863 0x30d60b5816d1651 0x1ddc61bc8e70dc1 0x30ee46988ec9873)) (q (w 0x1cc261ec7b70e65 0x100261fc65d0f66 0x190a620c28b051e 0x311632b8c438c2a) (w 0x311e29b85cd0ab5 0x312621282a30689 0xa6a625c6570e61 0x1e321cbc397074e)))) (q (q (q (w 0x1741ad4c4d8bba 0x137c3684c4f80b6 0x314615681a48da3 0x314e35b86b91651) (w 0x97262ac6610e69 0x2d541ac8c578596 0x17045944c598e3a 0x12b434883d107ae)) (q (w 0x1b7c3bc87770996 0x234c45f88ed0dc2 0x18dc44e88a111d2 0x1ab4391873b0482) (w 0x3176028816298b7 0xd6c1ac8c4f18ad 0xd0262bc1450abe 0x317e08a81650052))) (q (q (w 0xd4a630c5c91519 0x23b442287810e12 0x228445188d3118e 0x10941f1839698c7) (w 0xe5c5d84c658846 0x319418282f90536 0x2ec63828630872f 0x2174386884906a5)) (q (w 0x318463188f30c66 0x21261ec812f0b92 0x318e2d185130c1d 0x28ea632c61d0681) (w 0x30ec4504c678cd6 0x31a62d8860c9877 0xf7a61cc73b1871 0x31ae20f8425060a))))) (q (q (q (q (w 0x2c6a451c8c71145 0x315e62b8c6d828a 0x31be28685d30c19 0x2e2244ecc071139) (w 0x29461a4b8980fe 0x28c0528b9a980f 0x6bc0d9816b02d2 0x18742a24c718396)) (q (w 0x58c013815e98e7 0x31de32b873498eb 0xd0419f83671839 0xf8c182829a983b) (w 0x31e620f842507ba 0xdc263dc3dd0535 0xa41a24c7d82e6 0x1a343134c7f804e))) (q (q (w 0x320e34b87689903 0xc8c59ec2c71679 0x3216212833f068a 0x1b8a643c1190a89) (w 0xd02644c7551586 0x14c46434c8b8e36 0xb26164878a991b 0x282647c4b90c1d)) (q (w 0xff40024c91898a 0x6440448c3487fb 0x3222044c1cb031a 0xaa43134c898e76) (w 0x325617c8bd29927 0x109421183e317a5 0x21263568848992f 0x18da64cc6650e6d)))) (q (q (q (w 0x2d40e24c9b88a2 0x327e3928c26993b 0x2ae2650c3670801 0xfdc1f84ca3879a) (w 0x329614983b887e3 0xfdc3c582cf06ad 0xb2c1ad4ca78e8a 0x1dfa654c321150e)) (q (w 0x32ae356840f1612 0x32865438ca91941 0x15725edcbdb0681 0x1c0aa4cad8baa) (w 0xbb46554caf8012 0x17241e68caa9963 0x8dc1de835c9967 0x32de35686de996b))) (q (q (w 0x244265cc60102c5 0x307a65dc2ed05d6 0x18140b24cbd822a 0x216e42e885a997f) (w 0x2a1a660c8f3081e 0x1f546504cc387e2 0x1f56190833f1952 0x32861908ca70739)) (q (w 0x329e51a82ef120d 0x33160f983df0845 0xd5a424c72d1091 0x30ec3bf4cc780b2) (w 0x1c9422886ad0c6e 0x228646988a09993 0x150a469c34718d9 0xe6414d4ccb8b3e)))))) (q (q (q (q (q (w 0xa4c1dd4ccd8752 0x185431f4ccf8516 0x334e015854499a3 0x335648082ef13fd) (w 0xf3439d8cc1184d 0x21744044cd78e4a 0x336609e815e9013 0x1de266dc6190ecd)) (q (w 0x1cec6134cdd8e76 0x27ac1c48922984f 0x1e34362882099bf 0xe244984ce18f1e) (w 0xe244954ce394c6 0x1a5c5574ce59472 0x309c1e68b4299cf 0x33a609e8aea9687))) (q (q (w 0x325463c4ceb8642 0xc142124c95992e 0x1a143b44c978742 0x107c19f8c850e2e) (w 0xc940aa4c85874a 0x17245454ced8642 0x276018809c99df 0x96a12fc21504bd)) (q (w 0x85c196425b842a 0x1d3e345874e865b 0x11ca369c6870da5 0x1a1c36744738866) (w 0x11be219846e8d9f 0x962236c43308d9 0x8541304259842a 0x97610a825c84c3)))) (q (q (q (w 0x1aa2238c43308e1 0x84c11a46a98d0a 0xdb61b68bdc846b 0x1b4259ec2131679) (w 0x1ecc58746d18d0e 0x2a3e0888a8e97bb 0x1a4a34ac67d0d29 0x83412446938cfa)) (q (w 0x92e106824a8493 0x1aea35ec67f0d79 0x1a0430946bb8cfe 0x88610582208c27) (w 0x2c12111c20b0445 0x266c5ae4b05829e 0x30560fa8c1496bb 0x2c1a678c723153d))) (q (q (w 0x4bc5dd4b078e4e 0x309e3928c269777 0x1f62677c72519dd 0x1c9c5cc47d98e4e) (w 0x32ce3948cb29733 0x32aa658c7231961 0x1c945a14cab8e46 0x33263248cc89687)) (q (w 0x315a629c67f18a5 0x192c62d4c57868e 0x2a6e1058a9a98b7 0x123e8c7d10009) (w 0x1f3c00247c98f92 0x12e3f0804a800b 0xa22072c7f101c9 0x20a414447cf904e))))) (q (q (q (q (w 0xa2641682888fc3 0xd923f8c84b06c9 0x219424a4365909a 0x20a64338494904f) (w 0x1252416c86b0929 0x21bc259449590da 0x134e43884d28967 0x15b2425c8890ad9)) (q (w 0x226c309456d9116 0x213646687108c27 0x2012388c8cf0e21 0x23743f8480591d2) (w 0x212e46e884a8fe3 0x1fb2426c8dd1099 0x231c25947ed918e 0x134e46384d28967))) (q (q (w 0x201a3f7c8970fdd 0x225c0254807912e 0x39644b80e48097 0xd92401c85d1005) (w 0x235440a436590ba 0x217646a88b2902b 0x209a3e7c8d50f9d 0x235c407482791aa)) (q (w 0x1f2646b87c8901f 0x20a23f0c8d70fc1 0x23443fa482991ae 0x204646888108feb) (w 0x220240bc8d1102d 0x22e4455486591a2 0x1f9e45c87e690cf 0xa22002c8b90009)))) (q (q (q (w 0x22343f542899172 0x21ae44688848fd7 0x20b23e8c88d0fa1 0x286400c482d911a) (w 0x127624e801890db 0x6221ac4350031 0x25c400c44318862 0x109e213801890df)) (q (w 0x62219c4330031 0x126400c4437886e 0x128e25180188933 0x62438c9a50031) (w 0x27c400c48819412 0x22265128018910b 0x62445ca290031 0x283400c488d943a))) (q (q (w 0x226e4ed8018912f 0x62455ca150031 0x270400c48b39422 0x231e48280189173) (w 0x129a00cc9290031 0x25d42534017802e 0x3600684a6919b 0x2332009c013094d)) (q (w 0x262c43644a79316 0xdb610b836c90db 0x109a437c20910dd 0x86421b442792e6) (w 0x184e1088612886f 0x2202438c96310e1 0x25bc442488192f2 0x22264cb8888910b)))))))) (q (q (q (q (q (q (q (w 0x2232445c99b1115 0x25f444b488d931e 0x226e4b5889a912f 0x22ca455c9851155) (w 0x259c45c48b39302 0x231e47d88c69173 0xd7200cc91d0031 0x32043af425584aa)) (q (w 0x15242a285810e32 0x2ac45868408919b 0x110c21a48cf878a 0x167c2a185490a6a) (w 0xe041c1893a91a3 0xc6c18c8b9a91ab 0xcc419a821f11af 0x4c00b8a2091bb))) (q (q (w 0x10c2474ca6d001a 0x288247dc141026e 0xd32482c141026e 0x190a48ec3c5025e) (w 0x2f241a6492984a6 0xf64630896b91e6 0x1baa4b7c12f062e 0xd62375c6990a32)) (q (w 0x45c438497187e2 0x11444e44975820e 0x170c41649a59386 0x1ab44e445c38b8e) (w 0xf144f645c7939e 0x10cc24749c1879a 0x276e09b814111f6 0x27c61c183891241)))) (q (q (q (w 0x28265aa82510869 0x1764506c50d0c0d 0x285629a84309423 0x6ca50cc549159e) (w 0x6cc05381af180e 0x233e1c088ce943b 0x289618b8ae71561 0x31ea514c5ab0edd)) (q (w 0x109420f82f70606 0x301e2c085fa95cf 0x34263dc1230abd 0xcf2679c2c705a2) (w 0x90c5cd4cf58066 0x1d143c64cf7847a 0xc0c17b829a99f3 0x2d4e2d98b5299f7))) (q (q (w 0x33f627884fb0929 0x104a63ec32318f9 0x19fc36f4cff85da 0x82c1354d018cfa) (w 0x52407b4d03841a 0x22bc34a4d058a72 0xc7c1a648af905a 0x34261f283589a0f)) (q (w 0x213a685c5df11d1 0x33e2144c3930512 0xe4e3cc85e907da 0x18d2427c4bf0141) (w 0x16fc3bf4d0d8482 0x11742454d0f87b2 0x16c40918aa89a23 0x344e393855b0abe))))) (q (q (q (q (w 0x2a4268ac4c10ed5 0x169c57f4d1788b6 0x179c2f088e895ff 0x4c00b88849a33) (w 0x8fc1a74d1b801a 0x34009888a9a3b 0x1ab43184d1f94ea 0x348e1e9877a9a43)) (q (w 0x2c0a5cfc0f9173d 0x20240d74d25829e 0x2f2455b8aa89a4f 0x29ba554c899111e) (w 0x29be33e86830eae 0x1582694c0f90a85 0x1cfc3ac4d2b8bce 0x28821bec37d1a5b))) (q (q (w 0x1de2697c149029e 0x2c0215cc2b90576 0x117c2ad4d318f32 0x34d6190833e9a67) (w 0x18d269bc795172d 0xde46964d398e1a 0x11c02486349a5b 0x2a042f4895c8093)) (q (w 0x34f61de834a9a77 0x1032379c6bf0de5 0x20541254d3f86e6 0xdc2184815915a) (w 0x350e011826c9a83 0x1dea6a2c53115f5 0x84c6a04d47877a 0x35260a8835e9a83)))) (q (q (q (w 0x346a6a5c5b10ac1 0x113c6a54d1b93fa 0x35361e484109a97 0x16ba6a7c7430ef1) (w 0x2c026a8c5450976 0x2cc06c4d538d3e 0x355e00b84329aab 0x79c67083050841)) (q (w 0x1aea210c7a307da 0x4c44b4d59917a 0x356e5218017001a 0x10446aecb8b04dd) (w 0x11840a9855e9abf 0x145421d848a9ac3 0x157c2ef804f11d2 0x11842988d170ab6))) (q (q (w 0x359642d840c9ac7 0x1df26b3c8550819 0x2c243bec77f0dfe 0x166c474477f8822) (w 0x30ec3be4d698b5a 0x34bc68c85609ad7 0xd343848b069adb 0x33826b7ca93156e)) (q (w 0x1dea6b8c7a307c2 0x14c46994d73956e 0x35d622785609a67 0x35de284851511d1) (w 0xf1c5c2cb851759 0x35ee3a487689af3 0x35f64ae85bf1501 0x2ece2c683891765)))))) (q (q (q (q (q (w 0x35fe2dd85b31059 0x347a6c0cb8b0811 0x1de268fca75002e 0x113c63d4d838e4e) (w 0x28ec2f4894e98f7 0x361e479877c9b0b 0x362651385e91295 0x149a580c7931601)) (q (w 0xbe414d452789aa 0x84c19e4d8b860a 0x11846ab4d8d842e 0x1cac6864d5788b6) (w 0x2144549834c9b1f 0x35be3938d6e9b23 0x1b8c5ebcbd70bf5 0xf142df8d6e9b27))) (q (q (w 0x2aa63938aa89b2b 0x104a560c5311581 0x2f561c3869117aa 0x9626b7c3c71add) (w 0x365e321863f059e 0xf1c6b788510821 0x366e1208c229b33 0x31626cec10d0a89)) (q (w 0x15661a385591636 0x10ca58dccf5067d 0x14c4230847f1b3a 0xb4c3674ac19582) (w 0x345668a8b0099eb 0x104228bc5170915 0x10d229dc73b0a76 0x1cec3bb4d9f8a72)))) (q (q (q (w 0x1a742d38ab29b43 0x16fc1e6877e9b47 0x353616f8d4c9b4b 0x1cac1e182450695) (w 0x36a6123834e9b4f 0x36ae06c802501ad 0x156a6d6c4b511d1 0x2e343204daf8bbe)) (q (w 0xe0c3ab4b8d8c7e 0x36ce3da87369b63 0x35c06c80250141 0x36d627e85fa804b) (w 0x18326dbc111067d 0x36ee2ed8db98a0e 0x36f6356873b1589 0x70c0e082d10185))) (q (q (w 0x1ab439d8c209b7f 0x1ea43994c218e46 0xffc14984029b83 0x100e3ce873287ff) (w 0xb4261819d0141 0xb606980d9054e 0x67603f811502c9 0x1e941f083a11891)) (q (w 0x130e3d88c84854f 0x312634b87ad0ecd 0x1522642c05110e1 0x5140af4dc38b3e) (w 0x371e029846e9b8b 0x37262ae855f0ba6 0x321a57ec13f15f9 0x1e7c3994c6598ca))))) (q (q (q (q (w 0x373628088fc9b97 0x58254cca990bf5 0x149a6e7c35b00a2 0x28416380d50dce) (w 0x310410384010936 0xd743c381b90bda 0x119c02e8057064e 0x157c2ae8d61189e)) (q (w 0x5142ae41b98a62 0x1cec1d788ea8dcf 0x16341c78a8b075f 0x374e03c81649ba3) (w 0x1eac3994dd5821e 0x376633287349baf 0x376e0a28b550abd 0x321663a8c8502c5))) (q (q (w 0x10d26eec05310e1 0x13742374ddf80ee 0x378e2af855d1bc3 0x4ec0b14de58a72) (w 0x37a603781eb1bcf 0x16fc6f5c6ad0ef9 0x14c0b04ded879a 0x5926f7c1430abe)) (q (w 0x10646f8c15f009e 0x59420c83449be7 0x18da6fac02b006e 0x8bc3114df7963a) (w 0x18543114df98d36 0x37f63cd8c989bf7 0x21c26ffc7251515 0x157a700c147029a)))) (q (q (q (w 0x11042a44e038a62 0x48408688709c0b 0xc846638a868243 0x381e3d38c98998f) (w 0x2e32704c05904b9 0x26b45c6c6570c2a 0x30ca706c6ad1c17 0x1aac7064c338e46)) (q (w 0x383e29885409c1b 0x2f3a08dc11b183d 0x17246644e11875a 0x54c7014e13879a) (w 0x385e28f860c9c2b 0x3866106820f0695 0x150a70dc6150e3d 0x182a70ec541006a))) (q (q (w 0x198c2374e1f8f52 0xc946a04e218cee 0x109a6a0c345067e 0x1f642ab4e23889a) (w 0x3a421347d98b92 0x15f470e85431c4b 0x15945034e278aea 0x102c5e087789c53)) (q (w 0x232c42988eb11b2 0x10b418b8383109a 0x2f061e3873b085e 0x1df4715c6ab1719) (w 0x38be0f7860a9c5b 0x389270fce1f141d 0x110c2a44e25822e 0x8ac1a24e31823a))))))) (q (q (q (q (q (q (w 0x38d635f87889c67 0x2ad2693cd2710f5 0x14c45b54e378a62 0x10b421587d89c73) (w 0x349c2ab47d9825e 0x57a693c42d0856 0x17643c74e3b81da 0x109a71fc6c31c7b)) (q (w 0x592720c017001a 0x136c0e24e438052 0x57a723c60d1c8b 0x392e0bf8e4983da) (w 0x5f2726cb6b140d 0x8d2727c1f703da 0x1fc0b24e51855e 0x1912727c4271c9e))) (q (q (w 0x5c44934e538d92 0x10bc2158d0c9cab 0x395e1d5876a9a1b 0x1da272cc5dd0f1d) (w 0x396e35287450752 0x3976074811d084d 0x370a72ace551295 0xda40c08e5d089a)) (q (w 0x167c70e87150ed6 0x349a72fc4270f52 0x1cba693c12f0b72 0x1594503866b1632) (w 0x152438c85311416 0x283c08b8e230a8a 0x1db258cc4271cbe 0x201c0d74e238d46)))) (q (q (q (w 0x39863328a1a9cbf 0x2c6650f8e271631 0x157a731c66d0e6d 0x283a732c55d09ba) (w 0x399400b4e678b3e 0x39a607680f5142e 0x388e73485a71c45 0x39325b6c1eb16d9)) (q (w 0x76c72a4e4d8aca 0x3a47264e5583aa 0x3d42a18e6701ea 0x1cb46934e6781d2) (w 0x388c7338a0a9a4f 0x3a407a8cca9c47 0x157c26e85ec9ccf 0x282c735c55d1cd3))) (q (q (w 0x289c393894b0fb2 0xe0419f89be8fb3 0x1dec479885b081a 0x1c9c505855d0b62) (w 0x5c44938e4d078e 0x399c5078e550fb2 0x3b407a80e9078e 0x2cc2079ca2701e6)) (q (w 0x27ba3ecc0170b4e 0x1ce43a280f31bae 0xeac72540f39c46 0x1e4c67c4e2386d2) (w 0x281c24387369c97 0x150c2a285650ec6 0x57c0b081ef141e 0x121e07680f501d2))))) (q (q (q (q (w 0x155c2d885b91c3d 0xc5c48e884710f2 0xec40ca8199137e 0x121c4a5817f025e) (w 0xda4216842b0e5a 0x13743ec419593de 0x654505855d0abe 0x3d40748a171c46)) (q (w 0x276458c80f301da 0x1512074ca1f1c4e 0x354459840ed8976 0x3b42a140f38a62) (w 0x6566a8854281db 0x6660b081b502c9 0x6641d8c07f1c51 0x282c07a843502fa))) (q (q (w 0x25cc71280f3032a 0xf1469340f3941e 0x5940e481e31296 0x109c72e81670762) (w 0x6664ec85311416 0x282c72e8e4f1c51 0x6644f743b18a62 0x39745ba8e270762)) (q (w 0x389c07480f3084e 0x11945484199941e 0x121e2f2855c8763 0x3d42a181971c75) (w 0x389c0798e5d0332 0x193468640f381d2 0x364420641978e56 0x1f6617584108333)))) (q (q (q (w 0xf141c18b611815 0x2d8635586309633 0x1cd2686c73b160d 0x1edc39b4d278c8e) (w 0x387e3ce872e9aa3 0x388e50f840301e5 0x33c4713cc3b0c61 0x38ee217842b0d5a)) (q (w 0x38ec726cc771425 0xf1c39987b31436 0x388c51387270e76 0x3a451180f31a4e) (w 0x281a074c9d9143e 0x389c6194e23985e 0x1cec217842b0d5a 0x27ba727ce611c4f))) (q (q (w 0x3cc50f80e9187a 0x3ce2ce854881d3 0x39562ad805b0ab9 0x5f40d38e4f1b11) (w 0x284c00980ed0226 0x16c42bd846b08ce 0x50c2988e550abe 0x3a40078a171446)) (q (w 0x2dfc009417d8c8e 0x15ec0a1855f08ce 0x3a40be85311caa 0x119c2b0417d942e) (w 0x10426c4c14f08cf 0x3952727c3c503aa 0x192c71d4e5d8a62 0x39b61e38e3a9ccf)))))) (q (q (q (q (q (w 0x4a0bec17d0e69 0x157c2b084d70a6e 0x14402c84911676 0x39c634b86229cdf) (w 0x18fc02c87850ac1 0x11ac39786150c86 0x39ce02c855e8f0b 0x284c51386570f09)) (q (w 0x27640be872b0e4e 0x1c845e040e981d2 0x7a60f4860a82fb 0x27bc39d86491cd9) (w 0x1edc5138a231436 0x1ccc3ce87a90f66 0x1e165098a0f0e5a 0x370c5e0c6190e5d))) (q (q (w 0x1e145054e6d955e 0x39d62e48e268f0b 0x33d63c48cf50f19 0x1cec1e38d271c75) (w 0x289c5118a1b13de 0x1e743d487b30f6e 0x229c5e48b809cef 0x1ab473386390e12)) (q (w 0xf1c120842f0856 0x281c73b8c2c8c73 0x31dc5098a0f0f0a 0x27640748a0b0e5a) (w 0x39e622086208f0b 0xcd273dc5b71a19 0x388a73ec3170e42 0x282c3c28e238aca)))) (q (q (q (w 0x1d414040e981d2 0x1c743b1833e8f0b 0x2ce273fcc870a92 0x3a0e2988e818226) (w 0x3a162be85750a85 0x1dba743c463091d 0x16842a1476f991e 0x3a450f4c8f8226)) (q (w 0x3a2629888da81d3 0x3812745c531159d 0x14e407b4e8d8232 0x3a3e09c8105064a) (w 0x3902748c5350a85 0xb2c2114e418026 0x1a5c6bd4e9384f6 0x390650b8e409af7))) (q (q (w 0x119a74ac2c70de1 0xad435444678286 0x3a6629a8b6a9d2f 0x1d2c2bf4e9b820a) (w 0x2cfc19a4e9d8b9e 0x135c26c878e9d3f 0x3a8e22084889d43 0x12e42a087150ecd)) (q (w 0x80c3064ea5896a 0x31dc73b8a129d4f 0x100c51387330e4e 0x5f6393817c9cef) (w 0x39de4ec8e77143d 0x2dca5dfc387177d 0xf1c1a64b7381f2 0x140c3704ea9862e))))) (q (q (q (q (w 0x14dc72a4eab85e2 0x3abe08384269d5b 0x1ecc758c6730e5d 0x3ad633187349d67) (w 0x1b82714ce29141d 0xe0c1994eb785da 0x39dc7118a0e9d73 0x31147378d969c47)) (q (w 0x361e5e48d869b2f 0x365a737c53915f5 0x365e30a866108be 0x3aba31cc7270c71) (w 0x11ac5f68eaf822e 0x2a4c55b8d1308ca 0xe040ed840d10a2 0x283c50b8e83124e))) (q (q (w 0x388c50585311cee 0x27bc3c98a27078e 0x2fb64ec87330f56 0xd345e488f31c59) (w 0x2bec69981230b62 0x282c298831717da 0x289c1e387271c46 0x1ccc3d589ef0f26)) (q (w 0x19b439a4afb93b2 0x18e4689c9a317db 0x27bc5138afb1426 0x276439987ab0f26) (w 0x2d440cb8d128c73 0x7541e2840d10a2 0x30bc5038e371296 0x27647118a0b141e)))) (q (q (q (w 0x101c3df8a230706 0x1ccc36a8e770c72 0x228c6938630832f 0x289c39d86ad0e22) (w 0x1cac0cb89ef0f3e 0x1ccc217842d0856 0x288c39089d9062e 0x109a0cbce4d0c72)) (q (w 0x464747844d1bde 0x282c0748531190e 0x3a60cb89bf1c46 0x32620cbc7a7161d) (w 0x3a4730442d8f6a 0x18e60898b3081d3 0x283a074c0e90e69 0x199c75147118aca))) (q (q (w 0x1bb24ecc45b0a12 0x76c20646c78d8e 0x1dc26b848a95f7 0x2dd2587c1430ac2) (w 0x11bc2ad4d13822e 0x3a60748a1e9a67 0x9ba6f7c123069d 0x14dc2ae4e23846e)) (q (w 0x393608b81609c5b 0x5146074e6180fe 0x3aee194835a9cef 0x39463128e510c41) (w 0x94c13f4ebd8e32 0x3a660838e989d7f 0x504760c07702c5 0x3b1639a8a1e9d87))))))))) (q (q (q (q (q (q (q (q (w 0x373a763cdc11c51 0x100c7144dcf8282 0x4f44a58e75144e 0x3b1c5118dcf18b2) (w 0x1c742988a0b0e52 0x284c07489730a8a 0x27bc176840e9c53 0x72420a838f10b6)) (q (w 0x18d40b18a23114e 0x1441de87291d8e 0x2d541ac8a0b046e 0x10bc215871d0a62) (w 0x1c424f7c0e90282 0x238a388ca070c0a 0x240c281847d10c6 0x1c440b1806100de))) (q (q (w 0x50450384290856 0x6e2214c58101d2 0x1c460b1835d082a 0x3974029805d0bfa) (w 0x10a2431c1411c2a 0x282c7638a23071e 0x249c4f7854110c6 0x4640898427137e)) (q (w 0x38a407c8107022e 0x268c07487330c8e 0x31dc3358a1b1426 0x287c76286650cda) (w 0x218e3d68b228853 0x1d1434b87950ecd 0x27be3c987329207 0xd62714c3e706b9)))) (q (q (q (w 0x167c2a04ec58e3a 0x167c3cb8ab29d8f 0x3b2e08c83409d93 0x3b36015803502c1) (w 0x3b3e02880531bb5 0x1c42768c4410851 0x3abc0898ecf00ba 0x10a476687350e66)) (q (w 0x287c0a285310abe 0x281c2b28a0b01d2 0x3902388ca0f1da2 0x1c4459880ed0ade) (w 0x14c42ae855f09ba 0x281c2b28a0b028a 0x1c460748a0f1da2 0x11fc0b18c771b91))) (q (q (w 0x1ccc2ae855f0c02 0x1c8c733447f8e6a 0x95c4d183bd1426 0x2d545048359084e) (w 0x1cec23f871d0a72 0x100c3d98a271436 0x370451189730e66 0x287c0a28ecd0e22)) (q (w 0x23ea213c42901d2 0x10a44b9847f889a 0x144712442981d2 0x2b340e1835d02be) (w 0x16c44a583bd03de 0x284c7138e751c76 0x1c9439d842918ee 0x1ecc3238a271436))))) (q (q (q (q (w 0x282c39987350806 0x1c446e08a23084e 0x1cd2213c0e9143e 0x6e40b144298ce6) (w 0x4141a041b99d9e 0x2140b146018456 0x252e0e481628e23 0x284e217842b1a41)) (q (w 0x8d2125c8170495 0xe0c2064817855a 0x31f61f98c7c9437 0x15842ae846b1b3d) (w 0xefc06e8b9a9a43 0x2e6e1a58da7069e 0x2ca2589c2f31625 0x9226e4c3d107ae))) (q (q (w 0x38963188635057e 0xd02713c6151251 0x23da71dc321023e 0xd32720c1dd03aa) (w 0x602733c6fd0dee 0x144c009436b86d6 0xfc45f34e758a0e 0x3b461b3829a9d5f)) (q (w 0x3b4e3b587670566 0x36ba46bc8d70669 0x4ec59b4daf8a6e 0xdae1b581c0966f) (w 0x2da639d838f16d1 0x2f6a76ac38d0eb1 0x5142b04ed7822a 0x389e32d8e269db3)))) (q (q (q (w 0x20440988d1d0441 0x2046417882b0fa2 0x1b3a76dc2a10ebd 0xcca76ec2d509ce) (w 0x2a5c59f838d1db6 0x2e0441f8d029db7 0x18d444e8d029dbf 0x260c4c6845105da)) (q (w 0x83432386570cca 0x83c75c489d8422 0x31d46cf4eb98416 0x367e09f8ab51bd2) (w 0x57c63a810310dd 0x4d46ea886e9dc3 0x25826eacde91dc2 0x2ebc4b44ee184d2))) (q (q (w 0x4fc0a2893f1dc7 0x25da772c20f041a 0x21bc5c48ee78aca 0x8345d78969026e) (w 0x3b944bd804f041e 0x1f1c17782689dd3 0x1f44228eeb92c2 0x23e44b4886f069e)) (q (w 0x24fc6ea813d026a 0x3b944bd87251dd2 0x5940918061009e 0x83c10681f702be) (w 0x3bac47c4dd58416 0xd3c03c807d108a 0x5944b4886f00c2 0x7b409e81350276)))))) (q (q (q (q (q (w 0x48c105820f041a 0x21bc20c8c5e9dd3 0x50409b8d350642 0x3ba449f8baf12d2) (w 0x834772897b0e4a 0x375448d8b6512ca 0x3ba6105820f0e76 0x105449f8a871dc5)) (q (w 0x2594774815f03da 0x1cec6ea891b16ca 0x26644bf8995131a 0x1e7c3db87ab0f6a) (w 0x3756105820f041a 0x3b8e4c382090fa9 0x1c841c18bb51d71 0x2ebc4b48ee312ca))) (q (q (w 0x83c10681d5079a 0x246a5dac77112da 0x3b8c0f1896516ca 0x3b8e105820f02be) (w 0x16c42db8c0f12f5 0x3b8c4b483c71732 0x1dc44b6820f041a 0x2e665da893f0e76)) (q (w 0x25925dac2ed1dbd 0xe041de8969150e 0x2f2420984111702 0x3b7e107820d10b6) (w 0x208c2a18895180d 0x21bc13485050a6a 0x1fc03b896111f2 0x15944bb80850106)))) (q (q (q (w 0x57c0e4820b041a 0x301e2db816100c2 0xbb447c808112c1 0x5846038ee385e2) (w 0x357a603c96d01f2 0x20449f8961079a 0x1840e4820d03d6 0x1f46f2886e9dd3)) (q (w 0x3bae042866300ea 0x334209818b1235 0x1f1c3f788571d06 0x3bac4b082691046) (w 0x191c77488f90a0a 0x724105820d0e6a 0x584771806102be 0x301c4bd418b81f2))) (q (q (w 0x26543d3898d0316 0x3e46ea896d1732 0x2e6633689608317 0x2154336881f1dc1) (w 0x82c10683890826 0x1b8c258808c980f 0x20943f788c9019a 0x23614380011046)) (q (w 0x9a44b080851dcd 0x23e43f38505011a 0x246c08081f50fee 0x41068647180e) (w 0x1844ca820b0006 0x3fa143c1c91dc6 0x1f9420987f50706 0x9a43e3808d10ae))))) (q (q (q (q (w 0x3bac47c89610a0a 0xa1c48d897b03ea 0x72439a8647180e 0xc000820d02be) (w 0x1844ca80f90416 0x3e46ea896d1dc6 0x26643c9879b131a 0x607c81610316)) (q (w 0x33c4001cc771305 0x24fc76f83cd11e6 0x7240fc81ef1236 0x1cec0b0815f1dc6) (w 0x1e744c689951332 0x44bf87b30f52 0x607c8dd512da 0x2a4c046c8510815))) (q (q (w 0x24fc709897681ff 0x51409e8c2f12f6 0x23cc678418b841a 0x25a45c083c71792) (w 0x83463b89830316 0x26344cc873b041e 0x25a20c5c7b30f3a 0xa1e49f813d1756)) (q (w 0x21144b087c704d1 0x21bc396834f00fa 0x4fc09a896912f6 0x82c107820d027a) (w 0x9a602780610246 0x1f965dd83c51649 0x4dc437807f1dcd 0x13c10687e512d2)))) (q (q (q (w 0x1f9e134893f03aa 0xf1403e8d5f12c1 0x51409c896910de 0x1cd432387e712f6) (w 0x8340c5897f03aa 0x9a449f804f00c2 0x25ec0a289688317 0x7543f38d990feb)) (q (w 0x1ea44cc897f0b7e 0x24fc0c589950f26 0x25920c5c12304d2 0x103401483831746) (w 0x23cc09b885b10de 0xf345d78c9f12d2 0x13c107820d03aa 0xa1c772897b0e76))) (q (q (w 0x1cec772897b0b6e 0x1e6c4ca897f1332 0x3b8c4c687a70f66 0x25b4107820d0316) (w 0x19844c1418b9baa 0x110c4c6848f0d5a 0x155c4bb87a7089e 0xfac3be8565132a)) (q (w 0x1cb41e385b71516 0xa1e3908eb884d3 0x23e448d82f11729 0x5940e481eb03c6) (w 0x1e6c3c9898d132a 0x37544b682691332 0x2a4c428884710f2 0x1cb41a78bc911e6))))))) (q (q (q (q (q (q (w 0x592134c20f041a 0x21bc134897f03de 0x4d409d896912f6 0x62c091813d027e) (w 0x7d417888f884d3 0xe043d3891b131a 0xa1c208840d132a 0x21045498b3f10a2)) (q (w 0x72410683c50692 0x25dc66489828cc3 0x1f9e1068b1f0cc6 0xbb42088b8b1a05) (w 0x16fc1e687e712c2 0x26644bf898d0c8e 0x1e4c3d487a70e6a 0x1d7c36d85fa8fcf))) (q (q (w 0x23e40fa891b0b1a 0x25fc4c685b905e2 0x104c4cc879d0f36 0x225442988e5184e) (w 0x20ec59f883d156e 0xa1c39083831066 0x5144bd87e7132a 0x5940e4866112d2)) (q (w 0x48c134893f0316 0x2582330cdd512da 0x1b6e17683731512 0x25a44378d991706) (w 0x25ec0a281430272 0x26342df81d50fce 0x1ea43d3899912fe 0x25b4107820d0f26)))) (q (q (q (w 0x9a449f81231baa 0x10423f3c66112ca 0x2634428840d0db6 0xf141a4879b1526) (w 0x3b944b4886f1332 0x8340a281430272 0x24fc0918dd512da 0x2654330896504d2)) (q (w 0xe2448d46db8fce 0x214447c840d03ea 0x2eec3f28a9305e2 0x1f960e4820d078a) (w 0x4dc5d1823310dd 0x1f963f289690282 0xc8442d8d3f067d 0x2ebc613896911e6))) (q (q (w 0x26343cd8999079a 0x83436d897b0fca 0x24fc6ea896d041e 0x2654330896504d2) (w 0x1fd2330c1c90fce 0xe241788b771686 0x26344cc891b11f2 0x1ecc3ce81f90402)) (q (w 0x8340e4866112fe 0x48c6ea896d041e 0x1f9c4ca8269127e 0x3e4000818b02ca) (w 0x9a645a86ba8317 0x50409b8cbd10dd 0x1b6e65486618642 0x36da3f2c6ad1305))))) (q (q (q (q (w 0x8244c386db073a 0x349c68147e78642 0xbb42088855103e 0x25b43f3891b039a) (w 0x25841f783dd127e 0x8bc115898d0536 0x1b6c1ce833d1c0e 0xc844c38209077a)) (q (w 0xe743308a86873b 0x198632b8982873b 0x83439484510c69 0x2d44330c6610422) (w 0x313c50485588db7 0x15842ae8d21020a 0x330c3c38bdb1dae 0x261c1048145150e))) (q (q (w 0x25da104c7330642 0x8244bd8565185e 0x824201897e8413 0x24fc1de8c288413) (w 0x23bc61387790fcf 0x83435686331146 0x1fd6392873b0422 0x5144778bcd150d)) (q (w 0x1fd4319897b1146 0x195c4c187230d5a 0x191c4b687b3131a 0x83439a8c3d0e66) (w 0x266439d83210422 0x1fd61ce89950412 0x30cc3bc85bf0fcd 0x1ab431988a311de)))) (q (q (q (w 0x1f9e3918211041a 0x191c3f386651319 0xe744ca873b0642 0x26644c187f512fe) (w 0x82663b87350412 0x26421cec1450abd 0x1ab431942098412 0x3b2c30e8c868fcf)) (q (w 0x1fde0e6840c8feb 0x36247cc5d5181d 0x58a504c5250402 0xbb46814a899d9e) (w 0x21144518632964b 0x2e2e38e834096ef 0x1ab41de8be71331 0x2e563198e190d56))) (q (q (w 0x38ca5d1c7331321 0x2c944b04bab8232 0x191c39a8990964b 0x26645da898c979b) (w 0x1eac3c987a712da 0x25a44c8820f041a 0x2e8e5e68ba30412 0x25825dacd6b0c65)) (q (w 0x26445d18bcd97da 0x25a439580029747 0x210c3bc40038412 0x1cec5c083c7180f) (w 0x8244b4820f041a 0x25da64fcba3132a 0x1b844c184ff1b2e 0x20945a888c90c66)))))) (q (q (q (q (q (w 0x26341768d031036 0x8444c3820d1bfa 0x2f34001820904c6 0x1c542ae49879a4e) (w 0x24fc2f48791179b 0xd3c1de83c50246 0x340c40d8a931c32 0x1aac5f6896105da)) (q (w 0x25a4107820d130e 0x261e69380030412 0x25fc4c38dfd1319 0x19943df49878806) (w 0x2e8c39987351a7f 0x35ae4c384070be2 0x1ecc32b87e51319 0x35ac4bf87330e6a))) (q (q (w 0xc4c38999193e 0x1f946e5896c8fcb 0x39742d88c32930f 0xc94451886f11de) (w 0x321c3fa86331bea 0x195c4c186ad0232 0xc108820d0a62 0x26544c389990e76)) (q (w 0x263439a86471746 0x1f944b687330f6a 0x1fd610184228fcb 0x191c42288a30cc1) (w 0x24fc09183e890df 0x834001834f025e 0x25ec1048969041e 0x1b6c40d42098fca)))) (q (q (q (w 0x21bc104806104da 0x1f944bd820b041a 0x82633589770c8e 0xc104889d12d9) (w 0x1f944bd866b12ee 0x1dda001c7351732 0x25b2104c73b0b6e 0x14c457e46db9b66)) (q (w 0x14c42d08ace8fcb 0xe001899090df 0x44c19c838f1235 0x1c84105820f01f2) (w 0x11b249fc00312ca 0x1cca4c3c64109be 0xa1c4b689911baa 0xc4b28b3f127e))) (q (q (w 0xc14389649733 0x24a64c389289747 0x25da4c3cb3f1745 0x227c39a866b0cc2) (w 0x1cd2330c9911732 0x349c3304b998cba 0x22744bb46619322 0x25b244ec7350cd6)) (q (w 0x2fb44b0889d1bae 0x108a330c661132a 0x135c307489d83fe 0x1986330899092ef) (w 0x1ca44c186571321 0x19864c887350cc2 0x2e8e39d88e50eb1 0x2eb464fc5810c71))))) (q (q (q (q (w 0x20f45b288e51236 0x1c841c182870e76 0x1e6c4ca897f1332 0x82c10787a70f66) (w 0xc4b2866112f6 0xa1e33286db1932 0x25ec0a280010e65 0x2e544b440018cc2)) (q (w 0x44c186f70316 0x20e432b83330662 0x206c3e38a9316a2 0x25b417683811a06) (w 0x246c33689611bae 0x82c107820d1d02 0x263400189650422 0x19844bd8531050e))) (q (q (w 0x19b459240018c8e 0xa1c4c68987103a 0xe00089950c8e 0x195c4c187230fcd) (w 0x844106883316a2 0x62e3238287131a 0x26640c5893f1ba9 0xc4b687331b96)) (q (w 0x639a8001132a 0x39ba001c07d02c9 0x1364369418b8272 0x1dba105c6ed0dea) (w 0x1494306420d8b46 0x2daa108c201041f 0x45c0ca42878226 0x58c20a835c8cc3)))) (q (q (q (w 0x1bb63ef88328db7 0x184a000c0011321 0x131474b442f885e 0x1dbe3cc8e5a8c27) (w 0x121a3efc7a11421 0x12dc75244878a62 0x246e3918a128fcf 0x343a49fc5971549)) (q (w 0x1cb448e49618e4e 0x233e0e688ce923b 0x34524b2c00f1bc9 0x7446a649698e8a) (w 0x25ee3908b6892db 0x22ba4bfc1191431 0x76c5d948af8cfa 0x261e0ea8da49307))) (q (q (w 0x2f52179c2f31d25 0xa2c189498d85d2 0xc9430043118622 0x18063c989688627) (w 0x3742104c7250411 0x1c8c5da49698e42 0x26565e886329323 0x18c24ccc72914c1)) (q (w 0x94413f4a1188a2 0x4e44454a1380ea 0x78c0c04a198286 0xd3a552c1c5038e) (w 0x1af218fc129063e 0x4546e94b25857e 0x4e4082815e96d3 0x2ece1018164972b)))))))) (q (q (q (q (q (q (q (w 0x189c01c86690c25 0x322c1d2844d17de 0x46403e8229068a 0x10c42d785468453) (w 0x292a5dac4990946 0x257a5e8c5bf0b72 0x2f465e889510b6e 0x291a365c6cb0f21)) (q (w 0x9e25eac9e90e5a 0x1d4589829b049e 0xc940ca8bb5094a 0x8ac1a082170e3a) (w 0xe841d283950746 0x8a611481191756 0x93e47b81d91231 0x93c0e781d311e9))) (q (q (w 0x14142808a34849f 0x2df618b8b7c9627 0x1b824bbc9770c15 0x31325d5c2b7057e) (w 0xe1c3ac4bb587da 0x340e6c8840a989b 0x68c16882b11da1 0x68e0e18b170342)) (q (w 0xd341a580470265 0x16402e8560962f 0x13c02985609a1f 0x353661b877c9a2b) (w 0xd2222fc45f188d 0x1dda623c3d9025e 0x2ca23a0c7410b82 0x35ae00085c10b8a)))) (q (q (q (w 0x364628d850f0019 0x31c26cbc6a50ecd 0x461a4c718002 0x2260008088986b) (w 0x314a62dc00118b5 0x446e4c538002 0x33de0008cf691bb 0x123e2c0010f89)) (q (w 0x43e440058002 0xff600083fc8f93 0x1f423e5c0010f95 0x441747d18002) (w 0x28760008a1c905f 0x20aa418c0011061 0x43e7482b8002 0x1f8600087e08f9f))) (q (q (w 0xa22594c0011651 0x45cd42898002 0x36960008dc89737 0x204246bc00111ad) (w 0x42c43840018002 0x2f963818be49023 0x1bba6d9cbed14ed 0x10c26dbc6750d2e)) (q (w 0x150c2a08e1d020e 0x35dc12885970a66 0x2d5c33a8db70502 0xa025abca77010a) (w 0x2884334807504a2 0x165c2a18e1d020e 0x157c2ae84dd0bda 0x15945238531028a))))) (q (q (q (q (w 0x17c453b8b57146e 0x94c32d828096af 0x37b44898a610102 0x29f44f48b5705e2) (w 0x2a2c35581a70ee2 0x16fc1e6877d05b2 0x36de2c585fa96af 0x372653c8ded14c5)) (q (w 0x3746655865b14c1 0x37466e8866914ed 0x5140b18e83040d 0x17c40d38565148e) (w 0x43c5104dd3818e 0x58c1038dd58206 0x291c0a28de582c2 0x113c221848e9bdb))) (q (q (w 0x379409189db0aae 0x24141ad49db8be2 0x94c75f8a9d00fa 0x2f940ea8bb6953b) (w 0xf342df877b0df2 0x28dc4ed8dec9bcb 0x29dc18589131ba6 0xa0c5a58a610d5a)) (q (w 0x17c40d38a13153a 0x37424edc6ab0b7e 0x101c1a389db16ae 0x21cc10d877d07d6) (w 0x29f40ea840d10a2 0x276e1e685bf1516 0x9fc13c82d91ba1 0x276c4f48ba9046e)))) (q (q (q (w 0x2144549821b0b7e 0x276e0ea83cd081a 0x15942c08b31148d 0x244c51b85010bf6) (w 0x16fc4ed8081010a 0x103442c889501f2 0x276e0ea83cd1bca 0x6bc0d8804107f9)) (q (w 0x284e07e818701f6 0x2a760d780410361 0x1be44ed88370665 0xf342df8be50ef6) (w 0x20de1e681d51ace 0x13744edc56f0bd9 0x303c2a18b4b8abe 0x1dc40a28b578a62))) (q (q (w 0x1ab453b4d678be2 0x2e3c32c866714c2 0x159451b8b6b0e32 0x3740958a9a9ba3) (w 0x291c6b389e91ade 0x109c4da821d1ba2 0x1df433f8be5034e 0xf342df877b0e86)) (q (w 0x86c4288a9301f2 0x214c59f83330046 0x2f940ea8837081a 0xf342df877b0df2) (w 0x37646e448379bca 0xf343be86ab171a 0x1f444174d678b7e 0x1f4440c82489b93)))))) (q (q (q (q (q (w 0x374606e80490493 0x6cc06f80430491 0x9263168dd1035e 0x5bc2b385011b6d) (w 0x1ff443488870156 0x18b63e583fd0fd2 0x159c32988671105 0x25f42268a148ffb)) (q (w 0x160459885490a86 0x18d43fe84790bf6 0x37c316803b008a 0x221e07c81af0366) (w 0x10a64d484291489 0x14c460785971cd1 0x221c09184291662 0x1ab435b86b90492))) (q (q (w 0x16fc2f881a70ee2 0x39aa124c0f90cfe 0x13d42b348878a62 0x22d445d882910d6) (w 0x48c0d982c30d76 0x165c2fd84cd110e 0x69c2148b310b02 0x21a2214c67f0be2)) (q (w 0x13fc27d856710ca 0x2cc45f689a889f7 0x1acc27d85fb0b02 0x16fc3b882490852) (w 0x3832124c0f90cfe 0x16fc1e6877d17da 0x21ae5f68e0a8853 0x3ac26dbcc2f134d)))) (q (q (q (w 0x10a46db8db30f4e 0x1df40ea82490aca 0x1dec3a1870516a6 0x6ba124c3cd0b7e) (w 0x1fca06fc0dd01be 0x5be080816f0ff6 0x19fc3e7821d0491 0xb0c011877b0e86)) (q (w 0xf343be81d50366 0x87443542498b7e 0x11dc0218c350c6a 0x159c316847909ea) (w 0x1344161867f0d56 0x21a427e80aa8087 0x155c02287cb0fd2 0x17ec124887d0086))) (q (q (w 0xb0c268816f030e 0xfac6ca81af0366 0x21cc01187050cfe 0x359c0ea80df16a2) (w 0x1d0c3be8b53100a 0xf342df8a8b0ef6 0x8743298e248087 0x22dc33f882b0d76)) (q (w 0x884328826e808b 0xafc454880d0157 0x11414286b90576 0x33f443484fd00da) (w 0x22a43f1867f099a 0x6be26881b0808b 0x17ec2c5818710d2 0x1f441fe8819008a))))) (q (q (q (q (w 0x15942a8812d0f96 0x1df433f8be5123a 0x1dec3a1870516a6 0x75406f87f30202) (w 0x11601183cd0b7e 0x61c50981af0929 0x21aa0d7c67f0b16 0x11c35d82bb1abe)) (q (w 0x20a43e588b50092 0x11e427a847b10d2 0x6bc2fd84cd09f6 0x21f408080450ace) (w 0x1c1433f86ab0fe6 0x1df45a9877b0046 0xf342df81d501be 0x1ae415d80aa808b))) (q (q (w 0x1ff402440ab850a 0x2ac41586bb043a 0x220c432880f10ce 0x209c27a856710fe) (w 0x61c2fd84cd09f6 0xf402081b102de 0x21743e2812d008e 0x1c1433f8043008a)) (q (w 0x75406f8b510046 0x1df45a988051526 0xf342df877b0e86 0x216440f8895084e) (w 0x754206885110aa 0x303441b8de5079a 0x1dec37c8be503aa 0x18d2020c3cd0b7e)))) (q (q (q (w 0x38740dc404388aa 0x157c26e85971c42 0x5142988c0f110e 0x1efc4f18a3f1d06) (w 0x1ccc39a86730cc6 0x94c32d8640808b 0x3e45ab40ab8c2a 0x27a42f88bb7028a)) (q (w 0x101c02240df948e 0x1c8c39380df0be2 0x2f9402086f70e4a 0x69c1e681d50b7e) (w 0x31645ba40458ee2 0x5844b28ecf1156 0x28fc0a288d3185e 0x2edc07c8b8d13c6))) (q (q (w 0x1c8c39380df008a 0x1aac02086f70e4a 0x69c3b8877d17ca 0x1060ea85bf079a) (w 0x104022cd6511e5 0x1bba020c1d5079a 0x1f8a06fc2af0546 0x1f44409416f8f8a)) (q (w 0x35320dcc221035f 0x13fc370422189fe 0xaee2db877c8493 0x5c00680131165) (w 0xff424a43eb94a2 0x11e638686328853 0x1ae41eb8c07174d 0x52c2ae44cd848a))))))) (q (q (q (q (q (q (w 0x12dc24544f58a72 0x1546101860e89f7 0x159e15a82b30349 0x3d607a857d0301) (w 0x15f638e814506b1 0x18b6690846f0ac1 0xccc19a80230371 0x33ec04880d08ca3)) (q (w 0xa4c1da465380f2 0xfc43c846738516 0x1bbe15a809e8d77 0xf141a68b0d1505) (w 0x110c08b85488fc7 0x1fee32a86408fd3 0x35043fec71d190d 0x203608c8df1067e))) (q (q (w 0x203e320805d0c7d 0x57a40cc14506b5 0x20a609b8827820e 0x20de0b180e702c9) (w 0x217609b814110d9 0x2e9a432c11702c9 0x1cec54f48678482 0x1a243428e7890d7)) (q (w 0x2174196871e90fb 0x58c08c81170a7e 0x1843138165106e 0x1a2c135826f0436) (w 0x192c34486850532 0x34ca42ec9b114d2 0x18da43fce5d0a62 0x19ac43e48839aea)))) (q (q (q (w 0x221e3488b2890fb 0xd62454c25d06ad 0x22a245bc3571c12 0x2eca454ccc70642) (w 0x1eac7314a13822e 0x2d5e102860e953f 0x2e361388b870665 0x2a92603c52f1099)) (q (w 0x3166007805900aa 0x58262ec05918b9 0x58a663c139020e 0x7546cc4cfd828a) (w 0x10ca6b2c5b7025e 0x7d40ae810f0206 0x35d62988ec69acf 0x36562cf85311c39))) (q (q (w 0x2b326cccb550ab9 0x17a43c84db3827a 0xf141e3895714ea 0x1a1e343868b077a) (w 0x20c26e8c15106b9 0x102a6e9c37506fe 0x4441dc4af395e6 0x33da19ec33d0682)) (q (w 0x1b26f2c3190636 0x1134313406d82de 0x34e669c834a82df 0x37b60b1806f10d9) (w 0xf1c4ab8dd113c9 0x15826fac3bd079a 0x371c0ae4e09827e 0x17470a4e0b8abe))))) (q (q (q (q (w 0x39ca709c25d04b6 0x11042454e1580ba 0x22f641888bc9c33 0x2ca2710c05d08dd) (w 0xbb40464e258d62 0x46419f408d9526 0x37606e86509c67 0xc5c4338335069a)) (q (w 0xe0c5d48bbf048e 0x20f45e4873b0e42 0x21ac4758a9711e6 0x18e449a4651878e) (w 0xd3a49ac5810b1a 0x31ee120863718f6 0x31ec4f283e51ba1 0x23cc4768bc91142))) (q (q (w 0x16c42f683151866 0x14c4709887f0e3e 0x129425082950d16 0x1cec33689b10d12) (w 0x1ab42b28a430e46 0x1edc528866514d2 0x28cc399879f14ea 0x29c432b8a5d0cd6)) (q (w 0x374639a86471bae 0x29a639a866514d1 0x16ba58ecb1d1421 0x396e2a085450226) (w 0x26c639a866d1361 0x2792734c11302bd 0x104c3438383178e 0x17ec44c885b0822)))) (q (q (q (w 0x24d443f871f0b62 0x27bc5218a710a62 0x1a24250868b0aca 0x37444fe89b105da) (w 0x29a443e8a3309fe 0x290a343c7350cae 0x7744878d9f0aca 0x255c43e8a331316)) (q (w 0x7246e889fd03aa 0x37d411046878d0e 0x195c52e8e130d5a 0x98c39a8647052a) (w 0x37444fe89b105da 0x290c3438a7514d2 0x24d643e8a330aca 0x16fc2ae813f12ad))) (q (q (w 0x290c29889350b62 0x29d443e8a330aca 0x2c2461946878d0e 0x29c41c1873b0826) (w 0x27944548dc1139a 0x1ab43bf83bd078e 0xbb414a840314ea 0x29446e889fd14d2)) (q (w 0x29744d882630d0e 0x1a1c2018a50852b 0x98c120885c90fb 0x31d4767886c90bb) (w 0x27940a2896502c6 0x724479882510ba 0xbb436a82951866 0x26c46e889fd14d2)))))) (q (q (q (q (q (w 0x1cd432b8a5d0cd6 0x29446e08a710e76 0x217643e8a750d0e 0x128442e85b110fd) (w 0x128639a86570cd6 0x37b242ec06f02c5 0x189c2ab844d0246 0x9c4508821b0e16)) (q (w 0x209443a88a1121e 0x23cc476850308f6 0xa546198c390392 0x1cec35687230d0a) (w 0x2794344864717fe 0x19ac519845118b6 0x29746e889fd05da 0x128452187350cae))) (q (q (w 0x1a1c5288dc114e2 0x29a44d8887d14ea 0xa56345867b142e 0x21b40c0804d0381) (w 0x2b340af8c750226 0x17244ab81ef027a 0x27945ff82950b62 0x1284521845118b6)) (q (w 0xa643458dc114e2 0x285c344867b094a 0x37444fe8a6905da 0x29d43438a511362) (w 0x28cc32b8a5d10fa 0x19420c0c7350cd6 0x2c2420542958e46 0x11ba14cc72310d6)))) (q (q (q (w 0xcc11a44a180ae 0x194618c8332894b 0x19ee2dd86b70eed 0x3002342c7cf1159) (w 0x51e29a8329028e 0x102a343c3c11a9d 0x9041a4468985da 0x1f3e39d8c328d17)) (q (w 0x1b72436c3190fe1 0x20ba255c7550956 0x33c243ec3cb0782 0xac0b248a99762) (w 0x243e0158548915b 0x1bc249ac11d1069 0x1c1431949578a4a 0x26c63568c331317))) (q (q (w 0x1f2a2c1c5831651 0x99419949cd8262 0x2f2441e840b174e 0x143fc426590b6) (w 0x13cc59449e5962e 0x7dc73444f392da 0x27f60ee87d892db 0x299a0c0c18114d9)) (q (w 0xbb41374a178dba 0x290e17886e29467 0x108621083a719c1 0x2ca2528c0771111) (w 0x20aa52ec457047a 0xf9c1ac424b8496 0x29b612b864294d3 0x29c639c8d4706b1))))) (q (q (q (q (w 0xf741f182150535 0x29d60c0835906b6 0xcc258bc01f1a85 0x348a5e3c21d06fe) (w 0xa7c1384c018e86 0x348e35a877c853f 0x2a6e18b821d1535 0x17a6a1c6a50c4d)) (q (w 0x1afc6684d47815e 0x10bc4654d9f8caa 0x232e2578694885f 0x1e421bdc37b0ca1) (w 0x2462328c1c509ce 0xbc40b4dd183de 0xd5a6f6c627102f 0xcc26fac217042a))) (q (q (w 0x1fea1c5c21d0716 0x1e323fdc6150d7e 0x90431b4e1387ce 0x5a409380e49cd7) (w 0x1dcc356842e81cb 0x5a60a08888824f 0x1882217c7130c41 0x4a468347738caa)) (q (w 0x80c153841e9a0f 0x1a9411a42a78302 0x39ce17686e29cdf 0xf823b9c6150ee5) (w 0x60414d43e18302 0xf7e0c083de8537 0xe7a12ac18104a9 0x6041cd439f8302)))) (q (q (q (w 0x2e760c08b9c8737 0x31aa5e9c18117a5 0x60464a4c6b8302 0x2cf60c08b3c992b) (w 0x31e21f8c18107e1 0x6046624c798302 0x33360c08ccc998b 0x32823eac1810fa9)) (q (w 0x6046614ca18302 0x30c60c08c309987 0x324b8c18112e1 0x604573400d8302) (w 0x33ee0c08cfa95cf 0x5a009c1810025 0x6046b840178302 0x362e0c08d8a9ae3))) (q (q (w 0x355a1cbc181072d 0x6047694d578302 0x3a4e0c08eae9cf3 0x364273ac1811ce9) (w 0x6040d14d918302 0x1aee0c086ba8347 0x88a0c0c1810ca5 0x4d444442238542)) (q (w 0x32563dc8c948ca7 0x20ba74bc00d1171 0x4c4554ea58786 0x83a757c00d002e) (w 0x4c74b420f840a 0x1c5c3c64e97802e 0x2bae09e83f915d6 0x21c2259c08b0965)))))))))) (q (q (q (q (q (w 0x2c2a758c00d002e 0xfec14d4b0b83da 0x2f41b581c49d73 0xe0c3af40bd8276) (w 0x3b4638483329d7f 0x1d62769c389123d 0x84c1a04ed19da2 0x3b740e24ed7842e)) (q (w 0x1b2e1fd86ca9dbf 0x37465a48dd1125d 0x3b860f181eb11e9 0x3b8448c81f511ed) (w 0x3b8e04081649dc3 0xa6a599c1411665 0x2a92772c2f50602 0x3b74773c6cf093e))) (q (q (w 0x80c0fc89249dd3 0xfd41f7829a9dd7 0x3bb6337848e87df 0x3400b80130031) (w 0x3bc60b881a29ddf 0xfaa425c73d1095 0x27aa779c5e30bd6 0x214776416982d2)) (q (w 0x2c941e18ba69ddb 0x4c7584ef58d7a 0xf761ee829a9d63 0x56a77bc6b10dc1) (w 0x3bc277cc0750276 0xf8c1ee4ef1826a 0x3bee35a877887bb 0x33c2778c0151de1)))) (q (q (q (w 0x1b440554efd8e0a 0x1ee41cb4eff9c4e 0xfbc3e6829a872f 0xae615c840a8f9b) (w 0x2a8c3348697085d 0x4f40f7815e885f 0x3c0e61789c29e03 0x2222782c6d10c81)) (q (w 0x3c1e0a081371b82 0x1f52661c9051985 0x29d61908bdb14ea 0x21ac784cc3b0c6d) (w 0x1e4c56d4f0b8d5a 0x228c47889b095b7 0x272243cc87710f2 0x38ae61987771c56))) (q (q (w 0x28825f1c22717c5 0x23a2786c1350276 0x146c47445958b2a 0x208463e4f0f8a1e) (w 0x14943074c7d8536 0x3c4e2ed88e89e23 0x2ec278ac0751441 0x19a43114f178d5a)) (q (w 0xb1c0e24f198d2e 0x3c6e09a889a858f 0x189431184bd0d51 0x4441cd83449e3b) (w 0x3c8642d88c89e3f 0xacc25e8eb30d51 0x322c1a286250c46 0x18ca759c22b0cda))))) (q (q (q (w 0x221a791c6b1048a 0x3c8420848878d1e 0x1b3636687909e43 0x18a22cac5a50b29) (w 0x23a2792c699087a 0x29ea793c5cf0bb2 0xae2794ca530806 0x4d444642b98796)) (q (w 0x194e09d86529e57 0x1e42796c6c908d9 0x3c6a797c1c51dba 0x4d44454f1b8276) (w 0xb141304f318276 0x1a4a799c28304fe 0x143447446858d0a 0x3cd634d86f08d27))) (q (w 0x14643074f378d86 0x3cee28a86f49e73 0x3a84474874b1769 0x7cc305860d096e) (w 0x5dac3ed0bba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317910111547137614676465219986985602716404957188),(1,92919471177861),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,515044718053547161499015979150),(22,66800826099900788803485832),(32,4685909879624235917343),(33,886400735277397600362601693191),(34,1724914395572043808),(36,108203214755541699262603271),(37,129659876868988179732037639),(54,21763099804354644795244548),(68,3166850113202627131669033295454382120826470417),(70,11474383756343523115049),(78,108313439240333),(85,130857387352233),(94,549711271537550549223010877575),(110,419247151191322670932871097653401881845766),(111,8892402627796626940069),(114,1062178850868924119162109984787),(116,1491011),(118,14094540948),(121,123708817047700),(122,116010960257179),(127,1400655222401368112),(132,103366241001619),(141,99517748977797),(144,815243901531111464),(147,68629589690348594783829128449303920690),(163,100615985537171),(180,9297839136966555172918),(183,129757540024453),(188,9224371956933029240979),(190,38388006967726499579748405),(192,477901076598071986981486837893),(197,127008023060627),(201,837758051981418645),(202,9298167939327006572692),(203,139104932995273),(204,292173496603584993957834391574),(206,110513066606725),(209,4503239674595355770091976782954644),(215,1319590975911280644),(220,19948899517284195091136516),(244,9445746397716004724893),(260,14093884498193632993367),(261,633902075796053850299794063534),(262,9445872500153832145056),(263,9445818456959444590737),(264,1153054010859307153),(272,2576145827361938038853907807453232),(273,1315111018065862660),(276,123158255804585),(282,810742502202318980),(292,111225344864159682557190192),(293,262474118076966323544475885574),(295,711654512695975969),(298,1040435979809554582),(300,819750800968704134),(301,1035927981531660455),(302,1035923583082487942),(303,1035927981128999046),(304,1035927981531652230),(306,71946858883413538964472055771764768809),(308,14462751817976295047214),(323,14094508189),(324,307041168527758110209454997532),(330,314474553079777614694311190581),(332,314474553079777614144354091056),(333,102266259734690),(335,89464532510089730620424200),(339,633902377437019264621860896916),(348,945882908765622199109221318703),(349,14093884489946423287870),(355,67101913924231918769062030),(356,9445881521095975510191),(377,77379812613877415105822880),(387,72845455256526777146785932),(392,1080969475564830864),(393,12148088979),(399,11437512798288398827539),(406,837769598330101906),(408,1387141674136010772),(413,92368976379944),(414,76169411023214990914322596),(420,1396149973036613654),(424,11437512780696078565398),(434,130870721258093759498174490),(437,4503234731599910820776388678795406),(438,100067639189659),(439,124258908332187),(445,11363757363134139375652),(446,14020088509750529450013),(453,11363433064927097757716),(457,1148557007630377119),(459,72846082535909921343668381),(461,851279847053607069),(462,118211594469559),(463,1139514621251829917),(471,14130777986341454708796),(472,1148544913002610895),(473,5152281742740121736583994464714894),(475,9298023808193998979227),(494,869299743725289634),(495,869299742987010207),(496,1148524020670759074),(500,106113543618696),(501,1008926177124515936),(503,860288145685758111),(504,1148522920622260386),(510,1842008532686258180),(511,1144019871287656606),(513,17114800353),(528,5192928280800835027920022259622045),(531,67),(532,262470492037476332790507159556),(534,16712081601),(535,9445872508950931865769),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(559,1040455223679312073),(563,122060220784775),(566,963883583378350214),(567,1035941177416278150),(568,1035945575462789254),(569,1035945575865442438),(572,108203214782563847118413862),(575,108314177585303),(579,140202162643094),(586,15053020595190753755202),(588,923326993851793540),(590,932334193106534532),(592,1035941177416278159),(593,986377388634980484),(594,810742502202318997),(595,119860593524899),(597,63145794036039534116643755205296193613),(601,1052281677784264068520481103889),(609,76472859994752709356159124),(614,38387896309799845997486127),(617,128452427041132916653998094),(633,3568263527607189246879915393821370851401130001),(634,122060220588179),(637,8154384229017440518280),(651,7564070402610823307400),(659,8855446076609772716231),(669,314474553079777614144353992736),(680,1153045214430625985),(684,69521167678161807717236870),(691,8744747577974843482260),(694,130568489947322884614144026),(702,118211661512887),(705,20771337609745775615891122542405337132),(714,1117016417478754461),(737,122407650373614628820762655),(739,8855473082259450224692),(768,1148557009912176828),(777,138554573168781),(790,549710364806472495737670254724),(796,14765711517),(808,631424986090556572836222460054),(809,1134994527406293116),(816,9298167939327006572677),(825,864795044384989340),(829,115457101795695841048797263),(834,33853944816841031409844268),(835,14093884494345342033979),(836,11806425149670295044137),(837,11437445230550092947478),(841,9150670551779823460556),(842,1639378441399271468),(852,1135039063399170220),(861,77078245444448234050519202),(862,13503584176538181550126),(867,77380144848956864486310063),(869,9408965504507206557855),(870,9408965499558397722799),(871,1080995317645164718),(872,1144046262788087982),(873,1144045712428351662),(877,9482495749231247278216),(883,122060220809399),(885,9445818464106941522125),(886,11400619292548458135574),(887,1067465272343003277),(889,77380661380308928101482672),(896,9408852908468268966048),(904,110512261300374),(928,14093884494345342246999),(935,1144052860663316666),(951,140204712665261),(953,132506990731460),(958,1720444884026638398),(959,38387453479834795660148768),(962,1044931881915957383),(994,1751936540138848260),(995,3481897),(996,1769950938648330244),(997,1787965337157812228),(998,4503148070659668846165739286274198),(999,14093884498193834369118),(1000,1823994134176776196),(1001,7748447747163028619411),(1002,76773873919511505545642132),(1003,126035128903311657187844116),(1004,11806208975237504303121),(1005,3514653),(1006,11843318661460032880688),(1007,1148550411231920335),(1008,1769972931565568044),(1009,292173496529775496914805170198),(1010,15101255839),(1011,140754468610253),(1012,14765596805),(1013,3318031),(1014,3481873),(1015,3514641),(1016,126035017979635242799349786),(1018,1153045212618539184),(1019,11806208975238779363357),(1021,140203907670182),(1022,13154820275),(1023,3416349),(1024,138548465336372),(1025,3547421),(1026,3383583),(1027,3514655),(1028,3547423),(1030,12617949344),(1031,1071984270166999175),(1032,6198813155830516449320),(1034,13466582570659865747462),(1035,98967322140813),(1036,118209782366374),(1039,3449129),(1040,1148555905367113890),(1042,3547433),(1043,10738647187),(1044,12282232979),(1045,1783483730447679532),(1046,14942340130748496445506),(1047,1819512527466643500),(1048,1842030525603495980),(1050,14765162629),(1051,10738622600),(1054,3547445),(1055,2548009),(1057,3137847),(1060,2576175538829575279709225532833823),(1061,126035128804232467466305562),(1062,126035018231867610875183154),(1063,887303695062114436),(1069,3547457),(1070,87970997739655),(1071,3449161),(1072,3481929),(1073,1139543211977179324),(1074,10738532485),(1075,93696104915640006664953897),(1076,14610298737421724516418),(1077,115457101809206640602046526),(1078,126035017979635242799374362),(1079,123709488013469),(1080,756685010740740136),(1081,3383639),(1082,3449175),(1084,849265254698484198391960813606),(1086,14905541226988472623148),(1087,1035949974515990728),(1088,900800198816596040),(1089,7261652348470038079608838326902822),(1090,864771401797632064),(1091,2535581007852476998544656895000622),(1092,1134987379439861884),(1093,1143994578694602878),(1094,1080944183911415920),(1098,3514721),(1099,963850593599782998),(1101,819735405523927094),(1102,1153027620231053457),(1104,3449191),(1105,3481959),(1108,63477898215840277688793395428265082942),(1109,1035908187637710950),(1110,108312633966725),(1111,37480722203628425615786028),(1113,1008886589873487968),(1115,8486358058452854882472),(1116,810728206269186100),(1118,1652879341253935148),(1121,13614165527149926465544),(1122,3481969),(1123,657604719426961424),(1125,1639378441399410732),(1126,114855184725738376880095292),(1127,26296534901074886576562205),(1128,9335065921724982919302),(1129,14429905059),(1130,1134992872366907445),(1131,419247152002633912475140212974032112369668),(1133,14765670601),(1134,419247152002633912475140212974033521770502),(1137,15790975927630359339028),(1139,3137905),(1140,136354073264332),(1148,140202833797270),(1149,887309742778802308),(1153,140204713058524),(1154,136351724003460),(1159,120956212289669),(1165,13208440776058102145091),(1166,11437373174605322534943),(1172,4706091024657542299553403883536518),(1178,14765236357),(1183,140754468872411),(1184,711649014467035166),(1189,10067443745),(1190,118207634505758),(1195,77380144857966263972266129),(1200,14093884489946423025695),(1202,1035946125218201747),(1204,314474553264218049226603929629),(1205,14130737419306098114582),(1206,12953297046),(1207,38388006990255492161773599),(1208,9408663734191759048854),(1210,92368977051688),(1211,1153045214430617760),(1213,14020097521897922011165),(1215,990891434696556676),(1217,37783433390982034291671069),(1219,4685968444011913281567),(1221,108203399286036679835312166),(1222,37783212016539602115731488),(1224,314470019275912684102266372134),(1226,7261870196599025378302320429162534),(1228,136354877857879),(1234,8486403092793753395252),(1240,7748766872050815147554488925798438),(1248,1144014365272825887),(1254,119989097627488584571437060),(1260,132505581248713),(1261,9371954918371362455710),(1266,421969742839352174943318742096617521856516),(1271,17114833145),(1272,810733703222796349),(1278,11806353092076256960529),(1284,8892344050210917433480),(1286,9445818456959444811983),(1288,886400735498763035597200875593),(1289,123708011249797),(1290,950367834143244420),(1291,111230030337156604477898832),(1292,1144032512986611838),(1293,11806479192865823432736),(1294,3189150858733424164177580376726053472253952017),(1296,136349240836228),(1298,287228385538451353318900097044),(1300,1153060608666992797),(1305,89464680084053315413131272),(1313,111225344855152482161532945),(1320,9298064316948259307644),(1326,144296839210555928168030771995941166981159),(1332,1148524020133937302),(1334,8560329705973257527431),(1335,1711506404651393084),(1336,945862056861521402186907435102),(1338,9371770247692936200340),(1345,11806208974138932191261),(1346,76473782579684604398510133),(1347,104465887043734),(1348,968374535937245319),(1349,14093884498194169839678),(1350,14093884498192558907423),(1351,106115020243101),(1352,1148536116574019782),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,14056855885013754445856),(1357,3456788386828252150479121295447848218536230916),(1358,86441664369572614550798343),(1359,139104932602025),(1360,1153061708313116883),(1361,1153060609606951132),(1362,549711270910478344306795102350),(1363,544759509646406076895413289100),(1364,13023973324872827199510),(1365,1116968033194614833),(1366,16846127252),(1367,1153060608667254932),(1368,11437373172956055117855),(1369,1153061709319864540),(1370,140202162667679),(1371,3383679),(1372,314474553190408551085338230815),(1373,83021986971678),(1374,1013428127551529110),(1375,115462211010693),(1376,8597151122782810448034),(1377,3121521),(1378,2535603292889062664220725840937040),(1379,981885336094474395),(1380,1148557009912430812),(1381,1157562001754161216),(1382,123705729663112),(1383,14765670581),(1384,3121473),(1385,141295700901952),(1386,2271904730338006202848682145497134),(1387,106113677393950),(1388,675614717339238430),(1389,1148557009912299708),(1390,2576175533993503016825790451154975),(1391,9408852909568585900192),(1392,1013397337400311944),(1393,140204713124072),(1394,6641503475754548494366),(1395,77378373745326065200660625),(1396,1148518521434792086),(1397,1153061707239055519),(1398,128105990062120),(1399,1139543212446990532),(1400,1062973770363863209),(1401,1391648023146627120),(1402,15827743316089871400992),(1403,14130642861308592652320),(1404,15348127970173423058976),(1405,11806353092076257116189),(1406,123709488251039),(1407,139102315454665),(1408,1148557009912430780),(1409,999917328266346631),(1410,1148536115969646727),(1411,14093884496543291547703),(1412,3137857),(1413,106113676853276),(1414,2629943),(1415,7933032307332180639879),(1416,9999646748),(1417,1080973868241920017),(1418,112713432014996),(1419,10920940888539839766533),(1420,309520675531348156986790510623),(1421,103366241173637),(1422,913635416363041401644981608521),(1423,16711753897),(1424,16644218932),(1425,1153060609002799292),(1426,13503584176538181550119),(1427,139647976980532),(1428,262470492037476332793191841836),(1429,103366375415972),(1430,12617949331),(1431,7933005284632488460420),(1432,14765711508),(1433,104465886945415),(1434,139654620700759),(1435,716158662347915399),(1436,139102315061396),(1437,1044947826982305928),(1438,105015844151461),(1439,3416373),(1440,9445872508949925167261),(1441,38388006850631808615448607),(1442,963858837386477632),(1443,118210789007510),(1444,88521222914078),(1445,628941248031114869486241693846),(1446,1013396237888684168),(1447,1013428126947205270),(1448,3383655),(1449,14093884494344469831742),(1450,116010759012502),(1451,9445746396615688069265),(1452,9445872500154973159629),(1453,1153061707440586911),(1454,1143997327339405366),(1455,8892235973167320187016),(1456,108207678930658481849253958),(1457,3121461),(1458,37783433305389451108974621),(1459,309521886338902304169849552916),(1460,99516540919941),(1461,14094508180),(1462,905310946343420049),(1463,106389051217826614903808017),(1464,110511657238673),(1465,14429167637),(1466,14094073989),(1467,93998336402091954316001318),(1468,2576175539735826751410799137669158),(1469,114852565098911131708653601),(1470,38388006895667805359087654),(1471,16980263117),(1472,11437553318590417354790),(1473,38385793119740276106379296),(1474,314474553190408538990710325280),(1475,2531625),(1476,110511657296005),(1477,116010624778388),(1478,2353017023687608002572683399430152),(1479,127558517072036),(1480,4462669911486872350414054800654482),(1481,129757943185445),(1482,118209648001171),(1483,1153061709319880926),(1484,16712081639),(1485,28317910111549796070685366212282779530186689921028),(1486,9298240004618700030148),(1487,115461875015701),(1488,11363716799950899028004),(1489,15938558905564990767164),(1490,1139538264241840324),(1491,11437512784544503603238),(1492,11437553318590417379366),(1493,13577312602188096593959),(1494,14020097521899197399100),(1495,38388006895662307465281567),(1496,108203399286036679835312198),(1497,123708011348104),(1498,9445881519998812823711),(1499,287221736446443471758726266900),(1500,9445818464106941382829),(1501,11437373174605322436639),(1502,37783433354935644281241632),(1503,114852565098911132782436397),(1504,140754200404165),(1505,38385793119740276307705888),(1506,277331515939624790701357154348),(1507,11363487112520941248532),(1508,3547447),(1509,15975411826677053276198),(1510,138003609215126),(1511,103366375415981),(1512,1144031963700273247),(1513,869298644079460514),(1514,136353804632183),(1515,13614134027244725207072),(1516,1157562001888608368),(1517,99517749108884),(1518,136905372737737),(1519,900799097895395409),(1520,66497856775238581375606917),(1521,1139538264241578153),(1522,1720444882952634419),(1523,1153061709319880894),(1524,14093623317),(1525,7379508339545664528436),(1526,2039977),(1527,127558516768901),(1528,314474553190408551085203972127),(1529,314474552304843223513463832608),(1530,9408965508355497320607),(1531,292173496603584993958035767328),(1532,14020088509750529458227),(1533,4868332964281059952613237246247048),(1534,762637562868388334203147034674),(1535,137454121574547),(1536,14093884494344268242975),(1537,1148548761762881695),(1538,7674566190327676371077),(1539,1032478869355459468289835941907),(1540,10067542049),(1541,93696104744499372399837215),(1542,287221736446443471758726299680),(1543,14899929238),(1544,38388006895662307666608159),(1545,114852565098911132782338093),(1546,936835043887792261),(1547,96718234826099057001496593),(1548,11806208974137992675345),(1549,7084252354570109820981),(1550,76169411045732989051043988),(1551,99517748904069),(1552,314474553079800153585719427120),(1553,19647332212727234408218646),(1554,14430011540),(1555,14093884498192089227295),(1556,104465887019167),(1557,9445818464106941358256),(1558,17181909193),(1559,2040009),(1560,77378373754332164943773841),(1561,14093884496544566927454),(1562,2150128559605231334346751075393563),(1563,14130714927699528908848),(1564,2576175540341064627155384631164976),(1565,3137895),(1566,16711950529),(1567,136905372786913),(1568,1144019871287582878),(1569,127558852591782),(1570,136904701427878),(1571,11437553330685045162015),(1572,1139548160853287132),(1573,17181909223),(1574,114852565098911131373150253),(1575,109413689344135),(1576,66497856833789775383339156),(1577,314470321470415540720478142508),(1578,16711999689),(1579,8486470663287281696936),(1580,67103426624814251550957703),(1581,172884213875445638383925584918761343156265),(1582,11208491143),(1583,99517749002373),(1584,14093884498192089145375),(1585,9445872500153832251552),(1586,1049454174046404756),(1587,1144051210187161672),(1588,1153045213624926303),(1589,77380144655277888233537695),(1590,118209782243382),(1591,9445818456958974943392),(1592,389300641935207681905832873525591345864708),(1593,128107198849172),(1594,10738647173),(1595,2040039),(1596,77380144655277889642840224),(1597,487335861376858580438606891988761142771753),(1598,631406246227570903356657623197),(1599,103366240837765),(1600,124257968619629),(1601,1153060609606951100),(1602,6198858197875177963560),(1603,14094467253),(1604,2576175539736601708340870654853168),(1605,124806717800596),(1606,14430011573),(1607,15101214877),(1608,1067447680156934276),(1609,1017921279804940452),(1610,72846082535909922618753184),(1611,9445818439364506919072),(1612,17181909233),(1613,886400735498763035596462563366),(1614,67102393539577835217404049),(1615,14429691997),(1616,77380661434328480908484770),(1617,314474553190408551085539557407),(1618,9298023808193663434908),(1619,8855337954475728314409),(1620,100617462079638),(1621,2576145825245948775514051426254880),(1622,1148541614467727510),(1623,963870386419851397),(1624,2576145825245948775514051426197536),(1625,2576145825245690521095919175467039),(1626,100615380787239),(1627,111225861386506744800010288),(1628,1157548814258847880),(1629,1080943079768596521),(1630,12148162693),(1631,1157548814124613768),(1632,14130498728526183006240),(1633,77078171409751418980286596),(1634,77379554359460933129224351),(1635,14429610120),(1636,314470925933343368481358725158),(1637,139103322128532),(1638,1139516821281816738),(1639,1135011022027219100),(1640,130857454854342),(1641,115458654150789),(1642,8855301925678172479529),(1643,314474552120375782775898505247),(1644,100616052662420),(1645,9445872513899606802629),(1646,14093884498194169970750),(1647,9297978754048064987190),(1648,77380661380303427791585442),(1649,9298194926832661831741),(1650,9298059818841827450941),(1651,1153060609002799252),(1652,140200014921887),(1653,140200014946463),(1654,7896021713497137275014),(1655,14093884498192089202719),(1656,14093884496544566927422),(1657,7047444454062500708488),(1658,77380661420845722727334094),(1659,2150190453584585897409895756611588),(1660,1153061709319749822),(1661,869296994543485073),(1662,118209782218888),(1663,11806425149670160670752),(1664,1657386792460812336),(1665,292173496603584993957834522646),(1666,7932901679850289528979),(1667,11437512798288868728851),(1668,869295345343127702),(1669,9408956492909435797708),(1670,14093884498192558989367),(1671,122060220457095),(1672,7674777890300112208007),(1673,1720453),(1674,122060220211335),(1675,1148536116574019785),(1676,1117015317564457119),(1677,981897982156210240),(1678,93696104699460626541625351),(1679,1144034165945630846),(1680,8523395679379461947524),(1681,14093884491595489198127),(1682,999917328266420359),(1683,2039913),(1684,14765670421),(1685,968387732626989206),(1686,14020088509750529499195),(1687,1117010915759415428),(1688,1148557009039663292),(1689,69521425950599287018160262),(1690,103366375415956),(1691,1148557009375576286),(1692,7261870196598804012851694345314342),(1693,9298163434072474353694),(1694,11437841578103627202598),(1695,77682855991273379860316352),(1696,887312492832915590),(1697,1139534963693428900),(1698,127008023060630),(1699,59847953106111429574983815),(1700,7932955736241568268447),(1701,118207567093831),(1702,314470926191642825358326612016),(1703,14093884494345342009403),(1704,136904768757953),(1705,9445881522748665594029),(1706,62871780364728737918419079),(1707,65894390187793823386845316),(1708,15053047628335000698926),(1709,981902380337037398),(1710,11843278096073809510408),(1711,257511175503540295367743766536),(1712,968389382095954055),(1713,9408956502805040406663),(1714,38386973832963681350451231),(1715,60150036978055297937506438),(1716,1139547059999326365),(1717,2576128491667288936085707345477676),(1718,9150553446643297149060),(1719,15237582613718174720022),(1720,9408924967160811716770),(1721,15237582629114894598206),(1722,139103322169540),(1723,1117025213370474697),(1724,314474553190408538990576066592),(1725,1153060609002537147),(1726,9372080983420290474079),(1727,122408425186410819356295234),(1728,10957658747848140128288),(1729,14093884496544365264951),(1730,8228216240753963761694),(1731,1400689310483333182),(1732,999917328669073543),(1733,1085473625552068770),(1734,12617949347),(1735,108202698242201285109932073),(1736,1013429776952729733),(1737,2292179711696774801765023678332960),(1738,139103322169477),(1739,1153060609606779053),(1740,999917327058518166),(1741,255035295425001063863829135382),(1742,115461875736723),(1743,140203907670214),(1744,14093884498194169970782),(1745,1153061709319905485),(1746,2576128490155799620174094440783916),(1747,11437445232199360462895),(1748,93696104915636158038458375),(1749,7674638256168252850309),(1750,1117012568382750917),(1751,140202431144134),(1752,114852565098911132446892085),(1753,123707340349576),(1754,106389051217826614702506001),(1755,136900472537128),(1756,9445746397715132653728),(1757,9445746389468392456351),(1758,2576175539736601708340871393149008),(1759,549707643026093256057979797638),(1760,16980582625),(1761,139103322013844),(1762,118209782218900),(1763,1035941177416278153),(1764,262463237744553761983627837444),(1765,17114800321),(1766,6198754580444501057576),(1767,100617260531847),(1768,88517128732700),(1769,15089914069593136472110),(1770,136349979156614),(1771,16980582593),(1772,2040049),(1773,118210789040294),(1774,7342560826347343609896),(1775,7785431311700773118084),(1776,1035950523265114246),(1777,8486470663288422318214),(1778,2150190453584401461496005454520324),(1779,87971601645703),(1780,10671497351),(1781,14093884491596093440062),(1782,8707881124070914588813),(1783,11437661434118532382758),(1784,10738630791),(1785,1157531219791085703),(1786,12752183459),(1787,111527760786504077349011494),(1788,1085495068713197741),(1789,129757943226532),(1790,17114800369),(1791,14093884498192559169598),(1792,6752265023136403062824),(1793,14430027926),(1794,14765596820),(1795,16980582641),(1796,122060220711071),(1797,569517405582639575214889025684),(1798,9187235223271327522856),(1799,14765711556),(1800,100617462063261),(1801,9445881521098123124919),(1802,118211594215559),(1803,9445818456959444656288),(1804,114362699792520),(1805,137454457340082),(1806,14765670533),(1807,140204444549345),(1808,1035941177416278183),(1809,10921224649951651635208),(1810,18777597050402363529304283675741339692),(1811,127006882062505),(1812,1148524020133838998),(1813,7748497017140850126481818152321076),(1814,122060489285782),(1815,1153045214564941983),(1816,120959769223301),(1817,12617949362),(1818,9445881521099398504670),(1819,17114521759),(1820,14430052500),(1821,100617461989533),(1822,9445881514501254799550),(1823,9445881516150522241214),(1824,711647912471830561),(1825,90720447922309),(1826,67103094659984316997820566),(1827,633893310382754741953678794902),(1828,106113543618708),(1829,1148557009912316094),(1830,10067443845),(1831,11806353092075787255839),(1832,8560307171481238175876),(1833,9408879933364501004454),(1834,122060220809351),(1835,9445872513898734166173),(1836,9445881514501254660255),(1837,9298167939327006965956),(1838,14899929223),(1839,129660762420795607546544150),(1840,13490110597),(1841,17181909161),(1842,118211594543254),(1843,1396180210076278806),(1844,10738704534),(1845,886400735498763035595321565225),(1846,9445872513349314117780),(1847,9335119953376042066052),(1848,1139543212446990500),(1849,111225344855152482161532969),(1850,1013429776953188487),(1851,14899929271),(1852,77380587633858430155210914),(1853,115457101809195093984813111),(1854,11363757332347545362452),(1855,1157564205609951380),(1856,16980263069),(1857,16980304029),(1858,14698111124),(1859,8560329692229227577479),(1860,14765711561),(1861,14765711541),(1862,14765596853),(1863,118209647952019),(1864,14765162643),(1865,77380661434355418943291554),(1866,77380144857966262831538351),(1867,981897982156111924),(1868,1646739),(1869,13490364563),(1870,9408852908469007302810),(1871,15385107008019447037972),(1872,1153061706366836926),(1873,127557309112518),(1874,122105418783589787358388268),(1875,1153045214564843713),(1876,93696437024588977114882070),(1877,111225344864159680946511889),(1878,122060489285767),(1879,1035947774888738918),(1880,981897982156013608),(1881,9298280533164035481748),(1882,16711999657),(1883,111225344864159681416273961),(1884,9408699767386824523935),(1885,100616455241875),(1886,8560239617486827618436),(1887,114852565071885135562416181),(1888,110511657238663),(1889,110513200824455),(1890,116011228913814),(1891,139103322128580),(1892,140204713017569),(1893,12148162724),(1894,13221675141),(1895,118209782030471),(1896,940927521757207821935511511076),(1897,6198808639032118452264),(1898,114852565098911131373051949),(1899,12148039828),(1900,122060220711095),(1901,126035128903311656718057517),(1902,131957436235919),(1903,594283460661206683532781674646),(1904,88512699531280),(1905,92919471177873),(1906,1085469776657326242),(1907,326710787595978910934708934924408521375886),(1908,39881687938962269401209586782764712082),(1909,123705863176220),(1910,110514207752361),(1911,981897982155915292),(1912,67103500276667713489895571),(1913,9408848406517640323168),(1914,60818468666133590510411651901785825333),(1915,111225344837137533896097839),(1916,761196308627357831),(1917,115457101795695841719599151),(1918,14093884491596093481022),(1919,9372026980360896495785),(1920,123707340349588),(1921,136901277843508),(1922,628946084066479763372562038950),(1923,9187491959238963527804),(1924,115759001155155279460483110),(1925,2576175540341064600133235500367910),(1926,136350113390724),(1927,1117016417277452433),(1928,9445818456959310102673),(1929,9150598493086273863839),(1930,1116985626119446660),(1931,886403456061535570322036416582),(1932,1139543212043870372),(1933,819742553490358326),(1934,9298240004618699767972),(1935,815247201072857245),(1936,1661864000788758560),(1937,886400735609443500039457923119),(1938,1085495067304075428),(1939,1148554259522642124),(1940,1121528257067221088),(1941,8855153310743458250864),(1942,77077839584549018143350918),(1943,5172633491494854327299237135769750),(1944,1144001726661034110),(1945,70126183859670450447646854),(1946,9445818464105330507949),(1947,77380661380295732351074477),(1948,9445818456959310471328),(1949,77380144848956864352297136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544160,get4 s2544160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278a79ec3171239 0x7a279fc7290e5a 0x5d40d041e98bba 0x116422b84289e83) (w 0x3bfc169835c8853 0x1b82055c2530156 0xbc42084eff8a0a 0x1f742054f4383ba)) (q (w 0x164c2d188e89e8b 0xefc1e18dc89e8f 0x3d2e23686449e93 0x37aa752c3bf1d49) (w 0xbc46554f4d879a 0x4d409d88849957 0x84c78c898e9e9f 0x2a6e10f8a9a9e33))) (q (q (w 0x1e343b7c76f07c1 0x1e2c2718cf89ea3 0x23141244cf98e8a 0x3d56167835c9ea7) (w 0x20f47abc38b11b9 0x28463948a109eb3 0x18927adc2ab0469 0x256a737c6211cde)) (q (w 0x35ec6c54f5d825e 0x2d4455b89b09af7 0x64404580889ebf 0x6fc2e88ac68113) (w 0x2ddc1a74f61838a 0x220237ec6fd0df6 0x2dde00b800d0026 0x2e92723c5db1c8d)))) (q (q (q (w 0x2c245f24ba5887a 0xf1c5c1840d1613 0x1d1c2cd876c97cb 0x1ddc1e08c529ec7) (w 0xfcc75c4f658ef6 0x2c1e55b8b069d73 0x37ea7b3c13d02b9 0x1b3c5f34dfb8caa)) (q (w 0x3dae09e81629ed3 0x16b635185ad0ecd 0x1d9e43388431bd5 0xed2421ccf91ed1) (w 0x2c7452d4f6986ce 0x296e33f86811a02 0x389258ec2ab0c4d 0x3b7c5fa4d018d5e))) (q (q (w 0xcca712c3f9027a 0x43c5f04edf843a 0x2c265848bb697c3 0xc5c1e38af30669) (w 0x3db60378a2095e7 0x2fc05d82d51e95 0x2fe018884e8177 0x32f2262c4c50ddd)) (q (w 0x4f478d46ef8642 0x3c6e3338f24909f 0xc7a3a0c7250e81 0x1cb4683431f8e5a) (w 0x3aa63938ea89a0f 0x3b5278cc2191e31 0x1c8c4354ed58e42 0x219e395886690d7))))) (q (q (q (q (w 0x39aa036c42700d9 0x1c846094e6b8e56 0x19ee391867a9827 0x31f2072c52f01c9) (w 0x7f41cb439b8736 0xe5e3908db083fb 0x3c8a297c7211d7d 0x1c8476d4c7d8e56)) (q (w 0x60600581809b63 0xa9a266c7270999 0x3c05e42a78f4a 0x221e33e8886817b) (w 0x2ed2214c42b0851 0x1c8c43c4bb58f4a 0x3afe3918f5e90f3 0x340237ec72b0df9))) (q (q (w 0xb3405d4d018cfe 0x1f5676b87d48177 0x26c20d1c1e30345 0x1c5c53849b18e46) (w 0x10861f6842094e3 0x2972093c775024d 0x1c9c3b3442b8856 0x1dd60e58a1c8ecf)) (q (w 0x2e6a50ec7231ec9 0x1cac63d4a5d8e56 0x639680009737 0x2f20c0c1ff0301) (w 0x40c77840bd893e 0x10863d1842098f7 0x2f2a6ddc1ef1b75 0x37ac4c888f30e1a)))) (q (q (q (w 0x193452f49918d5a 0x143c7584bcb8c9e 0x3bc63c98c2c9db7 0xd7a791c5c91e99) (w 0x17447894f258e2e 0xfbc64e87cc9e27 0x32761fd8aa48f9b 0x9aa7a5c3bd13f9)) (q (w 0x22f435e4f5f8c96 0x22f60ba81c28d7b 0x1b32584cb090819 0x330a1fdc5eb07f6) (w 0x264c19086ef17b6 0x330e03c815c8d9b 0x3d9622886ad1cd5 0x34e2163c2c70765))) (q (q (w 0x21ec43b8bc91146 0x21ee462884490ef 0x369a69cc98b19e1 0x361e1e386b91b0e) (w 0x3aa2231c4630865 0x143c3044f6f8246 0x165c2d38eb09ee3 0x42c29a8b389ee7)) (q (w 0x3dd601985489673 0xd6a7bbc44d17de 0x7127bcc217042a 0x3df62ed8f7b816e) (w 0x3dfe30a8659171d 0x23a27c0cac7037d 0x24a27c1c5970b4e 0x8b45f7492984a6)))))) (q (q (q (q (q (w 0x42c5104f858c2a 0x3e2638e835e9f0f 0x9c27c5c5330bdd 0x5c2184f8d85d6) (w 0x113422384a70026 0xc5c10e80009f1f 0x3a5a000c34701d2 0x1c645d24f918b4e)) (q (w 0x3e462cb8f909f27 0x109c3e287f30201 0xf5c11c8ba68203 0xac7b38aa68f8b) (w 0xbc447e47f38062 0x45c4594f6785da 0x2bc0694f95820e 0x3c5603e8f1481a7))) (q (q (w 0x3472058c0b101a1 0x154c09341318262 0x1d0c6a7834d0ef6 0x2adc54d87d107a2) (w 0x3b1a093c3170262 0x5c25384350862 0x1d0e0098553801a 0x183c4bb893f0a32)) (q (w 0x356268ec7ad0b3e 0xf7412a4d599062 0x9c45c3833084ab 0x58c0af806101f2) (w 0x3e5e2998540970f 0x1dbc67c4f998b2e 0x3e6e09e8ae88edf 0x1bc27cec1071119)))) (q (q (q (w 0x2145af4f9f89ae 0xa2c147840496bf 0x1a7c15286f0880b 0x18642a4469f89ae) (w 0xfcc1fc832c9f43 0xfce2d58e56865b 0x2a8c21787471f1d 0x395e2d38d1e885f)) (q (w 0x151a7d1c2031a39 0x2e5a252c627094a 0x151e3618e930d3e 0xa6a34fc5cf1c69) (w 0x1d245f18ee50d8e 0x10bc33486970e26 0x1b1e2cf8f191546 0x2c2380c2030e01))) (q (q (w 0x1d2625180b180de 0x167c5f1c20312ed 0x3c663868a109dcb 0x41c17b80b10861) (w 0x150c70e8ccd017e 0x3e643b58d9707e6 0x14a447487470a66 0x80c5f1860f0fce)) (q (w 0x155a058c9930b3e 0xbac46740bf8e0e 0x1c1e2cf8e6c87e7 0x2f8e3a38cdb1f31) (w 0x28ba66dc4a70869 0x2f2e5e58a350c96 0x26cc4d386491359 0x19244fc4d979796))))) (q (q (q (q (w 0x3332736c9ff13e6 0xbec0124fa585f2 0xb6c20842fb8516 0x3e360358f8c85b7) (w 0x150c0ae85351bbd 0x2dc0124fa78fd2 0x4ec09a84309f53 0x16ac3f48fa70a92)) (q (w 0xf2c16d4fa78226 0x35c158802485b7 0xf7417b889c9f57 0x1ff63fe8e3285ef) (w 0x259a44ec2411d7d 0x4f453a4d8d9b1a 0x2d417d4fad8232 0xe141718412816b))) (q (q (w 0xbee089854885c7 0x3e9a1c2c7190c4d 0x1e44404fa783c6 0x24f40e7895e9f5f) (w 0x3ece35687409f63 0x3e721edc3db0ef9 0x23ec0b04f9d822e 0x19bc2494fb58a92)) (q (w 0x27327dbc441010a 0x19fc50b41298252 0x2bc44549cd8cfa 0x2e3e3378b8e942f) (w 0x3a642208463091d 0x3dfc1098f85010a 0x4c7c98afe88c7 0x3e6424784d508e6)))) (q (q (q (w 0x2bfe22080851f6e 0x12927c2c00d0869 0x45c75e44a5963a 0x3e4e3828c32963b) (w 0x1fda0a6c14d06bd 0x4a46d447f78702 0xefc752882b0fa2 0x17240978d6e9f33)) (q (w 0x142428a800c9f73 0x1b1e36a86c69f77 0x1b1a2e1c4f70b85 0x3bf450846c78f5a) (w 0x3ef65c58ace9dfb 0x1ab45a88ab71df9 0x53612b814c9dfb 0x5ba30fc61f0685))) (q (q (w 0x1ebc500416f8466 0x159451b4fbf8f4e 0x23d27e1ca551f83 0x254a7e2c1db03ba) (w 0x21427e3c35d027a 0xf1c4cf4fb99f72 0x1e47954fc99372 0x37a47ce816502be)) (q (w 0x137c3674f2b83d6 0x3c942b182cf0c7a 0x18f63c6878f0e2a 0x1b3e53384ff1399) (w 0x2c024e6c53116e9 0x1cc46508b2b0c36 0x1cc6298855a8c37 0x2dd64e5839713f5))))))) (q (q (q (q (q (q (w 0x1df2650cec50ab9 0xd746cc83bd0b62 0x33463608cd09f3b 0x35d27e5c151181d) (w 0x3e3c2a04fcd9f1e 0x37a7e8c5311f9f 0xa2c24b85150da6 0x16f62de85fa81bf)) (q (w 0xe5a369c5651385 0x161c0804fd38d1a 0x3f5621387cb10d2 0x3f5e52b87b314f1) (w 0x23943bc86d9072d 0x2bcc419883d156e 0x1cec3908317066a 0x419946d98e4e))) (q (q (w 0xcce18b8bc9107a 0x3f662e885910c11 0x2c762a48b1d0a81 0x18227b8c5db1ee1) (w 0x922722c5db1c8a 0x179c2374fdb8c9e 0x362a7eec55d0abe 0x31ac6628fdf872a)) (q (w 0x24fc2944c97992e 0x164c46d849b093e 0x182c0f88cc58a66 0x64a303c5930c0e) (w 0x14cc665857f06d2 0x1d1c3b585930e8e 0x64e30385930c16 0x181e10b82190e3d)))) (q (q (q (w 0x384a7f0c5cd0325 0xbdc6664e138b9e 0x1ccc3078993198a 0x1ec43b583a90406) (w 0x2c217bc7470b26 0x1bc2058c7b11f46 0x174c6dc4cc589be 0x167c4bb85529b73)) (q (w 0xbdc3d88ec318c6 0x370405842f78406 0x21c0b240b185ee 0x156c38c864485ef) (w 0x1354009846e8aa7 0x3f962188d749fc7 0x36440098017094e 0x1f9c29444a78a36))) (q (q (w 0x25dc2e684a71a3a 0x1ec42cf85510c16 0x318c3a144a78406 0x80c2538db91fc2) (w 0x1be43af44a78f62 0x15dc2f645518eb6 0x18fa2bbc5610abe 0x399a31fc6c908ca)) (q (w 0xf1c5c2840d161a 0xe1c1bc8d6a8e87 0x1d7e696882a8eb7 0x16ba631cea51a05) (w 0x340e2a485450ae2 0x1fc47b8135118d 0x4d47d74d918106 0x37c46c8894f120e))))) (q (q (q (q (w 0xf7a6c8c16502be 0x1743fd43a98752 0x16742a04db99b3e 0xe3476f4faf9f1e) (w 0x3f9e38e855a9dbf 0x3fa621984350ab5 0x20c641888b10d29 0xdcc1c48b11067d)) (q (w 0x35cc4284feb865e 0x3fb61c080409ae7 0x1024a5c0611295 0x36041384fef8706) (w 0x221a6c0c2eb00d6 0xdf43ac8ff18e7a 0x1cfc7f84ff38b1a 0x3fd61c1840a9fe3))) (q (q (w 0x37de3258df71fb5 0x18a27fbc2ed0531 0xcd410d87091fa6 0x3a5a7e9c3830662) (w 0x39427fcc5e50bbe 0xa3419e4e518cca 0xcf614b8213042e 0x9ec7998081061d)) (q (w 0x8541098011051a 0x7c52e430f8522 0x11541378edf066a 0x37dc5e48825107a) (w 0x3f6c120872b1192 0x100c63b89811156 0x2fb4438864f05da 0x226c18b898912e6)))) (q (q (q (w 0x54008800b11a6 0x27bc4cb83830e42 0x7c6fe888c803f 0x7e00a80110016) (w 0x9bc2098abb1295 0x2a4c3e388531816 0x252e4198839167e 0x48c55d87e30031)) (q (w 0x5940b088c703ea 0x2c00a806100d6 0x2aec60449898022 0x2a4c42b8c0b0826) (w 0x2624137881b0f8e 0x1cac4a5833501f2 0xbb463b88ab0482 0x4400580150c9e))) (q (q (w 0x252e1c18721062e 0xc3e315866d061d 0x263c2a5894b12c6 0x234c44d89971bfa) (w 0x22044f7833d1172 0x2c00a8885185e 0x198c32049898022 0x252c4b18989130a)) (q (w 0x7c3558dfd131e 0xcf444d89971172 0x86410a88d313de 0x30bc440854b110a) (w 0x7e00a80110016 0xa343a886571e39 0x226a146c2190426 0x44005801518da)))))) (q (q (q (q (q (w 0xa54332888c8cc7 0x25cc008800b002a 0x261432e828c9297 0xcf44b3465d9296) (w 0x22143a887350cba 0x266c008800b002a 0x3b2a19ec663003e 0x211210bc213042e)) (q (w 0x219c17686ad1ea6 0x19b463b88711156 0xf1c008800b002a 0x1cd44c0898f0c8e) (w 0x22e44cd8dc11bb2 0x2c0088881042e 0xcf44cb8663002a 0x544428c2f003e))) (q (q (w 0x100200fc0110016 0x226c6fa8f79109e 0xa44008800b002a 0x15944c0433d852e) (w 0x30bc440872f0f66 0x1994008800b002a 0x10064c9801f12fa 0x1dc419e8347061d)) (q (w 0x34e2187c4011326 0x21145e488a311e6 0x21c412088670c96 0x1ab419e83c7061e) (w 0x85c45c88850ee2 0x263c00a800b0022 0x7c4be87290802 0x1e4c421430f9326)))) (q (q (q (w 0x19766178978867b 0x1ccc3ce89810aca 0x7c4be830f1116 0x5400580111326) (w 0x31145718f04803f 0x261414689970cae 0x8544c98401003e 0x157a00fc2910432)) (q (w 0x14c40a28e771bc2 0x86661e801e842b 0x1d3c24f857910fd 0x225c29886071bae) (w 0x2c00a84750aca 0x260432e82970022 0x372c00f862b0432 0x259a10cc01f1326))) (q (q (w 0xe946c64217842e 0x1754306428d92ce 0x3c8412442918f4a 0x86463b8984852f) (w 0x10061e88d4e861f 0x84c10c8f7f1309 0x197635689868c0f 0x1d9a331c5a10a91)) (q (w 0x387c368474f87b2 0x1b4632b8c450c82 0x1734442c5910c15 0x2c1878a209297) (w 0x2d3a005c011002a 0x2c7f24011827e 0x25e60058fe892e7 0x3aa44c4cc8d1171))))) (q (q (q (q (w 0x226c68688f31792 0x222c2af8123028a 0x22244bc85b10baa 0x10d4219843112e6) (w 0x10cc2af49738016 0x2aec4bcc00b086a 0x128c4b983eb03aa 0x152c0058499093a)) (q (w 0x128c4f788e892e7 0x263e0058499093a 0x2c21a84330739 0xc5c1c181989337) (w 0x2edc2c08bf8969f 0x2a5c2a280f90a82 0x1c841c1840d10a6 0x25cc21a84311312))) (q (q (w 0x2626005898f1112 0xf144a085e91fd1 0x2fe63358b9c931f 0x2c4cd898f1135) (w 0x17b47f449899312 0x266e2d88fe8931f 0xe2445c81111ddd 0x37040b288890706)) (q (w 0x231c43880810402 0x103420882f105da 0x12742518d6f10a2 0x226c474800b0932) (w 0x48c09f81450bda 0x25cc21a84330abe 0x127424c89891116 0x3fa42d8800b0946)))) (q (q (q (w 0x2aec2af48c78016 0x262444588c7079a 0x152c00584350866 0x2aec1ec889a918f) (w 0x25ce4bc854b028a 0x26c244ec64b1139 0x21145e488a311e6 0x128c0a8898e92f3)) (q (w 0x17c43b8800b093a 0x2c21a84330abe 0x262461e83ea9313 0x128c24e88c71a36) (w 0x22224c4c00b0932 0x21c24c7ca8b1bae 0x31dc33688ab0d16 0x263c4798bc90e6a))) (q (q (w 0x10d4219855f0246 0x1c9c4b988c71a36 0x126424e89891136 0x1092345c00b0946) (w 0x1a2a4b9c41f167a 0x1a2e510800b1336 0x12744638dcb1a35 0x222c00584990946)) (q (w 0x15024c4ca210d16 0x1d445fc498f8b42 0x10c424c84370daa 0x19ac737499b8016) (w 0x10c421b899b1112 0x28840058263065e 0x126424e84a316ee 0x10c4776499b8016)))))))) (q (q (q (q (q (q (q (w 0x266c4388b770866 0x2c2518499093a 0x266c64388b89337 0x266e0058431086a) (w 0x2c21a8431190d 0x2e72636c8b9188b 0xaac6284d1b8cda 0x324a628c5670c4e)) (q (w 0x3b1c68d4c938546 0x10dc36a856507d6 0x26246ad84350862 0x2c2518499093a) (w 0x3c6419a4d1b9336 0x239446c883d16a2 0x222c39d86ad0eb2 0x2e7432b88ab0806))) (q (q (w 0x3e4444838f0e42 0x151476380190b02 0x10dc36a898f0a82 0x26246ad84350862) (w 0x2c2518499093a 0x21c43278c451172 0x356a32bc99b1a36 0x195c1f589890aca)) (q (w 0x2c2518499093a 0x1ab450846579336 0x195e32b8a209157 0x26262ed81ef0179) (w 0x39524c7c5d31ca9 0x80c56f499b8b9a 0x2d0e0e88b4295bf 0x64a68dc64f14ed)))) (q (q (q (w 0xa424641938f2e 0x188415784b9046a 0x14945ab448d973a 0x45c2a24b578f72) (w 0x4e46898436973b 0x344e38c855d1caa 0x34e60828115112d 0x353e09b8141112d)) (q (w 0x356e03c806f112d 0x363603a807d112d 0x37864298a970aa1 0x37d62a88ad119fd) (w 0x306270fcc730689 0x2a5c7684c1983ba 0x7442094e6f967e 0x1c143ac4ec785d6))) (q (q (w 0x15245e08aae9da3 0x1cd430e8e7e9783 0x387c39a4e7f8e66 0x3bbe719871d1ddb) (w 0x37c420c86050f7d 0x14d439a888b0cca 0x3c6630e87349e0b 0x39fc1198f05190e)) (q (w 0x152273fceef0e66 0x2c9c73f8f059e32 0x11946684b2793aa 0xa8c157820a9cff) (w 0x2c9c53f420b8516 0x1c841c18b8c964f 0x29ec54082ed0c9e 0x1edc3d987a9140a))))) (q (q (q (q (w 0x110475e88da971b 0xce70280330cd6 0xd425ecccff17b1 0xdc7ba43518482) (w 0x82e332820a9e33 0x3c7606d84db01a1 0x292a790c56518cd 0x90421589ed1bb6)) (q (w 0x18c4319844f046e 0x1c1439e868f1a02 0x1d642a8837d0dfe 0xcc444f883d11ca) (w 0xa742c6838f1cde 0x45c0898235127a 0x86c5138a7301f2 0x26e43258721065e))) (q (q (w 0x14c463987348857 0x3cce2b28a3a94e7 0x29cc5258f210e69 0x1ccc3da8a7b0856) (w 0x375c5408c7714ca 0x1b2215cc3d14b2 0x17c410380c70aca 0x141477a8eb694e7)) (q (w 0x27b448b872d0482 0x22d4539813d03d6 0x9c407d803f0f92 0x207c462833104d6) (w 0x215442b8a93167e 0x13245ec885110a6 0x169c49e800d0702 0xbb43df87510b56)))) (q (q (q (w 0x17c45028a270daa 0x3cca01fc1c90036 0x191c01f8a7b0ce2 0x14cc39a87331496) (w 0x15140b281610a62 0x45c01480371e32 0x1594525403f8436 0x1efc2b78e568ce3)) (q (w 0x187433284dd0a82 0x14c439a855f181e 0x19c463347c99432 0x17c44dc803f0f92) (w 0xfe39987350856 0xe045408a291279 0x31cc39746718706 0x1c8454087690e2a))) (q (q (w 0x86c1988ba101f2 0x8d415782ab0ce2 0x19c62158a05065e 0x29ec3b4c2ed1ebd) (w 0x19c441c87c70416 0x86c6258a650482 0x8d42158a051372 0x41c50b420b865e)) (q (w 0x19c60f5815d01a2 0x30323e4c5e11c59 0x82a45ac7210706 0x29643d4859f1e32) (w 0x19c448b4a17807e 0xab45c6806100d6 0x8d41058f310546 0x86c0198f191476)))))) (q (q (q (q (q (w 0xfc52c89b9065e 0x209c4454033862e 0x347c4c481ef1e62 0xcc2d085910b3a) (w 0x390a019c03f14b2 0x257c0f78033022e 0x2e844198a93123a 0x285c54087210706)) (q (w 0x10ac502821b062e 0x3c62019c03f14b2 0x82e08b8029197e 0x7bc2a08c411d89) (w 0x8d45ae8b870c0a 0xe0c53d82ed0416 0x2a043d986470c3a 0x27b46e087330e6a))) (q (q (w 0x28144dc832f0436 0xa8e01f8a590856 0x29ec338c2ed1fe9 0x214c4338a65187e) (w 0x20cc59f89c11526 0x14c457e8ba112be 0x2a0452587210706 0xa8c1a38a170066)) (q (w 0x10ac502803f14b2 0xce53f821b1372 0x29fa01fc7bf0e65 0x29fc019866d0e6a) (w 0x13747c74033964e 0x14c4690855f0ade 0x137c27185608547 0x16a42cc800c8857)))) (q (q (q (w 0x285e2ce8f389383 0x36720c1c5750305 0x1a442a84a298a6a 0x78c63d43918722) (w 0x6841db81a494e7 0x99c6f7815c8343 0x75c209426780c2 0x1ecc64c43b78712)) (q (w 0x2d762e68e2c964f 0x2e725c6c5e11f1d 0x44c49e4b9d8886 0x30362cc854297b3) (w 0xe0449e8e811501 0x1c643124c3f8706 0x312e220866b16d6 0x150a331c1130cc5))) (q (q (w 0x1de2086c535021a 0x2adc7ea8d0d099e 0x214401180fb008e 0x22d45db81990b1e) (w 0xc5c5c18d79081a 0x1c841e387270e76 0x100c52b4c678712 0x37045404c7b93de)) (q (w 0x22b264ccc7b14b2 0x22b670e85450c0a 0x102c400811311a9 0x26dc09182ed02be) (w 0x1c2c100866d0aae 0x228475588ab122a 0x23b442888bf10ea 0x11446f586ad1dfa))))) (q (q (q (q (w 0x3f5c3238c7714c6 0x1c9451c87330e6a 0x370464c85c9079a 0x303c7678cb8997f) (w 0x214477e8a629973 0xfd40eb84110da2 0x25744db89151976 0x1d4037871b077a)) (q (w 0xd6c1ae8a39197e 0x326462e8ec302c6 0x191c7eb87b31276 0x44c2f88acb0e6a) (w 0x1ccc7838cb91492 0x370408b81071112 0x30bc65f895c87eb 0x32e452483f503de))) (q (q (w 0x17c43998f071596 0x370408b81071112 0x31dc4338a6287eb 0x1024368c8511526) (w 0xf1c46a82eb03ae 0x2b2c3994d1f9276 0x1f8a6cec5f11af3 0x1bc4ae81630246)) (q (w 0x347c48a8de90402 0x367446a8bed136e 0x44c44483171276 0x370408381171002) (w 0x347e2f88c990e4e 0x36766e08b2714f1 0x1b4617686d10815 0x5942a1802b1429)))) (q (q (q (w 0x7e42d086631be2 0x26dc46a86d0942b 0xf1c5f68a151b3a 0x265c2f88c991a3e) (w 0x8dc5aa46d19b82 0x181403085431abe 0x191c399815f02c2 0x31545314b558e6a)) (q (w 0x5145248cbf1966 0x3f5c4db82ed16aa 0x32641e688d50e66 0x3c044ae81cd0be2) (w 0x27ac1fa8a151276 0x2d566e089970da2 0x29240a28cb90429 0x2d5475a8b1f197e))) (q (q (w 0x1ccc1fa8f0112ba 0x37042f886d113d6 0x10c40778c6487eb 0x321c302815f1be2) (w 0x18142a446d18a86 0x10d47658df10c3a 0x1816368871d0a6a 0x18141058b8b1159)) (q (w 0x274c40087330e6a 0x35e46e0899707ea 0x7443ec420b8be2 0x18163d086f287eb) (w 0x3cea368c9f11be9 0x19a437a46a18d42 0x4e42af47d98d32 0x125c24f85ae9003))))))) (q (q (q (q (q (q (w 0x2d563358ea2915b 0x31966ab845b0019 0x15bc26b84b71d2d 0x32ce0738e389933) (w 0x16042c68b110a85 0x3ce22380f29973 0x357a65fc3c70531 0x343268fc06b03ae)) (q (w 0x2e021d7c9f1075e 0x1c8c120864b08f2 0x2fb44ce44798d5a 0x2f2445084791aaf) (w 0xf1c43588f311da 0x1e744ea87b3139e 0x1ea44e987b7137a 0x6a42ab44798e66))) (q (q (w 0x1c2c3ad81e11096 0x13bc3a988871016 0x1b7c3f088ab095a 0x21d44508eab1d6e) (w 0x22fc1bc8389070e 0xa6429d88eb11da 0x1ab4391886b1dfa 0x4f44a241a985da)) (q (w 0x6a41de83cd06ba 0x272c4df8237047a 0xf2c1e088868353 0x1b7c435874109de) (w 0x228c45f88ef1d6e 0x26940d4863716a2 0x1ab4391862b137e 0x2bf20d4c2ed1386)))) (q (q (q (w 0xf341ac89450e3a 0x1a2a0f0c145077a 0x72463a81631d9e 0x5144b281e10a76) (w 0x267417681a9138a 0x1cd461786470cda 0x17c431584791376 0x1e744ea87b3139e)) (q (w 0x1ea44e987b7137a 0x31dc4e441a98e66 0x5720d4c1a903c3 0xb540624379821e) (w 0xe1e6f083b685ab 0x3c4223cc3cd1709 0xbac5a144ad8402 0x50c09c88b88d17))) (q (q (w 0x1d6e23984fa8ea7 0x2512425c9ef13a5 0x2d1c1af49a5827e 0x18cc3188237089e) (w 0xf1c12089909687 0x3c0a4c8c64b0e46 0xbb41104b478aca 0x16fc4d28c0e9af3)) (q (w 0x45c4e649a58b62 0x27146f0c7531b3b 0x171c6bc4def968e 0x25141e68e07139e) (w 0x27544e98dd7137a 0x26744e4864d1096 0x11ac5c68f0317da 0x150470e81071172))))) (q (q (q (q (w 0x157c7328f911662 0x14c44d28def181e 0x27144e9884b13aa 0x22844ca484b968e) (w 0x6a44e349959792 0x14ea425c84b134b 0x2adc715453b879a 0x26ea4e9c73b111e)) (q (w 0x274c4254d7982a2 0x37be750860c93a7 0x2742210c5e90841 0x372c4e84e2b8352) (w 0x2e362f38b8c9c87 0x1de4479899511d9 0x48c60749958e4e 0x30bc5f546fd8dfa))) (q (q (w 0x16ec37e88871b7a 0xf444df85b10b66 0x212c39d899507ae 0x14c45cd45bb939e) (w 0x23b445086330e1a 0x212c2dd8da112f2 0x16ee4e782410e4e 0x16042c686391241)) (q (w 0x27122ddc84b0b76 0x27442dd86fd968e 0x27442168e4313aa 0x16ec21685c68b77) (w 0x390c4ea89d10c56 0x32822ddc9d103c2 0x16fc4a283e502a2 0x3c0c4e84b478b62)))) (q (q (q (w 0x274c39181e09737 0x27542988cb90bf6 0x73c49049d39096 0x2e6c27f896d13a6) (w 0x27544e88b47028a 0x274e2dd89bb1c86 0x171c3918f090f9d 0x157c227863b1392)) (q (w 0xd7438e82370e6a 0x274c4a283e51a12 0x27544258b47028a 0x27442dd89bb1c86) (w 0x16ee4e886fd0daa 0x27442dd842d139d 0x273c32581e08b77 0x16ec32387370f6a))) (q (q (w 0x2fb44e841e193a2 0x1b8a0f0c1e1133a 0x26922ddc64f05ca 0x35ea0f0c9d103c2) (w 0x2a2a17cc2f9199a 0xcac07b45c79982 0x15742bc871e8657 0x1c7a075c0e701d6)) (q (w 0x15142b982a301de 0x185429880eb0a86 0x3e3c34c877281d7 0x3ae00480ea81df) (w 0x22e423587530abd 0x15ce7fc855c8547 0x18ee6d78ead08dd 0xb522b1c1510ac5)))))) (q (q (q (q (q (w 0x15944e242d589ce 0x367c6dc846c89cf 0x1bf62df8adc88db 0x2a423a9c0af0381) (w 0x1dce26c84d51542 0x360a45cce2b138d 0x221c134499d878e 0x34b43aa8c4d0fc2)) (q (w 0x1bdc39184d10586 0x2adc0d98a8b0efa 0x22444478809152e 0x16fc1e685fb1132) (w 0x4fc71641b38e76 0xb0e39989d084d3 0x274461786d31171 0x110438c8bf88da7))) (q (q (w 0x149c39846f796d6 0x13543984755896e 0x1d0c6bc8944934b 0x27c409181db0366) (w 0x26fc2cc8c0f1242 0x15a442585811396 0xb0c3aa879b13aa 0x271425b89a51d2e)) (q (w 0x32640f089bd0da6 0x22e42f889d109d6 0x156c24187348367 0x269474b85710366) (w 0x12dc4e886d3138a 0x173443f41b39932 0x2adc45442c3893e 0x18c22b8c6ad16a2)))) (q (q (q (w 0x14145b746319a02 0x6ce0d98e888da7 0xbe2024c0491b51 0x1e647a842f98f5e) (w 0x1dbe3cc876e8eab 0x122a454cc650ac1 0x1fc6ef48b980ee 0x16ce2d98da49243)) (q (w 0x251636185e51a6d 0x34a4ddc6551cfd 0xac405040d380de 0x2716235855e8143) (w 0x272e194814b06b5 0x255e18687b912ad 0x118403b81b31c31 0x45c66941b39386))) (q (q (w 0x243e08b890e93a7 0x27524f8c1131699 0x355a56ec9d11bfa 0x5b40b58d011d6e) (w 0x2a5c462818d0722 0x226444888931006 0x273c32484ff0bf6 0xe244e481b315ba)) (q (w 0x2c4408382a30866 0x12a407680f9022e 0x2754572857303aa 0x157c2a58967137e) (w 0x32e46f08c0f0b62 0x212c0d489c70a62 0x5ae0f089bd13a2 0x7840d48751007d))))) (q (q (q (q (w 0x2744425816b0ee2 0x10ca0b5c9d11bb2 0x1cc472e8c0f01ce 0x7863dc8a168367) (w 0x26c2151c5991e81 0x33d22b9cdeb196a 0x1e546d1484b8e96 0x39e41698b9692cf)) (q (w 0x2cc2169c7450f1a 0x26c62988e1d0366 0xb4a4dec1fb0c11 0xf1c4fe49bf8f2a) (w 0x270c088892a9393 0x21f4257882c939f 0x1de43ab87590b8a 0x2adc47287411b42))) (q (q (w 0x1cec3928833107a 0x21f609f83e88e83 0x39942af84851b8d 0x27566f684c6890b) (w 0x29b2446c6571119 0x112c313446b88d6 0x169c3b6444b8466 0x26a45198a4494db)) (q (w 0xf745e98bce9467 0x2b962e4877e95bb 0xc845ed89710fa9 0x2c461178d428fab) (w 0x254a5a3ccbb19a9 0x18825a6c90b03a2 0x346c51b4b6f9f1e 0x11a47294b9b936a)))) (q (q (q (w 0x45c24e4bcf84ae 0x16747584beb820e 0xc9c59e4bf98b22 0x313617583b6967b) (w 0x124a64ccceb1f59 0xc9432b4ca18a2a 0x32d61a28233067e 0x1ce43828b610f21)) (q (w 0x16442ce88e896c3 0x334e2ee8ef29983 0x3f2a66ac1451a9d 0x173c0c94ceb8bae) (w 0x9a62f082688327 0x2f820c0c28f0301 0x7c47be4be183ea 0x34260f68ef89a03))) (q (q (w 0x118a383c7a90e0d 0x1e546a944638cde 0xa4610182909a37 0x3342696c74b1c25) (w 0x14dc4cd4cd18caa 0x200629c88008a6f 0x1dca200c7270801 0xf8c56e47738bca)) (q (w 0x2b760f68f6a9337 0x4c20bec17d0529 0x1e542a341318e5a 0x151e2cb8be2852b) (w 0x20c230dc7930c35 0x1c8476f48318cfa 0x22ae32488aa97c7 0x2692544c1411511))))))))) (q (q (q (q (q (q (q (q (w 0x19fc6ac49a589ae 0x29d676b8a749a6f 0x1f3243bc72b10ed 0x118c57f41e583ca) (w 0x1f363248efc88c7 0x39ba57fc7b9192d 0x1c8c2b84c978e42 0x1f5676b87d48ae3)) (q (w 0x1221c3c389070d 0x399470540498e56 0xd601a87f29a87 0x3e62044c1cb0111) (w 0x1c9c09341cb8e52 0x184c2b381a0824f 0x1fce04e81a08acf 0x1a7a5bac67d16e9))) (q (q (w 0x338234fc7a10e96 0xb143204ce187e2 0x13a2162c7131042 0x3444648218a1a) (w 0x354e2c68ab89a9f 0x2d6a652c28b1949 0xe7444d4d578f42 0xa1cec433086a)) (q (w 0x50c4594003822a 0xd841a64d598272 0x146c5bb436386c6 0x4647594b778a1e) (w 0x31126bcc9c30f52 0xd146f881650052 0x339408489cf03f2 0x27cc4e183730712)))) (q (q (q (w 0x4263d48a390f6e 0x2a1c4a786ef109d 0x32fc1de83cd13ba 0x42463b8a2f0532) (w 0x28d46bc89a705da 0x1ea43d989f31472 0x270c2018a3b0f6e 0x175472a41098e66)) (q (w 0x273e0858e909387 0x22f2572c3cd15c9 0x174444248bd83c6 0x22163b9860c8ba3) (w 0x311630584b70c19 0x21421ffc1b707fd 0x8047714ce58ae2 0x35ee18b8bb69af3))) (q (q (w 0x18b26c1c3bd1d41 0x1fc1bc462d9a2a 0x188e38c862286f3 0x367e12086ad1329) (w 0x236a65bc64b196d 0x30a26d1c5330b22 0xbbc0364c298652 0x72a036c26d04d6)) (q (w 0x1fc52841cb9b4e 0x1d2c2f1878c84db 0x294610f83fc8bc7 0x5a26d4c5651471) (w 0x2c7c6d44169826e 0x29f46efc20b14ae 0xda4652829a9bc3 0xc943e98b2d17b6))))) (q (q (q (q (w 0x106477743698a6a 0x29f4399815f0fa7 0x29f43e9873297b7 0x274c38e8c5e8fa7) (w 0x5a60b489ea9bdb 0x3a6c0ce8df11111 0x1ccc2b28aca9c17 0x1f4c7058a3914fa)) (q (w 0x159452b47d3880e 0x2b2e51c8a7d0416 0x384e03c806f1111 0x1232379c7a30de5) (w 0x123630a8f7f0882 0x38660a181391111 0x2a0c1b98eef14f9 0xf141a48a9310a2))) (q (q (w 0x298c63b8a7c8693 0x257409183490482 0x29246f089b70ca6 0x2b3a1a4c1691c32) (w 0x29226f0c5330b22 0x382c6f68e191596 0x2b2e08c815f02ca 0x382e52b820b14f9)) (q (w 0x4640b08e9b04d9 0x2cb40cd836884db 0x66c70f4369821a 0x292474587350a62) (w 0xda470982070aca 0x17c44cb840714fa 0x9b451c8acb1c16 0x2f6a1b4c11902c2)))) (q (q (q (w 0xda45014b2d8232 0x1bbc0b44369965a 0x149a0b4c36913d6 0x21fc7f380d51732) (w 0xee4062856f054a 0x81c65288ad032a 0x35041a0819b0646 0x110c25d80370062)) (q (w 0x323429881431c32 0x382c2f881191d16 0xde565836902b2 0x90448a82eb1845) (w 0x31dc49d8a6303ea 0x29f401b8caf0692 0x72408c8a03078a 0x2b2c1b4812312ba))) (q (q (w 0x5a64db8169068e 0x2924646844d1c31 0xda408c81690fa6 0xdc6ef8a4882d3) (w 0x17c40b4822914fa 0x1d6c68140379c16 0x1fa42218c55115a 0x4ec70585f11b52)) (q (w 0x4fc524865302b2 0x2b2c01b81e30232 0xa45c5416994fa 0x36a21a4c11913a6) (w 0xda60b48e0b04da 0x5841368ecd0c59 0x22b46468169132e 0x17c429881950ade)))))) (q (q (q (q (q (w 0xdc0f181191c16 0xda45248e8b1596 0x5a60a18ec0806f 0x9b609c85391959) (w 0x2dc21b4c2f1076d 0x8f4319444383fe 0x11242a444bb8d62 0xa3c1588b908893)) (q (w 0x149e2a48aa70fe6 0x18b623080831acd 0x39ec479885b1391 0x271c0b584e68ca7) (w 0x2bea0b5cf030352 0x24c18341a9878e 0xc1e3d28d2c8127 0x330a0b5c16b13a1))) (q (q (w 0x8b433c44e7821e 0x16ea3adc6210c4e 0x196424645bb8d22 0x1f4e15a8c90891b) (w 0x212a48ac5a11379 0xb646d5484b893e 0x128627084a0932f 0x26f60e786fd13bd)) (q (w 0x1ed420f8fdf0845 0x1bbc66a8a86938f 0x2b2e2e78ade93a3 0x5aa57dcbd302d5) (w 0x110451c43a5874a 0x14dc4c78012965b 0x185432a8df88a6f 0x2e463a5878c96e3)))) (q (q (q (w 0x4025acc7ad16b1 0x66401181250256 0x2ca477d8bc48203 0x2a2e5458779099e) (w 0x30ca5ccc5e51a15 0x41c4464bd39e2e 0x2f6e2988ccb1b2a 0x2712224c59d0891)) (q (w 0x5646f64c558286 0x32461908eca82b3 0x32b6617842d1469 0x2232685c0771bcd) (w 0x342e6858d2d826a 0x106419f8157150d 0x359e3998321082a 0x42e08e810b1119))) (q (q (w 0x3b5255fc11d157d 0x277a5b1cbe316c6 0x5246074dab9cfa 0x377c55f888c9bbf) (w 0x2cba55fc5311a4a 0x5e63a585df02f2 0xde40ae80771119 0x377e2ef8e2c9a4b)) (q (w 0x29da6f3c59115bd 0x37c44464ded995a 0x382e6a08c249bf3 0x2232709cddf0329) (w 0x398462b8d610652 0x35160a285311a8a 0xca40c5853918ad 0x5a43888c75111a))))) (q (q (q (q (w 0xc6c603418b828a 0x174028848a8e23 0x54c0a5888c980f 0x54e18286a08297) (w 0xc16028804f06b9 0x10d2350c3090fb1 0x4362a1810d1e32 0x7123ecc0270939)) (q (w 0x1ea47f04c5780b6 0x214c3848e9e9ac3 0x1c841768cff177a 0x38b638483969c57) (w 0x2e42721c20b14ad 0x53c4e24e538b9e 0x38b671683349caf 0x39be4888f2b12b1))) (q (q (w 0x3012580c68d1601 0x1e432b4e7f83fe 0x57c0b28df1026e 0x3a5e08981f51d23) (w 0x10d20c1c183033d 0x574273819f80de 0x3a7e2e68f8e89cf 0x39f2751c68d1bf5)) (q (w 0x34b40af4eb38706 0x35466a88a3c9d6b 0x2232760c3c70db1 0x30f45294ec38286) (w 0x2b541428bc49d8b 0x2b563648e3c850b 0xa12132c31704c9 0x1de42b584af099e)))) (q (q (q (w 0x3a0c49742859a1a 0x5ac18a8b1a8ad7 0x29bc14283969637 0x99447288f3175a) (w 0xd1c07487270e76 0x3482142c7210706 0xdcc07f4a6f9d86 0xc5465d8c7f069a)) (q (w 0x45462f8b6902ca 0x48c09a813b111a 0x31fe705816a81ff 0x3482705c56513e5) (w 0x195a537ca6f0272 0x4fc6954657820e 0x31d432b815e9a43 0x14c40f6813f1cae))) (q (q (w 0x34ae0918e648caf 0x34a606c5331819 0xf1c14240d383d6 0x9940988f48850b) (w 0x1cb41a380e91792 0x2da475a4e3d862e 0x231a72bc1eb1bd2 0x2e540888b691be2)) (q (w 0xa163a882848223 0x5aa463c79305a5 0x2aa2088c1f50222 0xe243444b958246) (w 0x141c73a8f849d6b 0x3466d4ec38a26 0x3b3676989b699b7 0x14fe38e853f0c3d))))))) (q (q (q (q (q (q (w 0x24b230fcecd1341 0x353a766c9f50712 0x24426a7c0170026 0x4c66d4ed39626) (w 0x3b56359888699b7 0x18043b5856f1a9d 0xa5a300c7450f26 0x353a15bc2b7057e)) (q (w 0x353a15fc5970b4e 0x1acc6d245138a26 0x3b026d2c68f0b0e 0xf145a74ec18706) (w 0x2eb40c483349daf 0xe24390831718ce 0x3b8e39d8bbc9dbf 0x2d3a777c5a1139d))) (q (q (w 0xf1c5db4ef3878e 0x9043b44ef5862e 0x3be62d58e308ed3 0x3aa41a683731635) (w 0x23cc42d8bc9081a 0x250c438896103aa 0x4fc09c899f1f92 0x26ac39186ad028a)) (q (w 0x1ea44d089b91366 0x26dc3d587930f4e 0x16c0918c77135a 0x5aa3d5c7510e66) (w 0x177c75843a38746 0x2c6e70e887092c3 0x212a77dcbf91f9d 0x180277ecc770b9e)))) (q (q (q (w 0x5aa781c33506e6 0x15946db480d901a 0x21c2783c9a91b6f 0x5946f8813913a6) (w 0x14c40fb811312da 0x22b42b7887e9e13 0xcec745819510ff 0x3c462988c7702d6)) (q (w 0x16fc607813f1285 0x236455b87770b62 0x3c2448f8f1112f6 0x1ab439d8f07185e) (w 0x26b46e589b90e46 0x30f44d5875118ee 0x3f423bbc42d1366 0x375c4db4f09857e))) (q (q (w 0x137c5cb47778eee 0x22e2788c5e51522 0x15044ba84b708c2 0x10ee21d8531032a) (w 0x2c5245cc13f1c91 0x16a42a14f178226 0x1ddc4da4f218226 0x19462f586509e63)) (q (w 0x18322f5c5eb1ef5 0x116c6904f338f4a 0x108c7d2841e9a43 0x2c3e22d8b0e883f) (w 0x258208ec11d1021 0x258c4a289bf12ce 0x124c7bb8ddc9023 0x150429a87190912))))) (q (q (q (q (w 0x303476d49618882 0x44c22386091bbb 0x23f448f86630b42 0x26ac0e481d1039a) (w 0x3cee2208b1c9db7 0x21c27a0c13f02bd 0x39947a4c139089a 0x15140768bf90a6e)) (q (w 0x319a29bc5310a86 0x3cc44d04f51839a 0x270c48f89b91ea2 0x14dc19d89750226) (w 0x14de4a18531135e 0x5aa437c86f02d5 0x187c1c1811f823e 0x1ef27a9c9a10ea2))) (q (q (w 0x38364dc89b31c1a 0x1e2a5acc51916b1 0x15623c5c6c51d2a 0x1b9c6cc856100ba) (w 0x13fc57a4559828a 0x16340ed89a711c6 0x397448f843b0b62 0x268419d89750226)) (q (w 0x37644d9849b0be2 0x14c40768f5301f2 0x1f5a21dc9b70eee 0x111c2a447d78e42) (w 0x10ec7834d998b52 0x26e47f789428877 0x399475885df0bc2 0x14c44ba8e550286)))) (q (q (q (w 0x3484758433b8676 0xcec4d44e9584d2 0x1ddc4d0843b1b6e 0x2a1c0b5433b936e) (w 0x25942738d42950f 0x247c47e813f1d2a 0x7540ed81dd1286 0x268463b89630392)) (q (w 0x7ac6614e958eee 0x127c2ef863a9987 0x2a4402d8f488c77 0x38e431d8eb1090e) (w 0x3094298843b18ee 0xdcc77644878676 0x267c779874302d6 0x268460786e70246))) (q (q (w 0x2cc42c085310eee 0x3bb663b89ad0e46 0x267c60a8dcd0df9 0x50c0a2894310e2) (w 0x26942f384e50272 0x15bc75881951cca 0x3a542f889b71dda 0x2cc42c085310876)) (q (w 0x269c24389b90676 0x5aa19dc33b1c72 0x3c147de4325864a 0xcec783443b82d6) (w 0x14ee0e8853a890f 0x4f46148c8506b9 0x1c245db487183de 0x1c841c0898303b6)))))) (q (q (q (q (q (w 0x112608b8448934b 0x1dca642c1131429 0x19123b9c2910f4a 0xeb40b54dcd84ae) (w 0x2a3e547816a875b 0x5aa1a0c34102d5 0xe540b5433f867e 0xe861d0816a872b)) (q (w 0x5aa08cc11902d5 0xd140b543438686 0x416082816a868b 0x5aa08ac11502d5) (w 0xcbc1dd43218642 0xed619783b48777 0x5aa191c32302d5 0x8bc0b5422b8456))) (q (q (w 0x8ce119816a845f 0x5aa11ac32f0469 0x2cac0b54acf959e 0xdb6197836c9657) (w 0x5aa643cc8702d5 0x30740b54c8d991a 0x317e62f816a983b 0x5aa60fcc1f02d5)) (q (w 0x322c0b54c319862 0x333e1978cce9917 0x5aa4bfc97f02d5 0x34d40b54ced99da) (w 0x38e674d816a9a6b 0x5aa090c12102d5 0x2b040b5419d833a 0x3a36746816a9583)))) (q (q (q (w 0x5aa708ce1102d5 0x3a3c0b54d419a82 0x46e08d816a9d1f 0x3af274acecb02d5) (w 0x3a2c0b54e9b865e 0xc4e189816a9d17 0x5aa71dce3b02d5 0x2da40b542298452)) (q (w 0x32a6654816a96d3 0x19ca377c6ef02d5 0xa9c0b54673865e 0x29d653a816a854f) (w 0x5aa1cdc39b02d5 0x32540b544c38986 0x3ac678f816a992b 0x5aa366c6cd02d5))) (q (q (w 0xcbc7b44e339c66 0xcb6197832c9d7b 0x129264ccc9902d5 0x1ff40b544a5865e) (w 0x5be0b7816a8ffb 0x5aa58ec32f1639 0x2bfc0b54ecb9fd6 0x186e30d816a95ff)) (q (w 0x682728c32f1ca1 0xcbc1d741a1865e 0x387e70f816a875f 0x5aa776c32f1eb5) (w 0xcbc40b4a299452 0x1b4619786d0902f 0x2dd24cdc99b02d5 0x1f540b54b75865e))))) (q (q (q (q (w 0x112e225816a8fab 0x27523f9c32f0fe5 0x32d40b549d5865e 0x32f665e816a996b) (w 0x159a588cb1102d5 0x37840b54567865e 0xe001816a9bc3 0x123201bc03702d5)) (q (w 0x2e2c0b5448d865e 0x149e19785269717 0x5aa1a4c34902d5 0x32440b549d193a2) (w 0x359e6b3816a9923 0x5aa4e3c9c702d5 0x5640b54d399a72 0x436086816a82b3))) (q (q (w 0x5aa5b8cb7102d5 0x395c0b540ff81fe 0x5ae29f816a9caf 0x3b5a197c32f1e75) (w 0x199c248453f825e 0xf3c1ea882e9daf 0x143e887f90266 0x389c02d8928800b)) (q (w 0x2ae32d86150156 0x353a099c21d0661 0x2a6a1eac5990b52 0x30b451547f987a2) (w 0x2a6e54f8a489253 0x17641f387a51bdd 0x37be61e8a46953f 0x41c713cc5d112d)))) (q (q (q (w 0x3bce66a815f06ba 0x1ec410689771a9d 0x37d61c48df4841b 0x214a782ccff1369) (w 0x144a783ccff0fae 0xf146af45078a0e 0x5fe2ba817e8a27 0x385c283845f1095)) (q (w 0x171a22fc5d50c1a 0x3f422e3c3cd05e2 0x385e24d84971982 0x29544b48f8f1919) (w 0x385e24d84971c2e 0xe42a286130709 0x285650a8fc2870b 0x3afa4c5c6ff1315))) (q (q (w 0x17a47044ebf8b6e 0x227644e888e9c13 0x3c7e2b784b711d1 0x2a662c68a9912f5) (w 0x67279dce311f0d 0x9045f94f498406 0x3d6e2988d1697e7 0x10441c083bd150d)) (q (w 0x189a7afc2ed19fe 0x152438c81171dda 0xcbc5cd4eed8a82 0x37344f44b9b8c8e) (w 0x2624234895b119e 0x14d46654469830a 0x11a62348beb093a 0x38b26e6c1171069)))))))) (q (q (q (q (q (q (q (w 0x38b63908b3f152e 0x164400b8cb31579 0x1f6255ece890b3a 0x11045b5848b1a2a) (w 0x141c63285d30a62 0x16742c8800b1a9e 0x2764283cabd1d12 0x3a242838bdd1982)) (q (w 0x342c08c815e8a0f 0x27a3ecc1ed033a 0x7fc1d084c50896 0xd1401c8c8b03ee) (w 0x8cc0ce807f088a 0x39945ae8f8e833b 0x2212225c5311aea 0x40c6ad44c58baa))) (q (q (w 0x692442c15f02c6 0x60e14783a70306 0xc5c1a781ab174d 0xa7e10e829e8357) (w 0x175414884b715bd 0x1a643338620874f 0x50c0ae49d9887a 0x40c24c4abd80ee)) (q (w 0xd8c1444bdd821e 0x216c5e4840d1d52 0x662144c3c70e4e 0x2d521b1c3170702) (w 0x4c37b850908ba 0x188444b87610982 0x1c6429982330e5e 0x19ac5b58c4b0a92)))) (q (q (q (w 0x130608c84411452 0x1cca37bc24116f9 0x1d44203872f9a7e 0x291c3b887350be2) (w 0x28a66e58a468ec3 0xc4c1148d8d1765 0x387c39a4b558232 0x1c7408c8a4716fb)) (q (w 0x2b3a625c119067e 0x26f455d4c658b02 0x7fc0af8b6919aa 0x10646f882f6937b) (w 0x291427f89bd089a 0x1ccc3db87b5147a 0x4646328a47190e 0x24b45148a4b16aa))) (q (q (w 0x28ac1d28a490746 0x291c6f9873285ef 0x14d465e88970232 0x27d462582f70e3a) (w 0x16c27d8d0285ef 0x225c49081611766 0x3a3474c819d16d6 0xe8c1d282f70882)) (q (w 0x27d44be81191896 0xbde6178a46833b 0x292c5e88a991491 0x291c27dcdcb1bae) (w 0x7fc49689090a02 0x7240f681f7168a 0x28ac0ce89f51be2 0x242428084fa937b))))) (q (q (q (q (w 0x7dc5a281ff125a 0x27d40ce81c903da 0x21c37e8a9a89f7 0x292237ec0c703a6) (w 0x9046088a9b9bae 0x2d5663b8a3f1352 0x1ed44848b130df9 0x1bf65aa8e630102)) (q (w 0x1cec5228d9f1351 0x82c59386470cda 0xf6437e8a3d1aa2 0x59466a8abb13be) (w 0x28fc52584fb02be 0x28ac4fa8c771b96 0x225c29a85430b02 0x291c0ce82f7137a))) (q (q (w 0x199c7dd849285ef 0x1a3401486268dfb 0x28f427f8ac502ca 0x1cec35684fb0e42) (w 0x29243db8647148a 0x10b451f8a4b1456 0x30bc6eb87330e6a 0x1c645238c771b96)) (q (w 0x373422685810a8a 0xbde0ce89f505ee 0x1ebc20f83a918d5 0x254429d8a4a8753) (w 0x2c9c7808403148a 0xd0220fcc77147e 0x13ee5d48b81062a 0x2a4c27d84031495)))) (q (q (q (w 0x277c120826f1036 0xbac3838a49083e 0x26a40308c77147e 0x107c61e89f4883f) (w 0x26a451589090c9a 0xa403e807f1ab6 0x31dc51f8a3d004e 0x2d1443240278012)) (q (w 0x7bc676441f8be2 0x254227dc16502c2 0xd3c605812315c2 0x86c46649bd862e) (w 0x2a5c5d0844d158b 0x1c844de8841167e 0x2fb44d482410e56 0x107c1c48c77147e))) (q (q (w 0x307a4dec7071492 0x59227dc00709f6 0x277c4de892d03f2 0x32ec29d44fb89f6) (w 0x8045228a4b1212 0x594593840312a2 0x1c1c52484fb1b66 0x26a420f8c77147e)) (q (w 0x17c4013811717da 0x2654451898a804f 0x2ea4356841f908a 0x2c3460544fb878e) (w 0xf1c4ca453b9506 0x47c53a49bd8482 0x2b864fa83831d9a 0x254419481ef1c4d)))))) (q (q (q (q (q (w 0xef41e6835906ba 0x277c66a8ae10532 0x192c17686ad137a 0x29245258a450e76) (w 0x1ccc3d4879d0f66 0x28fc4d48def13ea 0x2fb4523802718ee 0x2fb45234027948e)) (q (w 0xbc40ee829695c3 0x2d166178a2a9627 0x31d25aac1cf1531 0x37645234ba9995e) (w 0xbb41108b44983f 0x192c2df89f5079a 0x28fc3568ae11352 0x9c51e8a4718ee))) (q (q (w 0x307c5228dd70443 0x88c7394c4b948e 0x231440988670ed2 0x215c3e88a93103e) (w 0x194092885110aa 0x357c611841100d2 0xbb43258241078a 0x27bc52547d189fe)) (q (w 0x29246258a471027 0x1c746e780869897 0x16042a18dcd1f6a 0x24b43ac81f50226) (w 0x1ac43578ff31fe2 0x1f441248e7313be 0x23146178a2b09fe 0x33fc4298857152e)))) (q (q (q (w 0x282c4be87210706 0x192c0138a3d0392 0x27d41768c77147e 0x2b844d48c4b1452) (w 0x1bbc66a4c65948e 0x28ac3e889df0faa 0x31dc51f8a0b0982 0x26a40138a3d148e)) (q (w 0x319408c89f515c2 0x2fda260ca290392 0x37f452247d18706 0x130652384c11453) (w 0x14145fbc5011959 0x7fc49689091532 0x291c3b089f503ee 0x2f445258c4b0392))) (q (q (w 0x9c51e81a70982 0x8844cd89d098cb 0x292c4be8c1f148a 0x17ea4cdcc650982) (w 0x24242c686d317ee 0x291c0fb81ff125a 0x22540d38bd10392 0x266c4ef8a9511e2)) (q (w 0x28f42608a4b1896 0x7d476649d1804e 0x27d44e48be51212 0x2a54479885b13a2) (w 0x2f444cd89df0482 0x69c62584c11496 0x28f45238c77147e 0x72457089a9004e))))) (q (q (q (q (w 0x37f43698a448983 0xbac1db8859112a 0x2b844d481eb1212 0x24b42c681ed13ea) (w 0x28f4260895103c6 0x292a4cdca47004e 0x9c51e899b0ec2 0x13044a881ed13ea)) (q (w 0x7b43b089f49337 0x13044a88027147a 0x3b741678ee693a3 0xc9c19487910f36) (w 0xfe45748aeb0e2e 0x4f44e88a4b19d2 0x13044a88a4718ee 0x2d12167c99b0b62))) (q (q (w 0x28fc325826f00d6 0xedc42a881f18ee 0x90451483b785d6 0x31dc51f8bf31496) (w 0x291c2c68ecd0392 0x78c49682cf13be 0x2b844d481eb1212 0x13044a881ed13ea)) (q (w 0x292a167c027147a 0x90435689df1f36 0x23145198eb7046e 0x306442a8857103e) (w 0x24b40f689f50702 0x31dc51f864d03c6 0x140457089a900d6 0x13044a881eb1212)))) (q (q (q (w 0x381c5228027147a 0x266e52382cf1492 0x1ab44ef861b1495 0x23145198eb70482) (w 0x25f442a8857103e 0x29144d48c77147e 0x90459589de8c37 0x26a41388a330436)) (q (w 0x12c4160883092fb 0x232406680cb0dc6 0x25f441188250fde 0x104c171836106e6) (w 0x31dc51f861b13fa 0x291452489a905d6 0x1ac2808e071336 0x291c63b8a3f0c9a))) (q (q (w 0x2b844d48027147a 0x24b40f689f50392 0x25440f5890903c6 0x2d141678a490982) (w 0x1ab475b42c1948e 0xd865a28a46859f 0xef44128e2306b9 0x3adc589813d1192)) (q (w 0x28fc11086ad12a2 0x1ac523840718ee 0x28f42808ae11352 0x376452244c1804e) (w 0xd8452384c10c37 0x22f462c88968983 0x24b42d8815b021e 0x3d7c2b983271ab6))))))) (q (q (q (q (q (q (w 0x2adc1ac8c2906ba 0x22fc1de885b16a2 0x3adc14b813d1192 0x88427f86ad12a2) (w 0x13044848c1f148a 0x28f463b8a3f06c2 0x101c16089a9004e 0x186a087ca4715c2)) (q (w 0x2b844d4810f05da 0x4f4442410f948e 0x754496890912a2 0x28f408781db03ba) (w 0x291c40982c1004e 0x8864948a46821f 0x3cbc3288a5d1e05 0x48c10e80210df6))) (q (q (w 0x28cc31983bd12a2 0x2e9c605834f04d6 0x2f24412883d16a2 0x3f6c22a88c9117e) (w 0x282c52082211bee 0x1cac1608027147a 0xc5c63b8a3f0482 0x1e4c3a2810f13be)) (q (w 0x29141768a471496 0x1b8a1b0cae11352 0x1a2427f83731602 0x2a4c46288510442) (w 0x2f9c1de8867108a 0x291417683610d56 0x9c51e8c77147e 0x43c4ef8ae11352)))) (q (q (q (w 0x8865238a4b0f26 0x292c110866515c5 0x13ec30d4221948e 0x43c4ef82410442) (w 0x26a45238c77147e 0x99c3b4410f95c2 0xb04420881d1466 0x2b844d482410e56)) (q (w 0x29145238c77147e 0x3adc3578ff08443 0x17dc2fc852f0eb2 0x21443388cff0786) (w 0x21145498a97118a 0xd861c187211082 0x12467f870516f5 0x206c3e38b5110ae))) (q (q (w 0x8c1338a5d1466 0x39f45d08be301f2 0xb045208b3f152e 0x90439583830e42) (w 0x307c5228361062e 0x2b844d4810f1492 0x31dc51f8027147a 0x15b2024ca0b148e)) (q (w 0x38c070882d1fe2 0x3a9441e86af0d1e 0x39f475b86e3000a 0x17e4010803d043a) (w 0x1da407c85f70bea 0x23041108cff1466 0xd3c0248853103a 0xbb41b08ba71b4e))))) (q (q (q (q (w 0x90418b8c1f148a 0x28fc5058a410e56 0x2b844d48a4718ee 0x29241c18027147a) (w 0x3a5c4964005821e 0x33fc60c81db1212 0x9c51e8ae11352 0x33644e78526807b)) (q (w 0x3a5c0898c0d0b02 0x3fcc7f8892d0eb2 0x92437186b10d5e 0x214c42b8a97118a) (w 0x31dc51f8a0b007a 0xe0c39084070582 0xbb46178a2b09fe 0x144ef8dfd148a))) (q (q (w 0x43c52487611496 0x26a45238027147a 0x165238d2715c2 0x308a01ecc1f1489) (w 0x1260918abb03aa 0x47c6af81db1259 0xb040b1815f00c2 0x9c51e864b000a)) (q (w 0x26a4120803d05da 0x2b845238c77147e 0x3fc5d4804881c3 0x1b5400282c101c2) (w 0xf41768027147a 0x28fc4d482410e56 0x2b844ef8a4718ee 0xdcc5868c188093)))) (q (q (q (w 0x32d44848123069e 0x4545b48c75062a 0x14160800718be 0x1cac0138a3d007a) (w 0x31dc51f89a90482 0x2422070cae1148e 0x47c037892d076e 0x2aec0b1815f1a72)) (q (w 0xb0402483c501c2 0x26a4120803d000a 0x277c5238c77147e 0x14377803d95c2) (w 0xd6c62e8d388093 0xc840248cd50faa 0x1420382c1007a 0x20343b1843a807b))) (q (q (w 0xf452487330232 0x161608a47000a 0x3bcc6d5403d833a 0xef417b80f9022e) (w 0xb0463b8a3f10d6 0x144fa8dcb1496 0x10b45224049948e 0x236441e8ab70092)) (q (w 0x28f41c7897b11ca 0x372c525803d004e 0x9e523800513ea 0xf6120841f10cd) (w 0x144fa80271535 0x44c17b4027948e 0x16013892d000a 0x1aa2013c4070339)))))) (q (q (q (w 0x7cc57f40498eca 0x32bc0db816481c3 0xad401c40e382c2 0x38a07fc2310c4e) (w 0x1ef2071c7910d76 0x155a087c7c11b86 0xbbc62d419d90f2 0x29844f4891314fa)) (q (w 0xcc73f8a6b148e 0x109c3548627102e 0x6de298871901fe 0xc7c098800100d9) (w 0x25e41eb83d11036 0xc5c2db803d1d7e 0x29fc52a86ad0482 0x29ac5238a6113d2))) (q (w 0x3cc46f681b711a2 0x6c227864708ea 0x3fc38a853101c6 0x11745f584330e32) (w 0x122c26f84dd09c2 0x19ac3338659092e 0x3a644908fb70926 0xdbc6070882)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,92919471054900),(2,1753174),(5,163),(6,119860593524869),(8,123709488152735),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1573027),(18,515044718053547161499015979150),(19,117660696887348),(22,66800826099900788803485832),(25,17047003262),(26,544759511011577729990475792517),(27,16912449588),(30,314470019275912664308439752745),(31,9372081033455855206592),(32,4685909879624235917343),(33,886400735277397600362601693191),(34,1724914395572043808),(36,8855504630001998209196),(37,129659876868988179732037639),(54,49183728013840390285115098396371238916),(68,386578382959305066761281567924922548912145),(70,11474383756343523115049),(73,72845455256526777952116878),(78,108313439240333),(80,918838238302544004),(85,76775645023133508268646569),(88,139103321989303),(90,596749970605233053198351302801),(93,69823804974946434722029711),(94,8191286701821508419719),(95,103367696007569365902344214),(105,936836143399403655),(110,419247151191322670932871097653401881845766),(111,628946386297930151885490462885),(112,8892344059557907259444),(113,42374213557371668345225631384407703685),(114,129660504112334830194294803),(116,1491011),(117,1040451924875559059),(118,14094540948),(119,1085494518420717773),(121,15101173908),(122,116010960257179),(127,8338811121961370976389),(128,160624078421806672051872830817179434975253),(130,10000425012),(132,1121520015695740980),(133,131951932645510),(134,8117310575441093902388),(135,77682855973254031065219220),(136,7932807096558781210676),(138,10000310324),(140,1220660),(141,97867072053300),(142,756691059061342248),(143,10537312308),(144,756686660007526440),(147,309071608233921923618160052616493259210473781279735812),(148,14647106643980540108804),(152,11437373169107428777991),(153,11363464594522804396052),(163,100615985537171),(165,1080982120351064196),(166,8523251546600273862791),(169,77380144830927622167339181),(172,83022322901044),(180,118210990178439),(181,1067469123385524276),(183,129757539770420),(188,5172559208745083154613084496306308),(190,38388006967746290789048373),(191,995397782834741403),(192,869289845570257029),(193,477897147109524877472645136524),(197,1080982121559285920),(201,140204712927451),(202,9298167939327006572692),(203,139104932995273),(204,292173496603584993957834391574),(206,172883050800944374822637983553506699952150),(207,7785255662519145537668),(208,5111711971772292256281481385705525),(209,549711874340248885204465402004),(212,96718751479049958212427805),(213,93696104699462275607814171),(215,1319590975911280644),(217,999917325649092740),(219,63778511762561988877008949),(220,19948899517284195091136516),(229,3456759802611396243640586916833859183545827332),(240,1085491219013312672),(242,549700692145365843257385468049),(244,9445881507354093281437),(254,8892344059559316570269),(260,14093884498193632993367),(261,16711950460),(262,626470203729605041796479942816),(263,9445818456959444590737),(264,1153054010859307153),(266,1035946125218472070),(267,1335348),(268,1335399),(273,1315111018065862660),(276,123158255706164),(277,11342749748),(279,11611185204),(281,11074052148),(282,774711505958502453),(293,262474118076966323544475885574),(295,711654512695975969),(298,8523265057398753345686),(300,819750800968704134),(301,1035927981531660455),(302,1035923583082487942),(303,1035927981128999046),(304,1035927981531652230),(306,8782575547291691768124030245576745),(308,14698602655),(310,140202833797267),(322,314474553042879622396837797929),(323,14094508189),(324,589390163516779758046256718972248668733462),(326,139101174259764),(328,1148541614467711169),(330,77078356138415229255475362),(331,2292184663456931848695686485114912),(332,314474553079777614144354091056),(333,102266259734690),(335,89464532510094128935411720),(337,8080394567646874599564),(339,77077322904563872234111028),(347,2292169806059954760060801288298528),(348,945882908765622199109221318703),(349,14093884489946423287870),(351,139104328851662),(353,1035951624051941576),(354,631425288912419899384035377314),(355,5152281742740121750094793346826382),(356,9445881521095975510191),(359,911162256478245238451875618857),(361,9445881522747390787746),(362,131402243891334),(365,11806488200064071442464),(369,11806208965891655467037),(377,77379812613877415105822880),(379,117657676988480),(380,1139543209829343394),(381,14765555869),(386,104465886683271),(387,1148541614736023735),(391,2039971),(392,1080969475564830864),(393,11342602292),(399,1396163716931960851),(400,12282388532),(401,12550823988),(402,12013690932),(405,7748474768760792842387),(406,9408699763537661280309),(407,1044956073319268405),(408,1387141674136010772),(409,4828269244114166887945519191159154856819834884),(413,9298280527665604337704),(414,77078356174462170967818414),(415,103366039601204),(416,97867541938228),(417,846774597487591476),(418,103365100077108),(420,9195003956),(424,93696104915636158239940630),(433,292173496603562474858977927190),(434,130870721258093759498174490),(436,11806479219254303629329),(437,4503234731599910820776388678795406),(438,100067571884085),(439,124258908332187),(444,905311496569012357),(445,11363757363134139375652),(446,14020088509750529450013),(450,76171181955672715442585733),(451,37782916774043986040168465),(453,11363433064927097757716),(456,14020088508101261893661),(457,1148557007630377119),(458,106115557187636),(459,14020088513050138124341),(461,77075441242078467832651828),(462,7932829615108083712054),(463,1139514621251829917),(464,106115557072948),(465,106115556941876),(466,139101174472756),(467,1148541614467686593),(468,9335137974920974434463),(470,103915459944500),(471,3164370372722851003696804773945397),(472,1148544913002610895),(473,5152281742740121736583994464714894),(474,7084401006900166230069),(477,9298010295745312423989),(490,131956228079773),(493,14093884489946221633567),(494,869299743725289634),(495,869299742987010207),(496,1148524020670759074),(500,106113543618696),(501,1008926177124515936),(503,860288145685758111),(504,1148522920622260386),(505,215421213909605466986906886161),(506,11806208975237504294929),(509,1148555357825917087),(510,1842008532686258180),(511,9371810785588482941079),(512,1720444884026351671),(513,17114800353),(514,1144019320927789214),(528,77077913299456171521073309),(531,67),(532,262474421489161483201370275844),(533,131406069620886),(534,16712081601),(535,9445872508950931947689),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(541,136903962820660),(545,110513871831185),(548,15101173893),(549,139103322169494),(559,9445881507353758081184),(561,1139538263436501161),(563,122060220784775),(564,189339732022777606495098712229471837755425756740452381),(565,8560329705974398378119),(566,9408924972110023606472),(567,1035941177416278150),(568,1035945575462789254),(569,1035945575865442438),(572,314474553190408538990575878175),(575,108314177585303),(578,8597218684474540343433),(579,1135044006570106920),(582,76171182113319046721372213),(586,15053020595190753755202),(588,923326993851793540),(590,932334193106534532),(592,126457260597391),(593,986377388634980484),(594,584376010969020972419532521525),(595,139103322169537),(597,63145794036039534116643755205296193613),(598,1153054010859290769),(601,1052281677784264068520481103889),(605,886400735609443500039457857577),(609,76472859994742263861379124),(610,9445881507353758130336),(614,4686022490505305563183),(617,128452427041132916653998094),(627,522459663977790119690865098897),(633,3568263527607189246879915393821370851401130001),(634,122060220588179),(637,314470925970277376929588224038),(643,15101255881),(649,2109531547609381915326955879915528),(651,7564070402610823307400),(667,68010010209966193390313512),(669,292173496529775498564542390301),(671,309520676343049933326802747423),(675,140754468806875),(680,1711436585126035516),(681,8781690632659889864870),(684,1035949974515802280),(689,8191322758108935544991),(691,5111761502976050173704969630416949),(693,1139533865456238620),(696,124826276857169123924820030),(697,7748766888976957276835357435682910),(699,76775054655261157344133270),(702,118211661512887),(705,20771337609745775615891122542405337132),(714,1117016417478754461),(726,1153060609606656157),(729,21103644608692609047026881622398394412),(733,111225787599515054718165033),(734,106389051208812818512216095),(737,8214655695967844510660144619077663),(739,21104030026474000835185441459411345425),(744,1153045214363123871),(753,1153061707037786271),(757,77076658808251026444042385),(768,77078356174462170498187452),(770,77077913376038260135559344),(771,1646755),(777,138554573168781),(783,9298023796647515365416),(785,129757943062692),(790,64987179291709346206105745),(792,3991994022591623291395634858234270115495886892),(796,14765711517),(797,1148544363515273416),(798,633902377990552206066352316566),(799,9408884439714182652111),(808,77078245304819051872379030),(809,314474552489409746191140593681),(811,1040449724375883889),(814,38387564200849226951163935),(816,9298167939327006572677),(817,15101100189),(824,96718677764131257546350633),(825,864795044049289269),(829,14093884496543895789647),(834,33853944816841031409844268),(835,14093884494345342033979),(836,11806425149670295044137),(837,38388006850631808145678353),(841,9150670551779823460556),(842,1639378441399271468),(847,1148550411634614491),(848,9445818447612454903977),(852,1135039063399170220),(861,77078245444448234050519202),(862,311994441502579288907440308268),(867,139104395993257),(869,9408965504507206557855),(870,1148554256703455284),(871,13577884560991651110985),(872,3164365417335621246404594833367072),(873,106389641527148872808505361),(876,2576175538828136249009048058765332),(877,9482495749231247278216),(883,122060220809399),(885,9445818464106941522125),(886,11400619292548458135574),(887,12282011700),(889,77077913376038258994585776),(891,314474552710815711071929016361),(894,8892312538760843690117),(896,1148541614803255489),(899,139104932864148),(904,1032478869355459468289835966483),(919,9372081033455385444544),(920,14899929286),(928,420610109544301462175157514935315024281644),(929,314474552304843223513463783446),(932,4442283510990026350577335271522436),(935,314470925933343350887830331423),(937,67101286662872519467475079),(938,9408979025751449280674),(941,614090803742624649063888879749),(943,8032775075259130361906439567818796),(947,314470925933343354736255344681),(948,89464680079549716725309476),(951,1148557007093506210),(953,1148541614467702977),(954,389300641935232441916208542080267184160785),(955,136902151045160),(958,1720444884026638398),(959,38387453479834795660148768),(962,1044931881915957383),(965,77380661420846272885686447),(981,76473745537557335224016936),(994,93696437024583479422476329),(995,3481897),(996,120410952949910),(997,1787965337157812228),(998,124826276857168573095288894),(999,14093884498193834369118),(1000,309520675531379683284700413984),(1001,130302598029444),(1002,864791743836618804),(1003,15385147558008749203476),(1004,1080974424440823860),(1005,3514653),(1006,11843318661460032880688),(1007,1148550411231920335),(1008,1769972931565568044),(1009,292173496529775496914805170198),(1010,15101255839),(1011,140754468610253),(1012,14765596805),(1013,3318031),(1014,3481873),(1016,126035017979635242799349786),(1017,41875144485144063628145144922815725621),(1018,1153045212618539184),(1019,11806208975238309601309),(1020,421971238626495625348940635779010127872006),(1021,140203907670182),(1022,13154877492),(1023,3416349),(1024,14430027923),(1025,3547421),(1026,3383583),(1027,3514655),(1028,3547423),(1031,1071984270166999175),(1032,77078356138422377825763368),(1034,13466582570659865747462),(1036,118209782366374),(1039,3449129),(1040,72846562295392469364818062),(1043,10738647187),(1044,12282232979),(1045,1783483730447679532),(1046,14942340130748496445506),(1047,1819512527466643500),(1048,4575283464424686731308),(1050,14765162629),(1051,10738622600),(1054,3547445),(1055,2548009),(1057,77380661434356521609183406),(1060,2576175538829575279709225532833823),(1061,9445881515601102094555),(1062,126035018231867610875183154),(1063,87421308928054),(1069,3547457),(1070,87970997739655),(1071,3449161),(1072,3481929),(1073,1139543211977179324),(1074,10738532485),(1075,11437445230550093045801),(1076,14610298737421724516418),(1077,14093884498193834369086),(1078,126035017979635242799374362),(1079,123709487816756),(1080,8301890617715088154664),(1081,3383639),(1082,3449175),(1083,103669226418631032005124134),(1085,3023159),(1086,118210453299336),(1087,623991301299596260677185503388),(1088,900800198816596040),(1089,7261652348470038079608838326902822),(1091,309519165997544756919495245870),(1092,1134987379439861884),(1093,1143994578694602878),(1094,131951194325124),(1098,3514721),(1101,819735405523927094),(1102,106692389562949135944310825),(1104,3449191),(1105,3481959),(1108,67103426737414140121596054),(1109,108203546837467422681391177),(1110,1135030266232430748),(1111,37480722203628425615786028),(1113,1008886589873487968),(1114,37781330218939061262123040),(1115,8486358058452854882472),(1116,118210453299348),(1121,13614165527149926465544),(1122,3481969),(1123,9408979025201693687970),(1125,1639378441399410732),(1126,114855184725738376880095292),(1127,26296534901074886576562205),(1128,9335065921724982919302),(1129,14429905059),(1130,1134992872366907445),(1131,419247152002633912475140212974032112369668),(1133,14765670601),(1134,419247152002633912475140212974033521770502),(1137,15790975927630359339028),(1139,3137905),(1140,136354073264332),(1148,140202833797270),(1149,887309742778802308),(1153,140204713058524),(1154,136351724003460),(1159,14765072517),(1162,1013431975908974737),(1165,13208440776058102145091),(1166,11437373174605322534943),(1168,950370033166598281),(1178,14765236357),(1183,140754468872411),(1184,711649014467035166),(1186,1148557009375387855),(1189,1153045214363574432),(1190,118207634505758),(1195,8892402629996791210129),(1200,8560280156481953005608),(1202,1035946125218201747),(1203,140204713058509),(1204,314474553264218049226603929629),(1205,14130737419306098114582),(1206,12953297046),(1207,38388006990255492161773599),(1208,9408663734191759048854),(1209,9445602263833949544608),(1210,92368977051688),(1211,1153045214430617760),(1212,93998668456996079970009126),(1213,14020097521897922011165),(1215,990880987457028148),(1217,37783433390982034291671069),(1219,4685968444011913281567),(1220,1013423726283423879),(1221,13208422760010325221414),(1222,37783212016539602115731488),(1223,1013428127752904839),(1224,38387564200847577683779625),(1226,314473646274736963220564008998),(1227,7674566190327676313649),(1228,136354877857879),(1230,14093884496544365289527),(1234,37782510824075525559132180),(1240,122060556394658),(1245,132506655056079),(1246,314473646274736963220765335593),(1247,9408979020803647176866),(1248,121509860581509),(1249,1148541614467727495),(1250,1040449725516660871),(1251,75264524470953386689429556),(1252,96718751479049957876768785),(1253,118209782268051),(1254,14429618309),(1257,14093983877),(1258,584376010969011970168549867573),(1260,132506319429833),(1261,9371954918371362455710),(1266,421969742839352174943318742096617521856516),(1271,17114833145),(1272,123705595445384),(1284,8892344050210917433480),(1286,9445818456959444811983),(1288,108202919607636519910301769),(1289,123708011249797),(1290,9150485869556390854743),(1291,1153054010859167904),(1292,1144032512986611838),(1293,11806479192865823432736),(1294,63473212966837899587181743815665393708),(1296,136349240836228),(1298,287228385538451353318900097044),(1313,111225344855152482161532945),(1320,123615100264526885496700934),(1325,569488085552399661013181997104),(1326,3456759802610970310560007358970267057571020804),(1332,1148524020133937302),(1334,1139548160517578940),(1335,8855477608954727776388),(1336,115461676862963292084027486),(1337,999920074226901139),(1338,1144014920733589556),(1345,11806208974138932191261),(1346,76473782579684604398510133),(1347,104465886789684),(1348,118209782218887),(1349,34894767858756870447681650797276955995298635137068),(1350,14093884498192558907423),(1351,106114818744372),(1352,1148536116574019782),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,314474552489441279634735104029),(1358,86441664369572614550798343),(1359,9408852901320436670624),(1360,1153061708313116883),(1361,1153060609606951132),(1362,549711270910478344306795102350),(1363,544759509646406076895413289100),(1364,13023973324872827199510),(1365,1116968033194614833),(1366,16846127252),(1367,1153060608667254932),(1368,11437373172956055117855),(1369,1153061709319864540),(1370,140202162667679),(1371,3383679),(1372,314474553190408551085338230815),(1374,968384431541878919),(1375,8855437072708851196061),(1376,8597151122782810292276),(1377,3121521),(1378,114855184653668137854009381),(1379,981885336094474395),(1380,1148557009912430812),(1381,1148541614803345601),(1382,123705729663112),(1383,14765670452),(1384,3121473),(1385,141295700901952),(1386,9445881510652964102334),(1387,106113677393950),(1388,675614717339238430),(1389,1148557009912299708),(1390,106115154305160),(1391,1148541614937571521),(1393,140204713124072),(1394,38387453448309597328900127),(1395,77378373745326065200660625),(1398,128105990062120),(1399,1139543212446990532),(1400,1062973770363863209),(1401,314471831225602389870454898708),(1402,15827743316089871400992),(1403,14130642861308592652320),(1404,15348127970173423058976),(1405,869298643609600052),(1406,123709488251039),(1409,999917328266346631),(1410,1148536115969646727),(1411,15237582629113283747895),(1412,2576153250165031468994611160285204),(1413,106113676853276),(1414,2629943),(1415,968387732828618887),(1416,1139534963693428788),(1417,279807698175895001061485166609),(1418,112713432014996),(1419,10920940888539839766533),(1420,309520675531348156986790510623),(1421,8117513240722726240296),(1422,1044956072983724085),(1423,16711753897),(1424,16644218932),(1425,1153060609002799292),(1426,13503584176538181550119),(1427,16712081633),(1428,262470492037476332793191841836),(1430,138551686561864),(1431,7933005284632488460420),(1432,14765711508),(1433,104465886945415),(1434,139654620700759),(1435,716158662347915399),(1436,16979828883),(1437,1044947826982305928),(1438,860288146155643045),(1439,3416373),(1440,9445872508949925167261),(1441,59487313999912299240833095701996822626),(1443,1080969473349263401),(1444,88521222914078),(1445,628941248031114869486241693846),(1446,8264852992934283845665),(1447,309520675531379683284700364822),(1448,3383655),(1449,14093884494344469831742),(1450,314474552489441279634735095837),(1451,1085491220019945617),(1452,1139543211977195725),(1453,1153061707440586911),(1454,123709756727446),(1455,1085478024068276390),(1456,7261734054629726861080875672330310),(1457,37783433282871452972195881),(1458,37783433305389451108974621),(1459,309521886338902304169849552916),(1461,14094508180),(1462,905310946343420049),(1463,1062977070576648398),(1464,132506654711860),(1465,14429167637),(1466,14020390255875379257397),(1467,8302016732800453058632),(1468,2576175539735826751410799137669158),(1470,1121511768553848884),(1471,16980263117),(1472,11437553318590417354790),(1473,38385793119740276106379296),(1474,314474553190408538990710325280),(1475,396186151126750249011279896612),(1476,110511657296005),(1477,116009483796532),(1478,122609976516767),(1479,124258304204964),(1480,1153061707239350462),(1481,129757943185445),(1482,13024081429407973490743),(1483,1153061709319880926),(1484,1148554259388358860),(1485,9150666045428060725301),(1486,14094508165),(1487,115461875015701),(1488,11363716799950899028004),(1489,15938558905564990767164),(1490,1139538264241840329),(1491,11437512784544503603238),(1492,963870386554126469),(1493,13577312602188096593959),(1494,14020097521899197399100),(1495,38388006895662307465281567),(1496,108203399286036679835312198),(1497,123708011348104),(1498,1148554259522396319),(1499,287221736446443471758726266900),(1500,9445818464106941382829),(1501,11437373174605322436639),(1502,37783433354935644281241632),(1503,114852565098911132782436397),(1504,1153060609539670164),(1505,38385793119740276307705888),(1506,277331515939624790701357154348),(1507,11363487112520941248532),(1508,3547447),(1509,1080990367828746281),(1510,138003609215126),(1511,9408879933364500881543),(1512,1144031963700273247),(1513,7748766872050815147554488925798470),(1514,136353804632183),(1515,13614134027244725207072),(1516,139647976980508),(1517,1139542662221324422),(1518,923326994590113926),(1519,900799097895395409),(1520,990895282651799685),(1521,11363757328498919055401),(1524,14093623317),(1525,113810326331526),(1526,2039977),(1527,127558516768901),(1528,314474553190408551085203972127),(1529,2576175535806817837663254319800352),(1530,9408965508355497320607),(1532,1013431426019033128),(1533,4868332964281059952613237246247048),(1534,762637562868388334203147034674),(1535,137454121574547),(1536,14093884494344268242975),(1537,1148548761762881695),(1538,7674566190327676371077),(1539,936859236566360199),(1540,10067542049),(1541,93696104744499372399837215),(1542,14698127508),(1543,14899929238),(1544,38388006895662307666608159),(1545,14020088513050473570349),(1546,936835043887792261),(1547,96718234826099057001496593),(1548,11806353092076122742801),(1549,7084252354570109820981),(1550,76169411045731338307141684),(1552,314474553079800153585719427120),(1553,19647332212727234408218646),(1554,14430011540),(1555,14093884498192089227295),(1556,104465886863507),(1557,9445818464106941358256),(1558,17181909193),(1559,2040009),(1560,77378373754321719448969268),(1561,14093884496544566927454),(1562,2150128559605231334346751075393563),(1563,14130714927699528908848),(1564,2576175540341064627155384631164976),(1565,3137895),(1566,16711950529),(1567,9371891814639795150901),(1568,1144019871287582878),(1569,127558852591782),(1570,1153045214564819104),(1571,11437553330685045162015),(1572,1139548160853287132),(1574,11806479192864413949969),(1575,109413689344135),(1576,68312426258419626032734356),(1577,314470321470415540720478142508),(1578,127008023134343),(1579,67102725648525156399825031),(1581,172884213875445638383925584918761343156265),(1582,11208491143),(1584,14093884498192089145375),(1585,67128407373934418065678652638176313366),(1587,314474552821352054828417941533),(1588,1153045213624926303),(1590,80273342496820),(1591,9445818456958974943392),(1592,389300641935207681905832873525591345864708),(1593,128107198849172),(1594,10738647173),(1595,2040039),(1596,77380144655277889642840224),(1597,140204443664480),(1598,108203030288100962167349295),(1599,968377283910877236),(1600,124257968619629),(1601,1153060609606951100),(1602,15100821661),(1603,14094467124),(1604,2576175539736601708340870654853168),(1606,14430011444),(1607,15101214877),(1608,12282265652),(1609,124257968726189),(1610,72846082535909921343668276),(1611,15385147558008749203492),(1612,100616186880052),(1613,886400735498763035596462563366),(1614,5172564160201938812958670295548046),(1615,14429691997),(1616,8892375591354986168456),(1617,314474553190408551085539557407),(1618,1135012671898640540),(1619,8855337954475728314409),(1620,100617059221556),(1621,2576145825245948775514051426123793),(1622,136902150586440),(1623,963870386419851397),(1624,2576145825245948775514051426197536),(1627,111225861386506744732450857),(1628,945824647734861876),(1631,314474553079777614144219832368),(1632,136354543149262),(1633,716154814057291909),(1634,77380144848943670346965168),(1635,14429610120),(1636,314470925933343368481358725158),(1637,139103322128532),(1638,1139516821281816738),(1639,1135011021691519029),(1640,132506654990534),(1641,1148540514217484384),(1643,314474552120375782775898505247),(1644,100616052662420),(1645,981900731069595794),(1646,14093884498194169970750),(1647,9297978754048064987190),(1648,77380661380303427321823394),(1649,9298194926832661831741),(1650,97020983006032652906577982),(1651,1153060609002799252),(1652,140200014921887),(1653,123709488029855),(1654,7896012694752540540980),(1655,14093884498192089202719),(1656,14093884496544566927422),(1657,7047444454062500708488),(1658,77380661420845722727334094),(1659,2150190453584585897409895756611588),(1660,1153061709319626942),(1661,869296994543485073),(1662,118209782218888),(1663,11806425149670160670752),(1664,8301967182756440096913),(1666,7932901679850289528979),(1667,1396163717401862163),(1668,869287647486574727),(1670,14093884498192558989367),(1671,122060220457095),(1672,7674777890300112208007),(1673,15235530967),(1674,122060220211335),(1675,1148536116574019785),(1676,1117015317564457119),(1677,1148557009375166637),(1678,139104395993248),(1679,2109551357672841570808838131785745),(1680,118211393167519),(1681,14093884491595489198127),(1682,72542965488657643831722130),(1683,2039913),(1684,14765670421),(1685,118211594543127),(1686,1080951331877863556),(1687,1117010915759415428),(1688,1148557009039663292),(1689,69521425950599287018160262),(1690,103366375145524),(1691,33854018585804027250196524),(1693,9298163434072474353694),(1694,11437841578103627202598),(1696,887312490618208308),(1697,69521167673658756302028948),(1698,1080982121559285928),(1699,59847953106111429574983815),(1700,7932955736241568268447),(1701,118207567093831),(1702,314470926191642825358326612016),(1703,131956026753228),(1705,2576175539736011317931827882352669),(1706,62871780364728737918419079),(1707,1148550411231821983),(1708,1008924524165496928),(1710,11843278096073809510408),(1711,257511175503540295367743766536),(1712,1139547610023682263),(1713,9408956502805040406663),(1714,38386973832963681350451231),(1715,1121502422369574964),(1716,1139547059999326365),(1717,2576128491667288936085707345477676),(1718,9150553446643297149060),(1719,15237582613718174720022),(1720,9408924967160811716770),(1721,11843381719552337100862),(1723,1117025213370474697),(1724,123706400735377),(1725,287221736446443472858439221268),(1726,9372080983420290474079),(1727,122408425186410819356295234),(1728,2109551357672841624852033526038545),(1729,1153061706366836799),(1730,8228216240753963761694),(1731,38387195225417763256680495),(1732,999917328669073543),(1733,1085473625552068770),(1735,108202698242201285109932073),(1736,720657309071818768),(1737,2292179711696774801765023678332960),(1738,139103322169477),(1739,1080990367829262441),(1740,13758603412),(1741,255035295425001063863829135382),(1742,1761413),(1744,14093884498194169970782),(1745,15101288649),(1746,1416267480067752096550160367624577235917570077),(1747,11437445232199360462895),(1748,1135017065582436439),(1750,1117012568382750917),(1751,140202431144134),(1752,15385147558008279416877),(1753,123707340349576),(1754,106389051217826614702506001),(1755,1121488672702259240),(1756,140203907670151),(1757,1153045213558153375),(1758,2576175539736601708340871393149008),(1759,549707643026093256057979797638),(1760,16980582625),(1762,118209782218900),(1763,1035941177416278153),(1764,262463237744553761983627837444),(1765,17114800321),(1766,1802373),(1767,100617260531847),(1768,88517128732700),(1769,15089914069593136472110),(1770,136349979156614),(1771,16980582593),(1772,2040049),(1773,118210789040294),(1774,557136191579524261211475681320),(1775,140202431144086),(1776,15101288500),(1777,8486470663288422318214),(1778,2150190453584401461496005454520324),(1779,1148541614937563329),(1780,10671497351),(1781,14093884491596093440062),(1782,131954348261448),(1784,10738630791),(1786,309519165960660268822827368477),(1788,1080951881432449156),(1789,132506990731428),(1790,17114800369),(1791,14093884498192559169598),(1792,6752265023136403062824),(1793,14430027926),(1794,14765596820),(1795,16980582641),(1796,140202162569375),(1797,900825485100638272),(1798,636377956280470972875318091816),(1799,14765711556),(1800,100616925061172),(1801,631425590627289396237514752148),(1802,118211594215559),(1803,5030569957884641269916423288242205),(1804,1135025313731870844),(1805,137454457340082),(1806,14765670533),(1807,1049454174515920948),(1808,1035941177416278183),(1810,631424986754742959874925396127),(1812,1148524020133838998),(1813,2535581007548732775505221023694868),(1814,126035128867268016761905172),(1815,1153045214564941983),(1816,120959769223301),(1817,12617924660),(1818,9445881521099398504670),(1819,17114521759),(1820,13490085940),(1821,100616321081396),(1822,4828269244114166900325524046922763820886802436),(1823,9445881516150522241214),(1824,711647912471830561),(1825,138555176222816),(1826,68010194853064910488985750),(1827,77379554422519023688474774),(1828,106113543618708),(1829,1148557009912316094),(1830,10067443845),(1831,11806353092075787255839),(1832,75264524619575473329963061),(1833,1153061707440677054),(1834,122060220809351),(1835,1080951331676626996),(1836,9445881514501254660255),(1837,9298167939327006965956),(1838,14899929223),(1839,129660762420795607546544150),(1840,13490110597),(1842,118211594543254),(1843,1396180210076278806),(1844,10738704534),(1845,108202919607636518030991401),(1846,8855473093258928529472),(1847,131948911771664),(1848,1139543212446990500),(1849,111225344855152482161532969),(1850,1013429776953188487),(1851,14899929271),(1852,77380587633858430155210914),(1853,115457101809195093984813111),(1854,11363757332347545362452),(1856,16980263069),(1857,16980304029),(1858,14698111124),(1859,8560329692229227577479),(1860,14765711561),(1861,14765711412),(1862,14765596724),(1863,118207835955252),(1864,824246702672322673),(1865,77380661434355418943291554),(1866,11946721332),(1867,100615851221105),(1868,1646739),(1869,8560239617486022017077),(1870,9408852908469007302810),(1871,1013432526134952133),(1872,1153061706366836926),(1873,132506654638189),(1875,1153045214564843713),(1877,111225344864159680946511889),(1878,122060489285767),(1879,1035947774888738918),(1880,783716505988866100),(1881,11363757335096324431892),(1882,96718677764131257546252317),(1883,111225344864159681416273961),(1884,1148522919883980959),(1885,100616455241875),(1886,7084410015748688412725),(1887,1022576860013929463193937829926),(1888,38388006967725399397015572),(1889,68010121084113462272213138),(1890,1121528261563514976),(1891,11806208974137992667153),(1892,140204713017569),(1893,801709457511260212),(1895,118209782030471),(1896,14020088509750999482428),(1897,8855337954478413062225),(1898,2576175538829833561149505236582446),(1899,1085481872896082056),(1900,122060220711095),(1901,67101581527001986645631007),(1903,7708078258839841491549495354630173),(1904,88512699531280),(1905,38388006945207401125904416),(1906,1153060607928950977),(1908,39881687938962269401209586782764712082),(1909,123705863176220),(1910,8707854102473754345525),(1911,15100780691),(1912,140204713124041),(1914,314471831225602389870454767636),(1915,111225344837137533896097839),(1916,139101711081605),(1917,8302016733350611714088),(1918,9445881520549575532763),(1919,111225344864159682556985361),(1920,123707340349588),(1922,96723215910897758081876000),(1923,2535581002713029497046704324870164),(1924,1139542661751562446),(1925,2576175540341064600133235500367910),(1926,136350113390724),(1927,1117016417277452433),(1928,9445881522746920943823),(1929,1117016417612955807),(1930,136350784438409),(1931,13758963869),(1932,14765301893),(1933,132504910110884),(1934,7637744768020833730696),(1935,1117015317967151310),(1936,14094540957),(1937,115457101755155196991250463),(1938,1130507972356915350),(1939,1148554259522642124),(1940,1121528257067221088),(1941,131952066830448),(1942,77077839584549018143350918),(1943,5172633491494854327299237135769750),(1945,9408852909567780593824),(1946,9445818464105330507949),(1947,77380661380295732351074477),(1948,9445818456959310471328),(1949,9150575962989415014534),(1950,11437373174605322559519),(1951,126456051982423),(1952,118208238706836),(1953,11806425167262682431505),(1954,279807093712908628154984661040),(1955,1139547060267884750),(1956,1013420430030053428),(1957,11806776448033617158161),(1958,115457101755155197461012511),(1959,864778549764063296),(1960,314474552821352054828417933341),(1961,7084306410963871440936),(1962,1076464776828543126),(1963,419247152002633912475140212972383449022470),(1964,589388335463103144206827516688267554750470),(1965,140202162643145),(1966,1116979574845399063),(1968,4564012633351515192303627992744078),(1969,1139540462795194525),(1970,7261417109033268289162141384499241),(1971,756683909819277361),(1973,100616052662408),(1974,1116972981668618372),(1975,11437661439067005837365),(1976,8302025738897511932049),(1977,1139532215585407016),(1981,67103020796430335752716433),(1984,4422035766125953499335997233741966),(1985,139104865722574),(1988,950363987262095510),(1989,9371950409823261671582),(1990,89464347903048400192700433),(1991,14631420101),(1993,14093884491596093481054),(1994,123155302629472),(1995,14765744324),(1998,115460348697398782632910958),(1999,77380144857966263838302384),(2000,130307766059156),(2001,139104395993281),(2003,1139521217516265629),(2004,4219253766397522424581977686638737),(2005,515044718533180521813973803150),(2007,1013429777020338381),(2008,9371657643955940237345),(2009,14093884491596093415511),(2011,13960290473),(2012,11843381700307326525471),(2015,141304224686144),(2016,136352864411735),(2017,136354475868247),(2018,702640713217089569),(2019,8264997129567534317598),(2022,1139534415414354126),(2023,120960910508238),(2025,7708078290576763779688409084633108),(2026,2535563671855190644012429787316228),(2028,1013430326641557663),(2029,111225344864155832655675433),(2030,69521167673658756234920070),(2032,1153060607929049303),(2033,8486484173537817460935),(2038,4685909879623765975069),(2039,4686035998006323879967),(2040,37783470270965980770877486),(2042,11806479192865823432752),(2043,314474553079777614144354091049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28040f9c2411785 0xdcc53089e9136a 0xe414d803306e2 0x6d4188809f05ae) (w 0x7241ff81eb03c6 0x6dc7308165195e 0x125c333871d04be 0x1c6407f80e309c2)) (q (w 0x117426e8beb0866 0x124c335865909be 0x24847db84410916 0x181c38a85311d32) (w 0x71c0b985ae813f 0xef409e8dbb154a 0xe0c651829912b6 0x160424b8a7d0e42))) (q (q (w 0xd7c11b8ebe82e7 0x33fc1de813d10a2 0x76c1c0877f12b6 0x295449c85b71fda) (w 0xbb40b988d10b56 0x29dc5008a7f0d5a 0x43c5238a61136a 0x199c32385330e3a)) (q (w 0x3fc0718e0509c2 0x13745f584330e32 0x19ac32c84df08ba 0x3edc220848b0926) (w 0x1c542988e991242 0x6720b9c09f0c0e 0x298453f895b0b92 0xd5c4cc8123046e)))) (q (q (q (w 0x2b741ee82f71cc2 0x27c0b984071bda 0x1c7438a847501c6 0x19ac32385310a5a) (w 0x113c24986590cce 0x10cc07f84dd09be 0x2484245845d17d6 0x110438c8e990c0e)) (q (w 0x5bc0248342813f 0x381407f809f0466 0x125c22e8beb0866 0x199c24587190e3a) (w 0x3a6430389210926 0x4640b040498882 0x14c4024847300b6 0x110424584930cb2))) (q (q (w 0x27e74c86071242 0x11cc02d853d02c1 0x122c24986590a62 0x12430389210882) (w 0x38ac53e41739d32 0x58c0e489b514ee 0x3e4239805b11aa 0x6d61018162833b)) (q (w 0x20f41ad8e7d13d1 0x29542c6855111ca 0x24e453e838f036a 0x1a34351819d1402) (w 0x38144ea82fb01f2 0x301c02d809f02e6 0x19640248cdb08e6 0x124c245866b0cce))))) (q (q (q (q (w 0x1c6438e84411f6e 0x181c49085310a66 0xb9446e40499d32 0x231436e86e30d62) (w 0x154447288e1107a 0x27e3908a6b084e 0x2d9444f87051b1d 0xe3c4f483170fae)) (q (w 0xef46a941738b1a 0x2b7445b803312b6 0x76c783419d94d2 0x5cc0ce8a01036b) (w 0x189c10d82350516 0xe3c2c6809f0d1a 0x24e45308a770e42 0xec4da8a7d14aa))) (q (q (w 0x3a6c21a866b0cce 0x1c7422080f9022e 0x3b0c27589210e32 0x3a6429986070092) (w 0x16ba0b9c531000a 0x2bd447141b7896e 0x256c0e785b90443 0x9262c6838f1e1a)) (q (w 0x227c3828c7d1fe1 0x27a418b87d716ca 0x6d212fc58d071e 0x6720dac58d071e) (w 0x86c11a825f0516 0x280434684570c4e 0x1964530809f02e6 0xe3c2c68249036a)))) (q (q (q (w 0x295449c8a770e42 0x19ac33389b514fa 0x1c742138441065e 0x1427589210e32) (w 0xec70280f90a62 0x3b0c0db87e9086a 0x181c74c85330092 0x35dc25c86a8813f)) (q (w 0x2e3c58f8af1044e 0x12429987190882 0x306464b885282e7 0x28040fb8164833b) (w 0x6764da819d04bf 0x6760ce838304bd 0x2cdc3e184150305 0x29fc21a87890f22))) (q (q (w 0x1aa415a8dbd01fe 0x67410d86270d1a 0x1c84489848d14c2 0x142c26a84d714ee) (w 0x35dc53e8a5509b2 0x2c54617858119b6 0x110404f811305f6 0x13ac49087190e2a)) (q (w 0x14cc30380491d86 0x3204fc1731d32 0x3a6c25b819d89aa 0x27c323832f091e) (w 0x2484299844102e6 0x27e0248e990c0e 0x87c38684bb11ad 0x5ce1988335043a)))))) (q (q (q (q (q (w 0x1f5a12fc2dd1ded 0x336a133c38f0b1a 0x2bc424784b909aa 0x14cc38c84410cde) (w 0x12474c86071242 0x3a6c5d2819c856b 0x29b20cec719091e 0x336c15f84b91dda)) (q (w 0x1db2160c5330e2a 0xf6401e42d79dda 0x2414356895b13d2 0x101c0b08ad31e1a) (w 0x8dc0a0805e85ef 0x207c433826b13d2 0x214442a83bd1526 0x43c5428c190f22))) (q (q (w 0xbbc3a882f71402 0x43e38a843514ee 0x1ab42db8bd70dc1 0x9ac0718a7e84d7) (w 0x764177810f01fe 0x29dc53089131272 0x14c400289b514aa 0x160438c86270436)) (q (w 0x1c5416b85ab0a7a 0x764177826a81c7 0x29dc53089131272 0x3fe00289b514aa) (w 0x16ac0718b970066 0x1c5431382d70b02 0x27a2071c5310e32 0x8dc12083bd06ae)))) (q (q (q (w 0x1c743568ebf0576 0x3d2c569410f956e 0x43c53f8b970f22 0x1b8c46488bf10b6) (w 0x29dc530891305de 0x1a3400289b514aa 0x136c28584d701c6 0x196424182c109b2)) (q (w 0x674323866b0cce 0x1c54220809f0ea2 0x3b0c27589210a62 0x3a6429986070092) (w 0x4bc611409f856a 0x3ae44f4895b0482 0x1e4435d8ad3077a 0x3fc0ec8a7f172e))) (q (q (w 0x1d4458885ab1272 0x298452a80050b02 0x26d453b891305de 0x1e241358a7e81c7) (w 0x2a3c50087c303ba 0x160427580e3036e 0xbbc5308a55000a 0x19644da8a771226)) (q (w 0x135426b848f0c8e 0x336c28484d90a16 0x27c74684b7185e 0x24840248ec3056a) (w 0x1c7438c85330a62 0x3a6422086070e2a 0x39d46888d4e8093 0x236c2208da30b3a))))) (q (q (q (q (w 0x2e7474c888d00ee 0x142c688409f8092 0x122c02b802c81c7 0x43e32c8e86805b) (w 0x122c15f856f036d 0x50c2308b0f0ac2 0x33c140419d80ee 0x16c02e852b02c6)) (q (w 0x3edc24788ad096e 0x67403b866f08c6 0x2e7474c888d013e 0x1104024828711b6) (w 0x29fc5e88b54819f 0x295449c8a7d12b6 0x2be20dbcc2d1096 0x256c13381cf0b72))) (q (q (w 0x9ae52a893914fa 0x110c6f487c3036d 0x14ac6a7856f185e 0x321c26a805b057e) (w 0x27c0ce8077021e 0xa1c5ce8e99111a 0x236c25b84eb0882 0x1d4c13541b78092)) (q (w 0x6d41248a0103fe 0x353c78f8a7d0aea 0x13ac2c082bf0a56 0x24e453b8a55096e) (w 0xa4c64e4249936a 0x280212dcbf504b6 0x2241b983811a62 0x1a3440188c504be)))) (q (q (q (w 0x17ec6c988991126 0x7641778a6b0b72 0x3c3412d805e8113 0x29fc3a2808912b6) (w 0x136426d891301fe 0x132428584d7115a 0x24e44da8249093e 0x19ac52a8a7714c2)) (q (w 0x13ac0db848f0c8e 0x2dac07c8c87084e 0x1403b810f0b02 0x3a64446809f033a) (w 0x12414388db173a 0x17ea02fc0cf0882 0x14140ec834f0a9e 0x90448988411122))) (q (q (w 0x27a40168267062e 0x160407c8add03da 0x7fc016408980ee 0x22413585051226) (w 0xafc53e81b51402 0x298449c8999136a 0x19ac22e8a5514ee 0x33c02f84930916)) (q (w 0x27c087819d000a 0x321c74c888d00ee 0x3e45ce82870882 0x12446d858116d6) (w 0x122403b8432805b 0x214728405f8926 0x10cc5108437091e 0x11046438e990c0e))))))) (q (q (q (q (q (q (w 0xb43338049173a 0x4bc3768e7c8113 0x38a44f483170482 0x81c2dc8a9914fe) (w 0x295448981d912b6 0x2692067c939071e 0xfa40e38a01077a 0x3e44da8163019e)) (q (w 0x266449c8a6114aa 0x71a067ca7d000a 0x28044d2826b077a 0x24e453e80cf16be) (w 0x15c0028c2f14aa 0x165c230805b00ba 0x43c247856f0aea 0x321c04480770026))) (q (q (w 0x16045b580f9050e 0x147c46d84b709d6 0x199c02f85090a46 0x110474c8049173a) (w 0x336a016c02d0c0e 0x38a024c5350a66 0xe0c783405f80e6 0x1de7938f3280e7)) (q (w 0x15443ac86d71761 0x33e68c8abe8113 0x1822071c531191d 0x1e8471f40ff83e2) (w 0x6760248542821f 0xd0a0dac549096a 0x25147b941b7845e 0x3dcc58d41d99022)))) (q (q (q (w 0x157c2f3814f0292 0x3f3a124c5310e62 0x14c42f085e71ee6 0x96c3d5855c84b7) (w 0x9264da85310492 0x247a12dce071369 0x268408e81211fda 0x3d3208ec9b50eee)) (q (w 0x26cc27f812195ee 0x474598825b0b02 0x31dc4d681d50b7e 0x250c4da87771342) (w 0x332a12dc9a70492 0x3c22135c53112ea 0x1e4c31d82879e22 0x26ac12d89b903b2))) (q (q (w 0x26d42988c7704d6 0x9ae77889b484b7 0x9ac4dc811d16d5 0x14c412d85071356) (w 0x3dca08ec2491286 0x3d9c744844100be 0x26ac4dc86ad130e 0x65c283826b1366)) (q (w 0x1ddc4d08c77135a 0x26d408e82491286 0x22c46e9811880bf 0x1b742c088cb1662) (w 0x103417082e90bf6 0x26bc0ea829709fe 0x365c1e689a70ea2 0x23cc42d86ad00be))))) (q (q (q (q (w 0x23c444a88ef118a 0x31dc4d689b31e9a 0x14c408e8e550b62 0x250c4da87771342) (w 0x263c77d41978492 0x14c40cb89ab1ac2 0x26d4703811d136a 0x18ec2f28f08832f)) (q (w 0x17c0cb89b903b2 0x14c463b811d1caa 0x14dc4cf405f936a 0x14c42ae813f1cee) (w 0x17c19d89ab136e 0x173477d411d936a 0x26ac298811d0ba6 0x17e4da805f0676))) (q (q (w 0x20f43a088e51825 0x26d208ec7210e76 0x46421d41978e6a 0x1bec3ac858103b3) (w 0x228433589a71156 0x267447588ed152e 0x1ddc4d0899f02fa 0x1ab439d805f1352)) (q (w 0x9264da8c77135a 0x380212dc9631931 0x143c68086df132e 0xef444381f1016e) (w 0x1a1c3bc8fb311fa 0x2adc46283690572 0x239446c88e110b6 0x16843ac84c9123e)))) (q (q (q (w 0x26844d1858117f2 0x17c4d487290eee 0x31dc4d686ad0e76 0x9ae12d8721136a) (w 0x1ca43bc83bd10e1 0x1ab439d805f1352 0x9244da8c77135a 0x6d43044297832e)) (q (w 0xcd40f88f7101f2 0x22ac755870d11fa 0x2284462866b134e 0x9ac14b88ed11de) (w 0x92412d8721023a 0x26bc35681970c8e 0x268463b89ad1346 0x26d402f89a90eee))) (q (q (w 0x26d43d98e2e832f 0x14340f7860c836b 0x26cc3d981b517f2 0x7620cbc9b5032e) (w 0x65c30f83830b42 0x1d444da87771342 0x65c20189b8832f 0x65e4da820b136a)) (q (w 0x6d61e2812f06c5 0x26e44d985c90b8d 0x1ccc4db879d0f66 0x23f448f83811b82) (w 0x72410081d903f2 0x26a439487771342 0x26d463b89ad00be 0x37720f8c1971286)))))) (q (q (q (q (q (w 0x3d9c7a9861f0a36 0x216c1e68ae5081a 0x17c4d48c2711e6 0x26d43bb89a1136e) (w 0x38344dc89b31db6 0x182c3d4879d0f66 0x1ddc4d081f10c12 0x65c4a189b50be2)) (q (w 0x309c1e6804483e3 0x26e420189b4808b 0x17c4d4861f008a 0x26842d0891f039a) (w 0x167c4db89b50eee 0x65e0cb894303e2 0x26d40cb8db71355 0x26aa0cbc05f1352))) (q (q (w 0xb44d385651b82 0x7c64da805f1352 0x2582124c7331369 0x9242fe85ff0cd6) (w 0x26d40f884871356 0x37419a425b832e 0x155c0ec80470706 0x1c3437d870b177e)) (q (w 0x365c2288a110c6e 0x21d4450825b134e 0x23ac476883d152e 0x26cc6d0873b11e6) (w 0x1ecc70685fd1372 0x121c4d582490f3a 0x65c2d881f1136e 0x268402f89a90e52)))) (q (q (q (w 0x26d463b8777135a 0xf2c69140479346 0x1a14267868680bf 0x31dc16140dd978a) (w 0x2d043c5839e832f 0x3b920ecc5150d3a 0x31dc75741f18f62 0x3e3c252424991d2)) (q (w 0x312438987150e8e 0x7c42cf869710c6 0x96c3d8842e84b7 0x23a212dc1f10b3e) (w 0x1d1c106426b8b9a 0x96c10187b10ed6 0x41c3a4420d8b3e 0x353c0248cfb1996))) (q (q (w 0x37343f385290142 0xe641d58ccd0c1e 0x2c101859f041a 0xb43d881f104b6) (w 0xa3408c84c283e3 0x353a0f8c1f10406 0x2e414d420d8d46 0x23a205cc497004a)) (q (w 0x96e2cf89670fbe 0xb4a146c1ef1a39 0x1e5c76486a31e4e 0x1eb425642978b3e) (w 0xad623a8fc30b3e 0x1a5c55781b51641 0x256c7d18a010b3e 0x7e449c81c9051a))))) (q (q (q (q (w 0x24fc12d8b351a3a 0xaee23a8fc30f5a 0x3c642a488fb0fa9 0x339a160cc910232) (w 0x11d47e1859f0f5a 0x214455b8a708587 0x167c0238ec71892 0xb0c0ab86c70b92)) (q (w 0xaec4f482c10702 0x96c49c8a7f166a 0x256c489893f03f2 0xad43d68d1d1402) (w 0x167c4c98fa3051a 0x298212dc4751f86 0xa5c0558a7f0f9a 0x8044898c1710a2))) (q (q (w 0x3c541de81630392 0x241412d8a771666 0xe0408b81071442 0xb0450081131272) (w 0x3f0c2cf89e90162 0x2ae4c9854b08ea 0x3345e384b11061 0x1fb47a28c0100be)) (q (w 0x140c0358ab7167e 0x214c42b83cd0b92 0x3c144ad891310a2 0xbb40e481ef0402) (w 0x205434a42b5808e 0x1b8c5d5808b0d5a 0x2f1c13780cd1d56 0x2cfc40f87ed118a)))) (q (q (q (w 0x3c14429885510ae 0xe040eb850300d6 0x1dea045c04705da 0x22bc37c83c10b82) (w 0x1ad43598f571062 0xbb41c086e30dc2 0x215c4628851156e 0xaee4298b3f178e)) (q (w 0x92c37c83c10ef5 0x16c402f8bd31eae 0x11dc23d860904de 0x2d44176838109d6) (w 0x215440f8851156e 0x17e4298b3f178e 0xaec25784b10321 0x1ffc462805f0dc6))) (q (q (w 0x287c782885310ae 0xad402382ed14d6 0x64623a8fc30702 0x3c4c0c781670381) (w 0xaec25484af0962 0x17c3ff88c50dc6 0x29ac50f885310ae 0xbb41c084751f86)) (q (w 0x19e47c78b1c80bf 0x6fc0e2814d0af6 0x17c20583bd1ec2 0x7344ad8989015e) (w 0xad404589130322 0xbb414b8a7f166a 0xec05580471736 0x241449c8a210702)))))))) (q (q (q (q (q (q (q (w 0x3e408b8113020e 0xb0412d8a770ea2 0x2c450089930b3e 0x17e23a8fc313d2) (w 0x4f441a819f02b9 0x7240eb895b1226 0x264c2058413079a 0x35e4489408b8a6a)) (q (w 0x2ae17682f1008e 0x2c4500859f0115 0x39144ad408b9996 0x24141de83cd1f1e) (w 0x24e40fc80350816 0x15240588a010116 0x332c29985350b3e 0x264c50a408b9f86))) (q (q (w 0x29820c7c47500be 0x2b9479186ab08d2 0x10d44c4895b039a 0x167c4c98dcd1f1e) (w 0x24e429985350e32 0xb044288ab7031e 0x332c2cf85491326 0x2c4500805f0156)) (q (w 0x3f0c12d8a7713d2 0x139c04e418f88ea 0x1a940fc81a5120a 0xe0454289391b9a) (w 0x28044c982c106e6 0x167c2a489e90162 0x17c66585350e2a 0x22a04ec4751f86)))) (q (q (q (w 0x280402f80ab031e 0x96c53b89e90162 0x17e04e84751f86 0x264c02f829714fd) (w 0x256a02fc4751f86 0x7240f7840f1f72 0x29fc5008df1078e 0x264c21a81f1052e)) (q (w 0x17c29a859f1b9a 0x22e23a8fc31996 0x5ac1c08a151271 0x7c450083730eda) (w 0x167c4c987150a92 0x355204ecfc31996 0x2aac48982011e1e 0x27404582d905e2))) (q (q (w 0x14d4299843511d2 0x29dc4c98ccb01e6 0x37340f88a0104b6 0x22e23a8fc30b3e) (w 0x2843e987470ed9 0x364068851b1e1e 0x1cb40e681b4813b 0x214437c8b068143)) (q (w 0x103477a854f0163 0xc5c1e3872d0332 0x75c6f4891281a3 0xe04050895b01a2) (w 0x44c08389391442 0x29fc04580f91642 0x7c45008dcd052e 0x11d47e1859f00be))))) (q (q (q (q (w 0x19cc3b5405f9326 0x28da045c7451086 0x291a068c1431606 0x126c294416b80be) (w 0x37450e418f893e 0x2adc4c58cf081bb 0xd920c8c6ad16a2 0x86c751419f8632)) (q (w 0x6d65f48758834b 0x87c0b98cf70085 0x1c0c38683190636 0x10e32683350662) (w 0xe5c3ac868f1fa9 0x2a5c1c187210e22 0x1904796864282e7 0x11c1c78042837f))) (q (q (w 0x44c6098f151272 0x57c07c8119020e 0x92e5358a1f02c6 0x8045008eab1225) (w 0x155c091824b0406 0x231445586fb0e16 0x20f454b88751142 0x23cc47588ed11de)) (q (w 0x17c53e873b0f9e 0x1ab459a84510c92 0x92e5238a7f14c2 0xed212dc22b008d) (w 0xa4c3008d4f0b5a 0x33e472585e30516 0x1e4c3a28c77067a 0xa5e2818a428527)))) (q (q (q (w 0xad62e580a70361 0x3a3a15dc1eb1ef5 0x10c41d1839502fe 0x323474582171a82) (w 0x380a160c1191172 0x50c0b082c380a6 0x113416042d78232 0x9e0138c8d05ae)) (q (w 0xd12141c283008d 0xcfa119c1150466 0x8644c242c18e3a 0x41419283408433) (w 0xb865ef8ed285af 0x28da174c0751119 0x2cbc2af42f7805a 0x28840a18993146e))) (q (q (w 0x4e40a18a2085f7 0xc660ff885c8623 0x58402982c10abd 0x64445f42c18286) (w 0x1ab41e382411d6e 0xcbe0168fc28637 0x1c5c19f433b8be2 0xa6c164841c867b)) (q (w 0x84c3cf822f07c2 0xcf4013832f0646 0x38cc1a28213054e 0xa9e22087fc845f) (w 0xbda119c2331bf1 0xdc0138dd700be 0x294c2b28dec8593 0x38cc38e8b7c867b)))))) (q (q (q (q (q (w 0xd862b280268687 0xbda1b2c2411091 0x11a1a1c3610686 0xd4c120836197da) (w 0x293418a88f31792 0x4bc2e48a8d07b2 0x27844a98c77067e 0x9c392834314aa)) (q (w 0xb2411783450066 0x33b419f422f9a6a 0x9c2a58df102be 0x8ca117c22f0406) (w 0x8bc0f6833f064a 0x594014888c845f 0x3f0c01342339be2 0xa9e153822f085a))) (q (q (w 0x1ee44b98323067d 0xd1411782a70406 0x152c71c8154845f 0x85c07042a7804e) (w 0x38e444640e1854e 0x37c47a4815f01c2 0x143c7d540e18406 0x37842a280ed1f1e)) (q (w 0x2bec67d8c3105a2 0x152c0aa801501e2 0x8bc1ca83a3004e 0x56101815f1be2) (w 0x83c18681bd0845 0x80c0af80151cae 0xd246f88086802b 0x54078c2031766)))) (q (q (q (w 0x384078401581c2 0x180c05c8d4e81c3 0x1e4037897f01e6 0x2c0708bb31bc2) (w 0xe8c00a84170f72 0x80c11783950742 0xc4c1a482e8802b 0x2e600a87b91766)) (q (w 0x38600582f315f5 0x9c2a5831302a9 0x3c410b83de81e3 0x8ac07082770846) (w 0xe846f8816502be 0x8bc00a80b90406 0x54399832e802b 0xcbc01340b9804e))) (q (q (w 0x3c6325836481c3 0x28b402382411991 0x293419e802d0452 0x27841ec8c770f6a) (w 0x295401389530b92 0x3820aac0150172 0x55452c81bd8f3e 0x6f20aac0150172)) (q (w 0x27720dec0b9002a 0x2f2c6c88a2f06ca 0xcc06385650daa 0x33b471c8e95010e) (w 0x5940af8ba918da 0xdc11480471be2 0x9c2a581550832 0x5436a87bb18ee))))) (q (q (q (q (w 0x8bc1d281bd0172 0xcf43da832e82ab 0x2e400a802702aa 0x5941a4808682ab) (w 0x10643ec8e571be2 0x2e43da8155045e 0x34b20dec01501c2 0x2e420c8e490006)) (q (w 0x6f40aa8d09045e 0x2e400a80e10f6a 0x566b389c68007 0x5420c81370465) (w 0xf746488733150e 0xc11783a1042e 0x9c2b282f7002b 0x2eca00ac01514aa))) (q (q (w 0x4dc0a0888d02b2 0xc1018217192a 0x54101815f002a 0x5603a80468007) (w 0x24aa001c1190005 0x6ac0c640278aca 0x30ec73540758fb6 0x2e6356864b0f9e)) (q (w 0x312070c5bf1531 0xc0c0c080db09b6 0x31603c81ff0516 0x5563db879f14b1) (w 0x60663b813912c9 0x21f20d5cc3d13c1 0x6f663b813f090a 0x14c44e98e190909)))) (q (q (q (w 0x85470a86da841f 0xd8210bc531028a 0xc10b89eb0e9e 0x2a0439987b514f2) (w 0x25746e58d7d14c6 0x83c7218531037a 0x83e63b8dd70e6a 0x11c6a2874f13d5)) (q (w 0x25746be820f163e 0x2a043da8a79037a 0x14c46e587330e6a 0xc6eb8a631c86) (w 0xb451c420f98ee 0x83c00282298aca 0x28ba107cdd71c86 0x2c5c19b422b8aca))) (q (q (w 0x116418f87f900da 0x2e44bc881b1066 0x109c2b285b71d7e 0x1cec4ca83170e42) (w 0x11c32586ad0482 0x1d645f4833880db 0x15644f0422f8e42 0x3e5213bcc77187a)) (q (w 0x254c66c8f6b060a 0x2b5c61e82a793c2 0x16c413b80050b92 0x83c43587cf077a) (w 0xf94153427797da 0x2b5c61e89e112a6 0x3e47ab42c98b92 0x24bc20a838f02be))))))) (q (q (q (q (q (q (w 0x155c091896d06ba 0x1c2c11b823d0486 0x28b42288a110c6e 0x27845278733005a) (w 0xc1078721084e 0xba607c804285a3 0x1c8c1648c3d05a1 0x23cc41e864b0d5a)) (q (w 0x11c47688a110ea 0x85a13bc27717da 0x85e0a28d45090a 0x1ccc29887350356) (w 0x1b5463b8277000a 0x6f44a941ab97da 0x9de61e85310e6a 0x2ca454b88bf0955))) (q (q (w 0x227c5a882e5110e 0x18dc62d85c50b82 0xb451684510172 0x1c8c39d8427149e) (w 0xb26120864b0d5a 0x2cfc54b81b51cf9 0x15543e741b58e42 0x227c475834f1cd6)) (q (w 0x192c35687231082 0x30f416442d18482 0xf641e88277000a 0x1c840d584cd007a) (w 0x1ab4107873b0006 0x6ae5f680470c96 0x16dc036867d1841 0x253213bc0470c96)))) (q (q (q (w 0x24644b68113139a 0x9dc0028735037a 0x6d41b9841b05b2 0x1ab401e83bd0e76) (w 0x2a5c4bd8b0b0c96 0x2fb402382411822 0x9de00181ab041e 0x2134002868100d9)) (q (w 0x1c8413b852d0a62 0x2fb4391820f0e76 0x1b600183170356 0x14091844f1c05) (w 0x227c168834f1cd6 0xc5c120806d1082 0x1ab4391820f0006 0x1b65f680470c96))) (q (q (w 0x16c42df8559128d 0x1ccc63b821684ef 0xe7210bc7350a62 0x6040a18c25089a) (w 0x248c016896d0226 0x23ac54b897b042e 0x1cd40de82770f9e 0x31dc10c80030a62)) (q (w 0x6ac5f686d5041e 0xb44ee427780da 0xb846538c388593 0xb24016892b1d2e) (w 0x15944758a9712f6 0x9dc00282090b6e 0x11c32581ab00da 0xc39186ad17da))))) (q (q (q (q (w 0x12036c6d5041e 0x1b5410b81ab8aca 0x31dc5178c3d149a 0x12104cbed00da) (w 0x85e2d885b71cee 0x1cd2104c02d0411 0x140dec531037a 0x2adc54a856512aa)) (q (w 0x83c001897b11b2 0xb4517820913c6 0x6aa13bc06d18ee 0x25b40168a2f027e) (w 0x31dc03682771262 0xf644b58a9485a3 0x48c168895505cb 0x83c13b893112da))) (q (q (w 0x278c3938003062e 0x8260368c770412 0x92213bc72712dd 0x30f452642499f5e) (w 0x1b663b806d0412 0x1b463b842d14bd 0x24dc1708a988413 0xc0e481f703fe)) (q (w 0xb46544821483ff 0xf642b289e7000a 0x1c8c63b800312d2 0x25642df81ff0412) (w 0x1b46568475085a 0x5140d541ff841e 0x279c18b82e485e7 0x24dc4b6812305e6)))) (q (q (q (w 0xc216895903fe 0x824391806d195a 0x6f40d541ff841e 0x3b140368cad03fe) (w 0x11a036c06d085a 0x15940aa41ff8cda 0xb451d806d0e66 0x2862104cdcb00da)) (q (w 0xb96298848513a6 0x16342fd82671121 0x3ec42d880f905c2 0xc640b08b2f127a) (w 0x222c701896d181e 0x83c10c80031432 0x1ccc0aa87b5037a 0x1b439a82e5198e))) (q (q (w 0x8240028c771b96 0x7dc43f85ae82ab 0x2e7470e816501da 0x30f41078751022e) (w 0x1439a82e50a62 0x31dc6e5806d0412 0x55653f806d82aa 0x1b470a8e2913d1)) (q (w 0x6f610c839d0286 0x2a641f18e7914f9 0x295428086db06ba 0x24e417d89e91226) (w 0x16c42f689db0af2 0xc72a8e151cca 0xc640de815500da 0x58c0e4820312da)))))) (q (q (q (q (q (w 0x331c10c839d0286 0x234c1ce415590fa 0x31540aa41bd9136 0x1a820aaccc7037a) (w 0x1c1431841bd8f46 0xe441be875902da 0x200c54b8b51031a 0x192444c8891111e)) (q (w 0x1d20b6c58d0da6 0x39f4419883b1526 0x29dc0de80470482 0x3e3c2a08f1f02da) (w 0x29fc6ef8b990952 0x1c841c7858d1532 0x3e40e48003084e 0x256c4b6893902c2))) (q (q (w 0x3154530872b10fa 0x295451b850102aa 0x1b448981630406 0x113c2d881430632) (w 0x3efc49f407589ba 0x9e430e878482db 0x19240238d4d05b2 0x5b453b87670d5a)) (q (w 0x101c2ef8a7f07b2 0x140443e895b0006 0x58c1018a55146e 0x50c18c806d1226) (w 0x12f455941bd8b62 0x6f42f680130f32 0x1d453e8f830a82 0x55443e84dd00ba)))) (q (q (q (w 0x29840a181630406 0x50c701806d18aa 0x1d613f804680bb 0x1760a1805d0ab9) (w 0x5562d385970025 0x375202ec02d00b9 0x6f603681f702d2 0x82634785891b79)) (q (w 0x198a107c64914c1 0x4dc0a0801911f6 0x62172c15904ff 0x2462179c8b303b6) (w 0x23da17dc1db03aa 0x24644a081d700f2 0x6403c88f48607 0x4dc18181cd03a2))) (q (q (w 0x7240af8df102ca 0x46478040198232 0x47c60440198032 0x1bbc13f43038032) (w 0xc0a189c407003e 0x614203801f05ca 0xc4c0ad42e58032 0x47c0e482e5030a)) (q (w 0x7544a040198032 0x39045a642e59166 0x4dc37782e48607 0xb9600c813d0282) (w 0x3f1448581d7125d 0x1e40148ca91d62 0x7c0e4811502b6 0x7e1728019080e))))) (q (q (q (q (w 0x57a08ac11f0fa9 0xbca0adc1c905ca 0x56c08282f39bd2 0x45449781d71216) (w 0xb9400c840712a6 0xbcc7e24115803e 0x6408f810505f6 0xb9408a8c09003e)) (q (w 0x24bc08f815e803f 0xb9400f81cd03aa 0x2dda00cc1c90032 0x17946a7401f8a42) (w 0x19a457741058bbe 0x28841878430822b 0x4547288a2082b7 0x22240ad8437111a))) (q (q (w 0x2c21a815b190e 0xb9633a8046822b 0x3622179c79d1df9 0x135c78f42fb8bce) (w 0xc4e63b8964861f 0x2dd218cc7270f89 0x1c841bd43378d06 0x3be24b80ee867b)) (q (w 0x1d5219fcc7719e9 0x84c08643438e8a 0x84e0058a6e821b 0x1bf21a7c67f0d79) (w 0x19f43424365888a 0x97e325825e86e3 0x3b2a062c0070189 0x19f45e2437b8706)))) (q (q (q (w 0xe4639083ae86fb 0x38b21cac6b51da9 0xf845c843998706 0x260048034873b) (w 0x2d8201ac3830db1 0x1cec15c439f8dfe 0xe860fa84e68573 0x14fa1d1c72317a5)) (q (w 0xaf415b43a58e5a 0x610f8000856f 0x318a15ec7211fa5 0xbf402343af862e) (w 0xbfe17f804685fb 0x11a180c301008d 0xc240234225844a 0xed633b80468613))) (q (q (w 0x11a1dbc669008d 0x197c02343d78cb6 0xc2e185804687bf 0x11a17ac2f5008d) (w 0x204023427584ea 0x21604280468103 0x11a03ec07d008d 0x1c4023407b80f6)) (q (w 0x9ce139804680e3 0x11a126c24d008d 0x89c023425384a6 0x8b61168046844f) (w 0x11a128c251008d 0x9e4023427b84f6 0xa06140804684f3 0x962023c27d008d))))))))) (q (q (q (q (q (q (q (q (w 0x98c12e425984c6 0x8d6131823484bb 0x21a13ec2630cf1 0x19f4545408784c6) (w 0x1894157823484c7 0xb44f942af8c42 0x325c5cf833087c7 0x16043848bfc87ff)) (q (w 0x189c34685510eae 0xffe54b83ff0436 0x38ca12cc2cb04b1 0x1ecc72d42cb8642) (w 0x1d440ad888d0e6e 0x128c24c8435022a 0x19945108c770432 0x272c08ac88d1442))) (q (q (w 0x89c13c415b80fa 0x27e210cc25100e2 0xa6a207cc7700da 0xe8a17ac30105ea) (w 0x28da20ac8f1114a 0x127c24b89931152 0x219c5868e4e882f 0x376a20cc3c505da)) (q (w 0x5846ea846104a2 0x16f220dc085028a 0xb94248441d89e2 0x3aec08a441f810a) (w 0x9ce03e801504e6 0xd32135c5d304d5 0x35a216c3c70e4e 0x8d2217c0db009a)))) (q (q (q (w 0x189c26382ad005e 0x10ce28c86990863 0x18541eb8b93045d 0x1c8439d87570d1a) (w 0x29fc13b8002845f 0x291c4f48a7d12b6 0x9de3db87a50f62 0x45221ac07d1425)) (q (w 0x10de41b81630282 0x10ee21b83050229 0x110e21b80150229 0x31d454481030229) (w 0x5140fb84459b8a 0x15f470a8de288ab 0x393222bc14506ba 0x113c1d1445980fa))) (q (q (w 0x5402e445d8b62 0x11a6040816288c7 0x38c2239c1070229 0x16640bc44779382) (w 0x5e67ad84771b5e 0xe960e483a51691 0x11de09d81350229 0xcaa04cc0990305)) (q (w 0xf542a1417782ee 0x366c0ff41838762 0x242c18182f10e6a 0x35644f08c15078a) (w 0x1b9c26a84e10246 0x29342f28a911cca 0x254c03689f718ee 0xf146bd432b956a))))) (q (q (q (q (w 0xd743c387328907 0x514373855f1c42 0x7243e8448798ee 0x5840b18a57023e) (w 0x1cac03689f713de 0x16b2244cc77149a 0x19c472187450f26 0x29344338a9310a2)) (q (w 0x1ac6af448b98ee 0x122c088890b0606 0x121c4f083c50482 0xcac1f5836105da) (w 0x1b44fb8a4d0c92 0x254c63b863b145a 0x39942434111956a 0x4446fe8a528657))) (q (q (w 0x1e1c687825c8223 0xd6c1ac81ff07ee 0x31dc0a287330e6a 0x12241e28b4887d7) (w 0x121e03689f702c6 0x3824181851312a5 0xc0e030805300de 0x31d408d8c0b1691)) (q (w 0x206c5498303022a 0x1cac243806104de 0x27dc6fe8a5305da 0x31dc526824100da) (w 0x2c34338430394aa 0x46c243c3c51816 0xc0c09f8d5912a6 0x37f4529806d13ee)))) (q (q (q (w 0x9043c98a570e56 0x60452a8c77149a 0x28b46fe8a530c92 0x44438e83eb13c2) (w 0x44652a8c77149a 0x4fc19f842b0f11 0x444399411b8bd2 0x2952088ca5506c2)) (q (w 0x3cba088c111185e 0x3e845644303979a 0x44c7218ae30b56 0x20b409483ae867f) (w 0x154439e868f10d2 0x4a61c187210eb2 0x242a1d7c3bf0001 0x27841538e971d8e))) (q (q (w 0x594030826f0482 0x33fc33881c9077a 0x31dc5268853103a 0x27dc1c182ed0226) (w 0x10e4562448980da 0x217c40f847d1f1a 0xef4153448b80d6 0x33fc3388ec70392)) (q (w 0x242c281848b10aa 0x1c8408989e11d2e 0x2a5c03689f70706 0x113408a448d8912) (w 0x86c4a988cd026a 0x2e842438df102be 0x2a5c2468241074a 0x1c841c18489167e)))))) (q (q (q (q (q (w 0x31dc52684510e52 0x295403689f70226 0x5941a48086874b 0x254c5a48e571be2) (w 0x2345dd43498226 0x10ea244c241078a 0x4341f881370336 0x1f5416586ef1b9e)) (q (w 0x1b41908e3b1c22 0x1c7470f410d8226 0x12240cdc37306f6 0xe941a4810d13c2) (w 0x191c6fe81ff14a6 0x44c03689f71302 0x29340888a3d067e 0x29540168a2d18ee))) (q (q (w 0x150c2b38622821b 0x295408687348223 0x7fe39a8a54821b 0x3f419fc0fb1fa9) (w 0x10c27782430693 0x304c37086370b1e 0x1e441cf86ab0eb2 0x2cfc4288b510e42)) (q (w 0x215c4628853152e 0xcd21bdc72908a2 0x13bc04482430692 0x1b8431b870d09ee) (w 0x21445a887211422 0x23144298a97167e 0xd26394845110ae 0x48c07e80bf02e5)))) (q (q (q (w 0x90c317835d1eae 0x21cc3908381046e 0x1ca44298b3f10a2 0x3f5205fc6af0d62) (w 0xcd43ac80fb0b1e 0x1c34382806500d2 0x1abc05f863504de 0x1ca41bd85b10692)) (q (w 0xbb4390838108a2 0x2a5c59f885116a2 0x1a642a881f10a6 0x27dc0e481cd054d) (w 0x11fc1ac40bf80da 0x1c4c38a871707fe 0x33fc4298069167e 0x283c22b8a3d017e))) (q (q (w 0x31dc5268a4f1302 0xb451687210702 0x31ec399879b14a6 0x1a603689f713c2) (w 0x2fe22682311199 0x1c7429a8dcf0229 0x81c037811482e7 0x185c0af816117fe)) (q (w 0x2fc0b9854511f6 0x2cfc54b804301f2 0xa74428885316a2 0x1e0c1f883f91fea) (w 0xb45168069077a 0x1e6c3908a5305da 0x283c4f0873318f6 0x29343238a4f1302))))) (q (q (q (q (w 0x27dc497838118ee 0x21a034ca5500da 0x4d40af816103d6 0x1340e340bf822a) (w 0x3a1438f832d02c2 0x4ec00781950e96 0x1f441de837a801f 0x12405e81c919fe)) (q (w 0x191c05f800f0e2a 0x1d44120872b0702 0xebc3b4400f85da 0x1f1c1a5831f1b4e) (w 0x1cac41988391526 0x3a024c241062e 0x18442238cd3089a 0x229c4728d8f119a))) (q (q (w 0x3f407d821b1c7a 0x39f45d08be301f2 0x38dc51e84510092 0x28b4529848712a6) (w 0x293c507802d0cca 0x27dc49783810c8e 0x90418b872b00da 0x295463b8a4d00d2)) (q (w 0x3e08681ff0e42 0xa4c1de808d10cd 0xbb451e88cf12a6 0x31dc526838114a6) (w 0x14c4143404d93ee 0x37f42a3804d011b 0x1a40078e430f26 0x24bc0ff8a5500da)))) (q (q (q (w 0x2b046d7400f821a 0x13629881950c76 0x9bc016806b1459 0x242c1b48855103e) (w 0x90424489531cae 0x294c17683890232 0xd5a034c00313ee 0x307465280bd84ba)) (q (w 0x278419082cb1b9e 0x31ec0268a3d00d2 0x37f452686470f26 0x260463b87350e66) (w 0x295408c8003125e 0x363a007c10d001e 0x20f45a888e51da2 0x34f43c8404d9066))) (q (q (w 0x39ac6c786ab0e1a 0x9043958a9316a2 0x2fe1b08a5480d3 0x147406a400f801e) (w 0x4362268c8c81ab 0xf5c30a822d17dd 0x27dc0368a548277 0x157c22780b8838f)) (q (w 0x14c472e814f0b62 0x53e00a8ad88173 0x3e742d882371105 0x1ab45a88ab70ae6) (w 0x1c767805c8463 0x14c44e942878a62 0x274c15d80868527 0xc8625081c4854f))))))) (q (q (q (q (q (q (w 0x138c7cf432d8ac2 0xbe472e85ed0693 0x14c4231434b8d2e 0x37c11a4357800e) (w 0xa0419382f481bf 0xfd448542f59032 0x37440fa837b879a 0x71c0078a59125e)) (q (w 0x10f43338ca0873f 0x37ac6a58570874b 0x349c52a43af956e 0x118e432843687ff) (w 0x64423d881b04dd 0xbb41e382410636 0xddc27b88308323 0x32dc67f82e305b6))) (q (q (w 0x22fc0e4839f0dc2 0x514118816310a2 0x278417686ad0e46 0x29345168a530322) (w 0x381c0078a59038e 0x295463b83ff14ae 0xf0434442db805a 0x24bc64888310702)) (q (w 0x3a5c10d82a1047a 0x11ec485827104de 0x1b847558cb709ee 0x1ab4428881b117e) (w 0x29340c889e105da 0x3c52c81c718ee 0xef411b8fc68543 0x15c418dc6371e46)))) (q (q (q (w 0x11441508b51156e 0x6444f082db147a 0x28b47038a530d5a 0x293439181c7005a) (w 0xffc0078a5918ee 0x29541b08a5514ae 0x3c39781fe85b7 0x1d4452a81c7080e)) (q (w 0x31ca16dc2db03ff 0x1cd408c8c9102e6 0xe7e3b18ace86ef 0x1cd21ffc25b0681) (w 0x1c6415743b5876a 0x11ee2988de2855f 0x22cc073802d0625 0x11fe61282db0526))) (q (q (w 0x11fa027c04f0585 0x5241898e030902 0xb6c149804f1166 0x6cc0738b4a8587) (w 0x39e2988c251c1e 0x356418984811c05 0x13c45982c301ce 0xb6c00789810526)) (q (w 0x56e129815a81cf 0x29520d9c32507fd 0x376452940e781ce 0x2adc18d87cc8527) (w 0x114439281c716a2 0x296435680e7147a 0x1bbc1bb40e7801e 0x294c07382a08587))))) (q (q (q (q (w 0x28b432687330f4e 0x29340ff8a57005a 0x294a073ca5518ee 0x39c4f081911c0e) (w 0x295c0168a2d0c9a 0x295463b8a4d03fe 0x2fc0e3800f14b2 0xd6c59e8280801f)) (q (w 0x93414d40bf86ba 0x25c41f8832706ba 0x6463248f0a81cf 0x5060a081370229) (w 0x71e2a1893502e5 0x31208ec6ad0239 0xca453440918122 0xcf45288494818b))) (q (q (w 0x3120ffc8870d1e 0x2fc03a40c5826e 0xf2c35c8cdc80eb 0x192c12084fa817f) (w 0x11041578540849b 0x135466242818cd6 0x177c2cd82d28543 0x177c1068ab2855f)) (q (w 0x8363b78343057e 0x3400980170229 0x240c2d18593001b 0x174c5064017928a) (w 0x154c16680c085a7 0x208410884670022 0x1bd2060c5d308ca 0xb6e1db869b0602)))) (q (q (q (w 0xc4e2ea89c31a65 0x9b40ab89cd0229 0x131447c85311386 0x26c21982da84db) (w 0x150426381190e32 0x12b47c780f30d32 0x285c0fc85190892 0xb6e32a86ea8137)) (q (w 0x1afc3028bb90589 0xe741f68090858b 0x84c6a785291ca6 0x2c3b98291074e) (w 0x11246a740918baa 0x80c0628a9f0876 0x1092062c30707ce 0x18ec00642918406))) (q (q (w 0x3cda183c3a70ee6 0x1434006431b8a1a 0xf7c18486f31856 0x321a1c6bf0d3e) (w 0x16440064377942e 0x3a9c50b860b0a1a 0xc9c05e439d8406 0x10ec1848d8b000e)) (q (w 0x110a003c8290846 0x2f61018829086a 0xdde637894b06ed 0xe9e2e885db0019) (w 0xf9e15982ab1bf5 0x4521ffc5d90019 0x58a212c01500fa 0x1b3c518427384e6)))))) (q (q (q (q (q (w 0xfe40a8863c8867 0x2cc6a741518bd2 0x2ce21780d9012a 0x2cc28d850f1a9d) (w 0x110e34e800c8167 0x251415781d90019 0x353a0ecc7450f2a 0x4fc0af8ddf17ba)) (q (w 0xabe0058d21160a 0xaf2233c2f11dfd 0x56c03a42bd81f2 0x18542358253028a) (w 0x1464006415b87ae 0x38d438982c50c7e 0x11ae34f87a10baa 0x6fc029805b00e9))) (q (q (w 0x94c30a83d71886 0xfdc7aa86ba80a7 0x78c157405b8516 0x1c542278068837f) (w 0xc0a034c55d0ac2 0x79c2f483ed027e 0x976166825c83cf 0x1e94101845f0121)) (q (w 0x7241de8f2e8123 0x6da145ccff0d12 0x31d421d41b7875a 0x15602a825c855f) (w 0x4f40e28e251e4a 0x19c400c841084bb 0xc0e00189d6859b 0x9663fd8db904b1)))) (q (q (q (w 0x321d6c31717c5 0xe0c13242db85b6 0x1e8434f82da84cb 0xb0463f42db8d7e) (w 0xb0674581190ec6 0x1c6038807b1119 0x45203dc5970019 0x1ce40da41498292)) (q (w 0x128462b846e87af 0x2c1ef846a87db 0x10466ce821287ef 0x59421dc1170229) (w 0x7241278081198e 0x14c408c80ec849f 0xe042b58a5688bf 0xe0c60d446f8706))) (q (q (w 0xbd44e5842488ff 0xb3a129c3df04a6 0xf6c59442cf89fe 0xb747ed42f598a6) (w 0x2c12942dd8d6a 0x26fc4b38b9884a7 0x3bc47443db8016 0x12062238d1887bf)) (q (w 0x14c408381151caa 0x3e3a246cfed12b6 0x12342a0448f9cca 0x29fc2988e1d0a86) (w 0x123a246c93907b6 0x150470e83111bbe 0x125e53f848f8a62 0x113c0d483c719c9))))) (q (q (q (q (w 0xe0473b856113d2 0x45462a8a610902 0x256c6978531020e 0x38742a185411fda) (w 0x24e42468a77092e 0x83c17b44818a62 0x41c62a811485ef 0x150c17b84978a62)) (q (w 0x12042468a771c3a 0x120674185810a62 0x2b2446385df0885 0x3af2221c00b128a) (w 0x1e4c082808b0d4e 0x31dc56488c715b6 0x3bd2045c4430016 0x2c61c081a90162))) (q (q (w 0x22d2221c3610901 0x120c1e2872b0202 0x4063908383062e 0x5e479d8b1511d1) (w 0x2c2988d631a2e 0x123631c89388903 0x160453e84998b1a 0xf7a221c3610886)) (q (w 0x90c0ff43df9376 0x126e089893083ff 0x2462251cdfd0209 0x2f647f78b8d0226) (w 0x383c59884470946 0x402252c00b1362 0x1294246410183aa 0x762246c5810b1a)))) (q (q (q (w 0x1abc45741d98016 0x23141c586e31d6e 0x33fc4298857167e 0x76c1c082ed09fe) (w 0x9045c1438b8c9a 0x1b9c0f989e8894b 0x29fc7f6895b171a 0x287c1c58a7707b6)) (q (w 0xb451b81db0a62 0x29f474189390702 0x125c2c5858514c2 0x387449c854101f2) (w 0x16042988e830a86 0x7ce2468a7d0886 0x29947f68b8d12a9 0x2cc424d8e830116))) (q (q (w 0x31dc20389b11c1e 0x298c2c084ab8016 0x12be0f98c77091a 0x2cb225bcb8d12b1) (w 0x383c2c585850716 0x16045118a791276 0x110451d44bb993e 0x162c2c28e0f0716)) (q (w 0x160449e8a2714f6 0x15a42c5838a8883 0x2e347c7894f1232 0x383c4d882ed0cba) (w 0x380c2308e65084e 0x2cc408381150286 0x2c2c085311c3a 0x24dc7f684b68717)))))))) (q (q (q (q (q (w 0x11044d88e0f0716 0x2c2c084070116 0x110c5b98c9f0976 0xe2e25781f3091a) (w 0xcaa220c1450889 0xcae0a283eb0e3a 0x37640f943eb985e 0x174c74f41f38716)) (q (w 0x2a4c7b783ae8717 0x21441bd4443878e 0x11041188dd103ea 0x1c8c12689e1028a) (w 0x221a1bdc64b030a 0x1c8c6108c3909de 0x146c006448d8d5a 0xf344a344af8a1e))) (q (q (w 0x12de1768ff7197e 0x121e3958241090d 0x2e240b488370229 0x32c41494169810a) (w 0x254c52c81cd079a 0x29342238b8d0946 0x16c4237892f18ee 0x2c4d88e0f06c2)) (q (w 0x24dc12689228527 0xe2e1c58e0e88df 0x12f600584bb9362 0x327c00584bb0525) (w 0x150a149c1f30b02 0x52c22544bb8216 0x23c08a414b9b2a 0x1c40fd8f1d0166)))) (q (q (q (w 0x36c04a800c8167 0x1c40fd8f0f0166 0x2566208ebc80e3 0x2d647f082d30019) (w 0x1eb404d40b38f5a 0x2cc13585cd0ba6 0x2ce10084688137 0x36e2e685d31f99)) (q (w 0x72416c809d1225 0x22fc206840b1d56 0x110c25086ad10a2 0x158453082f7078e) (w 0x50c68a8c5513d2 0x2f6c73b8d95146e 0x29dc1c085310a0e 0x27649c809b01b6))) (q (q (w 0xa4c52a8c9f0b02 0x13447ea40db83e6 0x2adc0d88a9d0efa 0x3f40c38851100a) (w 0xf3458487f701f6 0x16c42eb895b039a 0xe0453581f314aa 0x36c53e858f0e42)) (q (w 0x6c61498c9f1272 0x75c30485251225 0x39dc4f48c670392 0x295453585810362) (w 0x24e406d8a7d03e6 0x9220d8c293193e 0x256c1e68e170e46 0x174c2e685d704d6))))) (q (q (q (q (w 0x319a0fdc5310b62 0x39dc30589e90392 0x29f40d887bd03f6 0x101c2c0877101b6) (w 0x295464f893914d6 0xc4206dc1f30526 0x36c53f88f91b9a 0x16040f9829314aa)) (q (w 0x1ab41de803c81b7 0x4ce1c681328363 0x150c70e835708e5 0x36c50081f38a62) (w 0x6c41f642498b02 0xbec5c68d6d14fe 0xbdc530839303da 0xb414389e914ee))) (q (q (w 0x16fc3a741b1888e 0x29fc569820c8527 0x27a40d8895b0526 0x125c08a8a61050e) (w 0x150c70e8541020e 0x36c50085810a62 0x9240058a7714fa 0xc4473241b194aa)) (q (w 0x38742a08f8f05a7 0x160455187150e8e 0x36c53e81b11f7e 0xbde09c84248363) (w 0x160452a84990361 0x29dc1ca8e6a8363 0x1ee422783d10eae 0x2394305856110ce)))) (q (w 0x20f41c58a9316a2 0x27a439d8e7d1066 0x29841688a7f0c9a 0x45c24b8311060e) (w 0x80c213858101f2 0x161c1c782490e42 0x129c53e8507146e 0x6c60d880db1402))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,1581108),(2,1753174),(3,5192893615154119108661173332230304),(4,66498963746530484617977989),(5,163),(6,14631420108),(7,1835104),(8,123709488152735),(9,119860593524871),(10,9195020328),(11,1148557009375469783),(12,100609676443681),(15,1013429776952729672),(18,515044718053547161499015979150),(19,900805693891338268),(22,201),(25,17047003262),(26,314474553079606475708776751124),(27,16912449588),(30,314470019275912664308439752745),(31,9372081033455855206592),(32,4685909879624235917343),(33,32704533607949322257717609316852706240407930216468),(34,38388006850631809420754975),(35,8560081975006121230376),(36,6267544374017579297857590547357737),(37,129659876868988179732037639),(38,51343966925626357035674394081697914921),(39,14429528199),(41,9408879926766961352744),(42,126455045546025),(45,77078245372369198998896790),(46,7933045813728854990980),(47,139104864624713),(52,8377266582831491193191153260748841),(54,2040001),(56,5030631860934592174129754219356200),(57,309519165370242854677112946708),(58,8560113500202573299752),(59,77078171598917448884560032),(61,139103053660364),(62,9195003944),(64,9731907624),(66,13490004008),(67,7379346223155702169641),(68,4237628892841830226480252541472067797706653756),(69,631425893781104024329617899573),(70,9445881522748598730967),(72,9408920468511134507201),(73,72845455256526777952116878),(74,76773873955544700342730805),(76,477897147109524877472645136517),(77,9335169526510873444567),(78,5132063715993553054950018135892021),(79,16107970761),(80,3210026233041367851037),(85,9150598451847540252721),(88,2576106208443538593015117901963284),(89,123705125642280),(90,596749970605233053198351302801),(92,4361111770523534340076616561385513),(93,69823804974946434722029711),(94,123708011634728),(95,115457101809206639930646575),(96,77380144857963515193516239),(98,1148549861475885239),(103,74962256221648472977432733),(104,1117014767808077896),(105,936836143399403655),(106,72845344589564887233036424),(109,118203741642805),(110,285857938265479719394820416768816452900559477734228012),(111,42207877501359258044382718646785843241),(112,314474552489378214395135647773),(113,15101255837),(114,129660504112334830194294803),(115,9408663730892552978472),(116,1491011),(117,1040451924875559059),(118,14094540948),(119,132506655080653),(120,314474553079777626238512078879),(121,15101173908),(122,116010960257179),(127,8302034753246813479057),(128,309516143240161259941588623388),(130,1148549861341847756),(132,1121520015695740980),(133,131951932645510),(134,14429495348),(135,1148550411231813822),(136,41875550220000402630155324511766085685),(138,9798992004),(140,1220660),(141,77380661420850671200690335),(142,420610109544294033325885302574594197520437),(143,10537312308),(144,21103786600415720133422095515993243679),(147,309071608233921923618160052616493259210473781279735812),(148,2329486769000774954205589980249645365086154984430896513028),(152,11437373169107428777991),(153,11363757328498583478292),(157,15503237160),(160,12282159236),(163,100615985537171),(164,968361341193601156),(165,1139542662221324471),(166,8523251546600273862791),(167,5534631260843413930014),(168,9445881515600095142047),(169,77380144830927622167339181),(170,139103053660295),(172,83022322901044),(173,127008022913064),(180,968384431541952552),(181,139104865665097),(182,139104395944000),(183,129757539770420),(185,116010758865028),(187,7748474770410060284051),(188,9408825884121255657629),(190,38388006967746290789048373),(191,995397782834741403),(192,136903627702419),(193,77077876478037715989012628),(197,1080982121559285920),(199,1080984321119551632),(200,2576175540341064595613143198580774),(201,140204712927451),(202,9298167939327006572692),(203,1121520016971981000),(204,292173496603584993957834391574),(205,8596849339817341198388),(206,120960105152660),(207,130870721258093759498199066),(208,5111711971772292256281481385705525),(209,549711874340248885204465402004),(210,132506654187557),(212,96718751479049958212427805),(213,14362091593),(215,1319590975911280644),(216,9150553416399680086045),(217,81373725884456),(218,126038264890353077132386357),(219,801735851965055028),(220,19948899517284195091136516),(222,968384433756545173),(223,9408920459713430413469),(227,120958561263764),(229,3456759802611396243640586916833859183545827332),(236,9408979020803177259165),(240,1085491219013312672),(242,549700692145365843257385468049),(243,77077876473534115220807837),(244,9445881507354093281437),(248,16980385985),(249,120960709042216),(253,614086269791118139862765019165),(254,8892344059559316570269),(255,230484381442216198711414741526715674851204344075051026),(260,2576175539736601690325922725101645),(261,16711950460),(262,77380661434356520602575010),(263,1117019159009239113),(264,1153054010859307153),(265,1080990919061856388),(266,1035946125218472070),(267,100613837561951),(268,6752301059629600792616),(272,2535541389237231488941044099448852),(273,1315111018065862660),(274,95118829854760),(275,11611185192),(276,138546787393623),(277,1035937872303890519),(278,11074052136),(279,63144577353933200118832843816333361192),(280,8377167535838923441221850459078759),(281,1080954631016841362),(282,774709854475821097),(293,628948501844304988135467237449),(294,38387564200831634094071849),(295,64985592678048826017513505),(296,100616522227752),(297,1085494518219202600),(298,8523265057398753345686),(300,9408924972108479905833),(301,11073388584),(302,5172608729671458778632950497140777),(303,13577312601638340780073),(304,1035927981531652230),(305,4259615217133407037070513422980605916079407148),(306,8782592879058586254662610188673065),(307,15385147560757058314260),(308,14698602655),(309,1117016417613045964),(310,1153061707440644303),(313,1049439329229914152),(314,128104984256552),(315,9482639881463565566110),(316,792724804889280552),(317,1044931881714614312),(318,9150666052579047833641),(319,8301859080971683397660),(320,9187469451135155609641),(321,1044931881580167208),(322,314474553042879622396837797929),(323,118210453495943),(324,589390163516779758046256718972248668733462),(325,3568466361322402275981464315872792101907824681),(326,139104395993247),(328,1153045212618522800),(329,314470925933356861686712442911),(330,77078356138415229255475362),(331,111225344855152481691770897),(332,314474553079777614144354091056),(333,102266259734690),(335,89464532510094128935411720),(336,9445818463005751959728),(337,8080394567646874599564),(339,36890336701615811889476742935470981161),(343,855784545252982930),(346,708140088780875086135868735505),(347,279805884528803071295477833760),(348,945882908765635709908103430191),(349,8191286718314182787217),(350,940927525705171373019988762677),(351,139104328851662),(352,141304224473140),(353,16711606324),(354,5192928283823850728894325843427490),(355,5152281742740121750094793346826382),(356,12214403126),(357,12617965620),(358,792336938111085706143752126505),(359,7464241205069784993407111455580201),(360,1035946125218472096),(361,1117010919182426244),(362,131402243891334),(363,11007057972),(365,1148550411634614478),(366,111225861386500695405223977),(368,1080973871396167761),(369,11806208965891655467037),(370,132506789158952),(372,32704533652867093293764209770469827150526495948841),(377,1148554810285105371),(378,4259615213976105121872004117032728697103548447),(379,118207634546728),(380,1139543209829343394),(382,106114751766568),(383,97318390079528),(384,132503030833192),(385,100059853537332),(386,104465886683271),(387,9408875429215654707393),(388,132504104607784),(389,132503030603816),(391,136354408931537),(392,136353871487108),(393,77077507516134644034158792),(396,11437553313092724973609),(397,77380661380305078199910573),(399,1396163716931960851),(400,569519520833857488646804070550),(401,12550823988),(402,12013690932),(405,1148554808607178935),(406,569519521387264314457717989526),(407,16644833367),(408,1387141674136010772),(409,4828269244114166887945519191159154856819834884),(411,1711473419906539573),(413,16643792983),(414,1387177408666705956),(415,20771337599837721755893946054090997764),(416,97867541938228),(417,77380661380308377942892584),(418,103365100077108),(420,9445818463006825767088),(421,348491351847953542196158111650855280427143),(423,38085258954455229361668140),(424,93696104915636158239940630),(427,118210453102632),(432,2039848),(433,292173496603562474858977927190),(434,1085487370453713029),(436,11806479219254303629329),(437,4503234731599910820776388678795406),(438,100067571884085),(439,124258908332187),(440,4132561606655657492524),(443,1153054010859249824),(444,905311496569012357),(445,37222744988793989450258001342396538921),(446,33853944744784538091667500),(450,76171181955672715442585733),(451,37782916774043986040168465),(453,123710025203927),(456,386275680263920817619081814069),(459,14020088513050138124341),(460,15385147566805177770004),(461,77075441242078467832651828),(462,1153054010859307201),(463,1157564206549540916),(464,63776814436899185663033489),(465,945894393560867997995703713862),(466,132504910110856),(467,9445746398264686805151),(468,9335137974920974434463),(470,11363757329598632009769),(471,1022603457747123634779745738814),(472,1148544913002610895),(473,5152281742740121736583994464714894),(474,16711753768),(475,16175145000),(477,9298010295745312423989),(490,131956228079773),(491,126039777906174738909552693),(493,9408979024653212942551),(494,869299743725289634),(495,1117025214242963671),(496,1148524020670759074),(497,12885491776),(499,132506654843053),(500,106113543618696),(501,140204444410039),(503,860288145685758111),(504,1148522920622260386),(505,215421213909605466986906886161),(506,11806208975237504294929),(507,9408924972110761877544),(509,1148555357825917087),(510,1842008532686258180),(511,1148541615004664012),(512,1720444884026351671),(513,17114800353),(514,1144019320927789214),(519,16710942784),(520,131956899299543),(522,129359748680723983330164806),(523,9150584977888606601288),(524,279805582297312133344009723935),(525,9150553444993023057960),(526,106389641527147772424486943),(527,1085481872896081960),(528,77077913299456171521073309),(530,9799016488),(531,67),(532,262474421489161483201370275844),(533,131406069620886),(534,11437553318590417354774),(535,7674638256168252833927),(536,584376010969011970168548925481),(537,13577884612119143186529),(538,123708011225128),(539,100616052473988),(541,10000416902),(544,118209782218909),(545,8377167518912596803964546518016053),(546,968374535937302678),(548,15101173893),(549,139103322169494),(554,118210453495965),(555,1035946125218529463),(556,10067419176),(558,945894397103030182360946376807),(559,14430085172),(561,12282232968),(563,111225344864159682557124625),(565,77077913376038260135616674),(566,9408924972110023606472),(567,4868228962203493682039162933682204),(568,1035945575462789254),(571,10671546500),(572,314474553190408538990575878175),(573,1035946125218201734),(575,864776898751209525),(576,77078171670981640730517661),(577,287221736372633977464543240212),(578,8597218684474540343433),(579,309519165776071225399040090143),(580,279805581928377254618731978783),(581,38459999175325036611278088361125950218423849263121),(582,1416267480067610104824027446399264823448043566),(583,140204377342167),(586,15053020595190753755202),(587,127008022634628),(589,126453837250588),(590,932334193106534532),(592,126457260597391),(593,1148554809144172748),(594,314467902216688642325435719712),(595,139103322169537),(597,626472923628209152198772793397),(598,1153054010859290769),(599,123709689569425),(601,1052281677784264068520481103889),(603,3691789775305025165071558646399017),(605,1080984870942122118),(606,15101296855),(614,4686022490505305563183),(617,128452427041132916653998094),(633,3568263527607189246879915393821370851401130001),(634,122060220588179),(637,314470925970277376929588224038),(643,15101255881),(651,7564070402610823307400),(669,292173496529775498564542390301),(689,8191322758108935544991),(691,5111761502976050173704969630416949),(697,7748766888976957276835357435682910),(699,76775054655261157344133270),(705,20771337609745775615891122542405337132),(714,1117016417478754461),(729,21103644608692609047026881622398394412),(733,111225787599515054718165033),(737,8214655695967844510660144619077663),(744,1153045214363123871),(757,77076658808251026444042385),(777,138554573168781),(790,64987179291709346206105745),(796,14765711517),(797,1148544363515273416),(808,77078245304819051872379030),(809,314474552489409746191140593681),(811,1040449724375883889),(814,38387564200849226951163935),(816,9298167939327006572677),(817,15101100189),(824,96718677764131257546350633),(829,14093884496543895789647),(836,11806425149670295044137),(837,38388006850631808145678353),(841,9150670551779823460556),(869,9408965504507206557855),(870,1148554256703455284),(872,3164365417335621246404594833367072),(891,314474552710815711071929016361),(896,1148541614803255489),(899,139104932864148),(929,314474552304843223513463783446),(941,614090803742624649063888879749),(943,8032775075259130361906439567818796),(948,89464680079549716725309476),(954,389300641935232441916208542080267184160785),(995,3481897),(996,120410952949910),(997,1787965337157812228),(999,14093884498193834369118),(1000,309520675531379683284700413984),(1001,130302598029444),(1003,15385147558008749203476),(1005,3514653),(1006,11843318661460032880688),(1007,1148550411231920335),(1008,1769972931565568044),(1009,292173496529775496914805170198),(1010,15101255839),(1011,140754468610253),(1013,3318031),(1014,3481873),(1016,126035017979635242799349786),(1017,41875144485144063628145144922815725621),(1018,1153045212618539184),(1024,14430027923),(1027,3514655),(1028,3547423),(1031,1071984270166999175),(1039,3449129),(1040,72846562295392469364818062),(1043,10738647187),(1044,12282232979),(1045,1783483730447679532),(1047,1819512527466643500),(1051,10738622600),(1054,3547445),(1055,2548009),(1063,87421308928054),(1069,3547457),(1071,3449161),(1072,3481929),(1075,11437445230550093045801),(1076,14610298737421724516418),(1077,14093884498193834369086),(1078,126035017979635242799374362),(1079,123709487816756),(1081,3383639),(1083,103669226418631032005124134),(1085,3023159),(1088,900800198816596040),(1091,309519165997544756919495245870),(1094,131951194325124),(1098,3514721),(1102,106692389562949135944310825),(1104,3449191),(1105,3481959),(1109,108203546837467422681391177),(1110,1135030266232430748),(1114,37781330218939061262123040),(1116,118210453299348),(1121,13614165527149926465544),(1122,3481969),(1126,114855184725738376880095292),(1127,26296534901074886576562205),(1131,419247152002633912475140212974032112369668),(1137,15790975927630359339028),(1139,3137905),(1140,136354073264332),(1148,140202833797270),(1153,140204713058524),(1154,136351724003460),(1159,14765072517),(1162,1013431975908974737),(1165,13208440776058102145091),(1166,11437373174605322534943),(1178,14765236357),(1186,1148557009375387855),(1195,8892402629996791210129),(1204,314474553264218049226603929629),(1206,12953297046),(1207,38388006990255492161773599),(1211,1153045214430617760),(1213,14020097521897922011165),(1215,990880987457028148),(1217,37783433390982034291671069),(1219,4685968444011913281567),(1220,1013423726283423879),(1222,37783212016539602115731488),(1224,38387564200847577683779625),(1226,314473646274736963220564008998),(1234,37782510824075525559132180),(1240,122060556394658),(1246,314473646274736963220765335593),(1250,1040449725516660871),(1252,96718751479049957876768785),(1254,14429618309),(1257,14093983877),(1260,132506319429833),(1261,9371954918371362455710),(1266,421969742839352174943318742096617521856516),(1271,17114833145),(1272,123705595445384),(1284,8892344050210917433480),(1291,1153054010859167904),(1293,11806479192865823432736),(1296,136349240836228),(1298,287228385538451353318900097044),(1325,569488085552399661013181997104),(1326,3456759802610970310560007358970267057571020804),(1337,999920074226901139),(1338,1144014920733589556),(1345,11806208974138932191261),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,314474552489441279634735104029),(1360,1153061708313116883),(1363,544759509646406076895413289100),(1364,13023973324872827199510),(1365,1116968033194614833),(1366,16846127252),(1367,1153060608667254932),(1368,11437373172956055117855),(1370,140202162667679),(1371,3383679),(1372,314474553190408551085338230815),(1374,968384431541878919),(1377,3121521),(1379,981885336094474395),(1381,1148541614803345601),(1382,123705729663112),(1383,14765670452),(1384,3121473),(1385,141295700901952),(1386,9445881510652964102334),(1391,1148541614937571521),(1395,77378373745326065200660625),(1398,128105990062120),(1401,314471831225602389870454898708),(1402,15827743316089871400992),(1406,123709488251039),(1417,279807698175895001061485166609),(1420,309520675531348156986790510623),(1425,1153060609002799292),(1426,13503584176538181550119),(1427,16712081633),(1428,262470492037476332793191841836),(1431,7933005284632488460420),(1432,14765711508),(1434,139654620700759),(1436,16979828883),(1437,1044947826982305928),(1439,3416373),(1441,59487313999912299240833095701996822626),(1443,1080969473349263401),(1447,309520675531379683284700364822),(1448,3383655),(1449,14093884494344469831742),(1451,1085491220019945617),(1453,1153061707440586911),(1454,123709756727446),(1457,37783433282871452972195881),(1459,309521886338902304169849552916),(1462,905310946343420049),(1463,1062977070576648398),(1464,132506654711860),(1468,2576175539735826751410799137669158),(1471,16980263117),(1472,11437553318590417354790),(1473,38385793119740276106379296),(1474,314474553190408538990710325280),(1475,396186151126750249011279896612),(1476,110511657296005),(1477,116009483796532),(1478,122609976516767),(1482,13024081429407973490743),(1484,1148554259388358860),(1488,11363716799950899028004),(1489,15938558905564990767164),(1491,11437512784544503603238),(1494,14020097521899197399100),(1495,38388006895662307465281567),(1497,123708011348104),(1498,1148554259522396319),(1499,287221736446443471758726266900),(1500,9445818464106941382829),(1501,11437373174605322436639),(1502,37783433354935644281241632),(1503,114852565098911132782436397),(1504,1153060609539670164),(1508,3547447),(1509,1080990367828746281),(1511,9408879933364500881543),(1514,136353804632183),(1517,1139542662221324422),(1519,900799097895395409),(1520,990895282651799685),(1521,11363757328498919055401),(1525,113810326331526),(1528,314474553190408551085203972127),(1529,2576175535806817837663254319800352),(1530,9408965508355497320607),(1533,4868332964281059952613237246247048),(1535,137454121574547),(1537,1148548761762881695),(1538,7674566190327676371077),(1541,93696104744499372399837215),(1542,14698127508),(1543,14899929238),(1545,14020088513050473570349),(1547,96718234826099057001496593),(1548,11806353092076122742801),(1555,14093884498192089227295),(1556,104465886863507),(1557,9445818464106941358256),(1561,14093884496544566927454),(1562,2150128559605231334346751075393563),(1563,14130714927699528908848),(1566,16711950529),(1567,9371891814639795150901),(1570,1153045214564819104),(1571,11437553330685045162015),(1574,11806479192864413949969),(1575,109413689344135),(1576,68312426258419626032734356),(1578,127008023134343),(1581,172884213875445638383925584918761343156265),(1582,11208491143),(1584,14093884498192089145375),(1587,314474552821352054828417941533),(1588,1153045213624926303),(1591,9445818456958974943392),(1592,389300641935207681905832873525591345864708),(1594,10738647173),(1595,2040039),(1596,77380144655277889642840224),(1600,124257968619629),(1601,1153060609606951100),(1602,15100821661),(1603,14094467124),(1604,2576175539736601708340870654853168),(1606,14430011444),(1609,124257968726189),(1613,886400735498763035596462563366),(1615,14429691997),(1617,314474553190408551085539557407),(1621,2576145825245948775514051426123793),(1624,2576145825245948775514051426197536),(1627,111225861386506744732450857),(1628,945824647734861876),(1632,136354543149262),(1633,716154814057291909),(1637,139103322128532),(1639,1135011021691519029),(1640,132506654990534),(1643,314474552120375782775898505247),(1644,100616052662420),(1646,14093884498194169970750),(1647,9297978754048064987190),(1648,77380661380303427321823394),(1649,9298194926832661831741),(1652,140200014921887),(1653,123709488029855),(1655,14093884498192089202719),(1657,7047444454062500708488),(1662,118209782218888),(1663,11806425149670160670752),(1664,8301967182756440096913),(1666,7932901679850289528979),(1667,1396163717401862163),(1670,14093884498192558989367),(1673,15235530967),(1676,1117015317564457119),(1677,1148557009375166637),(1678,139104395993248),(1679,2109551357672841570808838131785745),(1680,118211393167519),(1682,72542965488657643831722130),(1684,14765670421),(1685,118211594543127),(1691,33854018585804027250196524),(1693,9298163434072474353694),(1697,69521167673658756302028948),(1699,59847953106111429574983815),(1700,7932955736241568268447),(1702,314470926191642825358326612016),(1707,1148550411231821983),(1710,11843278096073809510408),(1714,38386973832963681350451231),(1716,1139547059999326365),(1717,2576128491667288936085707345477676),(1718,9150553446643297149060),(1719,15237582613718174720022),(1720,9408924967160811716770),(1721,11843381719552337100862),(1723,1117025213370474697),(1727,122408425186410819356295234),(1728,2109551357672841624852033526038545),(1729,1153061706366836799),(1730,8228216240753963761694),(1731,38387195225417763256680495),(1733,1085473625552068770),(1735,108202698242201285109932073),(1736,720657309071818768),(1740,13758603412),(1742,1761413),(1746,1416267480067752096550160367624577235917570077),(1748,1135017065582436439),(1750,1117012568382750917),(1752,15385147558008279416877),(1753,123707340349576),(1754,106389051217826614702506001),(1759,549707643026093256057979797638),(1760,16980582625),(1762,118209782218900),(1763,1035941177416278153),(1764,262463237744553761983627837444),(1766,1802373),(1770,136349979156614),(1772,2040049),(1775,140202431144086),(1776,15101288500),(1778,2150190453584401461496005454520324),(1779,1148541614937563329),(1780,10671497351),(1784,10738630791),(1786,309519165960660268822827368477),(1789,132506990731428),(1791,14093884498192559169598),(1793,14430027926),(1795,16980582641),(1797,900825485100638272),(1799,14765711556),(1801,631425590627289396237514752148),(1802,118211594215559),(1805,137454457340082),(1806,14765670533),(1810,631424986754742959874925396127),(1816,120959769223301),(1818,9445881521099398504670),(1819,17114521759),(1822,4828269244114166900325524046922763820886802436),(1825,138555176222816),(1826,68010194853064910488985750),(1827,77379554422519023688474774),(1831,11806353092075787255839),(1834,122060220809351),(1835,1080951331676626996),(1836,9445881514501254660255),(1838,14899929223),(1839,129660762420795607546544150),(1842,118211594543254),(1843,1396180210076278806),(1844,10738704534),(1845,108202919607636518030991401),(1846,8855473093258928529472),(1847,131948911771664),(1848,1139543212446990500),(1849,111225344855152482161532969),(1851,14899929271),(1853,115457101809195093984813111),(1854,11363757332347545362452),(1856,16980263069),(1857,16980304029),(1858,14698111124),(1861,14765711412),(1864,824246702672322673),(1865,77380661434355418943291554),(1867,100615851221105),(1870,9408852908469007302810),(1872,1153061706366836926),(1875,1153045214564843713),(1878,122060489285767),(1881,11363757335096324431892),(1882,96718677764131257546252317),(1883,111225344864159681416273961),(1884,1148522919883980959),(1887,1022576860013929463193937829926),(1888,38388006967725399397015572),(1892,140204713017569),(1899,1085481872896082056),(1900,122060220711095),(1903,7708078258839841491549495354630173),(1904,88512699531280),(1905,38388006945207401125904416),(1908,39881687938962269401209586782764712082),(1909,123705863176220),(1911,15100780691),(1916,139101711081605),(1920,123707340349588),(1923,2535581002713029497046704324870164),(1924,1139542661751562446),(1926,136350113390724),(1927,1117016417277452433),(1929,1117016417612955807),(1931,13758963869),(1933,132504910110884),(1934,7637744768020833730696),(1936,14094540957),(1937,115457101755155196991250463),(1939,1148554259522642124),(1940,1121528257067221088),(1941,131952066830448),(1946,9445818464105330507949),(1948,9445818456959310471328),(1950,11437373174605322559519),(1951,126456051982423),(1952,118208238706836),(1953,11806425167262682431505),(1955,1139547060267884750),(1959,864778549764063296),(1960,314474552821352054828417933341),(1963,419247152002633912475140212972383449022470),(1964,589388335463103144206827516688267554750470),(1965,140202162643145),(1966,1116979574845399063),(1969,1139540462795194525),(1970,7261417109033268289162141384499241),(1973,100616052662408),(1974,1116972981668618372),(1984,4422035766125953499335997233741966),(1985,139104865722574),(1988,950363987262095510),(1989,9371950409823261671582),(1990,89464347903048400192700433),(1991,14631420101),(1993,14093884491596093481054),(1995,14765744324),(2003,1139521217516265629),(2004,4219253766397522424581977686638737),(2009,14093884491596093415511),(2015,141304224686144),(2016,136352864411735),(2017,136354475868247),(2023,120960910508238),(2028,1013430326641557663),(2029,111225344864155832655675433),(2030,69521167673658756234920070),(2033,8486484173537817460935),(2038,4685909879623765975069),(2039,4686035998006323879967),(2040,37783470270965980770877486),(2042,11806479192865823432752),(2043,314474553079777614144354091049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a124c7b906ed 0x6c62c085310362 0x6c60d88c9f1271 0x25422b42fb86c2) (w 0x1d1c149876d13ae 0x2e3430c8f091292 0x31dc39a8dd913fe 0x281470789b1081e)) (q (w 0x1184732806d0116 0x387408a81431c06 0x2c59881070a62 0x24942c68a030117) (w 0x1b406d89f70b02 0x160431c82fb0362 0x36c2c084bc81b7 0x6c65c6895a81b7))) (q (q (w 0xbee2d485990019 0x3d6c0bc85a90019 0xf6a0bcc00b0902 0xf6a1bbc9451f06) (w 0xd242ad438d8b56 0x320c6b487150542 0xeac34b82f91646 0x1541af43498016)) (q (w 0x15625085630e3a 0xa6a1afc00b07c1 0x2c1f8429b8016 0xe560058c788727) (w 0x12721d5c00b15cd 0x2c6b843db8016 0xfb60058d8a87c3 0x68a1f8c00b1d25)))) (q (q (q (w 0x2c1ee41a38016 0xfbe00583ee87bb 0x7921cdc00b0735 0x2c14a41e58016) (w 0x102e0058fa6852b 0x7f212ac00b04a9 0x2c07541fd8016 0x10360058eb881d7)) (q (w 0x2faa17cc00b05f1 0x2c67044618016 0x11ce005862c88d3 0x25fa1d0c00b0741) (w 0x2c1d444818016 0x12660058c848753 0x9fa24ec00b165d 0x2c106427f8016))) (q (q (w 0x10860058420841b 0xb12003c00b000d 0x2c23542c58016 0xd2e005834a88d7) (w 0x16a073c00b01cd 0xb544ab400b8016 0xac4159842f01ae 0xeac21183e507ba)) (q (w 0x16e3dc8525040a 0x118429889cd05a5 0x28040f98357057e 0x9044618fda81af) (w 0x3f3a0f9c64f0d5a 0x14c473287c9057e 0x452158c13f040b 0x17b46e682b381d6))))) (q (q (q (q (w 0x2714732855d057e 0x2e542fd42d58a62 0xa4c53082d5039e 0xac44ad85bf07b2) (w 0x1dc451b84ff01b6 0x8521d5ca7714aa 0x514143820505aa 0xb563b883ab13d2)) (q (w 0xb7618c887b05b9 0x83202ac0550389 0x35c16a8a7f15a6 0x35e50089390ea2) (w 0x22e4106c1070849 0xc4216ac13f07d2 0x14c423d863b0cc2 0xc4424b8e128633))) (q (q (w 0x14c418c813b0757 0x93c0708a7f0847 0x24e41ab82d512b6 0x295453e8a3709fe) (w 0x93e06b8a0114ee 0x21ac33d85b313d1 0x298416882091866 0x28dc27f8a1f14d6)) (q (w 0x3e40ca42d18e76 0x7b432b82d085ab 0x25ec46c8ab70e42 0xb4652a8a7d1272) (w 0xb42070c1cf01c1 0x238446285bb0c9e 0x29f4070895b12f6 0x24e452a8a3709fe)))) (q (q (q (w 0x3e42d8822081c3 0x18ec18c81951caa 0x14c453e838f01b6 0x295471b895b039e) (w 0x36741d541959272 0x295427f8531032a 0x93c0708a7f146e 0x35e5008a7701ae)) (q (w 0x17ea070c231117d 0xb406b4195913a 0x110c42881a881af 0x85c2fd41cf8702) (w 0x73c4f48231111e 0x3fb4391895b027e 0x298427f81db01b6 0x34ac3f141cf841e))) (q (q (w 0x38dc247895b057e 0x1cac18b83810a62 0x123c7328154842f 0x27a40a28531042a) (w 0x29840e78a7f042e 0x85e53b8a55146e 0x49407e873f1b91 0x120c4c18247056e)) (q (w 0x76c1e2853b0fc6 0x1cac18b87210702 0x88471b895a8443 0x287c53580db131a) (w 0x83c530893903b6 0x862110ca7d0e42 0x5421b820705fe 0x5440a2821508b2)))))) (q (q (q (q (q (w 0x8844f4814501ce 0x73c53f82170f86 0x28dc06b8939080e 0x27a20a8ca5514ee) (w 0x38dc73b895b0832 0xb3c2fd8a7f0b62 0x215c42c88c5112a 0x83c0a882ed0826)) (q (w 0xe040ed80db14c2 0x28dc27f80d71272 0x29f20a8ca5514ee 0x3fb4633895b0562) (w 0xafa0e7c1db14d6 0x85e298848f0762 0x85c2988c550845 0x35c49c81cf14fe))) (q (q (w 0x27a20e7c15114aa 0x56e0a881cf02b6 0x22542fd85b10821 0x56c176841310b2) (w 0x36c51b84ff02a2 0x24e41c081db14ee 0x105a06bca5501ae 0xb406b41518bca)) (q (w 0x4409f832081af 0x115c4f483d912b6 0x21ac3e783bd0b62 0x1cec3ac88d9156e) (w 0x36c530830714fe 0x129c53e87210406 0x3cc13582128023 0xe3c73e80f91b3a)))) (q (q (q (w 0x371463a849682b7 0x20f40ad89e9028a 0x29fc39d875911ca 0x1c841c780110122) (w 0x2804253820314fa 0x272008ca7701b6 0x29dc0be8a7d0b3e 0x1f8c4ad409181ae)) (q (w 0xe0447c8e370246 0x29843958011062e 0x35c008809114fe 0x1b82048ca611272) (w 0x386356872301c2 0x29f45ed81430895 0x2a0c4298b3f02b6 0x27a404887e512b6))) (q (q (w 0x24e406b80110702 0x7ec0a58a7c8123 0x152008c0111cee 0x5145ae81ef06d6) (w 0x52e76c84a109ea 0x24449c801101ad 0x51447c80d68023 0x4453f40918122)) (q (w 0x4606b85070122 0x24600881ed0751 0x10ac2b0830f0de1 0x118418882a1155e) (w 0xd2c6ce82f90d2e 0x5b45bf88e90122 0x1dc450080111f7e 0x22b46e340918a62))))) (q (q (q (q (w 0x3b42a1815d1ada 0x7b473e80f91b3a 0x2adc54a895b027e 0x25ec47288d9107a) (w 0x14c40488a7d071e 0x27a452a8a011272 0xc64027805c8123 0x441bb85311b3a)) (q (w 0x1760488a7f1402 0x9ec141801504c1 0xf7c6ce82b28123 0x4406bc53118aa) (w 0x85202ec05d02b7 0x1740ad816d850e 0x80c124405d9402 0x1760088a0100ba))) (q (q (w 0x16c410d8d131ce1 0x2cfc0ed80b10662 0x73e1c081a910a6 0xc5c07d80fd13c9) (w 0x7ec1db81ce83f7 0x2e0c42882471526 0x29fc7f683c70352 0x4450f854b06ee)) (q (w 0x76c39583170702 0x36c46e441cf9272 0x91442980fd0e7e 0x120c4c1812b024a) (w 0xf143f1853b1506 0x319c53f8e3712b6 0x287c53580db0e42 0x76c39583170702)))) (q (q (q (w 0x73c2528a7e842f 0x4410b8a7d06ee 0x24e40ed83170702 0x27453f41cf80ba) (w 0x27600880170b3e 0x2f2441e81fb1d65 0x2de40e688e5048e 0xe041e38c67175a)) (q (w 0x7ee390872b062e 0x29fc3d0826d0625 0x14c404e8a7d03f6 0x287c53580db0a96) (w 0x295402e80111272 0x6c20e7ca61039e 0x55453f85411fda 0x24e402e801106ee))) (q (q (w 0x7ac7c041558a62 0x1f241de89131a92 0x2a644ad89690a02 0x76c51b8fed0e46) (w 0x15c70a805d1272 0x55453e85b11c06 0x39dc0a285311cca 0x29840e789e9042a)) (q (w 0xc0404b80d48363 0x51467e80e7040e 0xb8c2768c3481ab 0x214c1e4818d0bf6) (w 0x99c4d287db112a 0xb540ed838111c6 0x2e644ad84a901aa 0x6c453f8e370c76))))))) (q (q (q (q (q (q (w 0x15c2d8815514fa 0x39dc7018e65009e 0x29ac06d8531042a 0x28dc0088939143e) (w 0x27a40a2805d080e 0x320a027ca55039e 0x1c5438e8359012a 0x3d1c6378e6503de)) (q (w 0x443d680170136 0x13c0a2805d080e 0x29fa00bc1cf13d2 0x33ac47c895b08f2) (w 0x29f4390814501b6 0x2cc48981d7002e 0x51449c805d0702 0x5e02781cf13d2))) (q (q (w 0x256a027c15b009d 0x27457e8a7d1ea2 0x17449c8a6b0a62 0xfdc53f825313d2) (w 0x5e008804f002e 0x7341e687211709 0x2744ad8a7f14fa 0xe0406d8ceb11f2)) (q (w 0x51402e804f1272 0x2760e7805793d2 0x26c7a386c10181 0x27402780110f5a) (w 0x1b5414280568137 0x18ac02e80170022 0x5e04d8a7d013a 0x5c53f865508d5)))) (q (q (q (w 0xb4008804f013a 0x3c6c03f80de8023 0x59200bc667074a 0x7dc0898e6905ee) (w 0x7ca027ca010022 0x4202bc06b05de 0x77c0ca405d9d06 0x1f84417880b1afe)) (q (w 0x1c8439d820916c6 0x15c1e8805d14fa 0x27a418b803d05ba 0x287c06d81a708aa) (w 0x1924008818514d6 0x1ab452a8a3709fe 0x28045308a7714fe 0x5b44f44057809e))) (q (q (w 0x13c02b895b0526 0x29dc52a8a611402 0x351c510405794fe 0x33cc06c808f09aa) (w 0x7041d982c702e2 0x78c2f380b70576 0x2bc5fd405d827e 0x57c16c805d1baa)) (q (w 0x22fc48986e10102 0x13ec2218b13046e 0x4fc22089e9078e 0x13fc324801103c6) (w 0x29fc3568a55146e 0x15c2038a6114ee 0x7542df812080bb 0x2d0c2d88f928137))))) (q (q (q (q (w 0x2adc1d783bd00aa 0xb3c4f488bf16a2 0x78c09f805d049a 0x1c8c02b809b12b6) (w 0x4406d8a7f0d5a 0x29dc27f8a610c92 0x109202aca3714aa 0x15e0b1815f0206)) (q (w 0x14c46a189cd0621 0x280400881f70226 0x39dc6cc8b9880bb 0x29f44ad810113d2) (w 0x3a0c04ec1131c6e 0x174059c011030a 0x15652a8a6100aa 0x29f45d788b912b5))) (q (q (w 0x27a41208e830226 0x13c18b8a6108aa 0x2804008845513d2 0x29f43d7834880bb) (w 0x26604c83e08183 0x350c5cc81390622 0x7dc08985311e42 0x280402e8a7f0842)) (q (w 0x78c7a0405d8022 0x44c53e8fef12b6 0x17453f80111d06 0x6141c6809c81ab) (w 0x298406a805d0022 0x33a02aca5500aa 0x13c149895b1e2e 0x44500845513d2)))) (q (q (q (w 0x29f202eca7714fe 0x106c4f4817d1d06 0x78c0c5409d8022 0x93432e89e912b6) (w 0x29fc02e809d05da 0x17653b8a550022 0x32424a801d07f9 0x4940d685b50196)) (q (w 0xd3420e85fb048e 0x2a4c3f688951816 0x1414428885710b2 0x1cac18b82f11e86) (w 0x5a200ec3c503aa 0x12a400e891303ea 0x36c0a88ddf11d2 0x13c23a8a6b143e))) (q (q (w 0x76008841b13d2 0x3c746b48b4f14f9 0x244c0fa808f17c2 0x21447278f4305b2) (w 0xd340cc8a9306e6 0xf1400e81230622 0x1cac0df895b03aa 0x106c02789e9062e)) (q (w 0x7653b8011010a 0x154047c1bd0021 0x208c2d88af4813b 0x18429c826f0aba) (w 0x141404e815d1a4a 0x192c06d81d305de 0x79c4ad81f714ee 0x4422a89e90482)))))) (q (q (q (q (q (w 0x295402a805d003a 0x11cc28b401d94c2 0x10f400e89130106 0x440a88ddf11d2) (w 0x298402a805d08ea 0x745c48310803b 0x1540088a0103ee 0x2954530805d0166)) (q (w 0x304500401d80aa 0x5c6b6405d8022 0x4fc1bc8103093a 0x7402e8baf12b6) (w 0x90418b8a7f14aa 0x2984027845513d2 0x1540088a0103ee 0x1c6c4ec8d18813b))) (q (q (w 0x28840b88d051b7e 0xde404e8b6d157a 0x2ebc4ad813f1a42 0x7452a8a7f00ba) (w 0x27a4120831703ee 0x13c0088a0108aa 0xa6a027ca6100aa 0xfb461581530d8a)) (q (w 0x288429c8177090a 0x23a40478abd02ba 0x11d40a88ddf06f2 0x13c50087a303ee) (w 0x17600e80550022 0x1fc1b285df0131 0x4e40a183111baa 0x7dc027842100ba)))) (q (q (q (w 0x7402a80111402 0x127459d8d6c809f 0x4fc0af83790206 0x3d8a02ec01103c6) (w 0x116c20f407f8d2e 0x4943e5408f8a12 0xdcc03f40998256 0x1fe7f78a7d0082)) (q (w 0x10fc51085390ab9 0x23a42f6849301a2 0x23c23a807f1aee 0x214008805d12b6) (w 0x1fe52a8a7f05ca 0x244c27e8b5309e5 0x2f842fd885111e6 0xc445548d6f0512))) (q (q (w 0x29f46b4807f0246 0x361c1b9837f06ea 0xf1c2df80411fde 0x29ac50f80db14fe) (w 0x27a43958317030a 0x106c02e895b03aa 0x295417280850022 0x36c43af407f811e)) (q (w 0x9144298099152e 0x2d3c50d8bb70046 0xe0c39088b50fa2 0x1fc1e281d914fa) (w 0x1cac02e895b03aa 0x21420d89e9062e 0x29ac50f80db05ca 0x1272011ca550022))))) (q (q (q (q (w 0x7d441b84911712 0x244c33380830a46 0x2e0454988511392 0x17600883170482) (w 0x34843e4801711d1 0x29fc02e89e9028a 0x15400e804f0046 0x3b5a00bca6114aa)) (q (w 0xbd203fc50908b6 0x2adc44a8b531b6a 0x261c42888590d6e 0x75439182eb07ea) (w 0x15da042c3cd0b7e 0x244c041847300fe 0x1041bf8375010a 0x27a40a2801712b6))) (q (q (w 0x287c06d8a7f00ba 0x8c52a801114d6 0x13c5308055003a 0x1cac1208b18802f) (w 0x740bc80168047 0x44071801100aa 0x18e473283d4802f 0x29fa00ec531027e)) (q (w 0x399447440418306 0xd346cc8123181a 0x2a541ec88f31792 0x256c02085310e4e) (w 0x44c298801d14fa 0x11544f483171d06 0x295400b80111402 0x7600e80108083)))) (q (q (q (w 0x12ec53f83b107a9 0x14c453e8c551fde 0x10400e895b1d06 0x35c52a80170022) (w 0x38c0084017802e 0x2b443384011802e 0x5e1c183cd175a 0x7631d87930119)) (q (w 0x32020c4c91fe1 0x13e2e9838b0b3a 0x27e4532801712a9 0x20f402140558e42) (w 0x227c472821d1236 0x1cec3eb875916ce 0xd84008405d8e42 0xf6c0a18e6480ff))) (q (q (w 0x22c6ce82bf0107 0x14c439987bf1d02 0xd8a042c18100da 0x24c415f81db1a56) (w 0x14c463b8e810956 0x1cec0da88528117 0x22c53186710706 0x31dc5328727078e)) (q (w 0x13473e408b8a62 0x3b439080f9009b 0x3994009844f1a76 0x3f747018c0f040a) (w 0x30fc4af813f04d2 0x2f2c045824d0832 0x303a009c53118ee 0x2d4455b8e0308ba)))))))) (q (q (q (q (q (q (q (w 0xb3c4a388bf027e 0x31dc4f689e30136 0x18643b6408b89fe 0xafc38b80951f2e) (w 0x313c74082051e12 0x115c7018e650f7e 0x51410a87350e66 0x2f2c29880130116)) (q (w 0x4e042806d18ee 0x1a240e483bd055d 0x514118885119fe 0x93449789e10702) (w 0x27dc52c872306f6 0x6040368013149a 0xcb2009cc771796 0x252409f85d703de))) (q (q (w 0x27e401e83bd07b2 0x11fc7758440807b 0x1c8439d8759071e 0x514118820b11b2) (w 0x1ab4391803d13ae 0x28140368c7713f2 0xf663b8bcb00da 0x14c457e80550415)) (q (w 0x2e8a042c06d18ee 0xf1c393838304ca 0x82c243895e8117 0x214126853115fa) (w 0x36c008807f007a 0x7bc222814a810b 0x51402a808d8bae 0x1b463b89e30416)))) (q (q (q (w 0x251c1de845680ab 0x1c8400b83830532 0x31dc2988afd0416 0x13c73b401785da) (w 0x51463b808c811f 0x5c04789ec811b 0xf40cb808500aa 0x36c008807f0026)) (q (w 0xf61c081a88027 0x214401e8e83126d 0x90453c8b811526 0x31dc52f83170dee) (w 0x256201ec06d13fe 0x3a0410289371fda 0x51439987bf0a62 0x29ec529803d13ce))) (q (q (w 0x22a01ec06d13fe 0x27fc10580558e42 0x29ec03f80db00da 0x111449b40858022) (w 0xe0c23c81c9039a 0x23410589590e42 0xf404289e7028a 0x36c0098a7b13fe)) (q (w 0x4e03f801100da 0x13200ecc770039 0x113c07c811308fe 0x50c0828e0301da) (w 0x14c46ce81151cba 0x280c01ec72100da 0x27e45e58181003a 0x275a026c06d18ee))))) (q (q (q (q (w 0x136036804d07d6 0x45407684a31cb9 0x120c042cd9d01f2 0x2554390838303aa) (w 0x14c463b8a4d14c6 0x121c52b408b9c6e 0xf44ae408d92a6 0x22c0468e370832)) (q (w 0x2f2c0c0801d1c6e 0x3c1a01ec04d18ee 0x27ac0ea8383010a 0x38dc195894713c2) (w 0xf400e81810a62 0x8a01ec403009a 0x38dc4ac402383aa 0x7453c8a5f0046))) (q (q (w 0x1b44ff8c7714a6 0x100c01e83eb13ce 0x1fc00880db0026 0x37a463a88808027) (w 0x19745ef894f03d6 0x7400b8a2c803b 0x9344ee814501c2 0x28bc5e581811476)) (q (w 0x1b44f982ed18ee 0xe0c51c4017946a 0x214408d828b0f26 0x4fc55a80690e2a) (w 0x2f2c20c894f1b0a 0x27cc51a8c77145e 0xfac4ee877100da 0x742018a2c803b)))) (q (q (q (w 0x36c03f8013002e 0x446ec802d0022 0x314401781a08023 0x22342b3844d0c4e) (w 0x3c4c07f40138216 0x4c5e788e8802f 0x4e2d0861501e6 0xb6417880711225)) (q (w 0x1f74209401d94ee 0xbe2728cc08047 0x291a01ec74b11d1 0x3c32026c0111f82) (w 0x7b41f48165022e 0x1b2c38980ba80d3 0x136016804c80e3 0x1fe6098ac30b75))) (q (q (w 0x9c413782390001 0x6327806b05de 0xb32042c13d055d 0x22e39d82ed1ae6) (w 0x2bc046c1070875 0x25603c8f6c811f 0x83a04cc5111f51 0x26e53b8a3700a6)) (q (w 0xa543618d1b07e1 0x2763ca89031f06 0xe0c2098ad10251 0x57404780d88167) (w 0x57a05dc13d03d6 0x69c786814f011a 0x280452a84350406 0x25dc7c5822e8183)))))) (q (q (q (q (q (w 0x160441e8a970c16 0x2fc412588f311d6 0x291c53f85c918c2 0x1c8410183170022) (w 0x13452a81f114fa 0x317413c40c992b6 0x33e083808d084a 0x3463ac87390f11)) (q (w 0x9ec323854d08f9 0x2f2442f8353046e 0x10e406888e511be 0x33c5d9854500c2) (w 0xd7c17e82910556 0x13647508aa1077a 0x3a9c2c08cc109d6 0xc5c5ea85b115be))) (q (q (w 0x256c09787210406 0x4413b80c9148e 0x29f41c780c1146e 0x28040268a5503e2) (w 0x9d45b7406193d2 0x3562a087190c4e 0xa4406782ab06bd 0x354067c2030fea)) (q (w 0x3c9c25a84b90a92 0x183c3058acb12ee 0x13452a8a010406 0x1dd434784b281ab) (w 0x34447288e11012 0xbf406785450872 0x244c1de835f053a 0x13647878ea11542)))) (q (q (q (w 0x16742ec807709d6 0x3542c085911982 0x28dc13b80c900c2 0x1c841018a6b143e) (w 0x7c453e838f14ee 0x256c0978a551402 0x291c4f4804d0182 0x13452a809f0022)) (q (w 0x126452a40619272 0x18602680610193 0xd9c1dd80c10809 0xc2414881f10fea) (w 0x13452a80610f72 0xedc04840c19402 0xeec15580c10686 0x1fd41b381f1199e))) (q (q (w 0x1843dc83090522 0x324500804d14aa 0x3c3c2944061809a 0x167c30789770fce) (w 0xe442578c688123 0xd40eb81891226 0x17440488a7d18ce 0x256c0f78a7714d6)) (q (w 0x4452389390142 0xd60268a55078e 0xd4060c05f0f79 0x442038a47146e) (w 0x27c52a403594fe 0x18401a80c9809a 0x3f405940cf93d2 0xbc41de8bb7131a))))) (q (q (q (q (w 0x1324750872103ae 0x23a42c08a7d1226 0x182c5ad80911e1e 0x29ac50f85d1188a) (w 0x7bc1c08a77062e 0x291c050895b0bba 0x3460268a550022 0x89c11b8617008d)) (q (w 0x10345d3871f05fe 0x7142a0836d077a 0x2bc3a585330afe 0x214c1b48913095e) (w 0x3acc4198b3f1526 0x2f540ae80f9011a 0x29f44f480610022 0x7bc2ee86090f2e))) (q (q (w 0x13452a8dcd1e1a 0x184c38c875a808f 0x113411680390a8a 0xe60ae8f0d0276) (w 0x11c78688270849 0x13452a81ef1b9a 0x57c03e8f0c808f 0x33044c4808d0072)) (q (w 0x2f540688797008e 0x2844ad81ef14ee 0x18452389e91272 0x33c0268a550022) (w 0x11e0268a55013e 0x174430789771b59 0x109478689f0819f 0x33c3de8b39126a)))) (q (q (q (w 0x16840fc8061080e 0x13452a80470cc6 0x23cc6868a7c81ab 0x3cf42e48bc900be) (w 0x291c53f80d512b6 0x356008806113d2 0x1e5c53984250071 0x16840fc81e90bba)) (q (w 0xe6089804d14aa 0x182c30784b51e4d 0x3bbc606801c81b3 0x3643cb8a7d1fea) (w 0x3cf41e28a9310a2 0x44c06a803912b6 0x27a452385a10cc6 0x11c0fc801100c2))) (q (q (w 0x7651b804d14aa 0x7201cc0410eb1 0x23c0af401d8192 0x7bc18580811412) (w 0x285c2e886928083 0x11e0f787a11aae 0x6ec05b8cc10c11 0xc2c0408a090082)) (q (w 0x319c0eb89130a4a 0xa3453e804714fe 0x1844f48a6b03de 0x1060268a55003a) (w 0x291c02080a112b5 0x1064f480610022 0x3c4c15186930c11 0x16840fc84490062))))))) (q (q (q (q (q (q (w 0x1092018c1130cc6 0xc478689f11dde 0x362018c04d14aa 0x23cc6138a7f0f42) (w 0xc44ad8f3d1792 0x16843318d1d14fa 0x291c020893903f2 0x27a40268a550022)) (q (w 0x68a00ec01d00c2 0x834231403182ea 0x5aa020c1ef1e02 0x23e51b80618022) (w 0xce423e80670371 0x216459f885f01ca 0x305c21c885310aa 0xc5438d83bd0c4e))) (q (q (w 0x9e41ad835d0552 0xa74113803b04a2 0x58407380f9011a 0x19e28181cd0702) (w 0x55c226822d0709 0x29842288067120a 0x1c8451b8a1f00a6 0x29f466b8a7f0136)) (q (w 0x80448982f10702 0x7345238a7708c6 0x2f4500804112b6 0x4400e804d14aa) (w 0x150a029c939011e 0x29fc073828f02fe 0x3dc53e8cd700cf 0x4dc19480ab1996)))) (q (q (q (w 0x14c21281070a6a 0x291c49c8381039a 0x2f45008a770022 0x295400e804112b6) (w 0x4dc2124053809a 0x14c0fc805708c6 0x27c00e804d14aa 0x2952029c04d14aa)) (q (w 0x15e00e804d017a 0x23412883b700e9 0x1d600e805302c2 0x163c17388090ee9) (w 0x17246518cd711e6 0x1e3204dc3cd184e 0x9e41aa810f007a 0x3c9c2348301044a))) (q (q (w 0x112404d8a7f0f42 0x1c8403a8123120a 0x24e41c0808f14fa 0x72410081f91226) (w 0x291c5358a1f08c6 0x15c50080530022 0x295400e804112b6 0x21b4594403d809a)) (q (w 0xb7c1738809056a 0x23cc47585870b1e 0x309c651873b19ae 0xe0c39081d1079a) (w 0x59c0fc893900ce 0x332c07b815f14fa 0x14d409b83291226 0xf42128081020e))))) (q (q (q (q (w 0x29ac50f804112b6 0x13452a8011148e 0xb402b8a01003a 0xf63278f64803b) (w 0x3a1407a82a711d1 0x341a020c15d0386 0x1b8437187591b4a 0x2314472821f024e)) (q (w 0x20f45c3807f1526 0xbbc28188331072 0x2541c789131cfa 0x25b407c81071272) (w 0x29ac50f806902be 0x743278011148e 0x29f439d87210406 0x256c0268a5503e2))) (q (q (w 0x291c0f88a7d12de 0x2f5451b804d14aa 0x14e53b89e90022 0xd402bc1f91cd1) (w 0x295453f80531402 0x1c02029c9e9009a 0x136466040678a36 0x80c56f860d0f1e)) (q (w 0x167403340758f4a 0x11f42a68c7080cf 0x211c21c8861100e 0x2ac414e8545108a) (w 0x13641de835f1542 0x198a03fc52900ea 0x24e4040c5a101b2 0x1f1c07280008137)))) (q (q (q (w 0x20e441d89131526 0x39f404a83cf1066 0x41c390838f144a 0x29f44ad893901f2) (w 0x2ed44b6816302be 0x291c535820303e2 0x29dc18b801d0022 0xda2055c04d14aa)) (q (w 0x25459f891310a6 0x57c07c81071d66 0x1e5c0f78acd14fa 0x291c05080d112b6) (w 0x13452a8a7717aa 0x27a402980ab1402 0x24e2029c011146e 0x13452a805300ae))) (q (q (w 0x39f407d812680a7 0x23645e4883d1742 0x37342c0875911ca 0x291c5358a1f071e) (w 0x1cec390801d0022 0x243c034401b8036 0x29f400d89390b42 0x3c340268a5503e2)) (q (w 0x2f54523896f12b6 0x7c453e89e90022 0x244a00dc04d14aa 0x1d40008f2700ce) (w 0xf3c54987c701ca 0x20cc41c883b077a 0x291c5358e7d144a 0x1c8418b801d0022)))))) (q (q (q (q (q (w 0x29540f88a7d071e 0x3c9c03f4001809a 0x1ac28180f300ee 0x291c5358a1f1226) (w 0x80c00e864f0022 0x407e80f90f4a 0x13452a8bb512b6 0x12ba000ca3714ee)) (q (w 0x19c03b8f271bce 0x404d40678406 0x29543d2820300ce 0x27a400d8a7f009a) (w 0x6029812314ee 0x13452a84990069 0x6e0008a0113d2 0x244c472885b06d1))) (q (q (w 0x8cc04a802b119a 0x29f408b872102ca 0x1e5c0f781351e1a 0x284068838112b6) (w 0x29dc5ea89e9148e 0x40088a0100a6 0x60268a550036 0x295400084991271)) (q (w 0xbc0124001809a 0xc342928b571e6a 0x31c43c089130d56 0x2cfc40388f3075a) (w 0x21044238bc901fa 0x4bc1ec8ab1144a 0xe3c2d88f1312b6 0x29f41ce87210e76)))) (q (q (q (w 0x80c0f887b903c2 0x445238a6b143e 0x24e40268a55003a 0x256c1f989128037) (w 0x4452381ef0402 0x9600e804d14aa 0x2343908aab15e5 0x58c0af8a7d01f2)) (q (w 0x28041c080251a3a 0x2f544f489390036 0x15c0268a550022 0x3b7a015c04d14aa) (w 0x210453e8b3f152e 0x2804012842d1a3a 0x295453589390036 0x48c24c8317009a))) (q (q (w 0x27a40088bd50056 0x6e0268a550002 0x80c0f08f270739 0x844489402b8f42) (w 0x233c50b82eb1e4e 0x740088a47004a 0x2804023895b0f42 0x960268a550056)) (q (w 0x9449c81f90101 0x295400d8a7f0f42 0x600089e9009a 0x6e789803111d1) (w 0x353447986b51eb1 0xec4ad85c919de 0x21c07c83bd07ca 0x287c63a815f055e))))) (q (q (q (q (w 0x193c0088a4714d6 0xe3c39080010406 0x13452a81f114fa 0x244c281801d05de) (w 0x3222012ca37012a 0x274c2c087191902 0x24142268dcd0052 0x244c1778503004a)) (q (w 0x118c53e80950e42 0x410181f11052 0x295451b801d0c9e 0x18453e4025809a) (w 0x7bc4ad80450053 0x29540088a470392 0x3e22017ca7f009a 0x2342a08257077a))) (q (q (w 0x16c42a4824b0116 0x29f43de860b019e 0x2954000801d011e 0xbc5238b35009a) (w 0x9450080110702 0xc651b8a7714fe 0x23941de885b0599 0x1ef43908bad1c8e)) (q (w 0x1604660859f14fa 0x13452a80010062 0xe04017801d05da 0x29dc53f80251402) (w 0x22c014402f946e 0x28dc00e83cd0b92 0x291c59a8a7f0002 0x4f401740298022)))) (q (q (q (w 0x94500802912b6 0x9653f8a770002 0x2ecc6f8890f1441 0x44c2d081f91052) (w 0x291c06080ce805f 0x198c2d081f9146e 0x13452a8001005e 0x17c53e40318022)) (q (w 0xa4018895a806b 0x9449c802f1402 0x29dc000804d14aa 0x5340c78ac6804b) (w 0x3a147874029815e 0x3914014808d0186 0x7bc0e181c50c12 0x1d340204029827a))) (q (q (w 0x16744c48651011a 0x71403880291982 0x4f42ee83f904ba 0x9400e801103de) (w 0xa6000804d14aa 0x3fc47ab833f0eb1 0x12c47648a7d0e42 0x294053821f0d1a)) (q (w 0x3e3414b80cd0146 0x287c03585030196 0x2cfc176864f14d6 0x215440f8853152e) (w 0x33fc42b88c50fda 0x740268a55039a 0x64c048402f8702 0x173c25740318f2e))))))))) (q (q (q (q (q (q (q (w 0x10a01dc60b0c1e 0x12bc2dd85331a52 0xaf2020c72109d6 0x182479380f3088e) (w 0x287c530827d0082 0x2cfc4288b5114d6 0x215c4628853152e 0x29f41c081cd19fe)) (q (w 0xbc48982010062 0x28dc49c802912b6 0x940628a0114ee 0x74000804d14aa) (w 0xdbc5ff817a8083 0x14e299874b1d3a 0x3e4218868d0731 0x182479380f3088e))) (q (q (w 0x10430a80531e1e 0xe040e68cff10a6 0x244c100803114fa 0x24e4014895b005e) (w 0x3145008a77146e 0x40268a55004a 0x2a40254041803a 0x114c096823b00ca)) (q (w 0x1cf47f888690f96 0x132407d80fd0d1e 0x330403986d10eb2 0x29f439080410b02) (w 0xbc48982010062 0x33fc4298859152e 0xe04014895b039a 0x291c5358a1f1272)))) (q (q (q (w 0x280453b8a37003a 0x13452a8025018a 0x442014c0110002 0x9f43f98aa7055a) (w 0x3c9c00983a11c4a 0x3bbc2a18c0d04fe 0xc455689351b32 0x7e42d086630226)) (q (w 0x940628029030a 0x400e804d14aa 0x9611a86288027 0x256c489868b0069) (w 0x80c0f782011402 0x295400e8011148e 0x1adc2694029809a 0x1d5c275837d014e))) (q (q (w 0x161c2c78a970c1e 0xa7447588ef0b02 0xef41ee8dff1572 0x3c4c667895b000e) (w 0xe740f083950b62 0x1b540008a1f0f72 0x1cec1c7872108a2 0x445238d1d14fa)) (q (w 0x24e453080290026 0x29fc0268a55146e 0x161c2c780dc800f 0x207c05f8bad053e) (w 0x214c42a8ab7152e 0x75c6268ee310a2 0x1cec0038a0105d6 0x347453e8721071e))))) (q (q (q (q (w 0x13452a8a6b143e 0x291c59a80130daa 0x2984014864d0022 0x74035893914fe) (w 0x16a003c913146e 0x1ba4012402f861a 0x2ec3e98097097e 0x41c046809501a6)) (q (w 0x1124256801d0002 0x29540098525002e 0x149400b80f3009a 0x13452a8013000e) (w 0xc60e68044804b 0x2adc27486ab19b9 0x2dc46c8471077a 0x2eb44c485db1a02))) (q (q (w 0x4f401285811982 0x1c841c7803112b6 0x291c59a8d1d14fa 0x24e453f80290022) (w 0xbc5008525146e 0x29540008013000e 0xf9c12a4007809a 0xe54231890f120a)) (q (w 0x4c00082030f72 0x3342012c04d14aa 0x1ee41ce8cc109ba 0x940268a550026) (w 0xdc41e58262804b 0x86c11a833d053a 0x161c2c78dcd1bf6 0x2cfc54b8bad0b02)))) (q (q (q (w 0x2144429868d156e 0xbac0eb8c4d1dc6 0x287c48980251402 0x2cd400986d5003a) (w 0x29f439d838f0e42 0x445238a3700be 0x3bc00b402594fe 0xe3c018895b1fb2)) (q (w 0x4c0178a010a4a 0x17c53e8a7f0002 0x8040088a47146e 0x295449c8007004a) (w 0x67c69b4017809a 0x337414e81670572 0xfbc0e0885b156e 0x2dc47288d9077a))) (q (q (w 0x2eb426485db1a02 0x4f400b85811982 0xbc500803112b6 0xe3c39d80250402) (w 0x18ac02f8a7d0e42 0x291c53f8b35000e 0x28dc0268a550022 0x24e400986d50002)) (q (w 0x29540158012800f 0x3cc0ce4017809a 0x90c11e88d701f2 0x9bc390821d043e) (w 0x207c3ef8a7d1f1a 0x214c42a809d167e 0x29545358a1f0826 0xe040098001009a)))))) (q (q (q (q (q (w 0xbac51b806b0c9a 0x5c50081d7003a 0x1fc2012c939000e 0x8f46f28371186a) (w 0x1d7423e826f09f2 0x10e454b885f103e 0x324c4298855043e 0x10246c087130e72)) (q (w 0xef43c4829d0636 0x176408786c308d2 0x11c660895b0992 0x1e8436a8a6b143e) (w 0x11441c080010026 0x28dc035864d148e 0x28040eb801d05d6 0x160449c8007002e))) (q (q (w 0x942cf8a7d0e42 0x440268a5514c2 0x285c7938210802f 0x244c012c2010f42) (w 0x1c0268a55002e 0x195416240178026 0x1e842ec850d1c6a 0x13452a8013002e)) (q (w 0x13452a82db000e 0x1e00b8013000e 0x3c4c00d850d0c11 0x1a2c4ad813d088e) (w 0x1684331811314fa 0x7e40088a471a3a 0x1c0fe8a01003a 0x40268a550026)))) (q (q (q (w 0xe842a1401794fe 0x127c004827f1dde 0x44c33181f9030a 0x51c04a89f08013) (w 0x30342f7401b827a 0x245408980090036 0x149400880070002 0x244c009804d14aa)) (q (w 0x24c0f24009802e 0x256c09e8f13016e 0x16042d285951946 0x5c48985250012) (w 0x29f41c18721148e 0x280400881f91a3a 0x2954009800703fa 0x653f8001009a))) (q (q (w 0x3c9a004c7a10c15 0x4c3d080091e72 0x295400381f90002 0x295400385a1009a) (w 0x75c6334001809a 0x60168000800f 0x24244858565120d 0x8dc75f88be8013)) (q (w 0x4f4323835d08ce 0xef41e389dd0e6a 0x253c0f580091956 0x1ab41c08fed0b6e) (w 0x28bc51a89f31476 0x9c03681c90aca 0x31dc0088005001e 0x440d540138002))))) (q (q (q (q (w 0x3e46558d90802f 0x76c1c080b1078e 0x3fb400880050b6e 0xc141de8cb08037) (w 0x4f47b5808d04e6 0x6c4ee873519b2 0x28ec2db8fed129e 0xe0400b8a2f146a)) (q (w 0x9c0368e0b03b6 0x463b8011000a 0x27bc009c013001e 0x3ba45fa401b8002) (w 0x1c5c19383290016 0x2e67483f9027a 0x3ec07e8a930395 0x33fc03987d110a2))) (q (q (w 0x76c4c683610482 0x281c18b806d13e6 0x31dc51787291462 0x1c840088a2b0002) (w 0x28e4495858d071e 0x7600b8a350036 0x16c42dc800b129d 0xd84000400b98ee)) (q (w 0x1cf42148088804f 0x2a5c44a87590bf6 0x2144429885916a2 0x33fc07d80fd0d1e) (w 0x191c01380731bea 0x27cc0ed800b0e6a 0x163400e89dd00da 0x24ac3948721071e)))) (q (q (q (w 0x28bc51a8a2b1472 0x31dc00880171462 0x3c00d80130002 0x4e03689fa8017) (w 0x2a00bc06d1409 0x2adc2b9400b805a 0x16741d3401b96a2 0x82c000401d8c1e)) (q (w 0xae03680008053 0x10043ab85c5110d 0x2adc47287cf1f66 0x133419a8833107a) (w 0x1cec35683170e42 0x440028427005f 0x3d3a01ac001081e 0x7bc0b2815f00fa))) (q (q (w 0x6240c38e5e8083 0xf645f8812f082a 0x3e402089490b92 0x1c842018017006a) (w 0x440028451071e 0xcca01ac001081e 0x229c07d80fd07a2 0xf40178191099a)) (q (w 0xe3c39087290e76 0x2522017c24108a2 0xef409786ab1cb2 0x2d4443383511cd6) (w 0x21a01ec7291526 0x26247a7815d0a1e 0x1512020c1ef16b6 0x10426c844d1542))))))) (q (q (q (q (q (q (w 0x1062ec879d16b6 0x1d643c485811559 0x363c73587050d56 0x4bc1a888451146) (w 0x342ec80411292 0x20cc73e80f901e6 0x1e74179803d11b2 0x109c01a802f002e)) (q (w 0xe3c39087290026 0x27cc2288c771cda 0x42078011000a 0xa401589d70016) (w 0x1b44ff402f8016 0x45768734806b 0x140c61b8cdc807b 0xc144808b47077a))) (q (q (w 0x3c047b5808d00de 0x17c46e08e4303de 0x20cc60980428083 0x37340a0801b11b2) (w 0x2284390805d0b02 0x6e39d8c3311da 0x20ac0c383d30fe1 0x1c343e58c130eb2)) (q (w 0x3f454b823d0486 0x23ac64d88ab01f6 0x30cc47688a10036 0xf402089490b92) (w 0x100c00b86ad0e76 0x143948013084e 0x27cc01a840f0022 0xe3c3908c771cda)))) (q (q (q (w 0x42f88dc11c86 0x401a802f187a 0x624633401b8016 0x214a017c0551d82) (w 0x3134550878907ae 0x12bc006890d09b2 0xbcc2ee8b5b188a 0x7bc0178a650f3a)) (q (w 0x31dc4f180a112aa 0x35ac1d1402f8702 0x1a443478b51156e 0xbb467f8bbd10a2) (w 0x3fdc1e583c10e76 0x12bc00e860c807b 0x213a00ec1ef0ba2 0x2340af816500f2))) (q (q (w 0xf40eb88ff1bd2 0xe040be84b703de 0xefc3e84041884e 0xe5c2c38189110e) (w 0x1c1435786b10eb2 0x229c4728d8f1cd6 0xcd407d80fd1c7a 0xc5c120804917c6)) (q (w 0xe2021c7210702 0x14a42c08e7304be 0x74622860b09d6 0x2f2c0f785dd16b6) (w 0x214c54b879d18ee 0xba200ec857118a 0x1c84281848b0b76 0x2cfc4288b5110aa))))) (q (q (q (q (w 0x215c4628853152e 0x16741ff860c8073 0x1e74100803b095e 0xe601c8c4c8077) (w 0x27b4179803b11fe 0xbc22880410086 0xbb452d84270702 0xd845e58c771e7e)) (q (w 0x2c0008c770052 0xbe00880050036 0x7c483801d1899 0x1e741798b5b06c2) (w 0x5f40508a3b129e 0x28bc4ee80290e42 0x2c0008c77005e 0x14213801b0702))) (q (q (w 0xc545db401f8022 0xef41ad81d7005f 0x1bc1828051121a 0x36cc09e80f9011a) (w 0x299401889551e02 0x1c841c08c770806 0x163c6b5848c8077 0x10602e81330b0e)) (q (w 0x32dc75b84cb03fd 0x23141d18c9b1f66 0x23644708b51156e 0x10407d8189175a) (w 0x47401e83c10796 0x1c841c086ad1fee 0x106228872905da 0x23201cc3810071)))) (q (q (q (w 0x8042318e9100de 0x1042018039122e 0xec394845114b6 0x2f2c0088005084e) (w 0x9c176800118ee 0x7bc04240398052 0xc41de894f1852 0x28bc2018a3b1fee)) (q (w 0x7c01480270072 0xe04005800118ee 0x7e00880050036 0x3ca400380311cdd) (w 0x42f88a670702 0x44002801f0052 0xd6a003c00b0036 0xc1402883bd005e))) (q (q (w 0x244407c808d03ae 0x36cc09e8f2b1e02 0x17c4794803112b2 0x1c4f387210702) (w 0x6c002801f0052 0x1e00580010022 0x1a00dc06d07c5 0xa40054007805a)) (q (w 0x346c18670803f 0x3e4079801d16b6 0x2464759879d05e6 0x27c2438049127a) (w 0x44496892308de 0x24cc4938c771262 0x9c49283830e42 0x1c49b801f0056)))))) (q (q (q (q (q (w 0x3c0200ec0010016 0x118c48c8305011a 0x3fdc0e483bd079a 0x1144201893d007a) (w 0x24941c18933124e 0x31dc49889370c96 0xa4016892a8053 0xac008892d003a)) (q (w 0x1c013801f0016 0x159400740078002 0x1b470589f68017 0x760088001000a) (w 0xa0200fc001076a 0x7c00e80011df2 0xac0038a030b56 0x29341da822a803f))) (q (q (w 0x239c791402998ee 0x191c4a7800908ce 0x1cd40f181f50d5a 0x10944f781651476) (w 0x140148b390226 0x440078001000e 0x142b283b5003e 0x26008800f0002)) (q (w 0x3c00483b51b51 0x260088001000a 0x3362014ce310501 0x35944f1402b83c6) (w 0x3be4205817312aa 0x29941158e8118ee 0x31dc24d8bc10f26 0x3c17681850002)))) (q (q (q (w 0xaa017c0070b56 0xae4ee894f0226 0xbb4007865d0052 0x400385ab049a) (w 0x1400f8009005e 0x1e4c5e0401f8022 0xa42d58a3b0226 0x2400385ab003e)) (q (w 0x3c00285650002 0x20fc3b440098022 0x24114401f86a2 0x260088005001e) (w 0x28d2014c5651469 0x245298565005a 0x41058011000a 0xcdc56184328013))) (q (q (w 0xe603689f2805f 0x297201dcc770455 0x4a44728bc90262 0x7c10f80b2807b) (w 0x153c2fa802b131a 0x109c39085b90be6 0x7e2b2872905da 0xefc1e185890b05)) (q (w 0xf2020c7d10166 0x2e8410f80410bee 0x90402483ad1d66 0xbb41c18721062e) (w 0x16040e3403d8e52 0x33fc42c88950bf6 0xac74b81d505c2 0x132400f803d13ba))))) (q (q (q (q (w 0x30342b28d99001a 0xe0c017803b0226 0x31dc5e5801d080e 0x142138001000e) (w 0x9c008800f0012 0xa40024009805a 0xb40048011001e 0x2424c80068013)) (q (w 0x260368948800f 0x43c3618bb90725 0x762b2801a8023 0x60038dd90001) (w 0x962003c5a700f5 0x19542868ad50022 0x253a008c7a108da 0x2d41d9401f805a))) (q (q (w 0x4640d98082804f 0xa6000810d0a62 0x315423288010229 0xbe0a28a748057) (w 0xb4c00082c10e65 0x14c4745810d000e 0x28da003c001006e 0x167c567403b86c2)) (q (w 0xec1b0856514aa 0xb408c825b1716 0x381c51b403b8002 0x28ba01ec02d0aca) (w 0x16dc2b28a351322 0x10e00082c28083 0x10c024c5650591 0xf419d8c770082)))) (q (q (q (w 0x3c3201dc03b005a 0xcec002403d82de 0x2e2c1cf83448083 0x10439989ef0066) (w 0x400281190076 0x1c1c02f8a368067 0xb408c8033001e 0x2a019c001000a)) (q (w 0xcc50089f30e0e 0xdc0168007000a 0x1e00081190006 0x1c741fd81b70735) (w 0x4542b78eac8067 0x3a2c08682d7001a 0x117c000825b0052 0xa619d80050002))) (q (w 0x5413c805902c1 0xee422682a5022a 0x126416b8c870646 0x4641a28b8b0682) (w 0x412d80070ea2 0x40018029001e 0x2b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1581108),(2,1753174),(3,124),(4,136899801382942),(5,15033098313),(6,14631420108),(7,1835104),(8,77077913371531361235042345),(9,16710983744),(10,2031656),(11,139654687866944),(12,100609676443681),(13,16710697024),(14,136895707930688),(15,10603790366),(17,279807093712908628154850344992),(18,1148554260596400273),(19,23204026034629812658342798273649816685704618582158),(21,1040449725517127812),(22,201),(23,1144032515134226484),(24,38388006850631809420746781),(25,631424985684728186171980677172),(26,136905304703040),(28,136902620020800),(30,9150648034327482523700),(31,9372081033455855206592),(32,16644751457),(33,2039991),(34,38388006850631809420754975),(35,1148554260596400287),(36,100062068400182),(39,123710025187543),(67,7379346223155702169641),(76,4888573283318027548572236979077265),(79,16107970761),(90,596749970605233053198351302801),(92,4361111770523534340076616561385513),(107,136355616973015),(116,1491011),(117,127008291610771),(120,314474553079777626238512078879),(121,15101173908),(122,116010960257179),(130,1148549861341847756),(132,1121520015695740980),(134,14429495348),(138,9798992004),(140,1220660),(143,10537312308),(164,968361341193601156),(172,83022322901044),(183,129757539770420),(192,136903627702419),(203,1121520016971981000),(205,8596849339817341198388),(210,132506654187557),(212,96718751479049958212427805),(215,1319590975911280644),(265,1080990919061856388),(273,1315111018065862660),(277,1035937872303890519),(309,1117016417613045964),(355,5152281742740121750094793346826382),(356,12214403126),(357,12617965620),(381,14832746653),(385,100059853537332),(392,136353871487108),(399,1396163716931960851),(402,12013690932),(407,16644833367),(413,16643792983),(423,38085258954455229361668140),(432,2039848),(436,11806479219254303629329),(451,37782916774043986040168465),(473,5152281742740121736583994464714894),(506,11806208975237504294929),(513,17114800353),(519,16710942784),(559,14430085172),(568,1035945575462789254),(571,10671546500),(576,120955272724532),(580,279805581928377254618731978783),(588,1843357),(592,126457260597391),(603,3691789775305025165071558646399017),(737,8214655695967844510660144619077663),(757,77076658808251026444042385),(777,138554573168781),(809,314474552489409746191140593681),(870,1148554256703455284),(929,314474552304843223513463783446),(948,89464680079549716725309476),(1013,3318031),(1014,3481873),(1031,1071984270166999175),(1039,3449129),(1040,72846562295392469364818062),(1047,1819512527466643500),(1063,87421308928054),(1069,3547457),(1079,123709487816756),(1081,3383639),(1083,103669226418631032005124134),(1122,3481969),(1140,136354073264332),(1162,1013431975908974737),(1166,11437373174605322534943),(1178,14765236357),(1211,1153045214430617760),(1220,1013423726283423879),(1226,314473646274736963220564008998),(1246,314473646274736963220765335593),(1261,9371954918371362455710),(1353,3383607),(1355,3416445),(1366,16846127252),(1383,14765670452),(1426,13503584176538181550119),(1427,16712081633),(1443,1080969473349263401),(1453,1153061707440586911),(1464,132506654711860),(1484,1148554259388358860),(1501,11437373174605322436639),(1503,114852565098911132782436397),(1508,3547447),(1509,1080990367828746281),(1519,900799097895395409),(1529,2576175535806817837663254319800352),(1537,1148548761762881695),(1538,7674566190327676371077),(1548,11806353092076122742801),(1566,16711950529),(1571,11437553330685045162015),(1578,127008023134343),(1581,172884213875445638383925584918761343156265),(1595,2040039),(1606,14430011444),(1628,945824647734861876),(1633,716154814057291909),(1647,9297978754048064987190),(1649,9298194926832661831741),(1676,1117015317564457119),(1679,2109551357672841570808838131785745),(1710,11843278096073809510408),(1728,2109551357672841624852033526038545),(1736,720657309071818768),(1742,1761413),(1772,2040049),(1776,15101288500),(1805,137454457340082),(1835,1080951331676626996),(1838,14899929223),(1842,118211594543254),(1843,1396180210076278806),(1853,115457101809195093984813111),(1861,14765711412),(1882,96718677764131257546252317),(1883,111225344864159681416273961),(1904,88512699531280),(1920,123707340349588),(1926,136350113390724),(1927,1117016417277452433),(1929,1117016417612955807),(1939,1148554259522642124),(1940,1121528257067221088),(1941,131952066830448),(1966,1116979574845399063),(1991,14631420101),(2017,136354475868247),(2030,69521167673658756234920070),(2033,8486484173537817460935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544160 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x14c47458e6505f5 0x76c5f940298002 0xa449c40378712 0xc4406b8a61006e) (w 0x1c2988cb9021a 0x1ab44de40298002 0xac68c89da8077 0x193c01d8a610426)) (q (w 0x4340148a3714ee 0x1dc42988e8b08be 0x1c2f8802d0e76 0x280400a80050002) (w 0x3ac0158f8e8053 0x32342988c55022a 0x256a015c001021a 0x75c0e68913004e))) (q (q (w 0x29dc1c48bf30392 0xec49c8fe30942 0x21bc6f085610c9a 0x2954135831114c2) (w 0x4342c0802b146e 0x1dc41a38e8b08be 0x4003802d0e76 0x28040148015000a)) (q (w 0x3c4c7ae8556804f 0x2b3c304852d0b62 0xa600081f90b42 0x2fcc05b81d71225) (w 0x182423885811042 0x256c0f78f131312 0xa449c83890062 0x9044de88770d56)))) (q (q (q (w 0x1c9c39d8a6108a2 0x143451b83c70a96 0xa60008de1001a 0x168449a880f0901) (w 0xe1a015c0010c2a 0x75c1758d81034a 0x1b9401e404b8712 0x2dc04c80b50766)) (q (w 0x18242c0804b1226 0x256c0f78f130c1a 0xac49c83890062 0x18543608b710caa) (w 0x1c3b883470052 0x14340168a37078e 0x4640798de1001a 0xa6000833b001e))) (q (q (w 0x1a340ae816f010d 0xbac3a183870246 0xb408c80c703ae 0x12e00080070712) (w 0x264372803d058d 0x16040258913016e 0x3c4c4c4860d0c12 0xe24018895b03de)) (q (w 0x1b045b8802b1272 0x191c3268a610c2a 0xd1c003850d0052 0x3cc6f0800d0ee2) (w 0x28dc19d800f0232 0x25da014c001005a 0x244a015c1f90b42 0x18342c08f0f0096))))) (q (q (q (q (w 0x7bc789898912ee 0x24e41c4803112b6 0xec53086150056 0xa43de8a770c9e) (w 0x1cec3b88751146e 0x3784006802d000e 0xcec007811901e6 0x540138a010002)) (q (w 0x386a006c0010006 0x4543c180f5064a 0x46466185eb0382 0x43648c03016e) (w 0x2e64188855c804f 0x14298845f021a 0x3ad449c40298002 0x94787891514ee))) (q (q (w 0xc50083f51226 0x3ada012c0011bc2 0xd3c41785570b86 0x19143278bbf089e) (w 0x185400886c914ee 0x8dc120823914c2 0x399c384870f063a 0x2a5c462891d1776)) (q (w 0x214c42b8a9310e6 0xd1c074802510a2 0xf14097872d0a96 0x23a42648a7f1e4e) (w 0x28047e180f31bc2 0xb45358a370006 0x460008119000e 0x16845678aad0065)))) (q (q (q (w 0x3572012c0010232 0xbb4327836900d6 0xac72b89128057 0xb451b80070482) (w 0x11c53b80031402 0x3cc47480251272 0xce0008de10232 0x2b459287eb1175)) (q (w 0x1fb446280cb1d6e 0xac42b823f0472 0xda4281806b03ae 0x301201ec2ed0c9e) (w 0x9c786816f0c26 0x244c78780b716b6 0xcc5308615007a 0x132401289391312))) (q (q (w 0x7bc78988e914ee 0xcbc6f080f3008e 0x29fc014801112b6 0xb400a8a371402) (w 0x1c3a881190006 0xba006c001001a 0x104008c0010232 0x344f481190d9a)) (q (w 0x3c0400740158002 0x1c022895b002a 0x6453f82cb06e6 0x4452380031402) (w 0x344f481190d9a 0x41472e40038002 0x40c0845f022a 0x2e40a48fdc801b)))))) (q (q (q (q (q (w 0x1ab44ca83d90012 0x19342988c770e76 0x5c20782410072 0xc0c6ec8035001a) (w 0xd840168d9d000e 0xfa008c0010006 0x36740038751001a 0x37640088407005a)) (q (w 0x60408a400d8006 0x340cb804f1cba 0xc0028d9d005a 0x361b08002800b) (w 0x15946238ee11b21 0x61408f822b0482 0x23cc5e4865318ee 0xda008c0011cf6))) (q (q (w 0x562b2892b0b1a 0x544988ce30351 0x39ec479885b0022 0x3a008cc770ea2) (w 0x140088015964e 0xc0168007001a 0x1c01680108033 0x2d1c68f40258006)) (q (w 0xc44ac8f2b1222 0x42424c89370712 0x3c04f8bcb0076 0xc63b8241004a) (w 0x1cec0068407000a 0x400c83c7000e 0x5940ac84768033 0xc44aa81ef02be)))) (q (q (q (w 0x3c24c893119c6 0x6401680110232 0xc63b80070ea2 0x46000800d000a) (w 0x6ba00ccdd90005 0x9bc010822300c6 0x2a4c40f831f0ed2 0x3064011885110aa)) (q (w 0x395c4838bdf03ba 0x1cd40cd8489003e 0x90451a811905da 0x15940008c771796) (w 0x140748007005a 0x7e00c800d0006 0x257a010c0010211 0xac24489171cae))) (q (q (w 0x1264794893d0712 0xc00381190806 0x27c01080010482 0x14001801f001e) (w 0x660088019001a 0x299451784030015 0xc63b8019005a 0x2a008c011000a)) (q (w 0x2e00182c9164e 0x6600880490009 0x57c0b28159109d 0x27b466f84b703de) (w 0x6400784030932 0x1d4408c800b13ce 0x278c0068005000e 0x40018c770022))))) (q (q (w 0x2c00e80048017 0x6c00140118006 0x5600a80028033 0x316c0048e57168d) (w 0x464201801701e2 0x114401a8013000e 0x40018019081e 0xc007800d187a)) (q (w 0x14008801501d2 0x400583030016 0x30086 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h60 h64 h76 h92 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544160 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z821 76),(R Z4076 u60 60),(R u76 Z821 76),(R u76 Z821 76)⟩,Z1603,Z2471⟩,⟨⟨(R u76 Z184 76),Z3727,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1040 u92 92),Z4167,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1848,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3903,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1221,Z2029,(R u57 Z2921 57)⟩,⟨⟨(R Z669 u69 69),Z4000,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2329,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u50 50),(R Z4098 u60 60),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1656,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3787,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1896 101),Z2795⟩,⟨⟨(R u106 Z505 106),Z3944,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1265 121),Z2055,(R u57 Z2953 57)⟩,⟨⟨Z719,Z4019,Z719,Z719⟩,Z1537,(R u106 Z2368 106),Z3298⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z945,Z4127,Z945,Z945⟩,(R u114 (R u106 Z1752 106) 114),(R Z2642 u123 123)⟩,⟨⟨(R Z347 u69 69),Z3827,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z2838⟩,⟨⟨(R u76 Z546 76),Z3962,(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R Z1338 u92 92) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z772,Z4037,Z772,Z772⟩,Z1557,Z2394,Z3315⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z988,(R Z4151 u60 60),Z988,Z988⟩,Z1800,Z2681⟩,⟨⟨(R u1 Z417 1),Z3877,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,(R u101 Z1997 101),(R Z2884 u64 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3981,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u21 Z1449 21),(R (R Z2221 u108 108) u123 123),Z3198⟩,⟨⟨(R Z799 u12 12),Z4056,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1583,Z2421,Z3347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4080,Z830,Z830⟩,(R Z1627 u28 28),(R Z2483 u108 108)⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R Z1865 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z491,Z3908,Z491,Z491⟩,Z1226,Z2043,(R u57 Z2925 57)⟩,⟨⟨Z684,Z4007,Z684,Z684⟩,Z1516,Z2343,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,Z4102,Z923,Z923⟩,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z317,Z3793,Z317,Z317⟩,(R u85 Z1106 85),Z1905,Z2803⟩,⟨⟨Z528,Z3948,Z528,Z528⟩,(R u121 Z1277 121),Z2060,(R u57 Z3013 57)⟩,⟨⟨Z725,Z4024,Z725,Z725⟩,Z1541,(R u106 Z2373 106),Z3302⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z957,Z4131,Z957,Z957⟩,(R u106 Z1756 106),Z2653⟩,⟨⟨Z377,Z3832,Z377,Z377⟩,(R u85 Z1159 85),Z1958,Z2849⟩,⟨⟨Z551,Z3966,Z551,Z551⟩,(R Z1362 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1561,Z2401,Z3319⟩⟩,⟨⟨⟨Z157,Z3665,Z157,Z157⟩,⟨(R Z1010 u28 28),Z4155,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1810,(R u114 Z2686 114)⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2009,Z2903⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,(R u85 Z1481 85),Z2276,(R Z3206 u122 122)⟩,⟨⟨Z807,(R Z4062 u60 60),Z807,Z807⟩,Z1587,Z2427,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4086,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1631 u28 28) u64 64),Z2488⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,(R u85 Z1065 85),(R Z1869 u108 108),Z2768⟩,⟨⟨(R u76 Z497 76),Z3914,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1233,Z2047,(R u57 Z2929 57)⟩,⟨⟨Z697,(R Z4011 u60 60),Z697,Z697⟩,Z1520,(R u106 Z2356 106),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 Z928 114),Z4108,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u101 (R u65 Z1692 65) 101),Z2615⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,(R u85 Z1110 85),(R u37 Z1915 37),Z2813⟩,⟨⟨Z532,Z3954,Z532,Z532⟩,(R Z1309 u28 28),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z748,Z4029,Z748,Z748⟩,Z1545,Z2382,Z3306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z4136,Z970,Z970⟩,Z1773,(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,(R u85 Z1169 85),(R u37 Z1974 37),Z2856⟩,⟨⟨Z557,Z3971,Z557,Z557⟩,(R Z1366 u28 28),(R u44 Z2179 44),Z3158⟩,⟨⟨Z785,(R Z4047 u60 60),Z785,Z785⟩,Z1566,Z2412,Z3325⟩⟩,⟨⟨⟨Z173,Z3684,Z173,Z173⟩,⟨(R Z1015 u28 28),Z4159,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1815,Z2690⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,Z2019,Z2909⟩,⟨⟨Z645,Z3990,Z645,Z645⟩,Z1496,(R u101 Z2307 101),Z3211⟩,⟨⟨Z812,Z4066,Z812,Z812⟩,Z1592,Z2435,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4094,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1648,(R u114 Z2579 114)⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u114 Z2791 114)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3940,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u57 Z1242 57),Z2051,(R u121 Z2942 121)⟩,⟨⟨Z707,Z4015,Z707,Z707⟩,Z1530,(R u106 Z2362 106),Z3294⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,⟨Z941,Z4112,Z941,Z941⟩,Z1712,Z2620⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2824⟩,⟨⟨(R u76 Z542 76),(R Z3958 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1313,(R u121 Z2106 121),Z3105⟩,⟨⟨Z760,Z4033,Z760,Z760⟩,Z1550,Z2389,Z3310⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z983,Z4140,Z983,Z983⟩,Z1785,(R u114 Z2676 114)⟩,⟨⟨Z404,Z3873,Z404,Z404⟩,Z1182,(R u101 Z1987 101),Z2863⟩,⟨⟨(R u76 Z596 76),Z3977,(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1390 u92 92) u123 123),Z2211,(R Z3181 u64 64)⟩,⟨⟨Z792,Z4051,Z792,Z792⟩,Z1572,Z2416,Z3333⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3722,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1036 u92 92),Z4163,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u44 Z1835 44),Z2698⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,Z1217,Z2024,(R u57 Z2915 57)⟩,⟨⟨Z651,Z3994,Z651,Z651⟩,Z1504,(R u101 Z2316 101),(R Z3233 u64 64)⟩,⟨⟨(R u76 Z816 76),Z4072,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1598,(R u44 Z2453 44),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z822 76),Z4077,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1604,Z2475⟩,⟨⟨(R u76 Z185 76),Z3729,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1041 u92 92),Z1850,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z486 76),Z3904,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1222,Z2030,(R u57 Z2922 57)⟩,⟨⟨(R Z670 u69 69),Z4003,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,Z2332,Z3241⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u50 50),Z4099,(R Z908 u50 50),(R Z908 u50 50)⟩,(R Z1657 u92 92),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z305,Z3789,Z305,Z305⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u114 Z2796 114)⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,(R u121 Z1268 121),Z2056,(R u57 Z3010 57)⟩,⟨⟨Z720,Z4020,Z720,Z720⟩,Z1538,Z2369,Z3299⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z946,Z4128,Z946,Z946⟩,(R u106 Z1753 106),(R Z2644 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3828,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1940 101),Z2840⟩,⟨⟨(R u76 Z547 76),Z3963,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1339 u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z773,Z4038,Z773,Z773⟩,Z1558,Z2395,Z3316⟩⟩,⟨⟨⟨Z147,Z3658,Z147,Z147⟩,⟨Z989,Z4152,Z989,Z989⟩,Z1801,Z2682⟩,⟨⟨(R u1 Z421 1),Z3878,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1193,(R u101 Z1998 101),(R Z2885 u64 64)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3982,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u21 Z1452 21),(R Z2222 u123 123),Z3200⟩,⟨⟨(R u76 Z804 76),Z4058,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1584,Z2424,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4083,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1628 u28 28) u64 64),(R Z2484 u108 108)⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,(R u85 Z1060 85),(R Z1866 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z492 106),Z3909,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1227,Z2044,(R u57 Z2926 57)⟩,⟨⟨Z688,Z4008,Z688,Z688⟩,Z1517,Z2344,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z924 114),Z4104,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨(R Z323 u5 5),Z3797,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2806⟩,⟨⟨Z529,Z3949,Z529,Z529⟩,(R u121 Z1280 121),Z2061,(R u57 Z3014 57)⟩,⟨⟨Z736,Z4025,Z736,Z736⟩,Z1542,(R u106 Z2374 106),Z3303⟩⟩,⟨⟨⟨Z113,Z3591,Z113,Z113⟩,⟨Z962,Z4132,Z962,Z962⟩,(R u114 Z1757 114),Z2654⟩,⟨⟨Z378,Z3833,Z378,Z378⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2850⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,(R Z1363 u28 28),Z2170,(R u121 Z3143 121)⟩,⟨⟨Z779,Z4044,Z779,Z779⟩,Z1562,Z2402,Z3321⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,⟨(R Z1011 u28 28),(R Z4156 u60 60),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1811,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,Z2011,Z2906⟩,⟨⟨Z621,Z3986,Z621,Z621⟩,(R u85 Z1487 85),(R u37 Z2278 37),(R Z3207 u122 122)⟩,⟨⟨(R u76 Z808 76),Z4063,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1588,Z2428,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4089,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1632 u28 28) u64 64),(R Z2511 u50 50)⟩,⟨⟨Z287,Z3761,Z287,Z287⟩,(R u85 Z1066 85),(R Z1870 u108 108),(R Z2776 u50 50)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z3915 u60 60),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1234,Z2048,(R u121 Z2939 121)⟩,⟨⟨Z698,(R Z4012 u60 60),Z698,Z698⟩,Z1525,Z2358,Z3291⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z929 114),Z4109,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u101 (R u65 Z1698 65) 101),Z2616⟩,⟨⟨Z333,Z3818,Z333,Z333⟩,(R u85 Z1111 85),Z1931,Z2814⟩,⟨⟨(R Z534 u12 12),Z3955,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1310 u28 28),(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,Z1546,Z2385,Z3307⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z971,Z4137,Z971,Z971⟩,Z1774,(R (R Z2673 u50 50) u60 60)⟩,⟨⟨Z401,Z3861,Z401,Z401⟩,(R u85 Z1170 85),Z1983,Z2858⟩,⟨⟨Z558,Z3972,Z558,Z558⟩,Z1367,Z2183,Z3178⟩,⟨⟨Z786,Z4048,Z786,Z786⟩,Z1569,Z2413,Z3327⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1025,Z4160,Z1025,Z1025⟩,Z1817,Z2691⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,Z2020,Z2910⟩,⟨⟨Z647,Z3991,Z647,Z647⟩,Z1500,(R u101 Z2310 101),Z3225⟩,⟨⟨Z813,Z4067,Z813,Z813⟩,Z1595,(R u44 Z2436 44),Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3508,Z35,Z35⟩,⟨Z883,Z4095,Z883,Z883⟩,(R Z1653 u92 92),(R u114 Z2580 114)⟩,⟨⟨(R Z294 u69 69),Z3773,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u114 Z2792 114)⟩,⟨⟨Z502,Z3941,Z502,Z502⟩,(R u57 Z1245 57),Z2052,(R u121 Z2943 121)⟩,⟨⟨Z713,Z4016,Z713,Z713⟩,Z1532,Z2365,Z3295⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z942,Z4113,Z942,Z942⟩,(R u106 Z1749 106),Z2630⟩,⟨⟨Z343,Z3824,Z343,Z343⟩,(R u21 Z1133 21),(R u101 Z1936 101),Z2829⟩,⟨⟨(R u76 Z543 76),Z3959,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1314 u28 28),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z768,Z4034,Z768,Z768⟩,Z1551,Z2390,Z3311⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,Z4148,Z984,Z984⟩,Z1796,(R u114 Z2677 114)⟩,⟨⟨Z405,Z3874,Z405,Z405⟩,Z1187,(R u101 Z1988 101),Z2875⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z3978 u60 60),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2217 u108 108) u123 123),(R Z3182 u64 64)⟩,⟨⟨Z793,Z4052,Z793,Z793⟩,Z1573,Z2417,Z3337⟩⟩,⟨⟨⟨Z179,Z3724,Z179,Z179⟩,⟨(R Z1037 u92 92),Z4164,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u44 Z1836 44),Z2700⟩,⟨⟨Z465,Z3899,Z465,Z465⟩,Z1218,Z2025,(R u57 Z2916 57)⟩,⟨⟨(R Z665 u69 69),Z3997,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1507,(R u101 Z2317 101),(R Z3234 u64 64)⟩,⟨⟨Z818,Z4073,Z818,Z818⟩,Z1599,(R Z2459 u64 64),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3460,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z823,Z4078,Z823,Z823⟩,Z1605,Z2477⟩,⟨⟨(R u76 Z187 76),Z3730,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1044 21),Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z488 76),Z3905,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1223,Z2031,(R u57 Z2923 57)⟩,⟨⟨Z671,Z4004,Z671,Z671⟩,Z1514,Z2333,Z3245⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4100,Z921,Z921⟩,(R Z1658 u92 92),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z308,Z3791,Z308,Z308⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u114 Z2797 114)⟩,⟨⟨Z524,Z3946,Z524,Z524⟩,(R u121 Z1271 121),Z2057,(R u57 Z3011 57)⟩,⟨⟨Z723,Z4021,Z723,Z723⟩,Z1539,Z2370,Z3300⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z954,Z4129,Z954,Z954⟩,(R u114 Z1754 114),(R Z2646 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3829,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2841⟩,⟨⟨(R u76 Z548 76),Z3964,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1559,Z2399,Z3317⟩⟩,⟨⟨⟨Z151,Z3661,Z151,Z151⟩,⟨Z990,Z4153,Z990,Z990⟩,Z1808,(R u114 Z2684 114)⟩,⟨⟨Z429,Z3879,Z429,Z429⟩,Z1195,(R u101 Z1999 101),Z2900⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z3983,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1470,(R u44 Z2228 44),Z3204⟩,⟨⟨Z805,Z4060,Z805,Z805⟩,Z1585,Z2425,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4084,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1629 u28 28) u64 64),(R Z2486 u108 108)⟩,⟨⟨(R Z272 u5 5),Z3756,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1061 85),Z1867,Z2753⟩,⟨⟨(R u106 Z495 106),Z3911,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1228,Z2045,(R u57 Z2927 57)⟩,⟨⟨Z694,Z4009,Z694,Z694⟩,Z1518,Z2345,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z925 114),Z4105,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u37 (R u1 Z1677 1) 37),Z2601⟩,⟨⟨(R Z326 u5 5),Z3810,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2811⟩,⟨⟨Z530,Z3951,Z530,Z530⟩,Z1282,Z2064,(R u57 Z3015 57)⟩,⟨⟨Z742,Z4027,Z742,Z742⟩,Z1543,Z2375,Z3304⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z967,Z4134,Z967,Z967⟩,(R u114 (R u106 Z1758 106) 114),Z2657⟩,⟨⟨Z379,Z3835,Z379,Z379⟩,(R u85 Z1167 85),(R u37 Z1961 37),Z2852⟩,⟨⟨Z555,Z3968,Z555,Z555⟩,(R Z1364 u28 28),(R u44 Z2175 44),(R u121 Z3144 121)⟩,⟨⟨Z780,Z4045,Z780,Z780⟩,Z1563,Z2409,Z3322⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1013 u28 28),(R Z4157 u60 60),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1813,(R u114 Z2688 114)⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2016,Z2907⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,(R u85 Z1490 85),Z2299,(R Z3209 u122 122)⟩,⟨⟨(R u76 Z809 76),Z4064,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1589,Z2432,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1642,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z288,Z3762,Z288,Z288⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R Z2778 u50 50)⟩,⟨⟨(R u76 Z499 76),Z3916,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1235,Z2049,(R u121 Z2940 121)⟩,⟨⟨Z700,Z4013,Z700,Z700⟩,Z1527,Z2359,Z3292⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z4110,Z930,Z930⟩,(R u101 (R u65 Z1703 65) 101),Z2618⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2815⟩,⟨⟨(R u76 Z539 76),Z3956,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1311 u28 28),(R u121 (R u106 Z2100 106) 121),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z751,(R Z4031 u60 60),Z751,Z751⟩,Z1547,Z2386,Z3308⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R Z4138 u60 60),Z980,Z980⟩,Z1775,(R u114 Z2674 114)⟩,⟨⟨Z402,Z3866,Z402,Z402⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z2859⟩,⟨⟨Z564,Z3974,Z564,Z564⟩,Z1384,Z2188,(R Z3179 u64 64)⟩,⟨⟨Z787,Z4049,Z787,Z787⟩,Z1570,Z2414,Z3328⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3719,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1028,Z4161,Z1028,Z1028⟩,Z1818,Z2692⟩,⟨⟨(R u65 Z450 65),Z3896,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2022,Z2911⟩,⟨⟨Z648,Z3992,Z648,Z648⟩,Z1501,(R u101 Z2311 101),Z3228⟩,⟨⟨(R u76 Z814 76),Z4069,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1596,(R u44 Z2442 44),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3509,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z4096,Z894,Z894⟩,(R Z1654 u92 92),(R u114 Z2583 114)⟩,⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u101 Z1894 101),Z2793⟩,⟨⟨(R u106 Z503 106),Z3942,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1248 57),Z2053,(R u121 Z2944 121)⟩,⟨⟨Z715,Z4017,Z715,Z715⟩,Z1533,(R u106 Z2366 106),Z3296⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z943,Z4124,Z943,Z943⟩,(R u114 Z1750 114),Z2639⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z2832⟩,⟨⟨(R u76 Z544 76),Z3960,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2150 106),(R u57 Z3111 57)⟩,⟨⟨Z769,Z4035,Z769,Z769⟩,Z1553,Z2391,Z3312⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,Z4149,Z985,Z985⟩,Z1798,Z2678⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3979,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2219 u108 108) u123 123),Z3183⟩,⟨⟨Z797,Z4053,Z797,Z797⟩,Z1580,Z2418,Z3339⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3725,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1038,(R Z4165 u60 60),Z1038,Z1038⟩,Z1841,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z476,Z3900,Z476,Z476⟩,Z1219,Z2026,(R u57 Z2918 57)⟩,⟨⟨(R Z666 u69 69),Z3998,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1510,(R u101 Z2320 101),(R Z3235 u64 64)⟩,⟨⟨Z819,Z4074,Z819,Z819⟩,Z1601,Z2464,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,Z4079,Z827,Z827⟩,Z1606,(R Z2482 u108 108)⟩,⟨⟨Z190,Z3732,Z190,Z190⟩,(R u21 Z1045 21),Z1860,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3906,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1224,Z2042,(R u57 Z2924 57)⟩,⟨⟨Z678,Z4006,Z678,Z678⟩,Z1515,Z2339,Z3247⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z922 114),Z4101,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1659,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z309,Z3792,Z309,Z309⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z525,Z3947,Z525,Z525⟩,(R u121 Z1274 121),Z2058,(R u57 Z3012 57)⟩,⟨⟨Z724,Z4022,Z724,Z724⟩,Z1540,(R u106 Z2372 106),Z3301⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z956,(R Z4130 u60 60),Z956,Z956⟩,(R u114 (R u106 Z1755 106) 114),Z2647⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,(R u85 Z1157 85),Z1957,Z2842⟩,⟨⟨Z550,Z3965,Z550,Z550⟩,Z1341,(R (R u106 Z2168 106) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1560,Z2400,Z3318⟩⟩,⟨⟨⟨Z154,Z3663,Z154,Z154⟩,⟨Z992,Z4154,Z992,Z992⟩,Z1809,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u101 Z2000 101),Z2902⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,(R u85 Z1475 85),(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),(R Z3205 u122 122)⟩,⟨⟨Z806,Z4061,Z806,Z806⟩,Z1586,Z2426,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4085,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1630 u64 64),(R Z2487 u108 108)⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,(R u85 Z1062 85),(R Z1868 u108 108),Z2767⟩,⟨⟨(R u76 Z496 76),Z3913,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1232,Z2046,(R u57 Z2928 57)⟩,⟨⟨Z696,Z4010,Z696,Z696⟩,Z1519,Z2349,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z927 114),Z4107,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u37 (R u1 Z1678 1) 37),Z2607⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2812⟩,⟨⟨Z531,Z3952,Z531,Z531⟩,Z1288,(R u57 Z2080 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z747,Z4028,Z747,Z747⟩,Z1544,Z2379,Z3305⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z968,Z4135,Z968,Z968⟩,Z1765,Z2666⟩,⟨⟨Z399,Z3839,Z399,Z399⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2855⟩,⟨⟨Z556,Z3969,Z556,Z556⟩,(R Z1365 u28 28),(R u44 Z2177 44),Z3155⟩,⟨⟨Z781,Z4046,Z781,Z781⟩,Z1565,Z2411,Z3323⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3675,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1014 u28 28),Z4158,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1814,(R u114 Z2689 114)⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1201,Z2017,Z2908⟩,⟨⟨(R Z643 u5 5),Z3988,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1493 85),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨⟨(R u76 Z810 76),Z4065,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1591,Z2434,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1647,(R u114 Z2570 114)⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u114 Z2790 114)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3917,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u57 Z1239 57),Z2050,(R u121 Z2941 121)⟩,⟨⟨Z701,Z4014,Z701,Z701⟩,Z1529,(R u106 Z2361 106),Z3293⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z4111 u60 60),Z936,Z936⟩,(R u101 (R u65 Z1704 65) 101),Z2619⟩,⟨⟨Z335,Z3821,Z335,Z335⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2823⟩,⟨⟨(R u76 Z541 76),Z3957,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1312 u28 28),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z756,Z4032,Z756,Z756⟩,Z1548,Z2388,Z3309⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z982,Z4139,Z982,Z982⟩,Z1782,(R u114 Z2675 114)⟩,⟨⟨Z403,Z3868,Z403,Z403⟩,Z1180,(R u101 Z1986 101),Z2862⟩,⟨⟨(R u76 Z592 76),Z3976,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1389 u92 92) u123 123),Z2196,(R Z3180 u64 64)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1571,Z2415,Z3331⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3721,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1034,(R Z4162 u60 60),Z1034,Z1034⟩,(R u44 Z1823 44),Z2693⟩,⟨⟨Z455,Z3897,Z455,Z455⟩,Z1216,Z2023,(R u57 Z2914 57)⟩,⟨⟨Z650,Z3993,Z650,Z650⟩,Z1503,(R u101 Z2313 101),(R Z3232 u64 64)⟩,⟨⟨(R u76 Z815 76),Z4070,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1597,(R u44 Z2448 44),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z4097 u60 60),Z897,Z897⟩,(R Z1655 u92 92),(R u114 Z2586 114)⟩,⟨⟨(R Z297 u69 69),Z3786,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2794⟩,⟨⟨(R u106 Z504 106),Z3943,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1251 57),Z2054,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z718,Z4018,Z718,Z718⟩,Z1536,(R u106 Z2367 106),Z3297⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z944,Z4126,Z944,Z944⟩,Z1751,(R Z2641 u123 123)⟩,⟨⟨Z346,Z3826,Z346,Z346⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2837⟩,⟨⟨(R u76 Z545 76),Z3961,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2152 106),(R u57 Z3112 57)⟩,⟨⟨Z771,Z4036,Z771,Z771⟩,Z1554,Z2392,Z3314⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨Z986,Z4150,Z986,Z986⟩,Z1799,Z2680⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z3980,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R Z1393 u123 123),(R (R Z2220 u108 108) u123 123),(R Z3184 u64 64)⟩,⟨⟨(R Z798 u12 12),Z4055,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1582,Z2420,Z3341⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3726,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1039 u92 92),(R Z4166 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1847,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z480 u12 12),Z3902,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1220,Z2028,(R u57 Z2919 57)⟩,⟨⟨(R Z668 u69 69),Z3999,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2325,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z820 76),Z4075,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1602,Z2469,Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
