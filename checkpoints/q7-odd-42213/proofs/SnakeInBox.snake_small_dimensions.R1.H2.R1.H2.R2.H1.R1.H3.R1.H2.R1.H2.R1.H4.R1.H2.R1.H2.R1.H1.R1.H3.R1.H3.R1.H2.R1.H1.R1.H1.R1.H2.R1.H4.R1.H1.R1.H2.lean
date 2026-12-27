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
private def s2544160 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289417) (lf 7449747535) (lf 1720444884831944766)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 68725718605853) (lf 3309863)) (node (lf 14429708439) (lf 139100906021045) (lf 15906709701) (lf 3309923)) (node (lf 35736342732817) (lf 811075) (lf 132507191861423) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 62128917192783) (lf 141304224686305)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 14832738461) (lf 3473717)) (node (lf 17044376608787) (lf 35738356211743) (lf 62129454243913) (lf 3375473)) (node (lf 12953329809) (lf 56630687883271) (lf 9445818463007429755056) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 132505178579145) (lf 3293443)) (node (node (lf 84672462880915) (lf 139653412798566) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973036711958) (lf 123710025195735) (lf 3506497)) (node (lf 85837127663780156267462668) (lf 140200686117047) (lf 15638012073) (lf 3506557)) (node (lf 10773132750418740527108) (lf 1044949476249747652) (lf 2089191) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 139650862661696) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 5839052823) (lf 3293463)) (node (lf 10537312389) (lf 35738222026781) (lf 6510338141) (lf 3473751)) (node (lf 122606218076311) (lf 1441187618913386528) (lf 13429734148749316948012) (lf 105562780467216)) (node (lf 56628540137479) (lf 1679437) (lf 14020088513050675216444) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 14027448519) (lf 1153061708313116862)) (node (node (lf 17043571204103) (lf 123158724870216) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833297) (lf 68725718491165) (lf 3457321)) (node (lf 118208171532435) (lf 139101174472877) (lf 15839592644) (lf 3457383)) (node (lf 10805829789) (lf 13758963909) (lf 62129856946225) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 53331750395921) (lf 141303956250817)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716796102272647188) (lf 69825498701915) (lf 3408183)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 1621357445551800392) (lf 3539313)) (node (lf 8265006124671624773776) (lf 118210990497927) (lf 1007715) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 139650191573046) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 132505178546321) (lf 3416479)) (node (node (lf 1243008891726479364) (lf 2031851) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819292311) (lf 123710025162911) (lf 3375433)) (node (lf 121508719730843) (lf 105015911309471) (lf 136904835670185) (lf 3408255)) (node (lf 12148088997) (lf 1044949476249731208) (lf 1892535) (lf 12885426211))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 62125695672361) (lf 14967038151) (lf 3391773)) (node (lf 47830836371475) (lf 35738221977629) (lf 141302345490653) (lf 3211609)) (node (lf 8191075032088930599054) (lf 141300197728433) (lf 16980484301) (lf 117657408552976)) (node (lf 100616656707719) (lf 7315496973) (lf 141304224653533) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 14966972615) (lf 141304358969585)) (node (node (lf 87420906365063) (lf 131954818023496) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607889) (lf 16980353243) (lf 3244331)) (node (lf 10134659209) (lf 139100905971869) (lf 129757942939812) (lf 3260777)) (node (lf 106113677910161) (lf 13490495621) (lf 13577312604388730732592) (lf 15771861020))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 62128917192721) (lf 9482770506747171700928)) (node (node (lf 7674638256168252833928) (lf 16644833376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12617949332) (lf 69825498701855) (lf 3522871)) (node (lf 837756402579759250) (lf 69823216672799) (lf 15638257865) (lf 3449251)) (node (lf 417827) (lf 8486466154191170060422) (lf 811059) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 5839151123) (lf 3383707)) (node (node (lf 99516339626131) (lf 17047576702) (lf 99516339626131) (lf 99516339626131)) (lf 4094124083) (lf 140202699612375) (lf 3195211)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 909419) (lf 3539327)) (node (lf 6641602578041397330052) (lf 1794253) (lf 8523849851) (lf 1597603))) (node (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446953) (lf 6376104027) (lf 3490079)) (node (lf 47832447049751) (lf 68723839311901) (lf 141302345474209) (lf 3211615)) (node (lf 8191210140077751713934) (lf 1153027620231151792) (lf 69826572574823) (lf 131951059927056)) (node (lf 1384489) (lf 15906513101) (lf 140754468831420) (lf 16912449571)))) (node (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 14966972559) (lf 141304358772929)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 15101304989) (lf 3440943)) (node (lf 10067542152) (lf 1564735) (lf 13208337187768711561254) (lf 3162479)) (node (lf 12953329821) (lf 1630279) (lf 9445818464107210014928) (lf 139648446742556))) (node (node (node (lf 4764852231) (lf 117659958689846) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 132506252353743) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 15772467302) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 52232641437727) (lf 3375425)) (node (lf 1286173) (lf 106115691405471) (lf 16175145161) (lf 3391869)) (node (lf 1351717) (lf 7047094345) (lf 2089209) (lf 138549069316126))) (node (node (node (lf 22541129293829) (lf 15772155968) (lf 22541129293829) (lf 22541129293829)) (lf 16040452239) (lf 14765555860) (lf 3490065)) (node (node (lf 1286293) (lf 16913465468) (lf 1286293) (lf 1286293)) (lf 12685107355) (lf 9371954918371161129118) (lf 3457357)) (node (lf 86441664369572614550798358) (lf 1441187619047702576) (lf 1958123) (lf 10939924496)) (node (lf 30239321546759) (lf 1925327) (lf 8523833403) (lf 14362632278))) (node (node (node (lf 7379454313395251101828) (lf 16107724912) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 14967070875) (lf 3227941)) (node (lf 12282159251) (lf 95509714816837451367415836) (lf 1153045214564941984) (lf 3473761)) (node (lf 53328528793629) (lf 1597507) (lf 69826572574767) (lf 86871887822876)) (node (lf 10920940888539839889416) (lf 14832738445) (lf 2089087) (lf 98967321215016))))) (node (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 7449862223) (lf 1720444884026638398)) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 68725987057741) (lf 3375401)) (node (lf 12282159239) (lf 106115557138605) (lf 15906709669) (lf 3359079)) (node (lf 53328528777233) (lf 1614019) (lf 8855513644349823500462) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 53331750395977) (lf 141304224686273)) (node (node (lf 82209907429036952849072136) (lf 16644751446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 16980353181) (lf 3506485)) (node (lf 32437673631771) (lf 69823350956087) (lf 62129454243881) (lf 3408241)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 1007733) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 132506252353741) (lf 3318163)) (node (node (lf 1220629) (lf 16107044971) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 140202833862875) (lf 3522881)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 136905372803273) (lf 3539325)) (node (lf 99517413531813) (lf 936859236700815496) (lf 2089175) (lf 12080930868))) (node (node (node (lf 11342520455) (lf 13422362691) (lf 11342520455) (lf 11342520455)) (lf 35737416622097) (lf 52232641470487) (lf 3162395)) (node (lf 12147990677) (lf 68723839311931) (lf 6510338081) (lf 3490135)) (node (lf 122606218043535) (lf 106115691421873) (lf 13429788191944845393964) (lf 9664225296)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 14020088513050138345532) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 14966989007) (lf 141304359002361)) (node (node (lf 25840603766799) (lf 126457259802696) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 15101305051) (lf 3506473)) (node (lf 118208171532423) (lf 139101174472861) (lf 15839592612) (lf 3506535)) (node (lf 10805829777) (lf 13758963909) (lf 13577312605488510992464) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 16644472884) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 62128917192777) (lf 141303956119745)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025196665124454420) (lf 69825498701911) (lf 3424567)) (node (lf 87421711769747) (lf 69823216705591) (lf 1621357445551554600) (lf 3359091)) (node (lf 1335331) (lf 127007083520135) (lf 1007699) (lf 109961766567966))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122137102) (lf 132506252353681) (lf 3449251)) (node (node (lf 10537312403) (lf 16912449643) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 140202833862863) (lf 3424585)) (node (lf 121508719763613) (lf 105015642808479) (lf 9150666052579047833768) (lf 3441023)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 1761463) (lf 12886237248))) (node (node (node (lf 92918464454789) (lf 15033172035) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605713) (lf 122060220711062) (lf 3490077)) (node (lf 47832446984211) (lf 68723839311925) (lf 141302345490641) (lf 3227993)) (node (lf 8191210140627843104918) (lf 141300197728417) (lf 16980484269) (lf 123154966773776)) (node (lf 127005875314855) (lf 100344827939109294114897932) (lf 141304224522429) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 16040714439) (lf 141304358969569)) (node (node (lf 96216999387271) (lf 16644636744) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497320616) (lf 14832853149) (lf 3260715)) (node (lf 87970997764232) (lf 7084401006900703232156) (lf 1892455) (lf 3178861)) (node (lf 123705863954577) (lf 1679557) (lf 141303419347121) (lf 131951865233436))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 123709085573321) (lf 9482770506747171569856)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 12148048020) (lf 69825364451415) (lf 3391803)) (node (lf 981871590655615122) (lf 69823216607263) (lf 15638257833) (lf 3187075)) (node (lf 811043) (lf 8486466157489704943750) (lf 679987) (lf 15771877406))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1802436) (lf 3178761)) (node (node (lf 10537312403) (lf 16644964464) (lf 10537312403) (lf 10537312403)) (lf 8254873627) (lf 122610245099679) (lf 3244363)) (node (lf 8117288054694580748428) (lf 9371806279240076607646) (lf 876643) (lf 85771570872336)) (node (lf 1368103) (lf 1925325) (lf 8389615707) (lf 13422362659))) (node (node (node (lf 11342585993) (lf 1925187) (lf 11342585993) (lf 11342585993)) (lf 62125695639569) (lf 8255135771) (lf 3522847)) (node (lf 47832446984199) (lf 33538661785629) (lf 141302345375905) (lf 3318163)) (node (lf 1318945) (lf 1153027620231151776) (lf 62129856897103) (lf 16644177936)) (node (lf 26940786663461) (lf 14832738501) (lf 140754468700348) (lf 16912769148)))) (node (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 16040714383) (lf 141304224751857)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 139103322218701) (lf 3375413)) (node (lf 10738647176) (lf 35738356244535) (lf 13208364209916567142438) (lf 3211631)) (node (lf 15100813469) (lf 56630687899719) (lf 9445818464107210014896) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 123709085573265) (lf 3227907)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 69825364418591) (lf 3408193)) (node (lf 51129237069845) (lf 140200686117051) (lf 16175145129) (lf 3416479)) (node (lf 29140078370853) (lf 5436416009) (lf 2040039) (lf 139648580960286))) (node (node (node (lf 40134926016521) (lf 131954281152576) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 1761367) (lf 3490067)) (node (node (lf 12147925125) (lf 17047683198) (lf 12147925125) (lf 12147925125)) (lf 12819325083) (lf 9371954918370892693662) (lf 3457359)) (node (lf 86441664369572614550798350) (lf 1441187619047702560) (lf 1941613) (lf 92368640737296)) (node (lf 56628540153895) (lf 1794243) (lf 2072701) (lf 15033172003))) (node (node (node (lf 24740957921293) (lf 2031683) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 122060556427418) (lf 3309861)) (node (lf 14429642899) (lf 106115557187765) (lf 1153045214564843680) (lf 3490145)) (node (lf 35736342749201) (lf 565315) (lf 69826438291535) (lf 10469269532)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 69827243663455) (lf 100066832859176))))) (node (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 7449731087) (lf 14093884496544365527102)) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 53332555702301) (lf 3408169)) (node (lf 14429642887) (lf 106115557138589) (lf 15637979301) (lf 3408231)) (node (lf 53330676293661) (lf 1630403) (lf 9372022478413690945710) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 62127843418185) (lf 141304224555201)) (node (node (lf 82209907429036952849055752) (lf 138552827412566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363716799950764785700) (lf 9298167940976811278492) (lf 3522869)) (node (lf 50029859676187) (lf 69823350956079) (lf 57731273269289) (lf 3457393)) (node (lf 15101075617) (lf 118211393167559) (lf 958563) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 16644489270) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 123709085556881) (lf 3326211)) (node (node (lf 29139004465171) (lf 16108052592) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036613654) (lf 123710025195679) (lf 3547567)) (node (lf 88521223397525) (lf 140200686117039) (lf 136905372803241) (lf 3359103)) (node (lf 11611218085) (lf 1044945627757707400) (lf 2089143) (lf 12214255651))) (node (node (node (lf 13490004103) (lf 13423370312) (lf 13490004103) (lf 13490004103)) (lf 62125695688721) (lf 52232641372183) (lf 3244315)) (node (lf 12147925125) (lf 68723570860061) (lf 6510321697) (lf 3539287)) (node (lf 122608365592727) (lf 106115691323553) (lf 16980517101) (lf 13087408144)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 114852565098911132447113276) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 385069) (lf 16040730831) (lf 141304359002337)) (node (node (lf 43432789811215) (lf 13422649416) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 139103322218715) (lf 3522857)) (node (lf 118209782210711) (lf 103915996946589) (lf 15570862244) (lf 3539303)) (node (lf 12953329823) (lf 1646789) (lf 13577312605488510992432) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 53331750363153) (lf 141303419248833)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716799950764670996) (lf 53332690001951) (lf 3473719)) (node (lf 120407194837147) (lf 69823216705567) (lf 16175145191) (lf 3391859)) (node (lf 303139) (lf 118211393151111) (lf 1007667) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 8855378520966094717072) (lf 3514795)) (node (node (lf 12147925139) (lf 16913358972) (lf 12147925139) (lf 12147925139)) (lf 1531963) (lf 123710025097375) (lf 3457353)) (node (lf 121506572181645) (lf 140200551833759) (lf 1925227) (lf 3473791)) (node (lf 12148121765) (lf 1695949) (lf 17249018089) (lf 1597475))) (node (node (node (lf 11342520453) (lf 15033983072) (lf 11342520453) (lf 11342520453)) (lf 62126769446957) (lf 6510272585) (lf 3522845)) (node (lf 30238650327047) (lf 35738221912093) (lf 141302345490593) (lf 3277145)) (node (lf 8191210140627843104910) (lf 141300197630113) (lf 9298240007368015970476) (lf 126453501706256)) (node (lf 8486322024707362447522) (lf 14027432133) (lf 139104127525053) (lf 2031651)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 13893165199) (lf 141304358969537)) (node (node (lf 113809185431687) (lf 138551887888456) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 15101305037) (lf 3309867)) (node (lf 87970997764232) (lf 9298023808194401632412) (lf 13208364209916567371846) (lf 3309933)) (node (lf 123708011454623) (lf 13758931077) (lf 141303419314353) (lf 16644276252))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 132505178595529) (lf 9482770506746634698944)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 52232909938719) (lf 3277117)) (node (lf 981886983952629915) (lf 96114251527134608856825886) (lf 136904835915977) (lf 3219847)) (node (lf 1351843) (lf 1646665) (lf 13651140117477859147826) (lf 131951999451166))) (node (node (node (lf 22541129293831) (lf 126456722931776) (lf 22541129293831) (lf 22541129293831)) (lf 12819226767) (lf 1802388) (lf 3244303)) (node (node (lf 10537312389) (lf 138554572243056) (lf 10537312389) (lf 10537312389)) (lf 94905178124558541550665754) (lf 122609976598687) (lf 3293515)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1007723) (lf 86871082516496)) (node (lf 30239724216359) (lf 1695939) (lf 8389615675) (lf 13423108168))) (node (node (node (lf 13490069641) (lf 1925315) (lf 13490069641) (lf 13490069641)) (lf 62126769446929) (lf 14967087323) (lf 3178789)) (node (lf 10256777031044682629126) (lf 68723570810925) (lf 1153045214564942032) (lf 3375457)) (node (lf 18144022470673) (lf 1153027620231053472) (lf 62129856897071) (lf 138548129792016)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 139104060407996) (lf 17046683683)))) (node (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 8781650092566125265038) (lf 141304224751841)) (node (node (lf 113810124955783) (lf 14362173526) (lf 113810124955783) (lf 113810124955783)) (lf 3959873587) (lf 123709890863261) (lf 3391797)) (node (lf 10738630792) (lf 69823350956091) (lf 13208364209366475784230) (lf 3244399)) (node (lf 123705863938193) (lf 56629748359175) (lf 8892402629997261095088) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 132505178595473) (lf 3252619)) (node (node (lf 10403094675) (lf 16644882534) (lf 10403094675) (lf 10403094675)) (lf 11437260579116744491030) (lf 69825364353055) (lf 3440961)) (node (lf 51129505521685) (lf 106115691372719) (lf 16712016073) (lf 3441021)) (node (lf 29139809902597) (lf 99135754491495030974873608) (lf 2040023) (lf 11274616867))) (node (node (node (lf 9740205138888510980100) (lf 16644571200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 6376054855) (lf 3178773)) (node (node (lf 1220741) (lf 139654889193596) (lf 1220741) (lf 1220741)) (lf 104466222637210) (lf 9371950412022486253726) (lf 3359063)) (node (lf 86441664369572614550765582) (lf 11806208975238779502624) (lf 68727060930637) (lf 98965710602256)) (node (lf 56627600613383) (lf 1925339) (lf 14020088513050675347548) (lf 15033720928))) (node (node (node (lf 42333143965709) (lf 2031811) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 1810525) (lf 3162407)) (node (lf 10671546503) (lf 139101174472891) (lf 1153045214430625952) (lf 3514795)) (node (lf 53328528793617) (lf 581699) (lf 69826438291503) (lf 10940022812)) (node (lf 10920940892388331913224) (lf 1695823) (lf 1720444884832075870) (lf 105564391079976))))) (node (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 17249067199)) (node (node (lf 918828892453707908) (lf 117661166649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 68725987057693) (lf 3424553)) (node (lf 14429905047) (lf 139101174472885) (lf 15906414757) (lf 3424615)) (node (lf 53330676293649) (lf 1613893) (lf 1974385) (lf 13087506460))) (node (node (node (lf 10000375941) (lf 15772057652) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 62128917192781) (lf 141303956250849)) (node (node (lf 114910844690577) (lf 139652339056726) (lf 114910844690577) (lf 114910844690577)) (lf 11363716799950764785684) (lf 1826911) (lf 3359031)) (node (lf 10404369013426366930962) (lf 69823350956063) (lf 62129453998121) (lf 3482023)) (node (lf 123708011454609) (lf 113812943986823) (lf 958515) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 138550679928886) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 132506252353737) (lf 3350935)) (node (node (lf 29139004465157) (lf 2031723) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 123710025162959) (lf 3342663)) (node (lf 121506840682651) (lf 140200686117023) (lf 132506789159081) (lf 3383707)) (node (lf 99517145063557) (lf 1044949476249747592) (lf 1892567) (lf 12215148598))) (node (node (node (lf 110512261111943) (lf 14362001475) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 12617996332616565440534) (lf 3293467)) (node (lf 1237015) (lf 35738221977645) (lf 12986944728738600452128) (lf 3178841)) (node (lf 7010483411371519295630) (lf 141300197744817) (lf 16175177901) (lf 109960827043856)) (node (lf 96218610196615) (lf 7315628109) (lf 14020088509751603462204) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 16644374568) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 14027448463) (lf 141304359002305)) (node (node (lf 9961593105863934074886) (lf 15772221512) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 123709890977949) (lf 3162411)) (node (lf 7896026205551422750854) (lf 139100905971885) (lf 15839297700) (lf 3178857)) (node (lf 15100813471) (lf 13490495621) (lf 13577312605488242360368) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 62127843385361) (lf 9482770506747171700960)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12617949348) (lf 69825498701903) (lf 3506487)) (node (lf 102815008776339) (lf 69823216672815) (lf 16712016103) (lf 3252619)) (node (lf 319523) (lf 8486430125394151096454) (lf 811091) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 109964048269376) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 8855446076609906966672) (lf 3547567)) (node (node (lf 1220755) (lf 17046683755) (lf 1220755) (lf 1220755)) (lf 4228358203) (lf 140202833862815) (lf 3162443)) (node (lf 121508719730829) (lf 140200551768223) (lf 893035) (lf 3506559)) (node (lf 12148056197) (lf 1679555) (lf 17181909224) (lf 1335363))) (node (node (node (lf 13490004101) (lf 15435874371) (lf 13490004101) (lf 13490004101)) (lf 35737416572945) (lf 23086153800) (lf 3359007)) (node (lf 47830836371463) (lf 68723839311917) (lf 141302345474257) (lf 3342681)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 1957999) (lf 15771762704)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 140754468831452) (lf 2031779)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 16040845519) (lf 141304358904033)) (node (node (lf 96217938927759) (lf 139651399532616) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 16980386013) (lf 3326251)) (node (lf 10738647188) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3342701)) (node (lf 10805813393) (lf 1613957) (lf 141303419117745) (lf 138548935098396))) (node (node (node (lf 2617368583) (lf 109963377180726) (lf 2617368583) (lf 2617368583)) (lf 15906218149) (lf 114912858284177) (lf 3162371)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 103366241058964) (lf 69825364418639) (lf 3277119)) (node (lf 981886983818403986) (lf 106115691405495) (lf 16712081641) (lf 3375485)) (node (lf 1368227) (lf 5436416071) (lf 8389566517) (lf 16644292638))) (node (node (node (lf 40134925950983) (lf 12885778496) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 1605780) (lf 3457297)) (node (node (lf 12147990677) (lf 139654083887216) (lf 12147990677) (lf 12147990677)) (lf 12819341499) (lf 9371954918371161194654) (lf 3342667)) (node (lf 1302559) (lf 11806208975238779502624) (lf 1941739) (lf 9663963152)) (node (lf 56628003282983) (lf 1794255) (lf 8523833435) (lf 14362001443))) (node (node (node (lf 13490266249) (lf 16107044931) (lf 13490266249) (lf 13490266249)) (lf 106114751783081) (lf 14832853147) (lf 3195173)) (node (lf 10671546515) (lf 68723570810909) (lf 1013431976714698912) (lf 3408225)) (node (lf 35736342749213) (lf 1153027620096835744) (lf 69826572574799) (lf 139647641436176)) (node (lf 10920940892388331929636) (lf 13758931085) (lf 1153060608667254972) (lf 17046986878)))) (node (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 1712209) (lf 141304224751809)) (node (node (lf 927837191354310790) (lf 15772336214) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 16980353229) (lf 3424565)) (node (lf 1269787) (lf 35738356211759) (lf 1908841) (lf 3285391)) (node (lf 123708011454621) (lf 56630687948871) (lf 9445818464107209818288) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 12214689846) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 123709085556937) (lf 3260675)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 105785658228184424664121374) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 106115691372703) (lf 16712016041) (lf 3473789)) (node (lf 10773096719422698307588) (lf 128107132035271) (lf 2039991) (lf 11275624488))) (node (node (node (lf 9731907719) (lf 138551351017536) (lf 9731907719) (lf 9731907719)) (lf 35737416622121) (lf 6376054807) (lf 3277079)) (node (lf 1482901) (lf 1548349) (lf 1843297) (lf 3424599)) (node (lf 88521357615255) (lf 1441187619047604256) (lf 68727060930605) (lf 100065222246416)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 14020088513050675347516) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849681) (lf 68725987057755) (lf 3227943)) (node (lf 12282224791) (lf 103916399665309) (lf 13060772241828601151522) (lf 3539297)) (node (lf 53330676293663) (lf 680003) (lf 110620845065368920025317422) (lf 92369446043676)) (node (lf 97318121808009) (lf 6376005711) (lf 1720444884832075838) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237e0bb832106b5 0x1802470c1c7056d 0x239619888e38ba2 0xcee19d83450441) (w 0x13f21a2c5ab0c01 0xfdc04245ab8c32 0x239e18282b0810b 0x1a9a36ec7470db9)) (q (w 0x12c447248e98e8e 0x23b639d873891d7 0x75415f48ef8dee 0x1a440df820f065e) (w 0x18ec31c863d0cea 0x17fa478c0010c6e 0x15942f748f38ae2 0x51405e813091eb))) (q (q (w 0x18042d682c08263 0x192c326874b0d5e 0x203a0a2c6df0dc6 0x17c031877304de) (w 0x133426283de8c97 0x3c414b82c091ef 0x23ee3a3874491f3 0x178430088fd8e6e)) (q (w 0x5247fc5d10976 0x11aa480c0f701fa 0x115a481c4c7074a 0x23b43914905871e) (w 0x24262c585dd120f 0x242e30f861d10a5 0x242c459862b10bd 0x24360c7811a9217)))) (q (q (q (w 0xce619c83430441 0x19a21a1c18d0235 0x37c22a46698e76 0x24462f888dc921f) (w 0x217a489c73b0d75 0x218248ac6150c16 0x245648a88dd0c3e 0x1eba48bc7350da1)) (q (w 0x46c48cc1a5031a 0x1d143a386f49237 0x194439585b4923b 0x247e30c84f88e57) (w 0x214a34fc7310d3d 0x63c3d2491b9236 0x246e08d891b034a 0x236446d860f10b9))) (q (q (w 0x23a434d4915922a 0xd361a682ca9243 0x1422491c5490b9d 0x1bf437d49258aca) (w 0x249e489869c8df7 0x4a2494c6fb09cd 0x139a094c47305a6 0xe2422942d38dee)) (q (w 0x24ae191860088e7 0x17ca496c7470d71 0x6643bc492f8c1a 0x24ce47486b89263) (w 0x1e0249ac5430b9d 0xa04110493781be 0x24ee0c481689273 0xa8a49ec55b0be9))))) (q (q (q (q (w 0x169c151493f852e 0x16f445342a3855a 0x1fe24a0c5b9055b 0x1d1c390494381be) (w 0x20aa4a3c703128b 0x190c330494981be 0x1986499835e8c87 0x20b2326c64d0cd5)) (q (w 0x37c417466b81be 0x253606f88289297 0xf2c34a86f30da9 0x191c34b494f841e) (w 0x7a41654697841e 0x139c48e88e492a3 0x24de06c893692a7 0xf1a4aac4a308a9))) (q (q (w 0x1a724abc3c507da 0x21f400a49598e76 0x24b43a2487d8fde 0x205a4adc35f125b) (w 0x21424aec821034a 0x1eba4afc899034a 0x81a4b0c19b0312 0x4524b1c1b5036e)) (q (w 0x132423549658336 0x25a63a3870292cf 0x1faa4b5c5d70c01 0x13d24b6c9630a8e) (w 0x1a54107496f8936 0x24be24b892e8d2b 0x25c60c784cf09f5 0x13e23a2c9450e89)))) (q (q (q (w 0x24b4479494588ee 0x1e743d4801492e7 0x40408280fb0f3b 0x21a448087ac8f53) (w 0x8223d4c7a90fb2 0xdda480c547051a 0xd6a4bac1990616 0x1a7c39e49779266)) (q (w 0x121c2f049798bc2 0x25f61c6845692f7 0x25fe0dc855b0a15 0x11524c0c18309cd) (w 0x11f42f0498388fa 0x261e1cb8456930b 0xc8446f89330579 0x26264748736857b))) (q (q (w 0x1cdc1ad84e50bc1 0xafc35387470d72 0xafa4c5c5d10646 0x174419185e11312) (w 0x26361c984529313 0xd6a4c7c323057d 0x25dc15f49918d72 0x244c39c49938646)) (q (w 0x1a124cac35b1227 0x4724cbc69d0e76 0x1cc435e499981aa 0xfd42b6499b8d0e) (w 0xbac2db898a933b 0x267e1c6850c9317 0xbdc24389790549 0x127c4c649798b6e)))))) (q (q (q (q (q (w 0xf2c48b871a931b 0x6e4285471b8afe 0x26861788360922f 0x1b2a36fc7310dbd) (w 0x1cc435546cb8e62 0x180415f86ab8e96 0x1a44397863a9347 0x8dc2b649a58002)) (q (w 0x8824d3c5090a1a 0x1cc434349a9861e 0xc0618089a88d0f 0x26a632487390bc1) (w 0x194632886a70585 0x177a4d5c2970549 0xa5c15f49ad8e72 0x26c60e682ae935f))) (q (q (w 0xd424d9c1c90a15 0xd460b7816905b6 0x2672322c6470c89 0x82c28682310b26) (w 0x1b8a118c1c90a16 0x34415846478dfa 0x1b8e19189ae81a3 0x17824cec3231345)) (q (w 0xcc44d149b58ba2 0x17824dbc5d10962 0x26542f049b98e6e 0x26f6493835a9377) (w 0x244c2ef49bf854e 0xbac2db83611383 0x27162af85de9387 0x177a4d6c6491359)))) (q (q (q (w 0xa5c4c949c78b12 0x18f431d80009393 0x94c12683708c77 0x18e4389856086e3) (w 0x1a3231ec3cb0d9e 0x193c358468d8c9e 0x1a924e6c2bf1397 0x269410746a58c9e)) (q (w 0x1a46348820e934b 0xf2a4e7c5b1057d 0xbec11046d38da6 0xc3417f822093a3) (w 0x274e48985e6861b 0x1be4392c7270e49 0x182c30888d493ab 0x237430d88d693af))) (q (q (w 0x193c39449d793ae 0xac2327c6c30b22 0x1c9c36649d98466 0x10ac21887668d9b) (w 0x277616f899293b7 0x24efc5ad0c01 0x1a2231bc6390c6e 0xc8416246398e4e)) (q (w 0x278614b82c28d13 0x14324f1c0c31305 0xcc447f49e5872e 0xc8c2d389ba93cf) (w 0x26ba4f4c5d11326 0x16b42f049eb92ee 0x1a7439c89ed854e 0x1ccc33146498c92))))) (q (q (q (q (w 0x1a761cb84588cc7 0x204a39cc38d08a5 0x3024f7c8050956 0x1a8c4f649f18256) (w 0x1a0a3a0c5b70e82 0x1a9e35389ed8e8e 0x45a4f9c0c3022d 0x26f415249f582e6)) (q (w 0x27de14b89b6937b 0x27e62af82f50bbd 0xd724fdc0770239 0x9bc1b049fd84ea) (w 0x274618189d093ff 0x1632500c1cf0565 0xa9a501c5fd0e8a 0x24cc16249219242))) (q (q (w 0x1802503c35f140b 0x173a504c4bb064e 0x9ec4e84a0b8a7a 0x114a506c37506e6) (w 0x140c1574a0f892e 0x17f2508c5cf0be2 0x4944a74a138ae2 0x1d142c741258246)) (q (w 0x1d2a50ac5fd0e8b 0x14f441b4a178e62 0x15ec2be894e9433 0x28762d785189437) (w 0xcac19784b3129d 0x17f41ff83e50abe 0x1d2c2c7858d0bfe 0x1c1c3a387310e42)))) (q (q (q (w 0x17440ed851b0e06 0x16bc23343ff8ae2 0x2886021811a943f 0x36c08e80230565) (w 0x239625d88e49447 0x1b8416385b308cd 0x16b41634a258d5a 0x1c9c3a586ad0c0a)) (q (w 0x289e38387090e62 0x2892514c5a90a29 0x289619880f10976 0x1b142d886b1058d) (w 0x239451387510a2e 0x1ac619880f10976 0x126c513c43f09f9 0x28b629e88969457))) (q (q (w 0x13ea50bca170e0d 0x174450a4a2f894e 0x209c47b87a0942b 0xa1c19c48f79036) (w 0x1c22518c37306ee 0x10e427d47098e4e 0x10e426384fa9467 0x1c0e4f68702946b)) (q (w 0x4924ccc06f1331 0x22c4d249ed8116 0x57409181210112 0x115a044c17502b2) (w 0x12ec3dc41238a0a 0x45a51bc8a511ba 0xdd251cc11b0042 0xc0c4e88339049a))))))) (q (q (q (q (q (q (w 0xddc14283389477 0x25c12d4a3d86e6 0x274451d833904f6 0x88212dca3d0606) (w 0xddc19b833d050e 0xcdc1104a3b86e6 0x29062b285f0947f 0x290e450839b1121)) (q (w 0x21a522c0df08ad 0x191400043fb87f6 0x50c03d81248c8b 0x291203dc175027e) (w 0x9f44e84125871a 0xdd419e89d0948f 0x9cc3bb4a4986ee 0x15c43584a4b91ae))) (q (q (w 0x293629b85ce8d63 0xc52527c32711fd 0x24b43014a518436 0x29562b8835d14a7) (w 0x43a4ecc9d90565 0x119a001c0050006 0x1632002c74f0c8e 0x9bc3b84a578ae2)) (q (w 0x36c5004a5984e2 0x1b0e36286c29403 0x23521aec75106ba 0x1d9a52dc77504e6) (w 0xdd252ec89104e6 0x180a52fc1950672 0x15c428d8a61942e 0x1cc43834a638736)))) (q (q (q (w 0x1cc624b84548e0f 0x882532c4a709f1 0xc5a533c30905fa 0x115a534c2110436) (w 0x37408e8a6b804a 0x1d84139885a94db 0x17441ae8a088ec3 0x1b143394a6f864e)) (q (w 0x29c607f81168ce7 0x283c539c5010bdd 0x17442ff4a75892e 0x29e62e88a0894ef) (w 0x29ee42382f10f05 0x29f645f82f10f1d 0x29fe44a82f10f11 0x256e53c832712b5))) (q (q (w 0x28ee5248a471475 0x291e181828706ed 0x212524c4bb11c5 0x6dc0f640858052) (w 0x16162ac858483db 0x160a1d9c3850765 0xe141d745598ab2 0x7be0db81ee875f)) (q (w 0x15b21d8c3850761 0x6d40e8456d8aae 0x160e313893483a3 0x158a473c0d711cd) (w 0x153c2b045638a9e 0x78e0d781e28ac3 0xe8a0f2c1af03c9 0x15442bf43a386fa))))) (q (q (q (q (w 0x13fe2a984fe8aff 0x7020dfc1ad037d 0x3c434441c1835a 0x28f60c88a3c8d13) (w 0x298a53ac61d14e9 0x154450d4a638a42 0x96e0c8825a9437 0x23c21ffc52307fd)) (q (w 0x190400048f1835a 0x631f80008c83 0x83a05cc65b0171 0x1a4c107463f8d1e) (w 0x92e34c824a841f 0xf2a16ac6b305a9 0x1b441e5465b8d9e 0x1a4e36a83ca8d1f))) (q (q (w 0xfaa1e5c6d70795 0x1b6c20343eb8db2 0x13fe38084fe880f 0x19ba2dac72d0b69) (w 0x1cec16a466f8e8e 0x16d639d85b485ab 0xfaa32bc7270cad 0x1c9c20343eb8e4e)) (q (w 0x196637e8658880f 0x2e2338c6fd0ce1 0x1b1433640b98dfa 0x19f6399867c8cdb) (w 0x18fa34cc7330e31 0x1ccc32d463f8e66 0x19de39a86768cb7 0x19e2347c7350d1d)))) (q (q (q (w 0x1cbc33f46798e5e 0x1ace39786ea8cff 0x2362c71f0e21 0x1c7c10740018e3e) (w 0x199e3798666841f 0x1a4a320c6f30c81 0x21d400a46938de6 0xf561ea80148d9f)) (q (w 0x521c1c3830029 0xde400a46d18f9a 0xe161c2801486f3 0x521e7c3cf0029) (w 0x200400a43db87b6 0x1b5e43280148dab 0x5236cc84d0029 0x221400a46db9102))) (q (q (w 0x1bce43c80148dd7 0x5237ec8690029 0x21c400a4701906a 0x1c6643680148e23) (w 0x5238fc81b0029 0x1e1c00a47278eca 0x4e00983de802b 0xf7a396c7d107bd)) (q (w 0x3c1ef40098012 0xf7e3f3872c801f 0x1b42367c7e70d9d 0x1f3c1bc46d18356) (w 0x13fe0d984fe86f3 0x1b5a36ac7bf0da9 0x1f2c36c46d78faa 0x1b6e3f986da8db3)))))) (q (q (q (q (q (w 0x1bca375c7f70dd5 0x1f6437e46f38fd6 0x1c063e387008dfb 0x1c62388c7e10e21) (w 0x1f0c38f47198fba 0x1c9e3ac87268e3f 0x8c200ac77d0029 0x24cc1ab42318a7e)) (q (w 0x1e5a396c32111f2 0x2692397c2e905d6 0x6f4399c29b0532 0x21f239ac2a3054e) (w 0x2324004800f0026 0x40c07c83828e77 0x40c07c887c8e8f 0xc8407882c08eb3))) (q (q (w 0x1d444e582c08ecb 0x3c414b833111ca 0x1e1e0e482b28efb 0x1efe06780dd0da9) (w 0x1f1e40e839b1045 0x1f2e41485711045 0x1f3619383211091 0x40c3a383850789)) (q (w 0xbc43c047d181f2 0x10e427a480185d6 0x5644f6815c9037 0x1cb241ac15d011a) (w 0x248447c472d85d2 0x2196190884d852e 0x28fa2fbc4a30bed 0xddc1b9827b050a)))) (q (q (q (w 0x21b623e84e690d3 0x2692438c99b03ed 0x8820eec1d703ba 0x25aa43ac28504f6) (w 0x109c1e548798952 0x9c41b044218842 0x153c2a8858c9103 0x6bc0d681f6910b)) (q (w 0x25ae08480c09243 0x1c5634987150ac5 0xb024f6c29f0581 0x83c35a45b38b66) (w 0xa1404342f985f2 0x1ad61fb8086850b 0x180a51fc1db0a31 0xde2540c3310962))) (q (q (w 0xe9c1e14a8381ca 0x2a1e24f8472950b 0x1cea072c0e508a9 0xb0a544c4d509a6) (w 0x3c37541d983b2 0x1802545c8d10012 0x177c465432d865a 0x1ada465c54f0aaa)) (q (w 0x83e1678335041e 0x178219ac4d508d5 0x21f2172c2e50baa 0x17c2084c1090216) (w 0x16c428c45d58c1e 0xec01e85188d6f 0x2a3616f835a807b 0x19f6389867d03c9))))) (q (q (q (q (w 0x11aa547c01d03f1 0x17fa548c399094e 0xfcc2524a938bb2 0x10f40564a9588ae) (w 0x4c1c24a978132 0x2400786fc9533 0x7ea54dc89f0026 0x2a7e1af8a9d9336)) (q (w 0xd6a550c6c306b5 0x294c1af4aa38d7a 0x424544846a94a7 0xb042d6892a954b) (w 0x1802553c8e911f6 0x110439d4aa991f6 0x26544da4441886a 0x1c32555c323132b))) (q (q (w 0xbc44dd4aad9396 0x27041ad49bb890e 0x266e4cd83569383 0x2a2e46880131515) (w 0x96c506825713a1 0x88212bc191147a 0x2a6212dc28704fa 0xb02143c3a50752)) (q (w 0x139a51ec6b911d2 0x2a662c889d593aa 0x2abe19084b1154d 0xbbc2af89d306c1) (w 0x2a9e1918aa693a7 0xf1e1e38957089d 0xc8c55386b906bd 0x2ac60ed8a0692af)))) (q (q (q (w 0xd7a559c1db153d 0x17f24b9c5d112e6 0xc9c5294ab58ba2 0x77c15f4ab78962) (w 0xfb439d4ab9863e 0x2af60e982089577 0x173a55fc2eb0bbd 0x2b0e2a18ac18c52)) (q (w 0x2b4057801f010d 0x2b1621484e6803f 0x1334563c43309f5 0x15c42e889089593) (w 0x2b2e2da87489213 0x280e2b885d11405 0x9c1fc814d010d 0x9e05580af045e))) (q (q (w 0x53603780db0239 0x8be07b80fd0da9 0x26121fcc7250b15 0x1141d7498585be) (w 0x23be47784e6959b 0x26a62e889a90e91 0x2b3e24382f711c6 0x354568c0690239)) (q (w 0x2b5607e811a95a7 0x180a56bc05f0316 0xc9c2588ad98ae2 0xfe61fc86f895b7) (w 0x2b7608b80410239 0x2b7e2b381cd0a15 0x1162570c52f0a11 0x16ec4044ae3871a)))))))) (q (q (q (q (q (q (q (w 0xc0c4d84ae58ae2 0x6bc0d882be9363 0x2ba6191888295cf 0x1152575c62b09f1) (w 0x2baa016c453005a 0xcc40ac4aed834a 0x23ac25887510ce6 0x2bc61cb837895df)) (q (w 0x2bac3098ae91095 0x2f41bc4ae989f2 0x11dc016845515d7 0x2bd6236886295e7) (w 0x1cdc1ac89c70bfd 0x16d439586bb0e92 0xe041bf829705d6 0x122dac3230ba2))) (q (q (w 0xdf40788a790976 0x63c27c400586fe 0x2bae06e8aea938f 0x1744191872b1321) (w 0x13d40b986171106 0xa5c1c0837f09ee 0x1cac4dc499185d6 0xe041bf829705d6)) (q (w 0x66c0c781329373 0x2be605f811695ef 0x2bee009800906f1 0x21cc1f78afd8872) (w 0x2c06011811c95ff 0x2c0e27d840f02dd 0x218a582c18d022d 0x66408b4b0792fa)))) (q (q (q (w 0x2c2e11b81d09613 0x2c361c0837d147d 0x2bf2587c30b0be5 0x2f45414afd8886) (w 0x2c4625185f49507 0x2c4e05e80e106f1 0x115a58ac4970059 0x2bc61bc80dd15e2)) (q (w 0x21da58bc67102b1 0x14fc2e74b198a6e 0x2c760d281169637 0x2c1a58fc49710d5) (w 0x115458f80bd08da 0x2c1e2de8867017a 0x219a58fc53f0ffd 0x2c1c5784b218b7a))) (q (q (w 0xfcc22b4af190f6 0x2a5654a8454960f 0x472583cb0708a9 0x2a520afc11902be) (w 0x2c4c4c34aeb95d6 0x2c343ff437986f2 0x2bc41bc8aea9647 0x16ec437437995e6)) (q (w 0x11540a38af8964b 0x2bcc5758b1306f2 0x1494586414795e2 0x2bae51e835a86f3) (w 0x2be628f85451645 0x2bf2589c26f06bd 0x17444954afd90e6 0x11f457e89909647))))) (q (q (q (q (w 0x16dc2da89b910ee 0x27ec3ff49918ba2 0x1484291819b10c6 0x276443782d9062a) (w 0x2a0c43b85bb0562 0x26442e788190c4e 0x26e628f887f06aa 0x220a593c62b0b9d)) (q (w 0x212c4dc8b298b72 0x2c8a4dcc51f164e 0x21ea565c5d11596 0x52427c4b2b8b72) (w 0x276416c83150336 0x285c28a4b2d8562 0xdf42b888f3165f 0x2cce5928b318702))) (q (q (w 0x2a0c596862710ee 0x174419189911032 0xd544dc8b2b1106 0x21ec578887f028e) (w 0x2cca4c8c83315e6 0x43a4dcc87f0ba2 0x16f408d80bd02c2 0x218c3ff807713f6)) (q (w 0x16ec43785210a46 0x26e428f85cf09da 0x2644191887b028e 0x21ba05ec83315e2) (w 0x189c2dd85cf15f2 0x1d2c38380bd10ee 0x21fc0a385d11256 0x129c419887b15e2)))) (q (q (q (w 0x2f643d8b291322 0x9740b0c31906e9 0x1c843a6858f0bfe 0x15c428a89690e12) (w 0x2bfc43b85bb10de 0xdf457684fb083e 0x147c0d2862b0702 0x13b643f85d1164e)) (q (w 0xdf42b88b2f1425 0x2c644c8c5d10702 0x2c9c28f85bb10de 0x16e444184ed094e) (w 0x21ec57980bd1096 0x2f60a38af110fe 0x21ba0a3c49508b1 0xeb423544ed8a5e))) (q (q (w 0xd7a085c10b075b 0x2cc24dcc32102fe 0x298428a4a838a46 0x212c44185710646) (w 0x186c30f860b10ee 0x2bce1918b3095e3 0x2bc61c0837d15e1 0x2bd257cc5650a15)) (q (w 0x16dc2da4aff8a6a 0x21fc591884a8b6b 0x2bca58cc61b0c52 0x21dc42585d10a42) (w 0x189c315888310fe 0x173a579c6130c3a 0x21ac5798a7594ea 0x110c0074b2d90de)))))) (q (q (q (q (q (w 0x13e427e84790816 0x2bdc07e816e965f 0x133404e82db0016 0x12640078133026e) (w 0x2c4398477092a 0x14844c84af790d6 0x129c26788771106 0x21cc0c784f9165e)) (q (w 0x102c2dc84dc965f 0x2cce27c84fd08f2 0x69442580051651 0x2bdc5978b330f4e) (w 0x21ac5798b2d10fe 0x8c257bc86710de 0x206454187ff00ce 0x212c2e885b50646))) (q (q (w 0x18ac441887f10ee 0x21cc309861d0c4e 0x1c344e5898e965b 0x2a0c28e85ad165f) (w 0x76c1c0837d0ae2 0x2cb45054b338646 0x21bc4358af710c6 0x20cc05e85bd0b76)) (q (w 0x2cb61c6850895ef 0x16f44338a0b15e9 0x12ac5914af595ee 0x21fc30f884a966b) (w 0x284c30185d10646 0x212a59bc4ab0ae2 0x5cc0c6825d14a6 0xaec08d87a70412)))) (q (q (q (w 0x147407380f103a6 0x1d2c36f870708ce 0xdfc1be8571166e 0xa9a15dc4ab0702) (w 0x200428ec2970b6e 0x30c06f80d91032 0x1435287a702be 0x2c6443f884b0ea2)) (q (w 0xaec43b861b0c52 0x15242dc88830956 0x2ce6236886300ca 0x26bc0af80df1031) (w 0x1419189cb0f4e 0x2c6443f884b0ea2 0x12ac0ed861b0c52 0x2cdc50b8b0c82bf))) (q (q (w 0x2ca40af88770a46 0x1ffc236886300ca 0x30c153415f9672 0x2bdc0af8af49633) (w 0x16f443385bb10de 0x82205ec0bd1066 0x3644aa415f80c6 0x2bde1d583c495eb)) (q (w 0x36459bc49908a9 0x251623c89449673 0x168205ec0bd10f5 0x3c57e4b3b851a) (w 0x3ec06680c095fb 0x2bee0078afa967b 0x94e102825306e9 0x2bf621c887315f9))))) (q (q (q (q (w 0xeb257dc87315f5 0x12c10343ad820a 0x3344be4b3f8236 0x13042638afa9683) (w 0x102c20686089687 0x13342628afa968b 0x2d261c683c0968f 0x114a5a5c0fd1219)) (q (w 0x1941d94b4d87da 0x14f41e483c10b7a 0x145904b4f8b76 0x212c441887f0f4e) (w 0x2bb4309861d031e 0x13ea002c4f509ee 0x12540024b51834a 0x16f40c784dc800b))) (q (q (w 0x16e41e883cd09fa 0x218c1c58b4e89bb 0xf342dd886f15e6 0x16002849509ba) (w 0x21fc43b85b51095 0x1874313862b1106 0x1443d438b8c26 0xbbc4e240059066)) (q (w 0x20cc58684ec89bb 0x2c7c28f896910f6 0xc8c16049c590f6 0x173a58fc297161b) (w 0x21ea4e2c87b138a 0x2cac4414b4f8b9e 0x6545a384fa9657 0x76c4258a250f4e)))) (q (q (q (w 0x163a599c37d1666 0x212c5a3c275085e 0x2d4e0d181a50ec6 0x2bec07884cd0f4d) (w 0x13f4253847508ce 0x248c4318b5309f6 0x16f44338b330ffe 0x145438587090c8e)) (q (w 0xdfc1be8b2b0ae2 0x1443d88330702 0x2d3c28f89c50e42 0x13b643d8b4f09da) (w 0x21ec2768a4d10ed 0x271611d856c89db 0x1ffc0e4850b055e 0x21dc5988a830a3e))) (q (q (w 0x2c94541c87f0ba2 0x212c1c588190646 0x189c30988830c56 0x13b430e8833000a) (w 0x122c23d400590f6 0x25a41bc8b2489db 0x149c02d83bd0d92 0x10ec43b88630ec6)) (q (w 0xdf457d8afd0866 0x13b257ec41f06f6 0x21ec4198afd017a 0x76c59240bd800a) (w 0x119c37289cb058a 0x220c3d380f10662 0x219c57d84c3098a 0x2f42538b430816))))))) (q (q (q (q (q (q (w 0x21ec419837f06fa 0x2c6c3ff40bd800a 0x2062276c87b017a 0x13cc1c58ae91506) (w 0x13b430e862709de 0x16e444180051066 0xe2e43d85bb10de 0x1ffc1c584eb1635)) (q (w 0x2f6002887b017a 0xde41c5cae110dd 0x16c1de86c912d2 0x1ffc293837b06fa) (w 0x107c43d88331636 0x10fc43183f107da 0x11143b1844310ee 0xe2a1bcc005017a))) (q (q (w 0xfc4431837915e6 0x1405e843f07da 0x2c82002c87b1066 0x14f443180bd88da) (w 0xde62e7800510d6 0x21ba1bdc2710b1d 0x21fc28f8aff1322 0x185444184ab0c3e)) (q (w 0xe2e002886b06f2 0x218c3ff80770575 0x264415dc5210a46 0x12ac1c585bb10de) (w 0x185430f888310fe 0x20cc1bc800510d6 0x21bc15d8af08717 0x17e431a84ab0b76)))) (q (q (q (w 0x1443585870716 0x21ba15dc83306f2 0xaec28f8aff15e2 0x21ac2fc84ab0c6a) (w 0x20cc1bc8587000a 0xbac15242bb8716 0xaee15d8b2886f3 0x2c821c5c0e70581)) (q (w 0x12ac56542bb8576 0x14435838106fe 0x2ca42db8833052e 0x20621bfc5bd10ce) (w 0x24d21bfc37f024a 0xaec43b83f18c36 0x212a1bfc37f10fe 0x21dc2a1837f1582))) (q (q (w 0x18a452642bb8576 0x13ae06c845486ff 0x218c00280bd10d5 0x14e45a440058576) (w 0xd6a05ec3a5086a 0x102c1e142bb830a 0x13b6082846b00ca 0x1422002c00510f5)) (q (w 0x25f2279c50d1616 0x19408d46c9819e 0xd0416547638206 0x125c30685ee8683) (w 0x20ce06f82b28f4f 0x212e00285bf10f5 0x218e0e480cd0565 0x26920f2c67f03c9))))) (q (q (q (q (w 0x2ae4161831b016a 0x9dc49c467f857e 0xf9c23883ca90df 0xcac197894e90ef) (w 0x24d601781d090ff 0x24e628585090466 0x145428c824503c5 0x61c0bf875483c7)) (q (w 0x26962d382c09323 0x3a16dc2db026d 0x882541c433087e 0x191443b4acb85ae) (w 0x178415385df003a 0x1ccc1534877854a 0xb6e16d81688e67 0x25ee2e882f712f5))) (q (q (w 0x6fa239c49508e5 0x190433c80f303b2 0x1562570c6950d22 0x24822acc2590836) (w 0x2482574c98f0d4e 0xe6c13885190e06 0x14bc29b87df0fd2 0x2bc60d981af0a3e)) (q (w 0xde60d681b106f1 0x45c51c80cb0da1 0x3dc56986d095e7 0x1f12569cad715e6) (w 0x41c3cd8af3936e 0x2bee0d881af0202 0x266457ec46d0fa5 0x26dc3e280f90da2)))) (q (q (q (w 0x1f5c02081b1035e 0x9cc0fa4aff95f6 0x1ab4585c7bd0c72 0x1f1436882c300da) (w 0x2b4c07f80f70eae 0x14c0208aff0f36 0x66408b811d01ce 0x2b4e0d681b1035e)) (q (w 0x1b43568b0b0ead 0x1b4402982c300d2 0x3dc07e811d0f8a 0x6c40d7818d01fe) (w 0x288a57fc0e7035a 0x3e415886d106d6 0x1e6c4db87c50206 0x25e43e081af15fe))) (q (q (w 0x6c42e88ad30ef6 0x16fc5794ad3835a 0x2b4c08b818d0f36 0x1fd43ed87f10fd2) (w 0x1854315861f0c52 0x1f12569c1b1035e 0x16f43eb4af38b7e 0xc8c4d184ab15ff)) (q (w 0x6c40d785bf0f8a 0x2ba2585c5d10f92 0x263c5794ae984e2 0x2c860d881af1396) (w 0x2c9622a86fb10d9 0x1d5c0fa84310d16 0x1f4c03b80750f7a 0x5cc0d681af08da)))))) (q (q (q (q (q (w 0x12ac08c8053022e 0x1d5c03987bc9653 0x2ca4595c27504e2 0x1f5c3e480c30232) (w 0x1fc430d87e90b7a 0x2c2e0618ad31616 0x1fd2594c53f0f79 0x2c2e5858b318b72)) (q (w 0x23cc599c5bb0fbd 0x1e6c59083270ea2 0x1fd42e88117031e 0x187430987e90fe2) (w 0x1f2458587db0c4e 0x23ca585c0c315a6 0x263c19189cb0ea2 0x16ec3ef85bf0f8a))) (q (q (w 0x1fd42e881b1035e 0x2c8631386130fd2 0x1f125a1c17f12b5 0x2d263cd80ff133a) (w 0x2bec3eb84ab1686 0x2d0e0d881af0ba2 0x1ab43de863903e9 0x1f1436882c300da)) (q (w 0x6c40d780ff01ee 0x10402980e7035a 0x1a24190866083eb 0x1b440378afc8cc3) (w 0x6bc33087c501f2 0x7d43cd817f0082 0x1f6c5a18b3095fb 0x41c3e24b219642)))) (q (q (q (w 0x2bf44ab8b438fae 0x1fd43ed84b102fe 0x2c843f8860b0c3a 0x7d607381f50f36) (w 0x8c17582b30f81 0x3e436186d106b6 0x26dc50487c50ea2 0x6c40d7817f064e)) (q (w 0x2bec3eb85d10082 0x2bec3eb84ab1692 0x1fc43ed87f50ba2 0x1fa430d86270c22) (w 0x6c40d781f51656 0x1f7a0facad30f92 0x1fa41e285710a6a 0x1f4c30d8399071e))) (q (q (w 0x180c23687f108ce 0xc8c25588e3068a 0xde62db83788a6b 0x1d5c3bd82751341) (w 0x4740b9818b0312 0x184430587e90fe2 0x2b4c3e485350fea 0x23a435c86af0c8e)) (q (w 0x6bc16189cb0ea2 0x63c08e45358362 0x1f5c36885350fb6 0x40407b80fd0f8a) (w 0x14d60fa80e701fe 0x1fa40cb82750ead 0x1fc4174861b0ef6 0x1ae41bc835f06b6))))) (q (q (q (q (w 0xb1435488e912b2 0x2bcc0b981af0642 0x14d43cd81f5023a 0x191e56987c901ce) (w 0x16fc15889dd0f89 0x1ef24abc1b1035e 0x238613882df11c2 0x1fd43ed817f12ad)) (q (w 0x2b4c3e4860b0c3a 0x191c3e085350f36 0xd6c470835e92af 0x184447487e90d72) (w 0x1b443fa8321058a 0x41407d8afb0f8a 0x2b4c3e481af020e 0x1f0429a879b01ce))) (q (q (w 0x23864ab87f10c8e 0xd6c0cb82f10ef5 0x23a413a86b90eae 0x6bc19086890cc2) (w 0x73c368466182e6 0x1f1408180f90566 0x2a3415846618cc2 0xc9c53c87510d86)) (q (w 0x19843f486110fea 0x2b4c3e488e10fae 0x191c3e085350f36 0x191e0b989570fe2) (w 0x9d415e895b1685 0x1fd43bd875705e2 0x184c0cd81a30fd2 0x5cc32387db0c4e)))) (q (q (q (w 0x2b4c3e481b1035e 0x1fc429a879b01ce 0x2c2c0fa811d12ae 0x14bc3ef41f58186) (w 0x6bc1cd8518857b 0xaf615e85358366 0x16fc3f6464792d2 0x1b462b885168cc3)) (q (w 0x238641985051489 0x1f4a4abc2731241 0xd6a4d0c457071a 0x68c05749dd82ee) (w 0x9c44904a098896 0x2bee24b890e951b 0x15c43e985430fd1 0x6cc0d785170a6a))) (q (q (w 0x263c3e44afd8a3e 0x1c344e58a11060e 0x16ec3fa87df15fa 0x267a508c5b90b9e) (w 0x263c5984b0b8392 0xdca590c1b1035e 0x6bc5084b2b831a 0x2bfc33087c50362)) (q (w 0x2c2c3e94a118fda 0x16f43eb846d1617 0x147c57d87db0fda 0x16ec29187de9687) (w 0x1ef43f6861b0fd2 0x1fa25a1ca111686 0x186c3e487f515d2 0x6c40d7861f0c16))))))))) (q (q (q (q (q (q (q (q (w 0x2986530851695d3 0x1f7c3eb85710956 0x6cc0d785bb0b7a 0x1fa457d87db1686) (w 0x187c3e483230c36 0x182c3fa86610f8a 0x17fa508ca110fda 0x95c3cd4b438d56)) (q (w 0xb0c4ab80f10eae 0x14d438689cb0d1a 0x14f43de87df0fa6 0x6c40d7853f0a5e) (w 0x147c31587e30356 0x1f142de87d7164e 0x6941ba41ab8cc2 0x248418c825d04af))) (q (q (w 0x1c344e5868d15ce 0x147c2a285350f7a 0x16ec3e987df164e 0x18ac0d587e90b06) (w 0x16f43eb86610f8a 0x198459087c48357 0x2cc23f1c1ab0f92 0x2c8629787df15fa)) (q (w 0x189c3f485711665 0x174419185ff0b9e 0x1d4459085b90fea 0x1f8c35689cb0e12) (w 0x19843e281ab0f92 0x16f43eb8a110fe2 0x1ab438482bc8357 0x39c1a142bd8a3e)))) (q (q (q (w 0x6bc16180f10f36 0x1f5c33087c50362 0x191c341479b8b7a 0xaf43cd805303f2) (w 0x16f43eb81ad035e 0xaf629e87d30a3e 0x1f4c15e8af10f91 0x2ca42de87d70a7a)) (q (w 0x17442558a12857b 0x16e42dd87f50fbe 0x1c2429a8b328c8f 0x1c1c29a479b8d5a) (w 0x267c3ef874b0fa6 0x1fc40e485bb0c8e 0x1f6c2de87d71422 0x1b423f1c2bd0356))) (q (q (w 0x1fd459981b3035e 0x1f242e786150367 0x1d2c3468707151a 0x1f8c3de82bd0ea2) (w 0x174425585fc8da3 0x1f6c36886468fc7 0x1fc42de87d70356 0x2c2c3de46d19422)) (q (w 0x16ec3ef85230a42 0x2672368c6d1057a 0x16e43fa85d10956 0x19843e281b1035e) (w 0x6ac3ed85bd0fae 0x1f220d5ca110fe2 0x1fa415e81ab1582 0x126448741ab8da2))))) (q (q (q (q (w 0x6ae0d587ec857b 0x36415582f70ef5 0x16dc0d681b10186 0x2684368c1ab0f82) (w 0x1e6c16147d792b2 0x2c242e780e70a3e 0x1fb40d881af15a6 0x19843e2479b8f92)) (q (w 0xa9417b877b0f36 0x6b436887d706f2 0x6ac3e085b712b2 0x191c3f443798362) (w 0x6ca323c6290fb6 0x1fb41bc87050b72 0x1f1437187c88367 0x2bf42e785bf0c52))) (q (q (w 0x16e43fa85bb0fbe 0x1f040d781b30fd2 0xde438286a90356 0x2c9c32341b38fda) (w 0x1f143fa86e30f92 0x147c2e785bf0b72 0x1aa43a487ed0366 0x6ac3e081af06f2)) (q (w 0xde629f8b268367 0x1f22323caf10fa5 0x1a6c47486e3164e 0x1fd416f80c30546) (w 0x16e42f984550f8a 0x6bc30e84970b7e 0x1fc40d587c1035a 0x128c3bd46618366)))) (q (q (q (w 0x187c2e746d18be6 0x1b423bdc1b30fe2 0x168c15282df05d2 0xc8c35489a312b2) (w 0x1f143fa84ab131e 0x6c40d785bf0b72 0x1fc40d587c1035a 0x1f2433087db0366)) (q (w 0x168c15446d18ef6 0xc8c35489a312b2 0x6b40d881af131e 0x7d457981ab0f82) (w 0x1b4430587f50956 0x19843ed81b30fe2 0x14fc0d5c77b0f92 0x6ac29e8646835b))) (q (q (w 0x6c60d08374835f 0x255c18c825d0eae 0x272c3468ae71242 0x1f4c3e485350e1a) (w 0x14f40d787e90fbe 0x1ef457485370a5e 0x147c2df87c5035a 0x6ae0d987f10356)) (q (w 0x1fb20d6c40b09f9 0x1d0c2f041ab8356 0x11f427541af8ba2 0x6ae0d58afe8367) (w 0x16120fac06d0239 0x14d62cd85a1081a 0x13ea2c2c05303f1 0x191e0d185a18896)))))) (q (q (q (q (q (w 0x1a6a330c0d912f9 0x6ac3f646518ca2 0xe061c084fe8357 0x23d227fc3ef1699) (w 0x124447a46d18c36 0x1cb60bb872c8eaf 0x1c523bdc5b712f5 0x6144dd47158a9e)) (q (w 0x1ef60bf8ab68f37 0x274a129c27704a5 0xf5c26d426d84da 0x16dc567427789ae) (w 0x136e30d8a4c89af 0x14523e0c9cf0a2d 0x7a410347c58736 0x1bc425f47c980c6))) (q (q (w 0x62409b44bf8d1e 0xb0a347c16f02e2 0x2b42378c0eb053e 0x69408e47d381b6) (w 0x12c425688a68faf 0x1eb425587ba8fb7 0x37c3c347db8fb6 0x1d540c187788fbf)) (q (w 0x5e40be87528fd3 0x21d43b347e98fd2 0x1fb62158431111e 0x1fc6218842d1121) (w 0x1c9a3fac2971315 0x1dbc00780090026 0x6b60d684f89243 0x90612082450b1d)))) (q (q (q (w 0xa5c4abca3d06b1 0x8e4565497b8646 0x24ec0a9815504aa 0xec07a415582d6) (w 0x11aa0b5c2c1057e 0x11aa49dc04b009e 0x180a022c041008a 0x3c416247458e8a)) (q (w 0x12cc2fe498b8662 0x12dc4a745d78bae 0x224cec1ab0966 0x17ba4d0c4450876) (w 0x6ac04449bb8ad6 0x1ee0d5807a8113 0x286a1ffc1ab07fd 0x6ac39a49cf8356))) (q (q (w 0x7760d581dc8e6b 0x231bc1ab0c6d 0x6ac32240018356 0x18ee0d5863a8c8b) (w 0x1a52320c1ab0c81 0x6ac41a46958356 0x1a5e0d58696906b 0x18fa348c1ab0d21)) (q (w 0x6ac4a7463f8356 0xbe60d582f8929f 0x19fa107c1ab041d 0x6ac43f467f8356) (w 0x1cce0d5873290ff 0x2b8243bc1ab10ed 0x16fc46941ab8356 0x15942ce49d39086))))) (q (q (q (q (w 0x33c1c14a118a8e 0x124422a8453005a 0x2844104844103d2 0x234c03b896d0a8e) (w 0x11b42e588a28883 0x822220c4411126 0x22f403981eb0a66 0x110413a8adb0ee6)) (q (w 0x238c2b788d9108a 0x12c4193860304ba 0x16fc2dd883c83d7 0x151e24284e68883) (w 0x25b652a85331179 0x25b64b6853b11a5 0x41c08d8af50351 0x137c0ab846d1146))) (q (q (w 0x35443e4a118142 0x46408d81a90196 0x28f645181071437 0x119c1cc838f0789) (w 0x137c50d80e70fa2 0x277c0bf89be8fa3 0xc9c25886010b46 0x224c3e88a3c9437)) (q (w 0x234c14787731422 0x82c4b188bd0ae2 0x137c0ab87c90b92 0x7ac4b647c98962) (w 0xd141aa82b90f92 0x1ae436e81b90c06 0x238c46c817f06b6 0x25b20f5c3270962)))) (q (q (q (w 0x74c103820304ba 0x12c40f588450dc6 0xd6c35c88e90372 0x139a0f5c17f064e) (w 0x1dcc449842d1306 0x12c40f5807300ee 0xd6c36086fb0186 0x7ae0bf83271436)) (q (w 0x5640ad80350c89 0x1f26063813b018a 0x1f460ac803502b5 0x168c0f5869f0549) (w 0xc9c25889df0c02 0x7ae193817f1546 0x224a34fc47509b1 0x23c24b6c46d12fa))) (q (q (w 0x211455380b501da 0x6ec4b688a30b96 0x15444ef884b101e 0x12c430085d90c06) (w 0x1ae447480c3064e 0x1aec4ac82a5003a 0x277c0bf81eb06b6 0xc9c25886010b46)) (q (w 0x16f445241eb9436 0x16fc423876512db 0x2846258832713be 0x284251ec6410d29) (w 0x10b42a34a1191d2 0x1bbc047812708de 0x191432a86650da6 0x1b1437645478c76))))))) (q (q (q (q (q (q (w 0x20e2332c46f0a56 0x1acc36946ef8b7e 0x109e215842708de 0x1fea546cadb0881) (w 0x15142e74aa38b7e 0x274c55bc61b154f 0x5624e9ca8d1546 0x197205bc0b5016e)) (q (w 0x49e06481270cc6 0x154431f81bb13a5 0x57412486010bb2 0x12c4193860302fe) (w 0xdc28c84408cc7 0x11bc2a383b9076e 0xde20282490aa2 0x19543698429011d))) (q (q (w 0xdc23380390c76 0x4ec27386630dce 0x5741248405024e 0x15441a28aaf02b2) (w 0x25a436e801d0b52 0x19bc508817f016e 0x18042ec860310f2 0xde19384b111c6)) (q (w 0x15fc0dd852b03c5 0xe638e85510d22 0x23e0df852903f5 0x90c122870f0cea) (w 0x17401c820d0afa 0x100421086d30852 0xe638786530aa2 0x1b4c0acc40502b5)))) (q (q (q (w 0xe427384850276 0x18ec32086450d02 0x1d94236846101de 0x21e4301855113be) (w 0x32430085d90b52 0x12c40bf80b70cba 0xf2a01cc01d064e 0x121409d87c902b2)) (q (w 0xf422041598aa2 0x108c369863b01da 0x56427384010772 0x1b9c064803908de) (w 0x742d485510cba 0x2dc30188790c02 0xe619384b102fe 0x8342be8243011d))) (q (q (w 0x6ec332803c811f 0x1b1404786910afe 0x1ba437686b30cee 0x109c32d842308de) (w 0x49c09d84e70802 0xec019803502b6 0xe434c863701de 0x742d48551006e)) (q (w 0x23a40bf80b712d2 0x176430188790cde 0x212c19384b10c02 0x1af436086870df6) (w 0xc9c0bf835b0d72 0x5fc4de81eb1436 0x12c430085a313be 0xe7428c4033864e))))) (q (q (q (q (w 0x152403b820a806b 0xe65508750806f 0xce0bf83270066 0x19ea01ec6370ca5) (w 0x163a047c1bf0c82 0x12ac30140b78856 0x16e42dd88c081db 0x24007871881df)) (q (w 0x145a093c8ad0026 0x2d0c4d741598b62 0x5760ef857d065e 0x23a0dfc1a509f9) (w 0x23e15282a7003a 0xc84160893311bd 0x7ae2ab85f083c7 0xac2121c5bb1191))) (q (q (w 0x9261b1824581be 0x3e4197c0cf022d 0x46c05d811c868b 0x26bc35381fa86c7) (w 0x14c100880b03b6 0xd4a1cec51f04ba 0xd8c36780fd0b72 0x87415c839d0236)) (q (w 0x22e41b28319043e 0x173c12488270486 0x1b3a1dcc3671192 0x21021e5c0f90206) (w 0x23241dc84018b7e 0xee41648a388773 0x37408e42c986ca 0x23221cec39d0843)))) (q (q (q (w 0xb24420839d0b9e 0xd9c1b283190772 0x92441382431172 0xb260ed89ae8493) (w 0x2cb21b2c5d111e5 0xee6447839d8aae 0x2322211c5bd1535 0x1734464442786fe)) (q (w 0x155c0fb81b90a16 0x10a640588c50a46 0x14c08e80dd0795 0x202c0ed88410596) (w 0x43454d43cb83a6 0x285425884ab0f66 0x49c46887ed0ae2 0x187c3158615119a))) (q (q (w 0x87c3f3825d0a96 0x144c1ee83d907a6 0xe3440588c50a46 0x7f40dc850b0a1e) (w 0x76c42082cb0796 0x155c12e842903a6 0x109c46285230492 0x108a086c36d1016)) (q (w 0x49c46885710fc6 0x187c3158615119a 0x43434188fb1192 0x23141ee83d907a6) (w 0x14f41ce410d884e 0xe762af894e8493 0x223c1cd83ff0801 0x9742de889f1416)))))) (q (q (q (q (q (w 0x43440588730a9a 0xf2e21388c51192 0x10062ab84970bdd 0x49c2368249111d) (w 0x10041ee83d907a6 0xf2c46684230493 0x4341ee83d907a6 0x16e4468410d9192)) (q (w 0x1f5a086c8c9021a 0x16e446443cb81ba 0x109e236888e8803 0x2324214c61f1635) (w 0x2322220c10d119a 0x108a230c10d1636 0x49c2188a150956 0x248412e88c90c56))) (q (q (w 0xf4c1ee83d90516 0x231420088d10ae2 0x1184220810d051a 0x147c29083b887a7) (w 0x43414688c507a6 0xf4e0d384fc821b 0xf660fe89970549 0x108e4668b110f21)) (q (w 0x110628589350a11 0x45a230c557042e 0x90c45c446f81ee 0x12c510410d821a) (w 0x3ec0678118890b 0x14a62ab89b28a33 0x14ae47d89df057d 0xb7c17482eb0845)))) (q (q (q (w 0x119416244238aae 0x152e49383588a8f 0xac42f5814b0629 0x37c48781ff023a) (w 0x43410f82171066 0x12dc43b41ff8b9e 0x15342e885b71646 0x3b210fc29710e6)) (q (w 0x187446288ad0ae2 0x23b410f88cd0c36 0x3ac07988fb12b2 0xd644bd86b90d76) (w 0xc8c0ff88270846 0x16f42df889f1082 0x90c45c885904ba 0x100446885cf021a))) (q (q (w 0x49444740ed9192 0x16f4456889f08da 0x85c14985cf0c4e 0x3b4230810d043a) (w 0xe8c32286c681db 0x3b607688c8824b 0x1e4201ec03d00b9 0x19e4348405d81ae)) (q (w 0x87e1cb850e83ff 0xa4a121c6b7057d 0x43410e82170a6e 0x2324076853f01da) (w 0x4364e5854681db 0x2a5210bc575129d 0x109a10ec0df11ce 0x66406c846113f6))))) (q (q (q (q (w 0x874413877b0f22 0x227c3f1874911da 0x187c46683dd0b7a 0x22b42dd88b90ae2) (w 0x234431488c50c56 0x209a10ec5cf0c2a 0xd6c16f8423048a 0x1e443a881850d86)) (q (w 0x21041918af50c06 0x15c410e88590b7e 0x186c46285bb1172 0x23442de889f0956) (w 0x173c30e88ad0c16 0xc56138880a8527 0x16f444f846d0771 0x2d605a808e8747))) (q (q (w 0xa5c16482a70582 0xbac37184dd03c2 0x1a944e585d10b6e 0xd943a488ed0ea2) (w 0x14a418a43b98646 0x174158431586b2 0xee441382df05e2 0x16ec45c85bf1082)) (q (w 0x189c462861311a2 0xa4c46683a3115a 0x21cc2e7821d10b2 0x1b0c1dc8827062a) (w 0x210419183650ea2 0x21cc2dd85bf1172 0x189c462821d10b2 0xe8c456861311a2)))) (q (q (q (w 0x17614988cd0b9e 0x187c2de8249113d 0xd940c88160843b 0x1c24139874d0ede) (w 0x1ac428d83ff0f66 0x227c2b881db0736 0x16fc2de88d11082 0x3b4439854d0b72)) (q (w 0x202c10e88cd0a3e 0x22e429b88c50a7e 0x17429e888f0a5e 0x2312076c05d0b9a) (w 0x1f120b0c05d0a6e 0x3642524191928e 0x202a10ec45308ae 0x45a124c05d0a7e))) (q (q (w 0xb7c1ac429381b2 0xe8e02f811a862b 0x2334361831503d5 0xe6c28d83ff0e1a) (w 0x210444f832303b6 0x15c42e685bf0b7a 0x14bc29e88b9111e 0x21cc2a685b911a2)) (q (w 0x584138805d0a3e 0x17612480ed10b2 0xd62076c3231565 0xeba0b0c365125a) (w 0x15ec2fe41eb8092 0x18fc3894249895e 0xf7618e8a92862b 0x284a200c27106b1)))))))) (q (q (q (q (q (q (q (w 0xa6416a44238ba2 0x17741f1858a85ab 0x109e51488f287c7 0x1162230c0250239) (w 0x38434e450f804a 0x14a6225859e81c3 0x284c2a3c5a90a2d 0x11fc4a7454d8ae2)) (q (w 0x155e079863a88ff 0xd644d781f30549 0x7ce36189cb0d4a 0x60b580010cbd) (w 0x2c4a0b5c1990525 0x174464457f830e 0x182e2c588c280bb 0x1b6a322c27103f5))) (q (q (w 0x75c4a7465380ca 0x794348439f873e 0x6600c8a8e83cb 0x19560dd82e70545) (w 0x7f2196c5d90659 0x15e4301465b844e 0xa5c0dd88f08cbf 0xe061c0872a8cc7)) (q (w 0x1de2332c5ad0bb9 0xbcc1514677831e 0x76c28d42f38376 0x48407480b88cf3) (w 0x17ec2b883808173 0x48608186da81d3 0x7421c0c0eb13d9 0x9c42c8456b8ad6)))) (q (q (q (w 0xcee02e833a8bf7 0xce2110c05d0441 0x174118433980ba 0xc3602e830c8463) (w 0x274233dc05d134d 0x174518468180ba 0x1a6602e8a3a8d23 0x299a34ec05d14bd)) (q (w 0x17418046b380ba 0x1ade02e8a0c8603 0x21a2004c05d0011 0x17443a46c580ba) (w 0x3e02e800e8d8f 0x96a009c05d0025 0x174143425b80ba 0x1b3e02e886e850f))) (q (q (w 0x268236ec05d1505 0x1740aa46e780ba 0x55607b86da80bb 0x1ba60dc825d03ed) (w 0x1bb60cc81a50f19 0x1c7a34cc62d0d31 0xc7c34a470f8012 0x253c19484be8e27)) (q (w 0x3c38844bf90fe 0x168238ec0090026 0x3c38745a1834e 0x18c0f7470f8026) (w 0xfae03e83ea8e57 0x1dbe00480130da9 0x24c23c8c6cf06e9 0xb6c0b747b3831a))))) (q (q (q (q (w 0xa9204ec0fd013a 0x8941ac42db8b5a 0x1dfa047c2a5011e 0xb6c2f0422585e2) (w 0x258433b878c85b7 0x6240c587528cef 0x1de40cb87548f93 0x1cc08e47c98f92)) (q (w 0x1fb608189508fcf 0xd261a583490441 0x1721a5c5410789 0x484423405d8256) (w 0x4ae03b834a8243 0x8821a5c00f0edd 0x15d42c74337866e 0x18c07e81128edf))) (q (q (w 0x17607b805c9017 0x2cac1bb82810671 0xcde19e8336904f 0xcf60f380630405) (w 0x172420c53b0411 0x16a4479405d8022 0x1314266870e90b3 0x3fc0c7811690d3)) (q (w 0x21ce0cd811690df 0x15c41b28a170a35 0x5b62ac816c90eb 0x284c2acc5bb1045) (w 0x3dc07e887c90ef 0x10ec222873a911f 0x22b622584fc913f 0x167a45cc4cd0e75)))) (q (q (q (w 0x18c43e48c58b02 0x23362b88a289193 0x1c02127c24f02dd 0x18c5a548d181ee) (w 0x23c631385ce91cf 0x18c37549218a8a 0x1b403186da924f 0x24d636187289263)) (q (w 0x145a4a3c721168d 0xe724a8c57503be 0x3dc38f439d8aba 0x25ee119837692c3) (w 0x1cea49ac93506bd 0x235a4d0c4c30996 0x3dc37949a78b72 0x55607e8154935f))) (q (q (w 0xf141e484090765 0x1b0c352808e9367 0x32c493811a93a3 0x356439819b01aa) (w 0x1baa439c0fd11a1 0x7ba468c0fd01ee 0x9361058207049a 0x1cea18ac3150ac1)) (q (w 0x159c2cf45618872 0x26d447e8b348acf 0x5b62e0816c91fb 0x5b24e9c44309f9) (w 0xfbc5a2873b128a 0x18240ca84f909f6 0x1d920b6c347099e 0x4b40a94347852e)))))) (q (q (q (q (q (w 0x61c13a835e825b 0x25162b4873a82a7 0x8824f6c64f06b1 0x28f2141c28304f2) (w 0x1c4a506c31b063e 0xce43c847138636 0x634413830905fa 0x209e1938ad88f23)) (q (w 0x1b62508c27514a9 0x162a50dc0f701fa 0x6f43314a218e42 0x28a612e81f70cc7) (w 0x1a94179c2f30e69 0x14242b5850c8e6b 0x258c36782088ad7 0x25a447d854c8d9f))) (q (q (w 0x50c03e807a92c7 0x2400786d680f7 0x13345814a318026 0x24b649689de9477) (w 0x277e191899306b6 0x186c2b289391481 0xc744e749398a6e 0x24aa2fec6010bfa)) (q (w 0x14b4285492b91f6 0x295607f811a947b 0x297e16486ab15b1 0xc4a533c19b09f9) (w 0x64445b431385ae 0x6462a88553110a 0x13f427d849b10d1 0x85a24dc18f0c3a)))) (q (q (q (w 0x6ec15242178ae6 0x221649689be8aa7 0xa5c191854b054d 0x24b602f887c8a97) (w 0x21ca35ac0290d69 0x212c01e487381fe 0x27e62db89f8807b 0x2afa05cc4510171)) (q (w 0x2c04e44518b6e 0x2762a7839c8017 0x85a0b6c61902d9 0xdf41cf42178aa2) (w 0xe760ba883486fb 0xc4618880e30561 0x2a1cfc61d14e9 0x32c02e400b87ae))) (q (q (w 0x20d60b98a6480bb 0x29843a885b11399 0x22ea4e6c57115b2 0xd2a530c5270a4a) (w 0x16fc4244a658876 0x2a0e18c82c894eb 0x1aac413c4bb104d 0x2c9c4304a8d91f2)) (q (w 0x28645934a8f8b72 0xc8c5464a199062 0x22e626288b8951b 0x7da1a7c34f0d1d) (w 0x22141ad468f8a46 0x14ae474852a910b 0x19e254ac6ab0589 0xd42550c39b0ae2))))) (q (q (q (q (w 0x1c24121424f849e 0x90e37286e11396 0xac2370c54711e5 0x131427c43018602) (w 0xeac1c248f3891a 0x258607e89608757 0x2552557c0e7163d 0xac22c495581a6)) (q (w 0x133404c816e9567 0x2b2e298899e957f 0x2b3e248849f0e75 0x1a520e5c1cb13c9) (w 0x1c3a34ac2e105da 0xe0a568c1ad09fe 0xe4c1ef800f0026 0x6ec0d54ad3872e))) (q (q (w 0x6ae15c8005052e 0x212c31b865d0191 0x9c413a875a8193 0x33c06e87188c6f) (w 0x2b8604880aa8cbb 0x2a2464c06d1191 0xba40f140938126 0x3ce07981d895cf)) (q (w 0xb04300846301d1 0x190419585d91526 0xa5c07988fb0cc6 0xf7c1c18a0e81d3) (w 0xf7e00481d98026 0x1d5c2218463801e 0x188424b84fd035a 0x7f44cb82a28bb3)))) (q (q (q (w 0x46c08b80530186 0x238647085ce8c83 0xd324cbc49108a5 0x33c379434d81fe) (w 0x240603b890095d3 0x856108821506a5 0x17621a9c4a3161d 0x96c4624af1834a)) (q (w 0x23d2462c2fd0d66 0x6942d54af3892e 0x24e02f80928b57 0x6940d64afd87b6) (w 0x1f12581c49715ff 0x24c1c14b098b62 0x1acc35a80cf04f6 0x26ec1a98455005a))) (q (q (w 0x113439d89970be6 0x69457f84fd09fe 0xdd2049c7ef092e 0xd4e18c832b1452) (w 0x265a35ac26f0e59 0x148c4454a2994e6 0x2022530ca611122 0x298440688030a42)) (q (w 0x213c290885494e7 0xa3c1044aff90b6 0x84413f801e9617 0x2c4604c801e961f) (w 0x2c860568239003d 0x6c213fc27f0441 0x258a0d8c33704f6 0x25c587427b83b6))))))) (q (q (q (q (q (q (w 0xbb41338360812f 0x2ca603486d6961f 0x180a595c5710bad 0x37457443338666) (w 0x2cb63118b3a95d3 0xe3403b85410791 0x3ae07585569663 0x15462a785510c15)) (q (w 0xf122abc0910dd5 0x1dc364838d0756 0x72e56581b50396 0x10241d98a87001d) (w 0x1dc5988997078a 0x2b4c28443ab871a 0x2cb42cd8757081a 0xece2b2828d0c46))) (q (q (w 0x249a305c2e913b9 0x18845794927819e 0x23ec42c87c493bb 0x87a42cc57112d2) (w 0x188c42e421f839e 0x11b44494a878c36 0x1d4a596c8b115e7 0x1eba599c185030e)) (q (w 0x1fea59dc2cb01fe 0x26ba5a1c8130646 0x2ba408e811700d2 0x1b5a4d7c18b15ae) (w 0x9608e8add004a 0x1546461842b0aa1 0x2d26412845110ad 0x114a5a5cad3141d)))) (q (q (q (w 0x12040644b4f95a6 0x326425863b0da6 0x18ee459862711a9 0x1d0c2ff858908a1) (w 0x152c34d86a511f6 0x17442db8297054e 0x1a940d582a48b13 0x7da152c2971396)) (q (w 0x96a5a9c639122e 0x291c348869d05f6 0xf5c3ab844c84b7 0x1a46246873907a2) (w 0x123427a84f90326 0x11ec16c8130948f 0x13e42f9848d0e62 0x1304098ca47091a))) (q (q (w 0x1a440d886b285b3 0x6942df84fd0fde 0x123431285f30612 0x189457880928363) (w 0xc26209859e8127 0xf7a23dc4c7158d 0x1d8c5158497035a 0x6c60d281b10c4a)) (q (w 0x24e0d885bf0125 0xeba0d8c0790239 0x7621efc409001e 0x76622286e7001e) (w 0x7642ec84ff0899 0x6fc27c81ad0982 0x6fe0d28625092e 0x11ec16c8a2b08c5))))) (q (q (q (q (w 0x6fe31281a5037e 0x179a0ecc5a70cc9 0x2692231c5e30b46 0xc8c4ca835b1266) (w 0x1236389895688f7 0x178e3ae80751039 0x1bc3aa80f70e4d 0x3dc594407580ea)) (q (w 0x2b7403a87ab0ece 0x114a03ac11d022e 0x154a2f3cad3092a 0x73c4f242f585ea) (w 0x1a5c38b85628aa7 0xbc449b82b08ccb 0x1ae2348c2a105be 0xba401946979552))) (q (q (w 0x1c5e17580328dcf 0x9bc02d899b03f9 0x1d8e17583588e4f 0x1daa499c27102c1) (w 0x13ca4abc58f085e 0x1cc14a44f38a6e 0x341098205049a 0x14fc10c81b7036a)) (q (w 0x6d441941b78a26 0x442df87008427 0x23a10cc00d000e 0x1b8c1c082c903c2) (w 0x1d0c36189cb0d4a 0xc8c2e882970bbe 0x1c442dc87f70432 0x1fcc2db82eb0b76)))) (q (q (q (w 0x14dc285855b0aca 0x1f6436c87cf036a 0x1fbc109871f0b7a 0x23e0088007001a) (w 0x1fbc10c82b9036d 0x1d4437041b7811e 0x148c35689cb0e12 0x6dc36a81db0592)) (q (w 0x1b642b882190646 0x1c00682130e3e 0x1fbc04787eb0022 0x23c2dc86ea811f) (w 0x44003800d0fde 0x6de2dd87e0811f 0xeba047c7ef011e 0x125451342958812))) (q (q (w 0x272c54183748db3 0x19e41ff870d04ba 0x1b542de87d90736 0x147c0d287e50f9e) (w 0xe7c3f98a0b0dae 0x1c047862b164e 0x1fac2b88011001a 0x14dc0478b270a7e)) (q (w 0x1bf236bc08f164e 0x1c008846d0b7a 0x14f44cf4701801a 0x1f7438087d5036a) (w 0x1fbc2dc87f70dae 0x1b5c10c887c8daf 0x86600680070022 0x1f0a109c2130f85)))))) (q (q (q (q (q (w 0x8660da82191066 0x6da05bc935016d 0xcac54941b78432 0x86456587e08daf) (w 0xc641b241b5836a 0x1f3e1988a5e8e03 0x13043eac48b09f1 0x21603980848fbb)) (q (w 0x4400381b710f9 0x4044b34007801a 0x1fae2de887c8fcb 0x19ea3f7ca450e3d) (w 0x148c13d47f78a7a 0x1c243a8854c84f7 0x114a2a6c6ad1396 0x176c3fb49358932))) (q (q (w 0x1c1c183cf0b0e 0x1b6c29e856a92cf 0x7c4150838312ce 0xf6c518887d000e) (w 0x15ae00383cf07aa 0x28c41c283830255 0xf3c1ea856b0daa 0xe0c3f7800707b6)) (q (w 0xe0c522412b800e 0x1fbe38f856b800e 0x49c507853f0cf5 0x2a6c1c1858708da) (w 0xf6c1e783d50fd6 0xa9a4b3c12b000e 0x1cdc35289691612 0x17442b885e10e86)))) (q (q (q (w 0x14bc38885b90dd6 0x1b6c17b85b70cf6 0x283c00a847d0186 0x161c49a845308ae) (w 0xf543f58a9b0706 0x1c7c00383db079e 0x259c36a85270ad6 0x11b454d452f8256)) (q (w 0xf5429781270fd6 0x4ac00383db079e 0x14be2b887c4824f 0x2a093c12710f9) (w 0x247a36ac4cd031e 0x5ec4ad4711834a 0x1fae29388d28e3f 0xf4a098c60d0261))) (q (q (w 0x115a1e9c62d0896 0x36c37e491f81ba 0x40c37e495b819a 0x17c37e496781f2) (w 0x1b437e499580d2 0x1c1c125499b80c6 0x23b4231424b8a2e 0x61c4ff49a58d76)) (q (w 0x256447682da93cb 0x27fe24c84f885b7 0x22d213bc2770839 0x23a43444a0f88da) (w 0x23440fb87bb0d06 0x13c4547811704e2 0x250429288d7141e 0x189c5074a2783b6))))) (q (q (q (q (w 0x16fc4a08849144e 0x29144be8505112e 0x6e42dd81cf1182 0x72422a88e11026) (w 0x14d20e7c82f1296 0x14d6108822d046e 0xf620e7c1cf11b5 0x9c429385b705d6)) (q (w 0x187443088d711ba 0x27821ecc62b0c4e 0xbc559494b83b6 0x289e29b853493c3) (w 0x28ae058840f0151 0x74428182330be1 0x173c282845701ba 0x11b451645038c3e))) (q (q (w 0x28c62e78a2d9282 0xdf442485cb114d 0x85c28a851703b6 0xb942d485d30aba) (w 0x1a943a185e108c6 0xbdc16d82a30e0a 0x7443cc8223090e 0x233c06180dd01b2)) (q (w 0x16dc15081b91106 0x225a16dc8130a46 0x229c4be837d88da 0x18a446b82db0b7a) (w 0x23742dd88c11462 0x25ea16dc2a10a06 0x69453681d1045a 0xb6c45a45038c56)))) (q (q (q (w 0x115a16dc2a10a06 0xdf2281c0dd005e 0x229c5168509071a 0x140c0e882370b7a) (w 0x17dc3cc45038542 0x145617582e911ba 0x6e44d585b71221 0x74411b82330a2a)) (q (w 0x145616d88610542 0x235c2fbc2710d1d 0x14543508639144e 0x6e42dd88c103b6) (w 0x74416d88611026 0x33c2ab45158542 0x155e0c581150152 0x1a3e2db82eb1379))) (q (q (w 0x187424b89e10a29 0x1dda441c503116a 0xf64029805b0aae 0x1454468822d046a) (w 0x1ce44f0889703a2 0x22d440982a10372 0x1baa116c2970a06 0x1b540c788d1065e)) (q (w 0x126424584951516 0x8b628188b5045a 0x8b411ac0dd1601 0x23a43b287bb031e) (w 0x16dc17589ab0d36 0x6e414b888311ba 0x140c45a82db10c2 0xb6e1388762845b)))))))))) (q (q (w 0x236c53a822d1281 0x23a41c580d4845b 0x26ac0bb869b0f32 0x16dc17587cd0d1e) (w 0x2a3a06ac849052e 0x249c08b438b8a7e 0x63c11a88d10236 0x23742df80d4846b)) (w 0xe2c11a87bb073e 0xd58372 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(1,963870386419851397),(2,1491011),(3,163),(4,119860593524869),(5,8191286701821508419719),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940888539839766533),(15,515044718053547161499015979150),(18,7379584926581276164168),(19,66800826099900788803485832),(22,1802373),(25,4685909879624235917343),(26,108202698242201285311119367),(27,1121506819946389668),(28,1724914395572043808),(30,2656412220204165152772),(34,122060220211335),(46,8191345248616664244371),(58,720657309071818768),(61,3166850113202627106908418604445470220431294481),(66,887303695934529673),(68,389300641935207681905832873525591345864708),(71,1573027),(73,139103321989303),(75,596749970605233053198351302801),(78,309519165997544756919495245870),(90,419247151191322670932871097653401881845766),(91,2292184663456931848695686485114912),(92,129660504112334830194294803),(94,132505581248713),(100,2535563671855190644012429787316228),(104,103366241001619),(106,76775977037480495915450421),(112,14765236357),(114,14765432965),(116,309071608233921923618160052616493259210473781279735812),(117,14647106643980540108804),(118,2576123542324171682469133957726216),(119,16711139430),(121,11437373169107428777991),(132,1117010915759415428),(133,999917328669073543),(134,130869725246509817381969958),(144,9297839136966555172918),(145,15637717140),(146,212949263467218831024366600196),(147,80273342496881),(148,1270082716897075218),(149,657599221734449224),(150,66499000473372251483439244),(152,1148557008301703387),(162,12655038443398636167190),(163,123708817047700),(166,110513066606725),(169,11806425167262682431505),(170,1134994527406293116),(172,13208364209916566986790),(174,4686022490505305563183),(175,1044931881915957383),(176,314474553079777614144354091056),(181,12953297046),(182,9408956502255955615903),(200,69517404073944176476626992),(213,421967749017621098016838501415330152333316),(214,1153045214430617760),(215,15938558905564990767164),(216,60452489807397539049160836),(217,1286237),(218,1646755),(219,2039971),(223,139103322169537),(224,1315079681447600132),(229,127558852616361),(231,139649050722356),(232,810742502202318980),(236,1711436585126035507),(238,2150190453584585897409895756611588),(241,19647258425752038611853334),(242,262474118076966323544475885574),(245,1035941177416278159),(246,1035927981531660455),(247,1035927981531652230),(249,8782570580117619737042018246213673),(250,92919471177861),(255,1319612968828518444),(263,311992928795602618697247981598),(265,1335348),(266,1144019320927789214),(267,279808000370424893023302664236),(268,1335399),(270,1135030266031079620),(271,15839174789),(272,102266259734690),(274,6198808639032118452264),(278,1144006675402833973),(279,756692158707171368),(280,9482761497894152642696),(288,13577312602188096593959),(289,103669226418631032005124134),(290,1540277),(292,14093884496543895789647),(293,2231322579063310801896093310566414),(294,70126183859670450447646854),(295,5152281742740121750094793346826382),(297,77379812613877415105822880),(299,1153045212618539184),(301,633898146196650609570183643295),(310,37783212016539602115731488),(315,5152321366493966170438770516803726),(317,124826276857168573564903465),(319,8892168410377017901201),(321,837766848812695697),(322,61662338040781445480423556),(323,65894390187793823386845316),(329,10738704534),(330,1035942826683719814),(337,1387141674136010772),(338,4828269244114166887945519191159154856819834884),(342,139654687866966),(349,11806353092076257116189),(350,15100977309),(356,11437445230550093045801),(361,15348127970173423058976),(362,126035017979635242799374362),(364,1153060607929049303),(365,96718677764131257546350633),(370,14020088509750529450013),(377,419247152002633912475140212972383449022470),(378,93091900318791571029205033),(380,307041168527758110209454997532),(384,1139510223205318804),(388,77380144848943670346965168),(390,851279847053607069),(392,16980025501),(393,7084410015749225414812),(394,33853944816841031409844268),(406,1720444882952609823),(407,10738647187),(409,14093884489946221633567),(410,968387732626989206),(411,869299743725289634),(412,869299742987010207),(413,1148524020670759074),(414,792729753027379335),(416,1148524020133838998),(417,106113543618696),(418,12282232979),(419,11437373174605322559519),(420,860288145685758111),(421,981897982156013608),(422,140200014823583),(423,5172564160201938812958670295548046),(424,5152281742740121736583994464714894),(425,15569026970058927262689962302905535258430276727324909540360198),(430,14130498728526183006240),(433,10738622600),(434,14093884498193834369086),(440,1153027620096827559),(444,136904298733737),(445,111225344864159681416273961),(446,1144024264971395159),(447,16712081601),(448,1396163717401862163),(449,887298196832829572),(450,896305396087570564),(462,389300641935232441916208542080267184160785),(463,16980582625),(465,87970997739655),(469,9335097462868783210665),(470,122060220784775),(471,1035941177416278150),(472,1035945575462789254),(473,1139543212446720169),(476,314474553079777614694311190581),(483,594281344819589377503037358216),(485,123708011249797),(487,923326993851793540),(489,1085491220019945617),(490,932334193106534532),(493,986377388634980484),(494,1720444884026400827),(495,8486484173537817460935),(497,63145794036039534116643755205296193613),(501,1052281677784264068520481103889),(504,139104932995273),(508,13023910283277224443984),(509,1067447680156934276),(511,172884213875445638383925584918761343156265),(512,11806425149670295044137),(515,128452427041132916653998094),(528,10738532485),(529,14093884498193834369118),(531,7748766872050630666602952947974206),(532,139104932602025),(544,1062977067489263784),(552,14020088513050138124341),(560,108312633966725),(561,1711436585126035516),(567,87971601744019),(569,15101173961),(573,314474552304843223513463783446),(575,20771337609745775615891122542405337132),(578,11208491143),(582,8194355942810861777645007886712854),(589,76473745582598280105418804),(607,144295676237479092629783422816950273032236),(619,38388006895683748747452445),(621,16980582641),(622,114852565098911132782436397),(629,1802397),(630,7933032307332180639879),(633,9187564023981773488260),(639,1712333),(647,120956212289669),(652,14429610120),(654,11363757332347545362452),(660,77380144857966263972266129),(661,15237582613717973393446),(663,886403455692537632955101274185),(666,77380624486820780614983845),(675,13208422760010325221414),(677,314471831225602389870454898708),(678,93998668456996079970009126),(680,13577884560991651110985),(681,15570739333),(684,136901278089268),(688,9150670551779823460556),(689,1639378441399271468),(691,9445818464105330507949),(693,99515601305732),(694,1135039063399170220),(703,11806353092076256960529),(705,136905372737737),(706,10921089541962360733732),(708,2576175538828136249009048058765332),(720,9445818456959444590737),(725,1148541614803255489),(729,1396161518378606614),(730,38388006967726499579748405),(746,1148557009039663292),(747,1720444884026613847),(748,139104395993248),(753,810723254305456144),(755,123709689544909),(763,89464680079549715785760804),(765,111225344855152482161532969),(766,63473212966837899587181743815665393708),(773,11806208975238309601309),(795,756683909819277361),(796,3481897),(797,9482761497890326970464),(798,277331515939624790701357154348),(799,1751958533056086060),(800,396186151126750249011279896612),(801,3318039),(802,89464680084053315413131272),(803,1153054010859307153),(804,126035128903311657187844116),(805,1116968033194614833),(806,3514653),(807,11843318661460032880688),(808,1391642524783001622),(809,9298064316948259307644),(810,11363487112520941248532),(811,3481873),(812,3514641),(813,89464532510089730620424200),(814,123155302629472),(815,14093884491595489198127),(816,1646749),(817,421971238626495623837783361260723659489286),(818,37480722275684918933962796),(819,3318043),(820,3416349),(821,138548465336372),(822,3547421),(823,3383583),(824,3514655),(825,3547423),(827,88517128732700),(828,108202919607636518030991401),(829,1135039063063625924),(830,13466582570659865747462),(831,3456759802610970310560007358970267057571020804),(832,869298644079460514),(835,3449129),(836,11437373174605322436639),(838,3547433),(839,37781330218939061262123040),(840,99514191454269),(841,14942340130748496445506),(842,14905446628856040898589),(843,1445725307562344510),(844,72846082535909922618753184),(846,77379554359460933129224351),(847,9371954918371362455710),(850,3547445),(851,2548009),(853,3137847),(856,2576175538829575279709225532833823),(857,1139516821281816738),(858,215421213909605466986906886161),(859,77378373754332164943773841),(865,3547457),(866,77378373745326065200660625),(867,869296994543485073),(868,1646739),(869,3449161),(870,3481929),(871,8560158547195238596744),(872,139104932995292),(873,14610298737421724516418),(874,1013423726283423879),(875,1720444884026351671),(876,1153045213423935648),(877,1134987379439861884),(878,1013429776953188487),(879,3449175),(880,7748766872050630666602952947908646),(881,11437553318590417379366),(883,4685909879623765975069),(884,10921269719486788083750),(885,1143994578694602878),(886,106113677393948),(887,136903559659574),(888,1396163716931960851),(889,1080944183911415920),(893,3514721),(894,963850593599782998),(896,14094172729670303096935),(897,2941225),(899,3449191),(900,3481959),(903,981897982156111924),(904,1148541614937571521),(905,14905446628856175190060),(906,37480722203628425615786028),(907,4686035998006323879967),(908,1008886589873487968),(909,2271904730338006202848682145497134),(910,1035947774888738918),(911,38388006850631808615440401),(914,3481969),(915,2109551357672841624852033526038545),(917,8486322024707429556361),(918,26296534901074886576562205),(919,1134992872366907445),(920,16980385940),(921,419247152002633912475140212974032112369668),(922,589388335463103144206827516688267554750470),(924,1802441),(925,136354073264332),(928,15790975927630359339028),(930,314470926191642825358326612016),(931,887309742778802308),(939,140754468872411),(940,136351724003460),(944,8855301925678172479529),(945,11806479192865823432752),(951,111225344837137533896097839),(957,14020097521897922011165),(958,4686035992508094652447),(963,12148088980),(968,9445872482559229968543),(973,37783433390982034291671069),(974,711649014467035166),(979,140204713017569),(980,83021986971678),(985,106113676853276),(990,4685968444011913281567),(991,92368977051688),(992,886458763938104537795170590758),(994,108202919607636519910301769),(995,8486403092793753395252),(996,88512699531280),(997,8855473082259450224692),(998,1144014365272825887),(999,314470925933343350887830331423),(1000,86441664369572614550798343),(1001,99516540919941),(1002,1153045214564933792),(1003,123708011348104),(1005,1144031963700273247),(1006,1153045214363574432),(1007,1482921),(1009,14093884498193632993367),(1010,123709488152735),(1011,92919471177873),(1012,711654512695975969),(1013,1117024656030244905),(1014,104465886945415),(1015,80273342496820),(1016,1080973868241920017),(1018,38388006895667805359087654),(1019,9298280541411916456132),(1024,810733703222796349),(1029,761196308627357831),(1037,9445818456959444811983),(1043,115457101755155196991250463),(1049,1482916),(1050,1153045214429700129),(1056,1085464278562291848),(1061,67),(1062,287228385538451353318900097044),(1068,1022576860013929463193266626622),(1073,12148088979),(1074,287228385649131817761157406740),(1076,8302039248048468779060),(1078,12987503176741796053024),(1079,123707340349588),(1080,11843278096073809510436),(1081,87421308928054),(1082,314474553079782138635239276582),(1083,945861452287701431454964367412),(1084,1720444883154198590),(1086,136349240836228),(1087,2576128490155799620174094440783916),(1088,11806425149670160670752),(1090,2576153250165031468994611160285204),(1095,136350113390724),(1103,1117016417277452433),(1110,9445818456959310102673),(1116,1117016417612955807),(1122,5192923329041194462796328870584482),(1124,136350784438409),(1125,1711506404651393084),(1126,108203546882508916916019270),(1128,1144001726661034110),(1135,11806208974138932191261),(1136,17181909173),(1137,1720444885033271358),(1138,14093884498192089145375),(1139,123706400825479),(1140,3383607),(1141,14093884498192760234015),(1142,3416445),(1143,14056855885013754445856),(1144,136905372795105),(1145,9445872500154771439775),(1146,140754468872412),(1147,8302039248048467902494),(1148,11437373172956055117855),(1149,3383679),(1150,2576175539736011340463570250334263),(1151,314474553190408551085338230815),(1152,1085478024068276390),(1153,1013428127551529110),(1154,13490094213),(1155,3121521),(1156,2576175539736601708340871393149008),(1157,1157562001754161216),(1158,123705729663112),(1159,1802421),(1161,3121473),(1162,141295700901952),(1163,15839592485),(1164,106113677393950),(1165,675614717339238430),(1166,3137889),(1167,1605765),(1168,136905372737705),(1169,140754200109225),(1170,139104396050628),(1172,15827743316089871400992),(1173,15237582629113283747895),(1174,1116972981668618372),(1175,140204712927420),(1176,1135000024628928636),(1177,314474553079777614144354091049),(1178,15101100189),(1179,9999646748),(1180,1139547611097104552),(1181,122060220457095),(1182,139102986403949),(1183,11363464595622852853780),(1184,16711139414),(1185,92368976379944),(1186,1139547061073166542),(1187,124523528879920601868279825),(1188,16644218932),(1189,11437445226701668032534),(1190,131951395471412),(1191,262470492037476332793191841836),(1192,108203030288100962167349295),(1193,2576175533993503016825790451154975),(1194,16979828883),(1195,7464481374806913532116191987441712),(1196,3416373),(1197,963869836059918422),(1198,810736450055700532),(1199,963858837386477632),(1200,810735354235617332),(1201,124826276857169123925016614),(1202,1013396237888684168),(1203,963870935705747542),(1204,3383655),(1205,968361341395042451),(1206,138555176222806),(1207,9445872500154973159629),(1208,1153061707440586911),(1209,314474553079777614144353992736),(1210,1153060605781213341),(1211,1400655222401368096),(1212,37783433305389451108974621),(1214,1646740),(1215,15570149413),(1216,106389051217826614903808017),(1217,1212509),(1218,14020520895449146540148),(1219,1212549),(1220,2576175539735826751410799137669158),(1221,11437553330685045162015),(1222,2072781),(1223,11437553318590417354790),(1224,711647912471830561),(1225,38385793119740276106379296),(1226,963850594338021462),(1227,16980336836),(1228,110511657296005),(1229,963863238788849750),(1230,2576128491667288936085707345477676),(1231,15570903204),(1232,1148554259522642124),(1233,38387896201690914952200230),(1234,1445724207111176252),(1235,136905304817776),(1236,14130777986341454708796),(1237,11363716799950899028004),(1238,15385147574505182167100),(1239,131952066830448),(1240,12953493677),(1241,70126184003803232857030790),(1242,14020097521899197399100),(1243,38388006895662307465281567),(1244,11806353092075787255839),(1245,140754468700333),(1247,287221736446443471758726266900),(1248,309521886338974364513270726688),(1249,37783433354935644281241632),(1250,1135039063399170237),(1251,1153045214564941983),(1252,38385793119740276307705888),(1253,3547447),(1254,314470925970277392872976605222),(1255,314470321470415540720478142508),(1256,589388334651804284785403324724320158236678),(1257,9445818456959310471328),(1258,13614134027244725207072),(1259,1157562001888608368),(1260,12148121748),(1261,900799097895395409),(1262,16980517089),(1263,38386863053417298511839264),(1265,761877),(1266,11806353092076122742801),(1267,314474553190408551085203972127),(1268,314474552304843223513463832608),(1269,19647332235249081842450464),(1270,279807093712908628154984661040),(1271,9371909852130196578344),(1272,716158662482231443),(1273,10738647061),(1274,10067542049),(1275,38388006895662307666608159),(1276,14020088513050473570349),(1277,110512261300372),(1278,96718234826099057001496593),(1279,1153045214564450461),(1280,1482885),(1281,314474553079800153585719427120),(1282,1445689568937689110),(1283,19647332212727234408218646),(1284,8892344050210917433480),(1285,17181909193),(1286,2150098845719631841347876782391300),(1287,1144037459110846537),(1288,2576145825245948775514051426123793),(1289,14093884496544566927454),(1290,314474553079809160784370073648),(1291,3137895),(1292,9187491958683905556534),(1293,864778549764063296),(1294,13208337187767704928294),(1295,12618018854463328534550),(1296,15200626083974951534672),(1297,12148015237),(1298,128150822743997068924469279),(1300,1153060608465928411),(1301,7637744768020833730696),(1303,1153045213624926303),(1305,9445818456959444705440),(1306,9445818456958974943392),(1307,9372081014208897974367),(1308,10738647173),(1309,77379554422519023688474774),(1310,132506990731428),(1311,108202698242201285109932073),(1312,140754468872380),(1313,8855401035659521876039),(1314,1605813),(1316,14093884498192089202719),(1317,9372026932528314458153),(1318,17181909233),(1319,314474553190408551085539557407),(1320,9298023808193663434908),(1321,38387453479834795660148768),(1322,100616052662408),(1323,111225861386506744800010288),(1324,1080943079768596521),(1325,9298239956233342033961),(1326,8855337954475728314409),(1327,314470925933343354736255344681),(1328,1080990367828746281),(1329,314470925933343368481358725158),(1330,68010121075103512023670824),(1331,1153045214430625949),(1332,1135011022027219100),(1333,9933234309),(1334,1310853),(1335,314474552120375782775898505247),(1336,100616052662420),(1337,1080990367829262441),(1338,139654687866934),(1339,1720444885033402430),(1340,14093884498192089227295),(1341,9297978754048064987190),(1342,9298194926832661831741),(1343,9298059818841827450941),(1344,14093884489946423025695),(1346,7674777890300112208007),(1347,141304224686144),(1348,1117015317564457119),(1350,314470925933311831188131192863),(1352,118207567093831),(1354,1724912745834659862),(1355,72845418376549429549342860),(1356,2292179711696774801765023678332960),(1357,981902380337037398),(1358,11843278096073809510408),(1359,257511175503540295367743766536),(1360,7261417109033268289162141384499241),(1361,136900472389672),(1362,9150553446643297149060),(1363,140754200436905),(1365,314474553190408538990576066592),(1366,2941239),(1367,11437661439067005837365),(1368,255035295425001063863829135382),(1370,1720444885033402462),(1371,139104932995241),(1372,11437445232199360462895),(1373,1117012568382750917),(1374,1044931881915711527),(1375,68009715161141307633746065),(1376,136905372795073),(1377,136905372541121),(1378,106389051217826614702506001),(1380,9445746389468392456351),(1382,1035941177416278153),(1383,139104865722574),(1384,633893310309017315701444313140),(1385,14631420101),(1386,87971601645703),(1387,10671497351),(1388,14093884491596093440062),(1389,115457101755155197662339103),(1390,10738630791),(1391,132506721886381),(1392,62870046294216368882516103),(1393,14765596820),(1394,9187235223271327522856),(1395,19647073949304102261596182),(1396,131951395651696),(1397,19647332235249081641074710),(1398,1121520017173348545),(1399,314474552489265612859512143894),(1401,136352864411735),(1402,2072733),(1403,8560329692229227577479),(1404,139104396050596),(1405,16980385973),(1406,4442283510990026350577335271522436),(1407,8855473093258928529472),(1409,1153060607928950977),(1410,106113543618708),(1411,1679508),(1413,8892375571561427640456),(1414,11437553318590417354774),(1415,11806208965891655467037),(1416,4219253766397522424581977686638737),(1417,11806208975237504303121),(1418,16980385925),(1419,129660762420795607546544150),(1420,11363865449525263376434),(1421,17181909161),(1422,123708011364500),(1423,11437553318590417379350),(1424,515044718533180521813973803150),(1425,14093884498192558989367),(1426,15827973001320268955680),(1427,136904768757953),(1429,14093884491596093415511),(1430,136354475868247),(1431,13245334237813953413158),(1432,13960290473),(1433,702640713217089569),(1434,115457101809195093984813111),(1435,15100780692),(1436,1843357),(1437,8264997129567534317598),(1438,118209647952019),(1439,8560050448708949573767),(1440,13490364563),(1441,9371765736939972976680),(1442,1153061706366836926),(1443,111225344864159680946511889),(1444,114855037223830736656498795),(1445,139103322194126),(1446,14765662413),(1447,14765736142),(1448,1153045214564843713),(1449,128457076242149432097054758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544160,get4 s2544160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c11ac37d1281 0x1f3414b868e86fb 0x1eec0bf85bf1092 0x2b9c3cc438b916a) (w 0xa5c4a08af501e2 0x23742df87bb1092 0xe2e06a81b90716 0x36415582f70f31)) (q (w 0xf5c1e343d98186 0x11b4099804d112e 0x4741b180d90dd6 0xda41b3836d05ba) (w 0x22d410486cf0516 0x11b436488968267 0xc099804b0dd6 0x14fc2e785bd1282))) (q (q (w 0x1a8a025c8b50b7e 0x16dc1ec84871252 0x173c2de89150fb6 0x1ddc218853f11b6) (w 0x4643cc81730342 0xa5c025816b0236 0x22d40dc85bf1092 0x8b41c5886101aa)) (q (w 0x2b02025c8d711b6 0x218402581338a8a 0x12e11688db0716 0x12c11ac0770469) (w 0x236c11680d5116a 0x115c01788d08097 0x4a409f438b8232 0x275c333848712f2)))) (q (q (q (w 0xa5c13a826b0e26 0xd6c1b086a30c9a 0xba415189590d76 0x97455e86f08253) (w 0x1ddc59983610252 0x256447486bb15ae 0x218417482a30d36 0x36446887990686)) (q (w 0x30c06780dd0dd6 0x16fc42489410716 0x8d40ab81b9119e 0xdf429f80d5116a) (w 0x236c06a88b50096 0xeca025c1cf045a 0x105c23540d58a76 0x12544e941298826))) (q (q (w 0x2ec05f8150827f 0x1760c4805c817f 0xd820a8c02b03e9 0x29320e7c2f10302) (w 0x134c569422d8c4e 0x225c2a1899e846b 0x11b4156437d8096 0xe3c48f42ad86fa)) (q (w 0xab615688da86fb 0x17fa1c5c49308a9 0x23ec0648b230806 0x1ae400e80c50076) (w 0x1a3c4df8aeb0912 0xa5c4c98aab06b6 0xbc42db83230ba2 0x22d41cf88dc803b))))) (q (q (q (q (w 0x2874233438f8b72 0x149451282430e12 0x3c425d881103b6 0x19ac3c343b38736) (w 0x235454683c7905a 0xf6619383b31242 0x22541ec85bb117d 0x13c423043d9873e)) (q (w 0x211a209c02d08ae 0xe3c1ec84178b7e 0x9d452943d9873e 0x160c45f88d50ae2) (w 0x1dd419183d90b76 0x68c42f87b9146e 0x16e40b981a5031e 0x116c26f838f073e))) (q (q (w 0x16ec16488be87b3 0xd5c230c6b911d2 0xc8c397826f0302 0x1c0c33c43578f2e) (w 0x235452d857103f6 0x22fc1cd81db045a 0x217c593851f0b76 0x204444a877506ae)) (q (w 0x1b6c498806500be 0x14c067866b01b2 0xf6408d81171472 0xf6626f838f073e) (w 0xcc41d98a0b1129 0x3f43dc8b1b0767 0x22942dd83d9117e 0x137c1c7890b0b7a)))) (q (q (q (w 0xe7c06e80cf0db6 0x1dd456b87b889a7 0x152c4df827502ee 0xf62281c323052e) (w 0x16f458f88a501ce 0x168c2ff87511396 0x22fc46a85710a06 0x1b6c06185bb1242)) (q (w 0xc8c3cb80dd019e 0x134c39784df071e 0x140e1cf80d90cd6 0x1ee408d80e703c5) (w 0x1dd456b81a300be 0x1cbc281881106ae 0x1b6c14b879709a6 0x33c06e866b01b2))) (q (q (w 0x78e26f838f073e 0xd5e1cf822d11a9 0x1186138846106b1 0x2b4c56e80f707a9) (w 0x2a3424584f10f72 0x115422b841307b2 0x14fc2e785bd114a 0xe3c1ab81e30fe6)) (q (w 0xe7c2dd88bf09be 0x204439784608827 0xc8c2098b3706ae 0xe7c26f838f03c6) (w 0xf1c1abc39f082e 0x2d4c35f43c7873e 0x76c291832306b2 0x22fc42382df138a)))))) (q (q (q (q (q (w 0x16fc15885cd160e 0x189c335838f0b76 0x20b4470863b04e2 0xf1c40884df06ae) (w 0xecc3dc4357873e 0x2b741c180f70a7e 0x78c1ec8457117e 0x22944238a6d0b76)) (q (w 0x16f42df8b27034a 0x1fcc1ab885f1216 0x137c0f1c39f071e 0xe3e0bd8b1286af) (w 0xece1e683d70949 0xa1e14383a50011 0x115205dc0bb12f9 0xf1e23e8487126e))) (q (q (w 0x51a1ecc5bf1029 0xc8c0b041478726 0x16c0c08a9e82c3 0x10e4245870e8827) (w 0x4fc43484fb09f2 0x126c4798ad0882f 0x11860c7861d092e 0x105e313818f082d)) (q (w 0x126e40089a91645 0x134e3a6870106e9 0x2ae417181ff0381 0x764231801b0452) (w 0x1a3447681fb03ee 0x17ec39487231396 0x76629181db04e2 0x18fc4a885b11571)))) (q (q (q (w 0x7dc00d81c10cea 0x272c346896903f6 0x76c13887290e42 0x16e4417401b8a46) (w 0x6c1bd85710383 0x107c291882505c6 0x6c0b081c08037 0x209420f81d90abe)) (q (w 0x6e2dd882304e2 0xc8426589cd105d 0x123c25388f70e1e 0x6c53384fb093a) (w 0x16ec41181db0a46 0x6e0cd85bf102a 0x207c53c86ab1315 0x1e842dc85bd105e))) (q (q (w 0x2c6c3fc81db082e 0x16ec41185bf102a 0x13e423e801a8383 0x27340b98801094e) (w 0x20bc191897302c2 0x1fe40ed82710b72 0x208c2df88151636 0x14dc414851f0b76)) (q (w 0x97438484d28037 0x1f2c3e383ff0cf2 0x16e42de882f103e 0x206400d881712ba) (w 0x16ec41184df104a 0x2c6c3fc85bf102a 0x14dc414853d0a3e 0x766204846a8037))))) (q (q (q (q (w 0x1d4200dc01b06ad 0xd944e683ff021a 0x704414852304e2 0x1fe40ed88251032) (w 0x207c2dd88231636 0x16e441783230b7a 0x2c9c40b85bf102a 0x12ec4e6410d8036)) (q (w 0x20a423085230f42 0xc8c086882d1272 0x16f44178817103e 0x76c00d85b9164e) (w 0x2c6c41188150ff2 0x263a00dc5bb0b7e 0x15c40ed852302b2 0x11cc1c687f6821b))) (q (q (w 0x119c1f2899c82b3 0x39c2c7858d059a 0x82408d825d0506 0x77c0d1807309ba) (w 0x1d742d285af03a6 0x1f1c5a3852f0a36 0x20643e18159103a 0x15c428985d1104a)) (q (w 0x1c9436f874911da 0x14fc2de881f0e9a 0x1d2c383810d0ff2 0xc8c1b287511396) (w 0x18ac40b861d105a 0x189c4148613105e 0x56440e410d8036 0x189c414810d0a42)))) (q (q (q (w 0x15641ec801b0c3a 0x27e12c809e8037 0x22b2086c9a5039d 0x9bc38f41598346) (w 0x20b430f8a0a8383 0x76c4e641ff903a 0xf64114c5230646 0x205c2dd88230ff2)) (q (w 0x16e441784ab03fe 0x7fe416839f1042 0x7fc12cc5bd103d 0x207441683f11052) (w 0x16f42dd83aa83ff 0x20b440e81ff0a92 0x3744c341ff88da 0x7fe0ff82588507))) (q (q (w 0x9664e587070f81 0x7fc166c01b1041 0x1bd447d887683ff 0x139a1f2c5d107b3) (w 0x1d74243843107b2 0x5cc0cc81a10f02 0x4aa1ecc1ff0ba2 0x28e408b8065019e)) (q (w 0x7fa1f8c81d0236 0x26644b043e587ca 0x5f40c187a10f02 0x1e8220bc43109ce) (w 0x24dc06e817912c2 0x2ac1c4828488c3 0x13402383c3015e 0x374273812b083e))))))) (q (q (q (q (q (q (w 0xd8c08e846101b2 0xf9420b875d0bc6 0x207c25583d907e2 0x207456188290b7a) (w 0x121c49b8ae2808f 0x7fc40e804708fa 0x2ae2dc882a808f 0x1d2a095c4d50469)) (q (w 0x8d62ff875104b2 0x16f440f846d008d 0x11e055882f1056 0x2ae29382690b21) (w 0x11e41580470599 0x290212cc47d0bc9 0x238a13ec27d0d66 0x106c04f428586ba))) (q (q (w 0xb361c889b2813f 0x5a21aec4b112a5 0x2cd440a43898122 0x7fc2dc85bf105e) (w 0x25a447d84268723 0x10c44c043d98ae2 0x9f6311827c87cb 0x2b821f8c4a910fd)) (q (w 0x8e4043405f80be 0xa443168528810f 0x106e06e8a6a882f 0x2592213c0dd0a1d) (w 0x16f4415446181b2 0x4be097896a88e7 0x4b2247c62d027d 0x67427b412d8926)))) (q (q (q (w 0x12a6191857e893b 0x35e40e80d70f11 0x2c2a269c1010685 0x49c37944f180e6) (w 0x73418782b48a07 0x201432288a0839b 0x143e25d8a52861f 0x1eba289ca590ec1)) (q (w 0x224a28ac76b02f6 0xf52294c80f0fd6 0xd2a2a1c0cf01ba 0x73a2abc48b092a) (w 0x89c2ef455984de 0x1cea113c2ef06b2 0x259a177c48b092a 0x130c0984107820e))) (q (q (w 0x160e0c98abe8263 0x72a2f1c18d1015 0x151427841cb8a82 0x17960c68a5489e3) (w 0x28a21dcc5b50771 0x153c33245b58922 0xbd62db82f48bf7 0x2312297c5210a5d)) (q (w 0x72c1d546238c46 0xeae29088588397 0x43212dc62d04b5 0x5d403d410d85e2) (w 0x5d62a78b4880f7 0x140a31dc4390839 0x844528463f8012 0x193630b89708c8b))))) (q (q (q (q (w 0x19962e984710bc1 0xb02333c0db03e9 0x2072160c2d1059e 0x8c2b542d18fbe) (w 0x66c15b8add023a 0xbc453f80d101ae 0x18ac427881d05be 0x20da068c61d112a)) (q (w 0x222c0b080d78b7e 0x200c13880d10b76 0x213c44a889105a2 0x225c315861d0c4e) (w 0x34640e88e10b72 0x143a15bc0d308a9 0x13143ea42d1864e 0x13e41f784fa898b))) (q (q (w 0x15ae1ec86b88a1f 0x8d2335c1a30fcd 0x295a33ac1db0ae2 0x122c39c46ab8a46) (w 0x7dc139803c8de7 0x1bc329403d83f2 0x194e236889483ef 0x912090c0f90241)) (q (w 0x1c0646c88e106d6 0x1b6a090c121108d 0x1c0e5a0814d15ba 0x2364470846d1215) (w 0xd543808703112a 0xd5c23688b28e03 0x1b6a387c89511b2 0x912389c10501f6)))) (q (q (q (w 0x23a435c88df05be 0x236238fc321058a 0x1c7c0ed88bf0b76 0x20440aa87b901ce) (w 0x243a38fc1210f0e 0x1c3c45247238916 0x474381841b0e26 0x2362381c0df022e)) (q (w 0xaea387c8b306ae 0x2d040fb472f8632 0x25b20fbc0df0232 0x225438788d908da) (w 0x2804090475d83ee 0xbc15941218eba 0xbe06f8a450e26 0x9bc50347138eba))) (q (q (w 0x22fc0cb81db0eea 0xc38f85bb0f2e 0x217c19088d90e26 0x39c3dc817301be) (w 0x48415c87030eba 0xbc45241219022 0x1d7406f81210e02 0x194a017c0df0f0e)) (q (w 0x22940aa870f120a 0xbe01780df0202 0xbc38781f70ca5 0xbc38988a4805f) (w 0x48613a81ce805f 0x5562ba81d70a2d 0x73e171829d15d5 0x9fa0fbc39508b1)))))) (q (q (q (q (q (w 0x1b0c254427f8512 0x25f2144cb350ea2 0x2084236881d126e 0xa76239881f0036) (w 0x1b0c15dc3230575 0x16e43a88815105e 0x11cc40f83910b7e 0xa74023881705e2)) (q (w 0x20ac00d882103fe 0x11e2af80aa8037 0x1272055c23d07f5 0x10540f541ff8932) (w 0x5e41ae883883d7 0xa761838244847b 0x72429d899b0415 0x17c2171c28d10c6))) (q (q (w 0x1a0400d43918c46 0xc1e183801a872b 0x25ba1fdc52d15bd 0x233450944158c42) (w 0x1276067850288e7 0x7da28bc731162a 0x2b0c44b41f7892a 0x2b0c3d5452d91ae)) (q (w 0xdfc44845f18f6a 0x12c419884d68c47 0x6340cc85f10f26 0x187c46a862b115e) (w 0x2b0c2dc852d1416 0x3644fd45f18c46 0x1a060328ad48ca7 0x140c06580f713e1)))) (q (q (q (w 0x76c4db87b50d02 0xa5c4cc8653101a 0xa5c58c81168ca7 0x140c03782cc8e03) (w 0x1ed4340870101ee 0x135c3a183310d4a 0x194c3c982f70ef6 0x16f445d88a10956)) (q (w 0x16dc2f885bb0a7a 0x18ac30f88af11aa 0x188c56188431416 0x140a037c5b90a5a) (w 0x14b634082cd81ee 0x1bc561894d12f9 0x2012037c5bf0c46 0x147441c45f18b7a))) (q (q (w 0x67e0cf89fe8c47 0x234a329c48b0e21 0x272c2d9468180de 0x10c02082ca8b67) (w 0x8601083d48083 0x22ca1eac04d02dd 0x26bc3da470186ae 0x1a409347038ee2)) (q (w 0x45c08e8add01f2 0x2b4a387c0d9032e 0x156c51e47138982 0x1d76175851c8e3f) (w 0x45a0e7c31b039d 0x2c9c44c4761859a 0x1dd619185888ecb 0x83638d820d0c79))))) (q (q (q (q (w 0x8320f9c29703e5 0x17fc23883e70806 0x26d446584511646 0x17440f987430ea2) (w 0x16dc17582b9000a 0x3f45118502841b 0x11b442745ff81ee 0xcd608083348e37)) (q (w 0x83202fc18b00bd 0x3cc506420d8646 0xae400289cb03e6 0x1f4c3b04781852e) (w 0x1dfa3b0c18b15ae 0x176c106478781b2 0x1e5e1788400841b 0x8963fe82251021))) (q (q (w 0x1e8642882f10f15 0x18fe009800f0c7d 0x2723dcc7f10ee1 0x127c31f47c18aee) (w 0x10fc31f47c38922 0x12042bb887e887f 0xbac3ba47c78aba 0x27044bf868e8eeb)) (q (w 0xa9a347c2eb0b6e 0xa5c00e89b5027a 0x270a3e5c2f10b6e 0x126415b47d58ba2) (w 0xa5c19189be856f 0x1fae0be84e68fcf 0x5c22fbc1db0bed 0x11d423b88070e5e)))) (q (q (q (w 0x256400785570d76 0x102402680490f3e 0xf1443282a707de 0xa5c229877f0792) (w 0x36403282eb0b6e 0x25f406187bf1286 0x14f42df838d0ff6 0xc16182801a8e5f)) (q (w 0x14dc22085350a15 0x11b42f844418b76 0x8b4403858700de 0x1efe03c83628a6b) (w 0x155c21d86d5024e 0x2d3a093c4f909f6 0x126409347f38aae 0x29b43f981ad099a))) (q (q (w 0x18ac29a880d098a 0xd2a093c3b5032a 0x200c56484c50db2 0x49e3158195024e) (w 0x119a1a5c62b1415 0xd940a287510b66 0x5141cf8810828b 0x20241cd80f10976)) (q (w 0x204c2f883310b76 0x49c3cf8535101a 0xd2c40185bf0ff6 0x238400d41278b72) (w 0x916122801a828b 0x3644a1877b0efd 0x200c3a4897d11da 0x16f4402846d0fc6)))))))) (q (q (q (q (q (q (q (w 0x20242dc88130ae2 0x203409388070b76 0x282c401434b8a6a 0x187c093880708da) (w 0xd2c40885bd100a 0xd2e0808b04824f 0x13ea29ac127101d 0xe9427645b38c32)) (q (w 0x13b61c58a64874b 0x126406c839309ee 0x5dc3ad877f126a 0x17c6403817302f6) (w 0x1ff236cc101022d 0xbac3f347f38a6a 0x1fde06189430b6e 0x1e1e3fb81770f0d))) (q (q (w 0x1fca15ec2bd0035 0x170c40247878f0e 0x250c2db82eb10ca 0x14d43fe88130186) (w 0x38c00d45358f0e 0x176c11282eb01c7 0x1cbc40147878ffa 0x203457286308e5f)) (q (w 0x110c20a47f39026 0x110e2db8648882b 0x1926250839308b1 0x49c3fe846d0e5d) (w 0x1cbe2de8811100a 0x8ba3fbc90f0035 0x8be08e81170836 0x1e6c0c285ad137d)))) (q (q (q (w 0x7da3cdc5b705d2 0x70c00d41f781ba 0xace159801a8387 0x6a158c2b10035) (w 0xc0c00d42fb85f6 0x37e06f801a8607 0x6a15ac2b50035 0x36c00d40cd819a)) (q (w 0x71e0e3801a81b7 0x6a18bc2a1062d 0x72400d42ff85fe 0x74615081d08393) (w 0x6a157c2af0035 0xc3400d42318462 0x1fe6522801a861b 0x6a400c9d90035))) (q (q (w 0xa8453446b78d6e 0x20565a0801a9017 0x6a0a6c14d0035 0x2bec00d4817967a) (w 0x2076419801a9033 0x6a40fc8630035 0x1f4c00d47df8fbe 0x2086500801a8fa7)) (q (w 0x6a34cc6990035 0xa8449c43118622 0xc4e15083129047 0x6a180c3010035) (w 0x1a4400d421f843e 0x154e2a9801a8d23 0x13ca12dc25b0035 0xa8424d44f38542))))) (q (q (q (q (w 0x5d615081748937 0x6a0e6c1cd0035 0x199c00d47238e46 0xbe017801a8ccf) (w 0x6a14ec29d0035 0xb8c00d482592b6 0xfee1fd801a85c7 0x6a2ffc5ff0035)) (q (w 0x39400d47618ec2 0xa86150844081cb 0x13ea00dc9b10035 0x19441244418c56) (w 0x266a414c1170236 0x18fa415c117019e 0x198a416c4930942 0x10a445246638656))) (q (q (w 0x20ce2df88a2905f 0xb2c06784850df9 0x203a165c107022e 0x110c35d48599102) (w 0x10cc21f485f9102 0x4d623b81348867 0x10fe19382750509 0xf441e682ef169d)) (q (w 0x135c56987f890c7 0xf441e688631162 0x218e4b48a3e87a3 0x1cea434c4ab12c5) (w 0x1dea43bc47507de 0x53243fc48711de 0x76c4f44883834a 0x1cec1898b44915b)))) (q (q (q (w 0x4c427a89bb0ad2 0xc4e306892f0f4e 0x240a27ac7390a51 0x125424580130176) (w 0x11401040bb8e72 0x131c1c6897d0786 0x1c31f8433050e 0x2ec39c84950916)) (q (w 0x1ce42de82ef017a 0x2ee06d82b48043 0x53429680df022d 0x2652143c18d017b) (w 0x10ce08b811b0196 0x812294c1bb0cb5 0xbe2296c20b0e56 0x272c1ad8b1f0582))) (q (q (w 0x2baa160c3230d86 0x228217cc29705d2 0x8dc0e8465b8c36 0x143428484570056) (w 0x8de0ed87f48057 0x1cae45188050dde 0x1cac44d85bb1145 0x23162dc88a28e57)) (q (w 0x1ea2465c47d0fed 0x45c3e98107047a 0x2b740d8423d8342 0x10ac11e839706d6) (w 0x18ac31488991142 0x232c45187f9028a 0x231445387df01be 0xc1c45283050f16)))))) (q (q (q (q (q (w 0x25f44288245110e 0x297c45041b181be 0x2c6c29b8805047b 0x2294198861f0b9e) (w 0x1f4e2df887f1072 0x16e444d88a70fb6 0x1da421688a30b76 0x257c0d087ad0f16)) (q (w 0x2b740b9818d0332 0x233644381b110a2 0x1e2c3b4842d0fa5 0x257c0d087ad0fb6) (w 0x6c40b9818d0332 0x16e445385bb1136 0xd7441747d390a2 0x20be050817d00f2))) (q (q (w 0x27dc45288230479 0x16ec44d880503b6 0x20ba11ec4b10662 0x1cc31487690fe2) (w 0x201211ec23d1636 0x14fc2e888a10cea 0x1d941ab822d0a3e 0x20e4198823d1132)) (q (w 0x45c08e81070f52 0x16e444d88a70fa6 0x11f444388510b76 0x6c44be88cd08aa) (w 0x143211ec9871146 0x107c22046758a7e 0x9ec39484a70b1e 0x14c0fd86830d1a)))) (q (q (q (w 0x1eb43d4825d121a 0x8d418c833106ea 0x18ac0d282830ba2 0x20e40ed87650a3e) (w 0x15c440284df1066 0x22841ab85bb1136 0x228c2dc822d114e 0x16b4597854684f7)) (q (w 0x229c2b88323046a 0x16e450588a114c2 0x16fc41c81db045a 0x151a220c5bb1136) (w 0x151e35682350e12 0x1b8e19186e30ae2 0x110642884411009 0x1f4e0ed83230469))) (q (q (w 0x174429185710dde 0x189c45288a71142 0x2144220861d0c26 0x16ec44d880504f6) (w 0x266c118427b9146 0x22941dc8231903e 0x173c41c88510c3a 0x16fc45088a70eca)) (q (w 0x9ec49085b90a7e 0x228c2dd889b09be 0x61c278876884f7 0xa5c3fa868f03a6) (w 0x1744191827b1132 0x228c11888a30a8a 0x214413d86350bb6 0x2282118c5f90bb6))))) (q (q (q (q (w 0x16ec44d83b9154e 0x228c11881451146 0x2504451423190a2 0x1bf2118c2310883) (w 0x2b5c1b1811d01ba 0x2da278c0730316 0x10ca05bc275030e 0x1e2c160819701ce)) (q (w 0xcc373875105ce 0x13c43d6817f15b6 0x1b8c0ef80b70ed2 0xc8c13d8899113a) (w 0x14842dc88a70ae2 0x226c4528ab71142 0xcf2019c8a30b76 0x13c413c810f0392))) (q (q (w 0x37c40f899b0232 0x3942f580ba816f 0x6a40ab87a9038e 0x266c08e8119016e) (w 0x37c0a2881f0602 0x9ec3ec80330622 0x8c445282b910a2 0x15240e540339146)) (q (w 0x8c44528033110e 0x20cc41c40339146 0x21b42f740338066 0x162c3c5855b02f2) (w 0x97439286fb12ea 0x2b643a2874d0e9e 0x226c29085710856 0x1f6c49188870b76)))) (q (q (q (w 0xcc413d88990b72 0xcc30f87910f5a 0x25042df88390fb2 0x2adc45040b79146) (w 0x2ee45180b7816e 0x39645181330065 0xd0a099cb1b1145 0x9320e3c0331056)) (q (w 0x1ea407e899b02a2 0x16ec0ab81c701ee 0x228c09985cd0b7e 0xe0018a3882a3) (w 0x209406584d70f15 0x46c08b80631336 0x5f44c1835c838f 0x1cc088876913b6))) (q (q (w 0x71c07288a100ee 0x16fc41c87ad0662 0x22942dc81510fb6 0x226445189410176) (w 0x5f457740e584f6 0xa2c16e8769023e 0x824367836706d2 0x3941b186fd090a)) (q (w 0xcc400181c701ce 0x17340a887ad0fb6 0x226405d88a50266 0x16e44a0803304f6) (w 0x2ee45185bf1072 0xd7417184311141 0x396198848709ae 0x1f6c07280b71149))))))) (q (q (q (q (q (q (w 0x6343c587690f5a 0x2ec0b981990342 0x16fc4a085b91072 0x9ec44c88a30066) (w 0xa742b282a08067 0x2de451861f0066 0x15c421882730e89 0x14ac35c40bb8a46)) (q (w 0x228405b88510952 0x17e413d88990176 0x226c019880503b6 0x228205dc8a30b76) (w 0x684428822909b6 0x226c19880bb0ed2 0xcc40288a30b76 0x1bbc13d88990962))) (q (q (w 0x228c45289411146 0x44617589ea81cb 0xf94273842d00dd 0x6843c58769090e) (w 0x1f6c0b988a30332 0x23ac3a786fb02ae 0x229c07288331072 0x4ce13d8899118a)) (q (w 0x277c3b481970f41 0x1b0c09988510952 0x20e40ed88eb0ea2 0x231445387db1066) (w 0x16ec44d815701ca 0x201413d88991146 0x2502072c1730066 0x5cc2dd889b115a)))) (q (q (q (w 0x20e445184870f42 0x20140c4878b1066 0x1eb40c688510066 0x4ce13d889901ca) (w 0x15c441c834d114d 0xc3c1bd81d303b6 0x1af435f86870e4a 0x63442882e913ca)) (q (w 0x226c29281890f16 0xcc402805b0b76 0x1eb40c58769085a 0x228413d889901ca) (w 0x228c09988a509b6 0xc3c0ed86ee82a3 0x16ec44d86bd0d0e 0x6e4157417d900a))) (q (q (w 0x17ea0e3c80503fa 0x28c2c883e9048e 0x1a3432c8729014a 0xb3c16f81c70d16) (w 0x5f42bf8361161e 0x544450880504de 0x149402d842d09b6 0x226445185bb1136)) (q (w 0x5cc019880504f6 0x6243c5818d10a2 0x3943d6818b0ed2 0x173a051c133114a) (w 0x226c28f85230cb6 0xcc40288a30b76 0x28fa0a8c133114a 0x1642d8829f024a))))) (q (q (q (q (w 0x54454f898f00aa 0x1ae425788e912d2 0x76c19184a90176 0x226c43388331072) (w 0x5cc13d88990b76 0x20140c5876904de 0x1eb40c688510066 0x28c2dc88a701ca)) (q (w 0x1564518133114a 0x110437188231141 0x226c419883903b6 0xcc40288a30b76) (w 0x2294395894080b3 0xcc13d889900b2 0x1cac45240599146 0x228446288a71046))) (q (q (w 0x16ec44d80590a46 0x201413d88991146 0x136c45240598066 0x9da051c8a11146) (w 0x2a5c21e809b0b02 0x1e41d88a9b04fe 0xc34250814f0836 0x47456e861105fe)) (q (w 0x514122838b0fee 0xcc13d85bb0fb2 0x16407188a300aa 0x20e205dc3b51142) (w 0x23144538833115a 0x2ec3c587a1030a 0x226445185bb1136 0xd54019880504f6)))) (q (q (q (w 0x2ee02c80a31196 0xc9c47581db1529 0x39c08387a91072 0x2314414814d114e) (w 0x226c05180bb110e 0x201413d88990b76 0x228c02c80550066 0x1ea40bf8a068147)) (q (w 0x6143c540bb81ce 0x45c02980e3153e 0x148c02c80550236 0x28c138827b1132) (w 0x16ec44d880503b6 0x2ea072c0331146 0x15407285ff0006 0x9ec44c858700b2))) (q (q (w 0x20140ed80a304e2 0x20e445185bb1136 0xc8c4a040598066 0x16fc41c88a300b2) (w 0x17ac3fb40599146 0x2ee02c81b08147 0x30c06e82cb0c45 0x226c1b28319047a)) (q (w 0x16e445380550b76 0x2282072c8a300b2 0x1a9447d80e506fe 0xbdc3bd87430e6e) (w 0x229c05d827b1132 0x228c02c88510b72 0x22942dc80b681cb 0x228c02c885101ca)))))) (q (q (q (q (q (w 0x76c2a382c8816f 0x59c2da8136820f 0xbf408b8251019e 0xdcc3d687a90d66) (w 0x41c18c833106ea 0x147c05b88a10ae2 0x16fc2e78a6d1072 0x229c07288a50c3e)) (q (w 0x16ec44d87d90b72 0x214402a8033100a 0x2ec09c88a300b2 0x16406c823c8067) (w 0x6c2019c0330f16 0x65412d405586aa 0x2de0ed89c880b3 0x2ee3c182f7108d))) (q (q (w 0x1292072c18510bd 0x24a43a0412587de 0x223c3db8179095a 0x392099c48705ee) (w 0x1cca072c48705ee 0x6ec0de85b102aa 0x1dba09bc2a3054e 0x121c221414d84c2)) (q (w 0x27542c7414f85ee 0x60c13985710956 0x234c45e87730f2a 0x546019880f1162) (w 0x125436e8a850c7d 0x19439c838d0de6 0x5561be86c90a06 0x9e1e18049004d)))) (q (q (q (w 0x4920bec53115ed 0x11ac1e187c308ea 0x19408283a9074a 0x46c0538208824b) (w 0xfbc026804f089e 0x72c59883c50766 0x55409280650a82 0x1ce41be86c90a06)) (q (w 0xb4a053c38d0cc2 0x1edc0a78179095a 0x5e6458879511b2 0xefc20487c30cf5) (w 0x65639c83ef071a 0x21740d0838902f1 0x236423b80e50266 0x1f0c227863f10ee))) (q (q (w 0x22c41f7841f08fa 0x4ce407879511a6 0x17140f6821b069d 0xba42ea885c8363) (w 0x1c940a6807b05be 0x1bfc37c855b0cda 0x231c25684e71532 0x14203dc18304e6)) (q (w 0x1ec3db888f0362 0x103c3b9815111b6 0xff421b840b0766 0x1e54407813307ae) (w 0x14f445888d3117a 0x107c0ca83c50a3e 0x25f406187f91096 0xcc032817d08fa))))) (q (q (q (q (w 0x1b242818155024a 0xe34330873906fa 0x117c273407b814e 0x1bdc21881830586) (w 0xa5c0ed87730d52 0x6344228027029e 0x19423e80c30bca 0x1dcc0d080268267)) (q (w 0x217409981790862 0x203c3e188d901ca 0x22c446988bd0f2a 0xf241e1853d074e) (w 0x49401980a700f6 0x140c032815502fa 0x19841c687f90d92 0x11f44be80c306fa))) (q (q (w 0x1941c240278e72 0x13ca03dc3c90782 0xe1443e83c500ee 0xe343fc86c9036a) (w 0x29e013853906fa 0xac49185971081 0x1b241be807b0ff2 0x1941e2804f036a)) (q (w 0xae1c680270a72 0x76c07886510a39 0x236c1a08845052e 0x1edc0d484ad10fe) (w 0xbdc45887730306 0xc643cd40e58f2a 0x3941a1817110ba 0x22c4061880f0236)))) (q (q (q (w 0x23640198795117a 0x5e418c817081cb 0x394480885d0f36 0xac458879511b2) (w 0x13402780490066 0x11d423b84910752 0x194007817d078a 0x30c33087f9014e)) (q (w 0xfbc20f847d12fa 0x10d422484470e72 0x1b241be853900f6 0x9e01381b5071a) (w 0x16ca015c0d312f9 0x16e440740499342 0x200c0c580bc809b 0xd6c236875b05d2))) (q (q (w 0x6140268b4302a6 0x161c40781270ffa 0xd6c16f824480cb 0x16e440986e7064e) (w 0x203c09387fd030a 0x29e2dc881280f7 0x13da03dc07b0f3d 0x16f440740bd8326)) (q (w 0xee406f822e81a7 0x20242df818f0ff6 0x203c09387fd0b76 0x4962df880e81cb) (w 0x4ce4078627138d 0x155c21c818f09f5 0x39440686270266 0xd5c40780a7101e))))))))) (q (q (q (q (q (q (q (q (w 0x3c417c40a7901e 0x1dfc55180e58642 0x1ff40b987f70336 0x203c0698805024e) (w 0x13b2099c0a70f3e 0x18dc3c38225088a 0x1b0c19382d106b6 0x34c4028a790ea2)) (q (w 0x203c09387fd1022 0x1fcc409880d0be2 0x13e430e86130c4e 0x49c3fe813309ee) (w 0x29c3cf880f09be 0x29e419380388267 0xe402688128073 0x5dc0698805044a))) (q (q (w 0x49c3fe84990efe 0x4cc24b8811101e 0x1ea053c0a70f3e 0x2b643a886c300ca) (w 0x204c40285bb1012 0x29c40380d313de 0x1ff402681251686 0x512026c80f024e)) (q (w 0x134406861b1046 0x203c05388070e5e 0x19625186d0809b 0x1cbc0268af50efd) (w 0x13640780a7100e 0x200c236839f100d 0x203c0698805004e 0x272c1c089d080f7)))) (q (q (q (w 0x2c8c4d1875103c2 0x2d0c2db82eb052e 0x17442df81450ff6 0x16ec40487ff1026) (w 0x201440781270ffa 0x204402684a701a6 0x14d455140a780f6 0x1e7c2ab8ad308b2)) (q (w 0x29c26784cb0986 0x1cbc4038811009a 0x1ce2053c80f00f6 0x1cbc40380a709d2) (w 0x496026880f00f6 0xec17580b5054d 0x16bc26e84670fee 0x1f1428d85b10b4a))) (q (q (w 0x4944018a730736 0x1a9447686df0e0e 0x17443a887490e96 0x13a4409880d156a) (w 0x29c30986270fe6 0x1ec408872f100e 0x34c402804d094e 0x16ec09388090ffa)) (q (w 0x197a01dc7ff101e 0x100c1ee404d864a 0x2c0a03dc63d062a 0x16ec38e40a78c4a) (w 0x130439d40b58e76 0x125c31285f281a7 0x1cc40678afc824b 0x1134043863f0d8e))))) (q (q (q (q (w 0x1acc27e802d09fe 0x125c09282fd0616 0x29c4ee8007034a 0x882053c0270c4a) (w 0x26e1e6801f0136 0x2512092c18f0bb1 0x18343d38131035a 0xc4c3fb4127892e)) (q (w 0x49c2b4819b1342 0x2cb2093c4970f4e 0x22f2098c3b513ba 0x49c2e488db0756) (w 0x68c3b989fd0d72 0x232418c811b02e6 0x1d6409888d30fda 0xba406e80cf10fa))) (q (q (w 0x1fdc42e80d90f2a 0x2cb424b88450126 0xfa42fd4133876a 0xcb402680a50caa) (w 0x23ec4ac865713da 0xc9c25d842f00b6 0x1dcc35c86bb0d7e 0x63c0d188590f6e)) (q (w 0x53601d827102e6 0x1f42b8867d0ac5 0x2945a385910482 0x195c392865503f6) (w 0x1af435f89590d0e 0x10bc02d88590d76 0xec13882e90302 0xc74259860080fb)))) (q (q (q (w 0xbcc2fd87150b46 0x16442c785790aee 0x1ae447d827105d2 0x256432a86bf0e4a) (w 0xc7430040a58d76 0x11cc17981e50b46 0x13dc0fd84a7009a 0xba420f83b70776)) (q (w 0x1ae447d896904e2 0x256432a86bd0d0e 0xfa40a1404d8d76 0x1342c880a507ce) (w 0x1aec35f86690e4a 0x9c4463887b10b2 0x2cb4174814d0076 0x47c0b44143876a))) (q (q (w 0xf9c1f488b90282 0x1c942c880a507c2 0x1aec35f804d0cd2 0xed459688c710f6) (w 0x2d3a026c27105d2 0xc640b3816f08f2 0x1b54048804d06b2 0x1dcc0a181770f6e)) (q (w 0x49c46d814d00fa 0x4cc01d84f504e2 0x1e5443e82e90062 0x37406c80cf0eb2) (w 0x4c446985db0186 0x24c42e84970fee 0x1361da8b2d108a 0x9d401d866b0ee5)))))) (q (q (q (q (q (w 0x1cc4596407d84e2 0x2cb402687308127 0xed4049404d876a 0x21c05585f48127) (w 0x21e05780a9088a 0x24aa052c17701c9 0x117c054c6b90b46 0xc8c575835b0fce)) (q (w 0x2b5c3b940e5852e 0x2943db80e50302 0x33c3ca887d05d2 0x24c061894901b2) (w 0x2174016812711b6 0x2cb424b804d014e 0xfe41f2404d876a 0x13445140938862))) (q (q (w 0x4c603d85fc824f 0x15c44b488fb0dc1 0x5060dc871e8267 0xd20a1c9e30bc1) (w 0xa6c0de813703ba 0xa9c15185b10532 0xbdc2f040358a4a 0xec17b8034826f)) (q (w 0x3644fc88c90f2a 0x45c06180df019e 0x536463887b0236 0x68c42e8b470ee5) (w 0x119c073814d034a 0x1c9429785a50b5e 0x1a9447686df0e0e 0x1d443a4874b0e9a)))) (q (q (q (w 0x13446c85d10846 0x22f42b8839b0a42 0xea0a6c8a311b6 0x14fc285414f8392) (w 0x12f4046815a82a3 0xbec09a881682a7 0x84c1588383060a 0x37c1a587f90fee)) (q (w 0xac418384a4826b 0x5ac0d2804508ea 0x37c0828add0232 0x59e3fb87f907e6) (w 0x1fe40b383970269 0x82c01d405580aa 0x59e10c87e0826b 0x1ee20b4c0cd0565))) (q (q (w 0x18c281417193b6 0x5f65568a3e82f3 0x21f20c1c0271125 0xe8a0c9c0fb020a) (w 0x4cc39041958342 0x15c419181db06f6 0x169c2d689ac8343 0x6a61ad8aeb0d76)) (q (w 0x137c0d8c0271659 0x22bc2368680836b 0x71e0ed86b08377 0x2b7408e80230a05) (w 0x116c40a810e8397 0x84c02c41dd80aa 0x2054281405983ba 0x2b74441811700b2))))) (q (q (q (q (w 0x10ec5904059834a 0x1c8c22b8b0715a6 0xe5436386b704aa 0x15422d810f0022) (w 0x2b7415882fb060a 0xdd2008c1a5022e 0x1d842d0829102ca 0x460d281170022)) (q (w 0x1f5c20d8add00f1 0x1640088165834a 0x16602c81648023 0x51c277809b0c7d) (w 0x1c02c87230fee 0xc1400883690c5a 0x69415882fb0606 0x207c20d81788023))) (q (q (w 0x166008862d0fae 0x26e00382530729 0x15422d881f021d 0x43c1098338821f) (w 0x72404d820106ea 0xc0c56e811d022e 0xac40088059034a 0x440a281b08023)) (q (w 0x6c402a405980aa 0x43e29181c68137 0x298a0b2c027112d 0x1f7c444803b03b6) (w 0x18a445481bb004e 0x12ec41d83310b76 0x16445880550f5e 0x185404d41798022)))) (q (q (q (w 0x1640bc88b50393 0x440e441798022 0x71c41b41c980b2 0x161c53080751116) (w 0x1e402580a108da 0xc3f78815103a 0x1f7c01d8add023a 0x116c0bc836b005e)) (q (w 0x161c31785bb00aa 0xc1c0e480590022 0x18a40d840038562 0x4402a80030376) (w 0x106c03c400380b2 0xa1c3b08add023a 0x18a400182b106d6 0x5e6008809b00b2))) (q (q (w 0xdac58286670599 0xc2f182b100b2 0x4404d862902f2 0x462df800380b2) (w 0x22c402a846d0306 0x106c3eb40118022 0x1a6407c81030a06 0x4400181a50426)) (q (w 0xe00881a5022e 0xa008c0630075 0x11b43c4400381be 0x1662de803280ab) (w 0x148c2118a170cf1 0x12c443f409b8ae2 0x18ac30a88b482f3 0x71e01388948377))))))) (q (q (q (q (q (q (w 0x16f401981c988da 0x11b445741dd8e02 0x46a0f2c03300de 0x63433180e70b0a) (w 0x1eac07986f10586 0x11b4341854d111a 0xa5c42588690956 0x15c4083833103b6)) (q (w 0x1c844ab42018006 0x97417e89690d8e 0xe6c1ba83730cf2 0xcc410088891232) (w 0x59c2b881070632 0xcc29b81e50b76 0x173c28f803b0006 0x16f41ab81dd0c3e))) (q (q (w 0x794507889683cb 0x16f401985b906ae 0x806236888a83cb 0xcc2dd81e51152) (w 0x7720f2c3570b7a 0x11b441d41dd8852 0xcc0ee81e5106e 0x9c2df83570b7a)) (q (w 0xf400c82a883bb 0x1a6c1d086f10cc6 0x21a404d854d0d06 0x16dc425846d0956) (w 0x76c2e88235052e 0x6601d85230ae2 0x1faa01ec0c30a39 0x1cc3d5876702e2)))) (q (q (q (w 0x115408e80f708fa 0x6640b580d9004a 0x1bec3bd85090f12 0x1d243a7853f11da) (w 0xc23684ab0fc6 0x156c01385710b0e 0x12fa012c05903ba 0x108c2eb81df096e)) (q (w 0x25a447d851b06ca 0x278c15541e58ae2 0x2fa105c5b70bc2 0x3640e5811d010a) (w 0xbdc376878d02d6 0x1cdc34d820b05be 0xa5c0dc81c503ca 0x54428485210736))) (q (q (w 0x14fc31588891076 0x16f401985bf1636 0x156c2ae855f004a 0x1744001884b0a9e) (w 0x9601381dd0b0e 0x1bb43c6862b06ed 0x162c2c6842b04ba 0x115406c87890a42)) (q (w 0x177416f82f708fa 0x16dc39b87210bbe 0x1eba042c00303ba 0x246c07e80bf86f2) (w 0x140c01980630fc6 0xd5406780dd0b7a 0x3dc05f406383ba 0x7d456e81170a06))))) (q (q (q (q (w 0x12ac02c40bf9232 0x108c2c38063017e 0x9c012808511f6 0x18e0ee85d10ae2) (w 0x1620a8c5cb1075 0x23ec21180630976 0x17440138025010a 0x1972012c57103ba)) (q (w 0x1ebc5388a550082 0x21cc51d40639076 0x29b43d1848b0c7e 0x18ac2df8aed0a1e) (w 0xcc25d891900c6 0x108c18c84a70b7a 0x2162c381dd06ca 0x67c23e80bb0bc1))) (q (q (w 0x176c31585bf15da 0x71600181dd0b6e 0x20ec3d7833f00c5 0x129c25d8919038a) (w 0x20ea031c1dd0ba2 0x30c01a41c58b7e 0x39c0b58b1d0176 0xe6c3e285af08ce)) (q (w 0x7142df8a19107e 0x176c425835500c6 0x1a9429185710b6e 0x1d2c38386df0ea2) (w 0x23b44fc80250076 0x7742e880850e92 0xf8a031c0590006 0x2744a788ed0e42)))) (q (q (q (w 0x12cc382896904d2 0x26c28d83ff096e 0x22ac01388890736 0x148c2b885d11096) (w 0x50c28e408583b6 0x26e2db895911da 0xb0c33c84650845 0x15c435487050e92)) (q (w 0x26c05dc1db0a46 0x214315837305be 0xcac48c85bd0066 0x57408383190662) (w 0xc2db8063052e 0x148c2b881dd0ba2 0x280a031c0250076 0x148c25580190a9e))) (q (q (w 0xdbc12e80590076 0xc642e8809b05be 0x1ecc2918571020e 0x76c4fb88ed0ef6) (w 0x18c0ee80250076 0x2ec02c40198006 0x77400182970032 0x20da00cc0250076)) (q (w 0x297450a4059804e 0x9c3c4870f02e2 0x1d24476877b00b2 0xcc3f184ab08da) (w 0x148c03180190b7a 0xc2b880250076 0xca00cc58703ba 0x18e2de802588da)))))) (q (q (q (q (q (w 0x642dd80271116 0x2fc473849c810b 0x2d205dc1a514da 0x1efc28140b58bce) (w 0x126427d800b0876 0x2ec05a81ad099a 0x29b43be87b1098a 0x16f40d2862b0066)) (q (w 0x20f401380851152 0xc2c380190b7e 0x22ea005c1dd0b76 0x6600585bb06fe) (w 0x18e005806300dd 0x1c2423385af147d 0x12ec1988a250486 0x3dc01d87b503b6))) (q (q (w 0x45c28180e71636 0x290c019862b15ba 0x1bc1da80190b7a 0x2c9c28f81a514da) (w 0x18c45785bf1086 0xd4a037c00b06fe 0x23a431c82c90de2 0x76c28e869b0d42)) (q (w 0x69446180191096 0x147c2de80330c56 0xbdc2df8843164e 0x18c4578b390f26) (w 0xc4061800303ba 0x2c1bf806f15d2 0x1be29f803a8033 0xdfc4578b270032)))) (q (q (q (w 0x235a005c00b00c6 0x662dc800b06fe 0x63417b803d022d 0x3c40b587bb0f32) (w 0xa5c0ed82c301ce 0x2c46081dd0006 0x1a8435685b90b76 0x11b40dd403d8076)) (q (w 0x2c2dc8a7480c7 0x844140852c810b 0x19d41c9850b0ada 0x21415c803d0a7e) (w 0x12c0ee85db0b76 0x642c385b90016 0xdb459f824c807b 0xdc2a4892300ee))) (q (q (w 0x27cc01a4037912e 0x3c43dd820f031a 0xb2416182f501ce 0x212c1aa89cb0d4a) (w 0x76c14b88cf0b6e 0x1c2404286790aea 0x9c44b839b0a46 0xec01e800303ba)) (q (w 0x16ec00588c10032 0x65452540358b72 0x14c06781fb0dd6 0x161c1a18a39022e) (w 0x64291803d0c72 0x2c460808503b6 0x63401d85b90b76 0x2d453688d0816b))))) (q (q (q (q (w 0x2d62dc800b031a 0x67c23e81370f31 0x129c0dd88b515da 0x1eec078846708da) (w 0xd43728743016a 0x21451f85a90b5e 0x148c01388970736 0xc0ee85b70076)) (q (w 0x16e42dd800b1182 0x6601e87090032 0xdc00580631636 0x2c02585bb0572) (w 0x6604280190b72 0x2e00c800b1281 0x2c00cc5cb1089 0xde2e188da806b))) (q (q (w 0x1e540b9800310fe 0x22c4449842d02d6 0x2c3b9811b034a 0xf62538105032a) (w 0x57a031ca870ead 0x1d1412e82030a0a 0x297c2b885210076 0x236c198806311a6)) (q (w 0x1edc001835509a2 0x22c4449842d09a6 0x2c3b9811b034a 0x2162538105032a) (w 0x3c30783f50bdd 0x2b3c229808509b2 0x1044027803d11b2 0x46c0d2803509a6)))) (q (q (q (w 0x2c2e388bd020a 0x13640428996807b 0x236426980510832 0x1e542e188db10fe) (w 0x22c4449842d02d6 0x129c0ca8773034a 0x41408d81730006 0x1acc49e404f8016)) (q (w 0xec39081e70b16 0x297c2b8852112c6 0x136434f806311a6 0x224c006800306aa) (w 0x1edc46d8331094e 0x17d2028c1d30016 0x2882042c5ef06d6 0x234c2b8852112c6))) (q (q (w 0x224c042855b0aca 0x148404940b591b6 0x35446d88d30ae2 0x17a42f6837103da) (w 0x236445e82b90ab6 0x224c21688db10fe 0x24e23e800b0006 0x2ee1aa8a870721)) (q (w 0x234c56c891d07c9 0x2d423e80930176 0x13c0e980510816 0x236c198887f11b2) (w 0xc253803d0b86 0x1e540b9800d006a 0x1edc2e388bd02d6 0x22c4449842d09a6)))))))) (q (q (q (q (q (q (w 0x2c3b9811b034a 0xea006c105032a 0x141c0ed803d840e 0x114c04280b50a02) (w 0x12c426b88d9159e 0x24ec1d688db0662 0x224c216800d0b86 0x22f43db87731162)) (q (w 0x134c00580030f2a 0x6540b585c7006a 0x9c082811b034a 0x15742418908801b) (w 0x13e29088bc806b 0x40c00a87471269 0x21620d805181f2 0x24e38c81850029))) (q (q (w 0x2d60c2817f0ef1 0x1e740c080690ea9 0x1a43a940bb8ef2 0x2ec0bb817b002a) (w 0x45c56e811d01f2 0x21ba00ac0df02e6 0xd2200ac01501be 0x27d205dc0411002)) (q (w 0x14205fc01501c6 0x1461aa808f1042 0xd540478085017d 0x44a042c0150272) (w 0x5cc042813900a2 0x1e7200ac01501c6 0x1452028c71902fe 0x208402840859322)))) (q (q (q (w 0x5407f810301f2 0x44c01182b280a3 0x8e028817301b6 0x44c05d89f10e31) (w 0x45a047c08f01c6 0x24a05dc17300a2 0x2ec066809395ae 0x23c3c681810ed6)) (q (w 0x541aa81730f5e 0x2cca047c02300a2 0x38c06680b50126 0x23c4fa8023002a) (w 0x38c08b402380a2 0x8c0bb817f0f1a 0x560b9801500a2 0xe0a011c53b1249))) (q (q (w 0x21f2028c87d036e 0x144281802309e6 0x8e02887f90db6 0x21da047c4d50215) (w 0x15540ba40938816 0x2ee1758690816b 0x126a05fc54f0c79 0x15e43e040cd8b6e)) (q (w 0x36e175858881ab 0x6aa085c17b087d 0xa5c2464113837a 0x50e2a2803a826f) (w 0xea0afc2810075 0xa3401d41758386 0x67e2a4803a832b 0xea0d5c53b0075))))) (q (q (q (q (w 0xa3c01d41b78a66 0x1ce039803a8377 0xea03bc0770075 0x1ac01d406d80da) (w 0x186030803a80d7 0xea033c0670075 0x1c401d41c383ce 0x72e0f4803a80e3)) (q (w 0xea0eec2050075 0x82401d41e58406 0x7460f881d08077 0x213a03cc1f100f1) (w 0x77c12541e7804e 0x7a60a188f083bf 0x140c2e786270439 0xf3c01185db00a2))) (q (q (w 0x21f42dd816707b6 0x8e281887d0a6e 0x1462dd800b10a9 0x59e3a7870b08e5) (w 0x2b2069c4c701a5 0x82a01fc0b1007e 0x177c2ad81b7122e 0xa0dbc5b70ba2)) (q (w 0x23643db88db0efa 0x186431288a3108a 0x1b41e541ed8c56 0x46c081802283e3) (w 0x104011410386c6 0x4401140418206 0x4400641f58206 0x80e0678022801b)))) (q (q (q (w 0x3f607e80f70045 0x19e03880670045 0x1b4c34980eb026d 0x178423185d30aba) (w 0x44a038c2eb0b6e 0x16e445840eb8636 0x8160138888826f 0x1bc455c80eb0bed)) (q (w 0x1a844748639057e 0x3ae0ed82970d36 0x22c2103c1ab0075 0xac2104c8530016) (w 0x246a105c455130a 0x7ac0b7420f8022 0x5f60be82c88423 0x1daa109c65d0239))) (q (q (w 0x19dc0cb8327071e 0x82409b88b50f1a 0x2b6454883d8832f 0x39406f421991f6) (w 0x30c1048137116a 0x38c3c640e582e6 0x226407282eb05e2 0x82408c811b0b7a)) (q (w 0x39645885bf1076 0x2c7c10dc09b0d51 0x22d42e8820905d6 0xf9c4ce421d826e) (w 0x99c0d4825f13be 0x2ac40e781db115a 0xac40b9814f05be 0x37c191811d0566)))))) (q (q (q (w 0x39c2de8899043a 0x22d4455886b01ca 0x16ec4548209026e 0x39645885bf1076) (w 0x1484457861b0b9d 0x81428f85bb1152 0x39645880e51166 0x166a081c4210205)) (q (w 0x159431c8af90dd2 0xb242b786ad0a6e 0x22d41918145020e 0x20ec0ed8209026e) (w 0x16ec454861b0b7e 0xeec34181fa8353 0xc8c0ed81a10266 0x22bc0a8813384e2))) (q (q (w 0x22d410488a91112 0x39445981a9026e 0x54601388b10b76 0x17ec174831d0801) (w 0x8ac0eb878d103a 0x7f40fd870f0372 0x1aac21283bb0ed6 0x1a0c390858f168e)) (w 0x20ec13885710d72 0x8242dd88a90266 0xd0c137116a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(1,1581108),(2,1491011),(3,163),(4,119860593524869),(5,2040001),(6,118210453102632),(7,119860593524871),(8,9195020328),(9,119860593524883),(10,100609676443681),(12,16644759606),(13,12953428020),(14,314474552821352054828417941533),(15,515044718053547161499015979150),(16,15101255881),(17,9798992004),(18,14362091593),(19,201),(21,13490167955),(22,1802373),(23,16912449588),(25,1753174),(26,2576175539736601690325922725101645),(27,16644759678),(28,38388006850631809420754975),(29,1044931881714384936),(30,1044926384022028328),(31,7674638256168252833927),(32,855784545252950148),(34,122060220211335),(35,111225787599515054718165033),(36,77078171598917448884560032),(37,17047003262),(38,139104864624713),(39,1117019159009239113),(40,16710942784),(42,900805693891338268),(44,12214403126),(46,999920074226901139),(47,936836143399403655),(48,79723788034088),(49,139104395944000),(50,139104932995229),(51,110510717607976),(53,79723788017704),(54,9195003944),(55,16712015912),(56,284361177800778518173198787046958210091618364102639620),(57,9731907624),(58,720657309071818768),(59,13490004008),(60,7379346223155702169641),(61,4259615214973147842880385474578630329367904300),(62,9150598451847540252721),(66,1008893187613794337),(67,42041399453605602031719395905256882308),(68,389300641935207681905832873525591345864708),(71,118211392823431),(73,136354408931537),(75,596749970605233053198351302801),(77,15385147574501423636533),(78,309519165997544756919495245870),(79,131402243891334),(81,141304224260148),(82,3210026233041367851037),(83,16980385985),(84,11843381716801947181111),(85,130302598029444),(90,1711473419906539573),(91,314467902216688642325637046304),(92,129660504112334830194294803),(93,8389140541),(94,8302034753246813479057),(95,33853944744784538091667500),(100,2535563671855190644012429787316228),(102,386275680263920817619081814069),(104,1121520015695740980),(105,1117016417613045964),(106,314474553079813667132507963450),(107,136902620020790),(109,314474553079606475708776751124),(111,1220660),(112,14765236357),(113,10537312308),(114,123154429976672),(116,309071608233921923618160052616493259210473781279735812),(117,6267544374017579297857590547357737),(118,2576123542324171682469133957726216),(119,16711139430),(121,11437373169107428777991),(126,10671546500),(129,12282232968),(131,314470019275912664308439752745),(132,1117010915759415428),(133,314474553079737081747573301265),(134,37782916774043986040168465),(135,314474553079777626238512078879),(136,37781330218940160975093792),(137,51509734987502575441508606129801043986),(144,11806479219254303629329),(145,15637717140),(146,139104395993247),(147,139104865665097),(148,131406069620886),(149,122609976516767),(150,8080394567646874599564),(151,968376734893375635),(152,34894767854671820327086543111080220139145730048044),(153,314470925970277381328305840169),(154,1044931881580167208),(155,17114595424),(159,1153054010859167904),(160,132506654187557),(161,136905372803112),(162,17181909044),(163,15101173908),(166,628948501844304988135467237449),(167,11073388584),(168,8265109693716876754985),(169,708140088780875086135868735505),(170,16107970761),(172,1153054010859290769),(174,4686022490505305563183),(175,106114751766568),(176,314474553079777614144219832368),(178,17046683720),(179,129359748680723983330164806),(180,11007057972),(181,12953297046),(182,9408956502255955615903),(184,1080973871396167761),(186,95118829191208),(188,314474552489378214395135647773),(190,257522661627091298389806456873),(193,2031688),(200,69517404073944176476626992),(201,136353871487108),(202,132504104607784),(203,11806925102007772848156),(207,136904835670056),(208,8356969318548473533956619986608169),(212,76473745654664665135579177),(213,16175145000),(214,1153045214430617760),(215,15938558905564990767164),(216,16644833367),(217,1286237),(218,16643792983),(219,7708078290271986674071792741924904),(221,132503030603816),(223,139103322169537),(224,38388006850631808145678353),(225,96218475716648),(226,136904230830134),(227,16912449608),(228,138546787393623),(229,100616522227752),(230,139099831959604),(232,774709854475821097),(236,999917328803684502),(238,1044931881714614312),(239,2231322579063310801899941668446222),(241,136904298168416),(242,792724804889280552),(243,12885491776),(244,136905372737576),(245,126457260597391),(246,9482639881463565566110),(247,1035927981531652230),(248,123708011225128),(249,1072091135268264128056886992937),(250,824246702537998376),(251,15101173893),(255,1013431975908974737),(256,1035937872303890519),(257,10000318596),(258,15033172040),(259,1085464278360719400),(260,15033172032),(261,14020192097491775029300),(262,314474553042879622396837797929),(263,5534631260843413930014),(264,569519520833857488646804070550),(265,1008894286589116512),(266,1144019320927789214),(267,279808000370424893023302664236),(268,1022603457747123634779745738814),(269,11474437830874998693941),(271,15838781492),(272,102266259734690),(275,940931148534693700615275003949),(276,38387564200847577683779625),(278,16712081633),(282,314473646274736963220564008998),(283,314474552710815711071929016361),(289,103669226418631032005124134),(290,1540148),(292,14093884496543895789647),(295,5152281742740121750094793346826382),(299,1153045212618539184),(300,114856106887287382635020348),(310,37783212016539602115731488),(318,1139543209829343394),(321,133),(322,314474552378630200908149293088),(324,314474552489409746191140593681),(329,10738704534),(330,1035942826683719814),(337,1387141674136010772),(338,4828269244114166887945519191159154856819834884),(342,139654150996065),(343,12617809972),(345,11007066164),(346,103365100077108),(347,15100780691),(349,96718751479049958212427805),(350,15100780596),(356,11437445230550093045801),(362,126035017979635242799374362),(364,1153060607929049303),(365,96718677764131257546350633),(370,14020088509750529450013),(375,136354543149262),(378,11363757328498919055401),(381,106115557187636),(388,77380144848943670346965168),(395,9298010295745312423989),(407,10738647187),(409,14093884489946221633567),(410,118211393142943),(411,869299743725289634),(413,1148524020670759074),(417,106113543618696),(418,12282232979),(419,11437373174605322559519),(421,118210453299348),(424,5152281742740121736583994464714894),(427,16711950460),(434,14093884498193834369086),(448,1396163717401862163),(453,14698127508),(455,11806208975237504294929),(462,389300641935232441916208542080267184160785),(469,124826276857168573095288894),(471,1035941177416278150),(472,1035945575462789254),(473,1135030266232430748),(476,38388006967746290789048373),(483,68725987057716),(488,74960964553203108209475613),(489,1085491220019945617),(490,67102725648525156399825031),(492,124826276857169123924820030),(495,8486484173537817460935),(501,1052281677784264068520481103889),(504,21103644608692609047026881622398394412),(509,132506654711860),(511,172884213875445638383925584918761343156265),(515,128452427041132916653998094),(521,2109551357672841570808838131785745),(522,1139543211977195725),(523,8892402629996791210129),(525,1122437),(529,14093884498193834369118),(531,14765072517),(552,14020088513050138124341),(560,123705595445384),(561,1711436585126035516),(567,87971601744019),(569,945894393560867997995703713862),(573,314474552304843223513463783446),(575,20771337609745775615891122542405337132),(578,11208491143),(583,1085491219013312672),(610,1153045214363123871),(621,16980582641),(629,1802397),(639,1712333),(641,131951194325124),(647,1153045214564819104),(649,1080969473349263401),(651,139104328884358),(652,14429610120),(654,11363757332347545362452),(660,89464532510094128935411720),(673,113810326331526),(677,314471831225602389870454898708),(680,13577884560991651110985),(681,15570346036),(684,11806479192864413949969),(688,9150670551779823460556),(691,9445818464105330507949),(693,97020983006032652906577982),(705,8301967182756440096913),(725,1148541614803255489),(748,139104395993248),(763,89464680079549716725309476),(773,11806208975238309601309),(796,3481897),(797,72846562295392469364818062),(799,131956026753228),(800,396186151126750249011279896612),(801,3318039),(802,1135012671898640540),(803,1153054010859307153),(804,13758603412),(805,1116968033194614833),(806,1148550411231821983),(807,11843318661460032880688),(809,1148541614937563329),(814,123155302629472),(818,14020088509750731038780),(823,3383583),(824,3514655),(825,3547423),(828,108202919607636518030991401),(831,3456759802610970310560007358970267057571020804),(835,3449129),(836,11437373174605322436639),(839,574441961661577726764230524960),(842,14905446628856040898589),(843,1445725307562344510),(846,77379554359460933129224351),(850,3547445),(851,2548009),(858,215421213909605466986906886161),(865,3547457),(866,77378373745326065200660625),(869,3449161),(870,3481929),(874,1013423726283423879),(875,1720444884026351671),(876,118208238706836),(883,4685909879623765975069),(893,3514721),(897,131948911771664),(903,100615851221105),(904,1148541614937571521),(905,1013432526134952133),(907,4686035998006323879967),(908,1008886589873487968),(909,900825485100638272),(913,15101288500),(914,3481969),(915,2109551357672841624852033526038545),(918,26296534901074886576562205),(920,16980385940),(922,589388335463103144206827516688267554750470),(924,1802441),(925,136354073264332),(930,314470926191642825358326612016),(940,136351724003460),(942,11363757335096324431892),(944,1080951331676626996),(945,11806479192865823432752),(954,38388006967725399397015572),(957,14020097521897922011165),(958,4686035992508094652447),(960,4828269244114166900325524046922763820886802436),(971,96718677764131257546252317),(990,4685968444011913281567),(993,139104328851662),(995,1416267480067752096550160367624577235917570077),(996,88512699531280),(997,7708078258839841491549495354630173),(998,1144014365272825887),(999,314470925933343350887830331423),(1000,86441664369572614550798343),(1001,314473646274736963220765335593),(1002,38388006945207401125904416),(1003,123708011348104),(1006,1153045214363574432),(1010,123709488152735),(1011,314471831225602389870454767636),(1012,711654512695975969),(1019,1802292),(1020,1605684),(1029,1135011021691519029),(1036,16980385844),(1037,9445818456959444811983),(1038,1343540),(1040,1089588),(1043,115457101755155196991250463),(1046,131956228079773),(1050,1153045214429700129),(1061,67),(1062,287228385538451353318900097044),(1073,124825428261902436262141993),(1074,287228385649131817761157406740),(1079,123707340349588),(1080,11843278096073809510436),(1081,87421308928054),(1082,314474553079782138635239276582),(1084,1720444883154198590),(1086,136349240836228),(1088,11806425149670160670752),(1090,2576153250165031468994611160285204),(1095,136350113390724),(1103,1117016417277452433),(1110,2576175535806817837663254319800352),(1116,1117016417612955807),(1137,1720444885033271358),(1138,14093884498192089145375),(1140,3383607),(1141,14093884498192760234015),(1142,3416445),(1146,140754468872412),(1148,11437373172956055117855),(1149,3383679),(1150,2576175539736011340463570250334263),(1151,314474553190408551085338230815),(1155,3121521),(1158,123705729663112),(1161,3121473),(1174,1116972981668618372),(1177,314474553079777614144354091049),(1178,15101100189),(1183,11363464595622852853780),(1187,124523528879920601868279825),(1189,11437445226701668032534),(1191,262470492037476332793191841836),(1194,16979828883),(1196,3416373),(1204,3383655),(1208,1153061707440586911),(1211,1400655222401368096),(1219,1212549),(1220,2576175539735826751410799137669158),(1221,11437553330685045162015),(1222,2072781),(1223,11437553318590417354790),(1225,38385793119740276106379296),(1230,2576128491667288936085707345477676),(1232,1148554259522642124),(1233,38387896201690914952200230),(1235,136905304817776),(1237,11363716799950899028004),(1239,131952066830448),(1241,70126184003803232857030790),(1242,14020097521899197399100),(1243,38388006895662307465281567),(1244,11806353092075787255839),(1247,287221736446443471758726266900),(1249,37783433354935644281241632),(1250,1135039063399170237),(1253,3547447),(1255,314470321470415540720478142508),(1263,38386863053417298511839264),(1267,314474553190408551085203972127),(1276,14020088513050473570349),(1282,1445689568937689110),(1283,19647332212727234408218646),(1284,8892344050210917433480),(1288,2576145825245948775514051426123793),(1289,14093884496544566927454),(1293,864778549764063296),(1295,12618018854463328534550),(1301,7637744768020833730696),(1303,1153045213624926303),(1305,9445818456959444705440),(1306,9445818456958974943392),(1308,10738647173),(1309,77379554422519023688474774),(1311,108202698242201285109932073),(1316,14093884498192089202719),(1319,314474553190408551085539557407),(1328,1080990367828746281),(1329,314470925933343368481358725158),(1334,1310853),(1335,314474552120375782775898505247),(1336,100616052662420),(1339,1720444885033402430),(1340,14093884498192089227295),(1341,9297978754048064987190),(1342,9298194926832661831741),(1344,14093884489946423025695),(1347,141304224686144),(1348,1117015317564457119),(1350,314470925933311831188131192863),(1358,11843278096073809510408),(1360,7261417109033268289162141384499241),(1362,9150553446643297149060),(1367,11437661439067005837365),(1373,1117012568382750917),(1378,106389051217826614702506001),(1382,1035941177416278153),(1387,10671497351),(1390,10738630791),(1401,136352864411735),(1402,2072733),(1404,139104396050596),(1407,8855473093258928529472),(1411,1679508),(1414,11437553318590417354774),(1416,4219253766397522424581977686638737),(1418,16980385925),(1419,129660762420795607546544150),(1425,14093884498192558989367),(1426,15827973001320268955680),(1429,14093884491596093415511),(1430,136354475868247),(1434,115457101809195093984813111),(1436,1843357),(1437,8264997129567534317598),(1442,1153061706366836926),(1443,111225344864159680946511889),(1445,139103322194126),(1446,14765662413),(1448,1153045214564843713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c18c81d31675 0x25a447d83d90a36 0x54444c839b0342 0x22bc2b881331076) (w 0x82401388890352 0x4dc45a85bb1152 0x54645888b301ca 0x8241d583230389)) (q (w 0x16ec4548137116a 0x6842de88988343 0x75e2de88b0839f 0x84e56b818b0425) (w 0x16fc0a78a8d1075 0x298c0e9806f007a 0x84c3d784bb064e 0x2d1c3b581d71132))) (q (q (w 0x22d42b881cf0e42 0x16ec4548209026e 0xf60a888b101ca 0x50e30d81430b9d) (w 0x50c457803d0409 0xf645888b302a2 0x23b404d80df0415 0x74c12e803a82a3)) (q (w 0x73e0a7881c8077 0x1d24586845f11c5 0x73c04d82970d52 0x226441d83230176) (w 0x174410485bd0b7e 0x22c401e8137116a 0x8162df88b08137 0x4740738a05032d)))) (q (q (q (w 0xc8c3c680e30232 0x76c1048137116a 0x16ec45482051076 0xb120cbc8b10136) (w 0x474073817312ee 0x65c17880df0232 0x4dc45a8323007a 0x81441d81db0412)) (q (w 0x26c45885bb1152 0x89c1f3807a832f 0x1d4433286b908a2 0x268c4c488e90e86) (w 0x16dc14b82c903e6 0x15f42b8819705d6 0x20ec19181db0fa6 0xf42e8809b040a))) (q (q (w 0x824455886b01ca 0x22d445885bb1152 0x86435c403d826e 0x23a42d382be80f7) (w 0x7e4342868302a2 0x26e40e80bb0372 0x114411383e7017d 0x23a43a184710d72)) (q (w 0xb240f989891346 0x26c2db82eb052e 0x76c09987d30af6 0x14c104886b0646) (w 0x4dc45a85d1007a 0x16ec45488890a4a 0x22c40e280271162 0x4cc0d488ae8137))))) (q (q (q (q (w 0x222429282051076 0x22a404d88b3004e 0x4dc45a88b10b76 0x1cc01e409b8412) (w 0x11bc04240bb8136 0x73c14b868f02e6 0x1c64596806f0cba 0x1744008807700da)) (q (w 0x26c0eb8899007a 0x4dc45a83230176 0x6844a340858412 0x22bc44485210ae2) (w 0x4dc45a814300ee 0x1dac04d803d0412 0x22c42dd88a90176 0x21445981d71132))) (q (q (w 0x1dc2df8b2c810b 0x226404d80851076 0x21d201ec03d03ae 0x15f453b40778a42) (w 0x10241844085864a 0x8840ba81348137 0x8a021c1c30086 0x26004800f0026)) (q (w 0xdda007c4c71035 0x10c0ee4013834a 0x2ee09f80088087 0x13e421c848b0011) (w 0x3960d28b51027e 0x4ce1a28a6d0081 0x6941a281f103e9 0x28d43ee80ba826f)))) (q (q (q (w 0x131426680088177 0x44036802282a3 0x65e2a8888c82eb 0x2bc04080950c7d) (w 0x10ec31f4095807e 0x5d204ac095088a 0x10207bc11d01ee 0x541af40419472)) (q (w 0xc41841a185b6 0x70e14b82f48353 0x140a0e2c2eb03e5 0x22030c06100d6) (w 0xf541d7406b8922 0x37401141d783d6 0x1cc28c811d03e7 0x2c1a0fac1730fd2))) (q (q (w 0xccc4a741f981be 0xe4c5444205939e 0x82e0dc8af88413 0x1aec4ac893f0356) (w 0xba42e588450576 0x170c46d84550186 0xc8c2b542138f2a 0x11ac42283990576)) (q (w 0x22f410482e90b96 0x1b9c3db81090b8e 0x234c01b802d08a6 0x60a084c7950426) (w 0x234c2e38183809e 0x2bd423e81090426 0xaec05487e68213 0x16f408440a985d2)))))) (q (q (q (q (q (w 0x82627587948213 0x11f446c8213890e 0x822084c5bd0212 0x82623e84870b7a) (w 0x211210ec1db1325 0x170c46d85cb016e 0x2bd43ca82e9030a 0x4242e388bd11b2)) (q (w 0x1c4a05bc5bd0412 0x2abc10c4109898e 0xd6a104c32311d2 0x111400442198d2e) (w 0xc9c3d142258876 0x586138893302c2 0x8a084c10908a5 0x674515809500fe))) (q (q (w 0x204004407f80c2 0x67444f807f0162 0x3c004406180c2 0x424310841505b2) (w 0x13042638b4a801f 0x974043877280ff 0xd6c1ac8b4702e6 0x7ac2b886b90e42)) (q (w 0x22f40c183230412 0x1142e3884508d6 0x172c58a8893020a 0x234c17480210a2e) (w 0x3e3ca800f00fe 0x16f445881b308fa 0x10140644045816e 0x23ec0ad87d10c06)))) (q (q (q (w 0x31c09d86b90cde 0xc9c442860b018a 0x129c26487b702ee 0xba446380b71162) (w 0x11446c84890b6e 0x1fe2de81b30f2a 0x60427b844b0ee5 0x172c422801d02e6)) (q (w 0x22c4463847d00fe 0x1e5402288d9016e 0xf4203fc5bd0366 0x132406987b7064e) (w 0x5cc00e4081894e 0x2042e584f9108a 0x11446c807f0c62 0x231c1aa847d0bf2))) (q (q (w 0x16f445881b30f2a 0x1162de8037016e 0x1fe2b88319020d 0x1154016800d0405) (w 0x11f4022885d0103 0x236c03f81d6810f 0x634047812b154a 0x234c0c188bd0b86)) (q (w 0xe4c01385cb108a 0x25625887ce80ff 0x211403f87b7006e 0x171c01188bd0b96) (w 0x11540168453019e 0x234c022885d08fa 0x23d203fc8b1010e 0x236403f8a8708fa))))) (q (q (q (q (w 0x3ec0ba407f808a 0x22c4109807e8163 0x35433c407f88fa 0xe6419585df11a6) (w 0x13e423582c90c5a 0x42447489690e86 0x174428e869b0d4a 0x172c46d8525108a)) (q (w 0x171c0c985c3117a 0x212c23e80c301ba 0xbdc04385b7034a 0x236401088930902) (w 0x1fc022885d037e 0x1fe31680ba808b 0x11623e804508a9 0x16f402281b30f29))) (q (q (w 0x12842498008808b 0x2de003833a810f 0x1a7205dc0070441 0x1c36240c9800e) (w 0x3ee003833681ab 0x150a082c00704f9 0x1c0214109800e 0x2b404f8416800f)) (q (w 0x3ec11c823b007e 0x69c06a8375067e 0x2a0201fc62d0896 0x22f442288fb0ae2) (w 0x139c2e385cb0dea 0x234c2e188db0962 0x4241a587b703ea 0x114040800d0f86)))) (q (q (q (w 0x234c449842b10ba 0x4ac22940439162 0x40419a846b0f86 0x20423482108103) (w 0x22f42b881070632 0x149c080818d0b8e 0x22f2040c89311a6 0x1edc04a809f8b8e)) (q (w 0x6446988b10102 0x10e42e8043006e 0xd2c040c0cf02e9 0xda04ac1010686) (w 0x2543db81f502f2 0x224c2158795001a 0x217446988b111b2 0xfc4422400d8086))) (q (q (w 0xd450983650492 0x21ec46388bd0b96 0x171c2e888930856 0x1dec39b88fb0b6e) (w 0x149c45888d90f2a 0x1dec39f8725008e 0x22c4449842b11b2 0x10c00680370f2a)) (q (w 0xaea006c02711a6 0x6417482090d72 0x1e5401b804f117a 0x22c44698893001a) (w 0x842006c0270b8e 0xcc43db87e50202 0xc6425385cb108a 0x1cdc47d83650846))))))) (q (q (q (q (q (q (w 0x170c46d85d10bc2 0x16dc0d28045117a 0xbdc2e381bf11b2 0x234c42e81bf11b2) (w 0x236424b800e806b 0xdc00688d30772 0x22f43ca800d006a 0x842e588450b8e)) (q (w 0x24c2cf400d801a 0x26c2f7812908d6 0xa0c08285650326 0x2a1c031898d0e76) (w 0x2b32010c85d001a 0x115408a8aa50766 0x14740618283160e 0x23ac3db8101031a))) (q (q (w 0x1d0c39b86a511f6 0x8446c82f70ef6 0x2114458885d0f2a 0x440f74021806e) (w 0x82008c1dd026a 0x1fa010c5cb0b8e 0x3442e8021034a 0x256410582a28043)) (q (w 0xd617482bb0d76 0xa5c06280c70001 0x40d580348003 0x264c35c81e111d2) (w 0x236c37383230576 0x3443d845b0b86 0x1e540c2829705d2 0x231c00e8036801b)))) (q (q (q (w 0x87446d4035830a 0xd446c85c3001a 0x1e540c2829705d2 0x3c46d400d8042) (w 0x1d72007c5c3092e 0x7844e586a50002 0x26d44c481770e86 0xa5c1748323003a)) (q (w 0x3c46c80370b6e 0x21ec463804508b6 0x3445880210f2a 0x9c2e38019117a) (w 0xa4c058811c8003 0x2174000819901b2 0x45c0658174801b 0xd2c3db400f8236))) (q (q (w 0x2bd406c88d9136e 0x22f42e5884503b6 0x172c422800d052e 0x3601b885d0002) (w 0x1c5c3db81890db1 0x457a80d911b2 0x22c42e1800d11b6 0x21e45628204801b)) (q (w 0x1b042bd88fb0df6 0x9bc1c787bd0d72 0x6619384b102fe 0x171c0008b390019) (w 0x7140d740018b7a 0xd7a006c32305d6 0xba415d402180f6 0x362db800c806b))))) (q (q (q (q (w 0xde0be85a91345 0x2f2021c20d117d 0x1843b940459172 0x186469825d04ea) (w 0xbba031c64f06c1 0x2bcc451407b8832 0x374447407f8002 0x2560c68343023a)) (q (w 0x11a03fc02700fd 0xda023c9f9120e 0xa5c1cd852503b6 0x7ec0ea8112806f) (w 0x149c02d827303fa 0x23f427282188137 0x2b62db82eb0ba2 0x174413886970341))) (q (q (w 0x2f606781f28163 0x1a449640cb8122 0x37621e8b1081ab 0x40656b80bd0239) (w 0xbac1b0891300e1 0x45406580ae820b 0x45a057c0ff0316 0x55c447820f017a)) (q (w 0x217445881f1034a 0x1a9447681b6820f 0x23940a687510e92 0x445188db0976) (w 0x22c405388d9052e 0x792084c7b700fe 0x33c05e8175090a 0x13c10b81de8227)))) (q (q (q (w 0x22c13285c1117a 0x118c2d4855d013a 0x13e43d82e50bc2 0x77428f845d0779) (w 0x272c36582c703a6 0xe1c02787430e7a 0x44c3eb845700a6 0x88c0af80130466)) (q (w 0x2d143b98319016e 0x122c177841f113e 0x12e43888b5108fa 0x69414b84a7096a) (w 0x228c3db80f10b6e 0x224c00081ed0212 0x29c46c82f7020e 0x211442e807f1162))) (q (q (w 0x44c11980b680a7 0x22e0d282570026 0x13f427c8b4d1341 0x1fc458885d034a) (w 0x17842e9804e8227 0xe742ae83ea809f 0x13c3a1873f0ce6 0x57c0458457070e)) (q (w 0x1dcc18c80b70446 0x12420f889f168a 0x122c177849507fa 0x424029811308fa) (w 0x231c43d889303da 0xbdc46985b7034a 0x22c442e80a711b2 0x1fc08387b701e2)))))) (q (q (q (q (q (w 0x55400088a3108a 0x13e3ca807f1162 0x13c029cb391161 0x41c10a404f80fe) (w 0x29c12b82d7062e 0x13c31681950026 0x22e42e807f1162 0x22c2e081ab0021)) (q (w 0x29c40583170466 0x654009825705ae 0x1fc458804f0c5a 0x4e03f805310ba) (w 0x6b427f889f0899 0x28ba027c49709fa 0x4f43b980cd044a 0x236400e80db0302))) (q (q (w 0x234c46384c5009e 0x1e5405287b7031e 0x22c419180011146 0x134318405380fe) (w 0x228c44980530117 0x14e46d800106aa 0x33603f81551161 0x36e422801300a6)) (q (w 0x26fc13680c70209 0x16dc0c082750632 0x23643b983fd168a 0x13c44f873b08fa) (w 0x131428784f912e2 0x234c14b88c710f6 0x1edc267818f05d2 0x22c400088a3014a)))) (q (q (q (w 0x181c0b7404f80fe 0x1aec09087730122 0x30c05e875d12b2 0x23644228013022a) (w 0x223c0c784cf0c1a 0x24603f88b1005a 0x41e08a8987111d 0x223c084c32f02e9)) (q (w 0x22c40c7802d0122 0x1b4447409180fe 0x1b5405e8107022e 0x234c027809105de) (w 0x1e5405287b7031e 0x400988a3108a 0x55406d807f1162 0x2aea048c07f1162))) (q (q (w 0x36e26284fd035a 0x3840ba888f08c1 0xd5406d863112aa 0x24d424c819b0026) (w 0x38603f88b10122 0x1343a88b2311b1 0x1edc1a384bb1396 0x211445188db01c2)) (q (w 0x41a070c0010026 0x66c267805d02ea 0x36403f88b10932 0x13f41f689a080bb) (w 0xe2c030410789f2 0x183446c8763056e 0xc8447486b9020e 0x38402e87b7068e))))) (q (q (q (q (w 0x228c24c893501b2 0x66c0008013108a 0x224c03f88b10122 0x32c08b405d819a) (w 0x63c0dd80731412 0x4fc262856080c3 0x2460c786170c9a 0x58c04c82ef09ed)) (q (w 0x6ec0398a0900c2 0x740c087730896 0x49446c809111b6 0x4c42288c7031e) (w 0x18603f88b100ba 0x228c03080a50f6d 0x18642280130002 0x22e4096856109ed))) (q (q (w 0x12640cd81f70052 0x5d2014c0d9126a 0xa44478461056e 0x41a014c07f1162) (w 0x1d4453c88db0c2e 0xa43db83471396 0x126449a85d911b2 0x228c03087950336)) (q (w 0x211403f88b10002 0x40a009c05d0026 0xa60c7886f0102 0x224c02ec001024d) (w 0x2062e288da80c3 0xba4065c8d914de 0x40c0d1877304ea 0x1edc0bb88a311a6)))) (q (q (q (w 0x22c409b885d0052 0x184000801300fe 0x1cc406540cd8f2a 0x3340ba80cf00fa) (w 0x228c3ca82e902ee 0x4dc42e88d30002 0x22c400980290f6e 0x3e40ba407d80fe)) (q (w 0x1f40cd800f0206 0x554009807f1162 0x22c203ec07f1162 0x32e009807f026e) (w 0x236c537825d040d 0x217403e80011146 0x2f40e585c50f6e 0xba40b980290232))) (q (q (w 0x4c081819b0f2a 0x32c42e807f1162 0x9ac339839c80fb 0x293c53787510912) (w 0x2041938a790976 0x23642db807d01ce 0x1dcc3ca82e900c2 0x40c0b981a30336)) (q (w 0x445188c710f6 0xa43db80cb10ba 0x1f603f88b10026 0x19cc0a982d5129d) (w 0x1204244826304d6 0x174453787510e92 0x5ec1938a79149e 0x1e5404082eb0b6e)))))))) (q (q (q (q (q (q (q (w 0x45c46c811f0336 0x3e43b987310182 0x1f40ba8073019e 0x231c43d80290f6e) (w 0x1fc45880011146 0x9c065885d0026 0xa62938aa08027 0x16442f087c70701)) (q (w 0x1d0c0de80e90b1e 0x190402388e90e4a 0x10bc34d86a10d4a 0xbdc3b9851d04e6) (w 0x30c067879501aa 0x21ec04a811702d6 0x149c00088a3118e 0x17442db81a50026))) (q (q (w 0x1fc45880a711b2 0x29c46c877d0f6e 0x224c03f88b11146 0x11e46988450002) (w 0x14c03ec19b0525 0x22c446d804710ba 0x16aa023c84500fe 0x10341774053888a)) (q (w 0x69438884fb0c12 0x125402940818c32 0xef422e808880a7 0x1abc1c386cd0ce2) (w 0x23e411184570d5a 0x2de0408319016e 0x32e24c81071269 0x2e404d40cd8f2a)))) (q (q (q (w 0x1a8c3b988e90c72 0x354194869b0d42 0x16dc17b884d0a3a 0x1edc3ca80c3019e) (w 0x5ac08d811711b2 0x231c0d280a702da 0xa5c00980011146 0x38603f88b111a6)) (q (w 0x25643b986bb0241 0x30c067875d01aa 0x63c48688d9022e 0x29402787b70c1a) (w 0x1fc45888d31146 0x211402380e110ba 0x1e52023c0011126 0x1fc458804700fa))) (q (q (w 0x147406280e8808f 0x1cdc4e586a51356 0xb423e85e10e86 0x228c463887b05ee) (w 0x17442db80130002 0x109c04a4017802e 0x236400b87950932 0x223c03f88b1014e)) (q (w 0x4451877d0f6e 0x22c405388d9108a 0x14c3b9401780fe 0x2e4040809b1342) (w 0xc6419488e90c72 0x213434d86a10d46 0x445188c70a3a 0xbdc2db82970026))))) (q (q (q (q (w 0x1fc45880a711b2 0x51c4d080b6805b 0x21ec3b9805b085e 0x149c00088a3118e) (w 0xb406380c30026 0x1fc458816d0f6e 0x892016c89311a6 0x14c02489a10ca6)) (q (w 0xb40664049834a 0x22c430c81a50092 0x211400b88db00fe 0x5e02380e711a6) (w 0x1edc0c78a6d111d 0x11c42288a3014a 0x22c400b800110ba 0x2ce43ca401780fe))) (q (q (w 0x5e03f88b1002e 0xf4c2b3807b003d 0x1dcc2b782910896 0x1d440e180890c0a) (w 0x272c06389590ce2 0x23e442686a90d5e 0x22e43db80f10662 0x16dc2e882f7094e)) (q (w 0x18b424788d901ca 0x231c43d81a5014e 0x22c400980011146 0x1dca00fc79500fe) (w 0x63c0d187b70d6a 0x1fc45880011146 0x192c2a5402d8026 0x236406180bd0b6e)))) (q (q (q (w 0xb42ec811b022e 0x1e5400f885d05d2 0x1f403f88b1108a 0x1f2a023c07f1162) (w 0x1aa446c895911da 0x21740168b0d0bb2 0x22c44638795003e 0x39c59c829700fe)) (q (w 0x22c400b8845008e 0x2684072401f80fe 0x11e30b81a5091e 0x9bc4d086470ee5) (w 0x228c016872d027e 0x1edc30b80130002 0x22c4023885d0122 0x66c065402d80fe))) (q (q (w 0x236c30b802d0f2a 0x211403f88b1003e 0x15e439a4017802e 0x12ec52487450ea2) (w 0xc6419f80310f6e 0x45c02080790186 0x228c463887b1472 0x5c0d285270002)) (q (w 0x29c46c82f70b6e 0x4c139807f1162 0x224c06a8773085e 0x7c20d8758803f) (w 0x5c0d283450206 0x236200fc07f1162 0x1edc01c802d80ba 0x44518173031e)))))) (q (q (q (q (q (w 0xc646d807f1162 0x18431880db08a5 0xba4018807f1162 0x234c46d801f10ba) (w 0x1b0c0d040419126 0x26d451d87430632 0x125c46c86310b6e 0x5c020847d05de)) (q (w 0x4c138807f1162 0x7c42e82e90062 0xc644988d311b6 0xc9c25d80b10059) (w 0x236c00b88930026 0xc2016c0011146 0x217401687b701fe 0x236c4698017003e))) (q (q (w 0x2b74213887c803f 0x12640cd83450fae 0x22c06d403181b2 0x12640cd88931146) (w 0x22c400b8031126a 0x2362020c00100fe 0x1043db4047809a 0x1e54018885d005a)) (q (w 0x5c03f88b1003e 0x7e00b85c511a6 0x11a016c1d10a21 0x21743db87730382) (w 0x228c0d2818f0346 0x1fc45880130002 0x2342bd84068063 0x13f42ef841f017e)))) (q (q (q (w 0x11f4240848911da 0x23fc11187490e9a 0x4cc18c80fb11c6 0x123c25388b90f6e) (w 0x5c43d862d01ca 0xbdc2db839b0b0e 0x228c2ec88d90ba2 0x22f4018801f0002)) (q (w 0x1fc45888930f2a 0x1224098404191b6 0x2144da85290902 0x1af447d88ed0d0e) (w 0x15643ea86b90d76 0x10442e826f0302 0x23642db82f70ba2 0x22c4463887b0bb2))) (q (q (w 0x149400f858700fe 0x1e5446d88bd0062 0x1dcc449801300b6 0xfe148803e8083) (w 0x20c1fb85950059 0x35402f80af0156 0x4c00b80cf017a 0x112c02281f702b2)) (q (w 0x51c03f88b1003e 0x7c020844b008a 0xe2009c07f1162 0x15bc53b402d82ee) (w 0xec418c88fb083a 0x13342c180990e6e 0x11f417789b50daa 0xb43db80ff0026))))) (q (q (q (q (w 0x176446c85b705ee 0x236c01880011146 0x217422588930f2a 0x5c00f8041007e) (w 0x5a009c07f1162 0x5a009c0130b92 0x191a009c0130b8a 0x68c30b813f1342)) (q (w 0x12642758012802f 0x4e03f88b10026 0x4a00fc1810039 0x11b43b34013804e) (w 0x142a018c7690ed6 0xc8c06b403f80de 0x1eac0c580311422 0x225c17486e70956))) (q (q (w 0x11b44458891109e 0xf402a800b02e6 0x4c2dd80010066 0x18c2ad803e8063) (w 0x960008024807f 0xc8c0618a1100e9 0x12ac0c282e90152 0x35c37380010066)) (q (w 0x944458891112e 0xcc02a800b0e36 0xf400985bb0002 0x9600985b90062) (w 0x62c018c0730201 0x215a020c7bb0eee 0x2c43040458016 0x960138024808f)))) (q (q (q (w 0x4a024c5bf0025 0x2c009404d86ae 0x177c25b809c809f 0x1d0c2118b2b0dae) (w 0xa9c34d86a511f6 0x15c414b85b702ba 0xcc42580538ba2 0x15600980510002)) (q (w 0x47408b806d1435 0x4ec58b405d831e 0x279c0788167027a 0x1743d284bb0662) (w 0x16e402380550186 0xcc1cd82f70b6e 0x15600980510002 0x314063832b0549))) (q (q (w 0x14c03b815d0e1a 0xbdc2db85d10052 0x11a014c1db0736 0x212c02a80290b72) (w 0x213c2dd8aff008a 0x4c02880010066 0x1340278831004a 0x2c42d4029804a)) (q (w 0x14c024802880a7 0x78c00940298026 0x1db400f88c080ab 0x1ec40c780310b72) (w 0x16ec45b883d014a 0x21cc084890c8063 0xea02ec18f14da 0x1d7c531828500e6))))))) (q (q (q (q (q (q (w 0x12ec08587cd02ee 0xee4037805d0f46 0xee01882e90bf2 0x10bc13a8181007d) (w 0x2942dc80410096 0x16e4424403f85d2 0x148401d803f0083 0x4f400e40318062)) (q (w 0x20f4077800d0eea 0x2674239400d8b76 0x157c2ae896911f6 0x9c444089c30d72) (w 0x24cc192831d0ba2 0x4740348872803b 0x1d7c56b80bd022e 0x5840c7801d0302))) (q (q (w 0x7642582e90772 0x4f404e831b0221 0x15d42f084510902 0x28fc33c85a90ae6) (w 0x31c3c0870d0e86 0x3ac17a82a7018a 0x16dc174829703b6 0x341cd801d0082)) (q (w 0x16ec13881911096 0x16ec026803114c2 0xcc01480250026 0x16e444b400d8002) (w 0x20dc02683b9003b 0x4c2dd800d1116 0x360248029004a 0x269c00f802d0e05)))) (q (q (q (w 0x13400988c305d2 0xa40008033001a 0x16fc421401f804a 0x36009800d003e) (w 0x3200fc00b03cd 0x134012400d804e 0xee42dc8798804b 0x16fc3c185bb0f1e)) (q (w 0x94009804f0f0a 0xf2006c00d0f26 0x1c6c429402588da 0x400980330016) (w 0xc657a800c8053 0x3e0c480f7001d 0x1eac06c818914e1 0x1a9c2fb403b906e))) (q (q (w 0xc40e4403f9296 0xc60008033007a 0xc2020c46d1121 0x20b2018c01306ae) (w 0x1ce41e289b3074e 0x16ec1c6802b00ce 0x241c0cb402b833e 0x3640074049816a)) (q (w 0x1c5c00e400f8f56 0x11b4005800f109e 0xc4019800d0026 0x4c0158001007a) (w 0x802007c001001a 0x3cc33f401d8b76 0xae03887431396 0x9b401f81bd0209))))) (q (q (q (q (w 0x138422f84e30076 0x9c442585b7095a 0x120c23f403f88da 0x444082831b063e) (w 0x134272802a809b 0x70c3ae89ab037a 0x16dc14b81db01d6 0x1b02015c27105d6)) (q (w 0x5fc0b88881164a 0xac41b803b0e1e 0x192400483fd007e 0x7406c838b08da) (w 0xa41aa82eb0092 0x4c00685bb14c2 0xf401880331096 0x4a007c00f0002))) (q (q (w 0x9c007401d803e 0xf40208032801f 0x3e013800f0002 0x360078b390019) (w 0x22007c00b0f49 0x4fc26281511466 0x3403280128053 0x50c0e3402b8f12)) (q (w 0x16ec013888a8063 0x10c460403b8026 0x342c380130b76 0xfc11b8164807f) (w 0x162020c5db003a 0x15401e40438b7e 0x11f441a81108093 0x16dc1918989006e)))) (q (q (q (w 0xde0ed82eb052e 0x20c2014c18f0051 0x189c014404d8b7e 0x340f4803c8053) (w 0x86c4c7404f8026 0xbac14b81650ba2 0x13c2ed803f03b6 0x5f41218a1e809f)) (q (w 0x3c40ed84bb0662 0x176236801e80ab 0x401981e9007a 0x7202fc013001a) (w 0x76000803308da 0x79c1cd852500a9 0xcc0268029001e 0x4c023800b00a2))) (q (q (w 0x400e803d001a 0x2e00985b900be 0x7a401e846d0061 0x4019800d0026) (w 0x12ac0058323015a 0x3400981e9007a 0xab402180010066 0x4c0f4803d08da)) (q (w 0x760008033001a 0xd4013802b1129 0xec16488e90d72 0x4019846d003a) (w 0x34156800b0646 0x4019846d0086 0x104021402b8026 0xcc009846d0056)))))) (q (q (q (q (q (w 0x124015c01d0002 0x16a412c84548063 0x1aa40be80c311da 0xd1c19088650ab6) (w 0x12c3dd85370a16 0xfc1cd8525006e 0x176c0198627003a 0xa400582eb0b6e)) (q (w 0x4015803d0062 0x1d7a01ac013001a 0x293c0e0847d02b2 0xa401a88490f46) (w 0xcc01885b705d6 0x189c2df800b003a 0x34000802b007a 0xac02740018026))) (q (q (w 0x10c00580310002 0x4c2dc80130002 0x2e24f806a8003 0x73a006c09706a1) (w 0x21c44dc40138002 0x1dcc21e859d04ba 0xad400c81b90246 0x277c16f82ed05c2)) (q (w 0x14940ed88c70962 0x6600081851126 0x281c076805701e9 0x190c091859d04ba) (w 0x76c16f8695056a 0x7600083230a4a 0xaec2d888630d71 0x2ec11f801d1326)))) (q (q (q (w 0xa5443e80b3025e 0x1edc552808f0732 0x116c42581850032 0x224c29281db118e) (w 0x4a40e6885d117a 0x1e5446d8193108a 0x37c2b285c30b7a 0x2bd40fc80270006)) (q (w 0x2c2e3801308fa 0x2e00088210fee 0x234c13883230041 0x1e540c288450016) (w 0x22c4001885d15ea 0x9c44985251032 0x236c2e388bd0026 0x16f441081930b86))) (q (q (w 0x401785cb0002 0x11b426d88928017 0x8a44454019804e 0x76255846d1122) (w 0x16fc010c46d00b1 0x640da85bb003a 0x223a00cc013004e 0x6d4019401d843e)) (q (w 0x12c05182b48053 0x6401481450b72 0x66000803301be 0x37c00c87310079) (w 0x1cc401240198002 0x2c0198019109e 0x37c001802f004e 0x3543b9400b8002))))) (q (q (q (q (w 0x22b408a80c1030e 0xad416f814b0292 0x41e387f701be 0xbc40c288ac8033) (w 0x166404981d88057 0x21c00c81230a0e 0x8d42b7802b0f2a 0x171c45e81db0a4a)) (q (w 0x37c2e888930326 0x1fe43fb8323004e 0x400583c71042 0xbe2b887d28033) (w 0x224c4698527013e 0x2c01385d10032 0x137c31980130066 0x217400585db0bf2))) (q (q (w 0x1dcc00687b68033 0x22b40b9818102ee 0xf7c0f588d305e2 0x11ac292802f0f2a) (w 0x64c45e82bd0e46 0x171c44988b101a6 0x1fdc0fc882108fa 0x9c2e885f90572)) (q (w 0x4c01980010016 0x1dca006c85d0032 0x18ec45680990302 0x1b5427b83b108fa) (w 0xb43db818f1172 0x15bc59c879505e2 0x116c2e888bd0fa6 0x439180090872)))) (q (q (q (w 0x1c9c0a0810c8033 0xc6178818104de 0x25c1a885930039 0xc43b9809901ba) (w 0x22e427d84f708fa 0xbc401687b7031e 0x641fd8b390f2a 0xc8c00585f90572)) (q (w 0x2421c80271126 0xf406f81470e46 0x1e200cc001036a 0x39c2ad8115043e) (w 0x604137847b021a 0xbc401380df0142 0x93a018c0010016 0x26406e8593003a))) (q (q (w 0x13dc23e80310ee6 0x63c45c86d509f6 0x1e54178802d0f6e 0x149445e83fb1672) (w 0xae400584390032 0x51c39180090bf2 0x224c0da803d01be 0x6b200cc001004e)) (q (w 0x1dca00ec19b0932 0x13ec23e889f0062 0x63c45c86d5035a 0x1e54178802d0f6e) (w 0x176c00c8631003a 0x1c8c004800b0bf2 0x6d401e80df028e 0x4c006885d0002))))))))) (q (q (q (q (q (w 0xca004c0010006 0x1e5c3ca400d8b86 0x5c44f81ff11a6 0xc42e838f0ee6) (w 0x22f200bc0010e46 0x1a240ed80198b82 0xc8400b86b911d2 0x2cb40a388db1342)) (q (w 0x2c013800310ba 0x2a7200bc00101be 0x9c4293812100b6 0x743b08772803b) (w 0x9c449800b03b6 0x244469800310ba 0x406f8b390f2a 0x5c3db81b10032))) (q (q (w 0x2400988db001a 0x3600081688013 0x2442285cb0051 0x4c437803c8027) (w 0xb7c00580390f6e 0x217400a88db048a 0x17142e588a30006 0x4004884501be)) (q (w 0x2601985bd0007 0x19144e285930021 0x143428580e30726 0x1bc15785cf0566) (w 0x16ec00585db029e 0x1a008c0010006 0x173c157836905f6 0xd5400840078002)))) (q (q (q (w 0x262c3e480748027 0x38c10081db08da 0x272c14485bb0272 0x560008b350ea2) (w 0x11b43c484870055 0x1e3c53e82ba802f 0x1d443618015002e 0x562dd85db166a)) (q (w 0x5e01e86270289 0x4c0048001002a 0x6600180270016 0xc00580270029) (w 0x1dc42898412803b 0xbc401687b5135e 0xbc0688b390f26 0x7401e815514c2))) (q (q (w 0x2400185bb03b6 0x2c2e8801306aa 0x6600080190646 0x45c08e841b01f9) (w 0x29f401687b1031e 0x37c01e8b390f1e 0x176c00c8027002a 0x2400185bb0016)) (q (w 0x207200ac0010026 0x400185b90096 0x8b40124015802a 0x2200cc00300b2) (w 0x21ca00ec0150042 0x63c08b811d0836 0x2ce44248a7b02c2 0x210c00e803d0b72))))) (q (q (q (w 0x2c2ed80df0032 0x5441e80130012 0x4e00080030b76 0xc009805d0011) (w 0x6600f8002802b 0x3401180070021 0xc0378553029e 0x5c00140078002)) (q (w 0x1d84289400d8002 0x11c08783ff001e 0x11400580df0b72 0x64028839b00a6) (w 0x322008c0010006 0xffc00d800f04ba 0x18ac2dc8047021e 0x641cd80070022))) (q (w 0x114028803d00a6 0x3400280030016 0x4c00480150002 0x16fc00080130352) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544160 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R u37 Z1961 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,Z1219,Z2339,Z3505⟩,⟨(R u76 Z545 76),Z1533,(R u114 Z2579 114),Z3773⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2842,Z3944⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z3304⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1288,(R u106 Z2373 106),Z3568⟩,⟨Z619,Z1559,Z2653,Z3826⟩,⟨(R u76 Z820 76),Z1785,Z2911,Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2049,Z3325⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4153,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1364 u28 28) u59 59),Z2409,Z3618⟩,⟨Z696,Z1586,(R u114 Z2689 114),Z3878⟩,⟨(R Z908 u50 50),(R Z1865 u108 108),(R u123 (R u121 Z3036 121) 123),Z3983⟩⟩,⟨⟨⟨Z173,Z4078,Z173,Z173⟩,Z1189,(R u44 Z2179 44),Z3428⟩,⟨(R u106 Z503 106),Z1503,(R u44 Z2436 44),Z3721⟩,⟨Z763,(R (R Z1632 u28 28) u64 64),(R Z2776 u50 50),Z3903⟩,⟨Z956,Z1905,(R Z3181 u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),(R u101 Z1985 101),(R Z3261 u125 125)⟩,⟨⟨Z305,Z4105,Z305,Z305⟩,Z1224,Z2349,Z3512⟩,⟨Z551,Z1541,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3789⟩,⟨(R u76 Z804 76),(R u106 Z1749 106),Z2863,Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),Z2026,Z3308⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R Z1312 u28 28),Z2385,Z3574⟩,⟨(R Z644 u5 5),Z1565,(R (R Z2668 u50 50) u60 60),Z3832⟩,⟨Z827,Z1800,(R u57 Z2923 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),Z2056,Z3331⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4157 u60 60),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u123 Z1386 123),Z2415,Z3652⟩,⟨Z707,Z1591,Z2693,Z3882⟩,⟨(R u114 Z924 114),(R Z1870 u108 108),(R u123 (R u121 Z3040 121) 123),Z3987⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4084,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1195,(R u123 Z2213 123),Z3452⟩,⟨Z525,Z1512,Z2464,Z3726⟩,⟨Z772,Z1647,(R u114 Z2796 114),Z3908⟩,⟨Z970,(R u37 Z1915 37),Z3198,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z3295⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,Z1228,(R u106 Z2361 106),Z3521⟩,⟨(R u76 Z593 76),Z1545,(R (R u114 Z2593 114) u122 122),Z3797⟩,⟨Z811,(R u114 Z1754 114),(R Z2885 u64 64),Z3956⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u85 Z1106 85),Z2031,Z3312⟩,⟨⟨Z405,(R Z4138 u60 60),Z405,Z405⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2392,Z3579⟩,⟨(R Z665 u69 69),Z1572,(R u114 Z2676 114),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),Z1815,(R u57 Z2927 57),Z3974⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R u85 Z1158 85),(R u57 Z2080 57),Z3341⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,(R u21 Z1452 21),Z2420,Z3663⟩,⟨Z718,Z1601,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z3106 57),Z3992⟩⟩,⟨⟨⟨Z183,Z4090,Z183,Z183⟩,Z1200,(R u37 Z2278 37),Z3465⟩,⟨Z531,Z1516,Z2477,Z3752⟩,⟨Z776,(R Z1654 u92 92),Z2811,Z3914⟩,⟨Z989,(R u101 Z1934 101),(R (R Z3206 u122 122) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u101 Z1999 101),Z3300⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R u57 Z1242 57),(R u106 Z2368 106),Z3539⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1553,(R Z2618 u59 59),Z3818⟩,⟨(R u76 Z815 76),Z1765,Z2906,Z3960⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1110 85),Z2045,Z3318⟩,⟨⟨Z429,Z4149,Z429,Z429⟩,Z1341,Z2400,Z3614⟩,⟨Z671,Z1582,(R u114 Z2685 114),Z3874⟩,⟨Z883,(R u44 Z1835 44),(R u123 (R u121 Z3026 121) 123),Z3979⟩⟩,⟨⟨⟨Z153,Z4074,Z153,Z153⟩,(R u85 Z1171 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3397⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4165 u60 60),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u85 Z1481 85),Z2432,Z3675⟩,⟨Z747,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3899⟩,⟨Z944,(R u101 Z1896 101),(R u57 Z3118 57),Z3998⟩⟩,⟨⟨⟨Z190,Z4096,Z190,Z190⟩,Z1214,(R u101 Z2317 101),Z3491⟩,⟨(R u76 Z541 76),Z1525,(R Z2484 u108 108),Z3761⟩,⟨Z781,Z1659,Z2815,Z3940⟩,⟨(R Z1013 u28 28),(R u101 Z1940 101),Z3211,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z289,Z4101,Z289,Z289⟩,Z1220,Z2343,Z3508⟩,⟨(R u76 Z546 76),Z1537,(R u114 Z2580 114),Z3784⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),Z2855,Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,Z2022,Z3305⟩,⟨⟨Z378,(R Z4130 u60 60),Z378,Z378⟩,(R Z1309 u28 28),(R u106 Z2374 106),Z3569⟩,⟨Z621,Z1560,Z2654,Z3827⟩,⟨(R u76 Z821 76),Z1787,(R u57 Z2915 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z2051,Z3326⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),Z2411,Z3619⟩,⟨Z697,Z1587,Z2690,Z3879⟩,⟨Z920,(R Z1866 u108 108),(R u123 (R u121 Z3037 121) 123),Z3984⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4079,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1190,Z2183,Z3441⟩,⟨(R u106 Z504 106),Z1504,(R u44 Z2442 44),Z3722⟩,⟨Z768,Z1634,(R Z2778 u50 50),Z3904⟩,⟨Z957,(R u37 Z1907 37),(R Z3182 u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),(R u101 Z1986 101),Z3291⟩,⟨⟨Z308,Z4107,Z308,Z308⟩,Z1225,(R u106 Z2356 106),Z3514⟩,⟨Z556,Z1542,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3791⟩,⟨(R u76 Z808 76),(R u114 Z1750 114),(R Z2880 u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4047 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),Z2028,Z3309⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,Z1313,Z2388,Z3575⟩,⟨Z645,Z1566,(R (R Z2673 u50 50) u60 60),Z3833⟩,⟨Z830,Z1801,(R u57 Z2924 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1154,Z2057,Z3333⟩,⟨⟨(R u76 Z486 76),Z4158,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1388 u89 89) u92 92),Z2416,Z3654⟩,⟨Z713,Z1596,Z2698,Z3883⟩,⟨(R u114 Z925 114),(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3041 121) 123),Z3988⟩⟩,⟨⟨⟨Z179,Z4085,Z179,Z179⟩,Z1196,(R (R Z2218 u105 105) u108 108),Z3456⟩,⟨Z528,Z1513,Z2469,Z3727⟩,⟨Z773,Z1648,(R u114 Z2797 114),Z3909⟩,⟨Z971,Z1931,Z3200,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u101 Z1996 101),Z3296⟩,⟨⟨Z332,(R Z4111 u60 60),Z332,Z332⟩,Z1230,(R u106 Z2362 106),Z3522⟩,⟨(R (R u76 Z612 76) u92 92),Z1547,Z2594,Z3810⟩,⟨Z812,(R u114 (R u106 Z1755 106) 114),Z2900,Z3957⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2042,Z3313⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2394,Z3591⟩,⟨(R Z666 u69 69),Z1573,(R u114 Z2677 114),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,(R u57 Z2928 57),Z3976⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u85 Z1166 85),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3351⟩,⟨⟨(R u106 Z492 106),(R Z4162 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1467 21),Z2421,Z3665⟩,⟨Z719,Z1605,(R u37 (R u21 Z2719 21) 37),Z3896⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z3111 57),Z3993⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4092,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1201,(R u37 Z2296 37),Z3467⟩,⟨Z532,Z1517,Z2481,Z3756⟩,⟨Z777,(R Z1655 u92 92),Z2812,(R Z3915 u60 60)⟩,⟨Z990,(R u101 Z1936 101),(R (R Z3207 u122 122) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z3301⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,(R u57 Z1245 57),Z2369,Z3563⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1554,(R Z2619 u59 59),Z3820⟩,⟨(R u76 Z816 76),Z1773,Z2907,Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2046,Z3321⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,Z2401,Z3615⟩,⟨Z678,Z1583,(R u114 Z2686 114),Z3875⟩,⟨Z894,(R u44 Z1836 44),(R u123 (R u121 Z3027 121) 123),Z3980⟩⟩,⟨⟨⟨Z160,Z4075,Z160,Z160⟩,Z1180,Z2170,Z3408⟩,⟨⟨(R u76 Z499 76),(R Z4166 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1487 85),Z2433,Z3684⟩,⟨Z748,(R (R Z1629 u28 28) u64 64),Z2753,Z3900⟩,⟨Z945,(R u101 Z1898 101),Z3158,Z3999⟩⟩,⟨⟨⟨Z261,(R Z4097 u60 60),Z261,Z261⟩,Z1216,(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨(R u76 Z542 76),Z1527,(R Z2486 u108 108),Z3762⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),Z2823,Z3941⟩,⟨(R Z1014 u28 28),(R u101 Z1941 101),Z3225,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u37 Z1974 37),(R Z3237 u59 59)⟩,⟨⟨(R Z296 u69 69),Z4102,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,Z2344,Z3509⟩,⟨(R u76 Z547 76),Z1538,(R u114 Z2583 114),Z3786⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),Z2858,Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),Z2023,Z3306⟩,⟨⟨Z379,Z4131,Z379,Z379⟩,(R Z1310 u28 28),Z2379,Z3570⟩,⟨Z622,Z1562,Z2657,Z3829⟩,⟨(R u76 Z822 76),Z1796,(R u57 Z2916 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4062 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2052,Z3327⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,(R (R Z1366 u28 28) u59 59),Z2412,Z3620⟩,⟨Z698,Z1588,Z2691,Z3880⟩,⟨(R u114 Z922 114),(R Z1868 u108 108),(R u123 (R u121 Z3038 121) 123),Z3985⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4080,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1192,Z2188,Z3445⟩,⟨(R u106 Z505 106),Z1510,(R u44 Z2448 44),Z3724⟩,⟨Z769,Z1640,(R u114 Z2790 114),Z3905⟩,⟨Z962,(R u37 Z1908 37),Z3183,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z3293⟩,⟨⟨Z309,Z4108,Z309,Z309⟩,Z1226,Z2358,Z3515⟩,⟨Z557,Z1543,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3792⟩,⟨(R u76 Z809 76),(R u114 (R u106 Z1752 106) 114),(R Z2881 u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),Z2029,Z3310⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R Z1314 u28 28),Z2389,Z3577⟩,⟨Z648,Z1569,(R u114 Z2674 114),Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u57 Z2925 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2060,Z3337⟩,⟨⟨(R u76 Z488 76),Z4159,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1447,Z2417,Z3656⟩,⟨Z715,Z1598,Z2700,Z3884⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),(R u123 Z3083 123),Z3990⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4086,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1197,(R u44 Z2228 44),Z3458⟩,⟨Z529,Z1514,Z2471,Z3729⟩,⟨Z774,Z1652,Z2803,Z3911⟩,⟨Z984,(R u101 Z1932 101),Z3204,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z3297⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,Z1232,(R u106 Z2366 106),Z3524⟩,⟨(R (R u76 Z613 76) u108 108),Z1550,(R Z2615 u59 59),Z3816⟩,⟨Z813,(R u106 Z1756 106),Z2903,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4052,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),Z2043,Z3314⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1339 u89 89) u122 122),Z2395,Z3602⟩,⟨(R Z668 u69 69),Z1577,Z2681,Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R (R u57 Z2929 57) u59 59),Z3977⟩⟩,⟨⟨⟨Z147,Z4072,Z147,Z147⟩,(R u85 Z1169 85),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3385⟩,⟨⟨(R u76 Z496 76),Z4163,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1470,Z2426,Z3668⟩,⟨Z720,Z1606,(R u37 (R u21 Z2720 21) 37),Z3897⟩,⟨Z941,(R u101 Z1894 101),(R u57 Z3112 57),Z3994⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4094,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1202,(R u101 Z2304 101),Z3488⟩,⟨(R Z534 u12 12),Z1518,(R Z2482 u108 108),Z3758⟩,⟨Z779,(R Z1657 u92 92),Z2813,Z3916⟩,⟨(R Z1010 u28 28),(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),Z2009,Z3302⟩,⟨⟨Z344,Z4127,Z344,Z344⟩,(R u57 Z1248 57),Z2370,Z3564⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1557,(R Z2620 u59 59),Z3821⟩,⟨Z818,Z1775,Z2908,Z3962⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2047,Z3322⟩,⟨⟨(R u65 Z437 65),(R Z4151 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1362 u28 28),Z2402,Z3616⟩,⟨Z684,Z1584,(R u114 Z2687 114),Z3876⟩,⟨Z897,Z1841,(R u123 (R u121 Z3028 121) 123),Z3981⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4076 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1182,(R u44 Z2175 44),Z3412⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4167,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R (R Z1496 u89 89) u125 125),Z2434,Z3716⟩,⟨Z749,(R Z1630 u64 64),Z2767,Z3901⟩,⟨Z946,(R u101 Z1901 101),(R Z3179 u64 64),Z4000⟩⟩,⟨⟨⟨Z262,(R Z4098 u60 60),Z262,Z262⟩,Z1217,Z2329,Z3498⟩,⟨(R u76 Z543 76),Z1530,(R Z2487 u108 108),Z3763⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),Z2824,Z3942⟩,⟨(R Z1015 u28 28),Z1958,(R (R Z3232 u59 59) u64 64),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),Z1983,(R u123 Z3244 123)⟩,⟨⟨(R Z298 u69 69),Z4104,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,Z2345,Z3510⟩,⟨(R u76 Z548 76),Z1539,(R u114 Z2586 114),Z3787⟩,⟨Z797,Z1712,Z2859,Z3948⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),Z2025,Z3307⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R Z1311 u28 28),Z2382,Z3572⟩,⟨(R Z643 u5 5),Z1563,Z2666,Z3830⟩,⟨Z823,Z1798,(R u57 Z2918 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),Z2054,Z3328⟩,⟨⟨Z476,(R Z4156 u60 60),Z476,Z476⟩,(R Z1367 u59 59),Z2413,Z3651⟩,⟨Z701,Z1589,Z2692,Z3881⟩,⟨Z923,(R Z1869 u108 108),(R u123 (R u121 Z3039 121) 123),Z3986⟩⟩,⟨⟨⟨Z177,Z4083,Z177,Z177⟩,Z1193,(R Z2196 u59 59),Z3447⟩,⟨Z512,Z1511,(R Z2459 u64 64),Z3725⟩,⟨Z771,Z1641,(R u114 Z2792 114),Z3906⟩,⟨Z968,(R u37 Z1913 37),(R Z3184 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z3294⟩,⟨⟨(R Z323 u5 5),Z4109,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,Z2359,Z3517⟩,⟨Z564,Z1544,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3793⟩,⟨(R u76 Z810 76),(R u106 Z1753 106),(R Z2884 u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2030,Z3311⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2390,Z3578⟩,⟨Z656,Z1571,(R u114 Z2675 114),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,(R u57 Z2926 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4067,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2061,Z3339⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4160,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u21 Z1449 21),Z2418,Z3661⟩,⟨Z717,Z1599,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨(R u114 Z929 114),(R u101 Z1890 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z3991⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4089,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1199,(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),Z3460⟩,⟨Z530,Z1515,Z2475,Z3732⟩,⟨Z775,(R Z1653 u92 92),Z2806,Z3913⟩,⟨Z988,(R u101 Z1933 101),(R (R Z3205 u122 122) u125 125),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,(R u85 Z1064 85),(R u101 Z1998 101),Z3298⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,(R u57 Z1239 57),(R u106 Z2367 106),Z3525⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1551,(R Z2616 u59 59),Z3817⟩,⟨(R u76 Z814 76),(R u114 (R u106 Z1758 106) 114),Z2905,Z3959⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4053,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1109 85),Z2044,Z3317⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1340 u92 92) u122 122),Z2399,Z3610⟩,⟨(R Z669 u69 69),Z1580,(R u114 Z2684 114),Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z1823 44),(R u57 Z2953 57),(R Z3978 u60 60)⟩⟩,⟨⟨⟨Z151,Z4073,Z151,Z151⟩,(R u85 Z1170 85),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3395⟩,⟨⟨(R u76 Z497 76),Z4164,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1475 85),Z2431,Z3670⟩,⟨Z724,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3898⟩,⟨Z943,(R u101 Z1895 101),(R u57 Z3117 57),Z3997⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4095,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1213,(R u101 Z2311 101),Z3489⟩,⟨(R u76 Z539 76),Z1519,(R Z2483 u108 108),Z3759⟩,⟨Z780,(R Z1658 u92 92),Z2814,Z3917⟩,⟨(R Z1011 u28 28),(R u101 Z1938 101),(R Z3210 u122 122),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),Z2011,Z3303⟩,⟨⟨(R Z352 u69 69),Z4128,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u106 Z2372 106),Z3566⟩,⟨Z618,Z1558,Z2647,Z3823⟩,⟨Z819,Z1782,Z2909,Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2048,Z3323⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u28 28) u59 59),Z2406,Z3617⟩,⟨Z694,Z1585,(R u114 Z2688 114),Z3877⟩,⟨(R Z906 u50 50),Z1850,(R u123 (R u121 Z3029 121) 123),Z3982⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4077,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1187,(R u44 Z2177 44),Z3427⟩,⟨(R u106 (R u76 Z501 76) 106),Z1500,Z2435,Z3719⟩,⟨Z751,(R (R Z1631 u28 28) u64 64),Z2768,Z3902⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),(R Z3180 u64 64),Z4003⟩⟩,⟨⟨⟨Z284,Z4099,Z284,Z284⟩,Z1218,Z2332,Z3501⟩,⟨(R u76 Z544 76),Z1532,(R Z2511 u50 50),Z3764⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),Z2829,Z3943⟩,⟨Z1027,(R u37 Z1960 37),(R (R Z3233 u59 59) u64 64),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
