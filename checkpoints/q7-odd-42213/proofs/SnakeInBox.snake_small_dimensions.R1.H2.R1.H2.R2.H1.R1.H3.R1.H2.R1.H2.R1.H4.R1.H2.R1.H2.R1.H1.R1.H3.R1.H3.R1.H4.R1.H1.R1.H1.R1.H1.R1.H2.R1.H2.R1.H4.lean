import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1881794 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 69825364418639) (lf 126454441230366) (lf 141838207991812)) (node (lf 56628540153895) (lf 69826572574823) (lf 131956697071716) (lf 56628540153895)) (node (lf 136902151184553) (lf 141304224686273) (lf 136902151184553) (lf 136902151184553)) (node (lf 5436465223) (lf 3309933) (lf 5436465223) (lf 5436465223))) (node (node (lf 29138736029701) (lf 61029808136231) (lf 98967321215016) (lf 29138736029701)) (node (lf 7315365933) (lf 141303419347121) (lf 7315365933) (lf 7315365933)) (node (lf 69823216672815) (lf 3326231) (lf 69823216672815) (lf 69823216672815)) (node (lf 62127843385361) (lf 3359103) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 118209782210711) (lf 66527500754985) (lf 126455917625396) (lf 118209782210711)) (node (lf 33538661720085) (lf 140754200363192) (lf 33538661720085) (lf 33538661720085)) (node (lf 1459221259950268420) (lf 3326271) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1540282755446259734) (lf 98966247473176) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 4362313753) (lf 132506789388489) (lf 126456722931776) (lf 4362313753)) (node (lf 12752183446) (lf 1153061709118554334) (lf 12752183446) (lf 12752183446)) (node (lf 12101532530700077006856) (lf 3342667) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 53332555816989) (lf 100066027552796) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 1122313) (lf 140202699514015) (lf 1474612) (lf 1122313)) (node (lf 10920940892388331929636) (lf 132507192058063) (lf 131956831289446) (lf 10920940892388331929636)) (node (lf 1548349) (lf 3162371) (lf 1548349) (lf 1548349)) (node (lf 100949364644900102929432590) (lf 3375473) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 12147990677) (lf 13208364209916567142438) (lf 123156577386536) (lf 12147990677)) (node (lf 1450033) (lf 9445818464106941382832) (lf 1450033) (lf 1450033)) (node (lf 140200686117023) (lf 3522845) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709085524113) (lf 83572547584016) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1677893641) (lf 66527500738601) (lf 139650057355316) (lf 1677893641)) (node (lf 12617949332) (lf 2072701) (lf 12617949332) (lf 12617949332)) (node (lf 1630279) (lf 3178821) (lf 1630279) (lf 1630279)) (node (lf 2040023) (lf 117657945423896) (lf 2040023) (lf 2040023))) (node (node (lf 4362280977) (lf 136905372803241) (lf 139650862661696) (lf 4362280977)) (node (lf 136901614297269) (lf 1148555359906676926) (lf 136901614297269) (lf 136901614297269)) (node (lf 1695949) (lf 3424599) (lf 1695949) (lf 1695949)) (node (lf 16980386013) (lf 125354795368476) (lf 16980386013) (lf 16980386013)))) (node (node (node (lf 92919001391241) (lf 1585320401457348688) (lf 1753174) (lf 92919001391241)) (node (lf 101166882300040) (lf 139654084813006) (lf 138554572243056) (lf 101166882300040)) (node (lf 139100905971869) (lf 3252619) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040845519) (lf 3375481) (lf 16040845519) (lf 16040845519))) (node (node (lf 47830433718279) (lf 1908841) (lf 136350717116456) (lf 47830433718279)) (node (lf 35737416572945) (lf 991333) (lf 35737416572945) (lf 35737416572945)) (node (lf 4362575921) (lf 3375401) (lf 4362575921) (lf 4362575921)) (node (lf 1613973) (lf 100065222246416) (lf 1613973) (lf 1613973))) (node (node (lf 85837127663780156267462668) (lf 66527500509225) (lf 125356540198966) (lf 85837127663780156267462668)) (node (lf 170428463505446) (lf 1153060609606779068) (lf 170428463505446) (lf 170428463505446)) (node (lf 56630687883271) (lf 3375433) (lf 56630687883271) (lf 56630687883271)) (node (lf 1843353) (lf 131951596797976) (lf 1843353) (lf 1843353))) (node (node (lf 10625756948515482959888) (lf 68727060930661) (lf 136352864600136) (lf 10625756948515482959888)) (node (lf 136901614297257) (lf 141304359002305) (lf 136901614297257) (lf 136901614297257)) (node (lf 5436448837) (lf 3277149) (lf 5436448837) (lf 5436448837)) (node (lf 1826911) (lf 139648446742556) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1812127763) (lf 15571132612) (lf 1966192) (lf 1812127763)) (node (lf 483373) (lf 13577312605488510992432) (lf 139654889193596) (lf 483373)) (node (lf 69823350956087) (lf 3482023) (lf 69823350956087) (lf 69823350956087)) (node (lf 62128917192783) (lf 3506553) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 47832446984199) (lf 57731273498665) (lf 105565196386356) (lf 47832446984199)) (node (lf 106114751733905) (lf 827445) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620231151792) (lf 3359031) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 52232641372183) (lf 85772107743256) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 6509813789) (lf 128108608659625) (lf 139650191573046) (lf 6509813789)) (node (lf 12752191671) (lf 210015244632158) (lf 12752191671) (lf 12752191671)) (node (lf 1646665) (lf 3195211) (lf 1646665) (lf 1646665)) (node (lf 1117015867253129368) (lf 86871887822876) (lf 1117015867253129368) (lf 1117015867253129368))) (node (node (lf 55528894308389) (lf 139104127590605) (lf 126458870415456) (lf 55528894308389)) (node (lf 136902151184565) (lf 141304224751857) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315628109) (lf 3514795) (lf 7315628109) (lf 7315628109)) (node (lf 69825498701911) (lf 100066161770526) (lf 69825498701911) (lf 69825498701911))))) (node (node (node (node (lf 4630585349) (lf 69825364418591) (lf 131951999451166) (lf 4630585349)) (node (lf 56627600613383) (lf 69826572574799) (lf 136354743648356) (lf 56627600613383)) (node (lf 136901614182553) (lf 141304224555201) (lf 136901614182553) (lf 136901614182553)) (node (lf 6376005711) (lf 3211631) (lf 6376005711) (lf 6376005711))) (node (node (lf 99516339658901) (lf 1612349146718330950) (lf 100066832859176) (lf 99516339658901)) (node (lf 7315234829) (lf 9445818464107210014896) (lf 7315234829) (lf 7315234829)) (node (lf 96114251522628260181950494) (lf 3375385) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 101553310987325458780586000) (lf 3383707) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 117658348617879) (lf 57731273269289) (lf 131953475846196) (lf 117658348617879)) (node (lf 12617973941) (lf 17114833147) (lf 12617973941) (lf 12617973941)) (node (lf 15369576645) (lf 3350935) (lf 15369576645) (lf 15369576645)) (node (lf 999917328870719638) (lf 100065759117336) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 6509797401) (lf 132506789388457) (lf 131954281152576) (lf 6509797401)) (node (lf 106115288719541) (lf 1153061709118554302) (lf 106115288719541) (lf 106115288719541)) (node (lf 8560226109437932765320) (lf 3359055) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 53332555702301) (lf 105563585773596) (lf 53332555702301) (lf 53332555702301)))) (node (node (node (lf 40134925950981) (lf 9371954918371161194702) (lf 1490998) (lf 40134925950981)) (node (lf 10920940888539839889416) (lf 140203907735759) (lf 136354877866086) (lf 10920940888539839889416)) (node (lf 106115557138589) (lf 3187075) (lf 106115557138589) (lf 106115557138589)) (node (lf 14027448519) (lf 3457393) (lf 14027448519) (lf 14027448519))) (node (node (lf 1237015) (lf 15973810407) (lf 125355600674856) (lf 1237015)) (node (lf 62125695688745) (lf 2056403) (lf 62125695688745) (lf 62125695688745)) (node (lf 140200551833759) (lf 3326241) (lf 140200551833759) (lf 140200551833759)) (node (lf 1761491) (lf 85771570872336) (lf 1761491) (lf 1761491))) (node (node (lf 1261021641035644936) (lf 66528037642313) (lf 105565330604086) (lf 1261021641035644936)) (node (lf 103366442524820) (lf 141304224653501) (lf 103366442524820) (lf 103366442524820)) (node (lf 47834058006599) (lf 3227973) (lf 47834058006599) (lf 47834058006599)) (node (lf 1761433) (lf 123155503644696) (lf 1761433) (lf 1761433))) (node (node (lf 6509764625) (lf 8855486620552901755048) (lf 125357748158536) (lf 6509764625)) (node (lf 106115288719529) (lf 141304359002361) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794253) (lf 3473751) (lf 1794253) (lf 1794253)) (node (lf 139103322218653) (lf 126454307012636) (lf 139103322218653) (lf 139103322218653)))) (node (node (node (lf 5435957257) (lf 1153045214564942032) (lf 1835104) (lf 5435957257)) (node (lf 127555698294953) (lf 139654017630414) (lf 139654083887216) (lf 127555698294953)) (node (lf 138551351550108) (lf 3326211) (lf 138551351550108) (lf 138551351550108)) (node (lf 14966972559) (lf 3424633) (lf 14966972559) (lf 14966972559))) (node (node (lf 47832447000599) (lf 62129454243941) (lf 138549740404776) (lf 47832447000599)) (node (lf 62126769446953) (lf 991285) (lf 62126769446953) (lf 62126769446953)) (node (lf 1441187619047702576) (lf 3522857) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832672917) (lf 126453501706256) (lf 14832672917) (lf 14832672917))) (node (node (lf 855771350710796430) (lf 132506789404901) (lf 126456051843126) (lf 855771350710796430)) (node (lf 170428463505430) (lf 1139548160517701820) (lf 170428463505430) (lf 170428463505430)) (node (lf 12027736546106405347334) (lf 3457353) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040009) (lf 136349643374616) (lf 2040009) (lf 2040009))) (node (node (lf 29140078370853) (lf 13429788191944442740780) (lf 139651399532616) (lf 29140078370853)) (node (lf 136901614297241) (lf 141304358969585) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315529805) (lf 3318163) (lf 7315529805) (lf 7315529805)) (node (lf 53332690034775) (lf 1294366) (lf 53332690034775) (lf 53332690034775)))) (node (node (node (lf 1220629) (lf 15839568068) (lf 2031736) (lf 1220629)) (node (lf 163831125229612) (lf 13577312605488242360368) (lf 163831125229612) (lf 163831125229612)) (node (lf 69823350956079) (lf 3547567) (lf 69823350956079) (lf 69823350956079)) (node (lf 62127843418185) (lf 3539321) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 84022336846697872777953286) (lf 66528037642343) (lf 109963242962996) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 2039929) (lf 132504104607913) (lf 132504104607913)) (node (lf 1153027620096901296) (lf 3424567) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 188022797295686) (lf 86871619387416) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 4362330137) (lf 136905372803303) (lf 109964048269376) (lf 4362330137)) (node (lf 104465954168982) (lf 210015244632126) (lf 104465954168982) (lf 104465954168982)) (node (lf 12101532530700077023300) (lf 3244363) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1794139) (lf 1277980) (lf 1794139) (lf 1794139))) (node (node (lf 10773348923201055662084) (lf 138554573168844) (lf 136354475212896) (lf 10773348923201055662084)) (node (lf 101716973658265) (lf 141304224751841) (lf 101716973658265) (lf 101716973658265)) (node (lf 14027432133) (lf 3359079) (lf 14027432133) (lf 14027432133)) (node (lf 53332690001951) (lf 105563719991326) (lf 53332690001951) (lf 53332690001951))))) (node (node (node (node (lf 4630814725) (lf 123710025097375) (lf 139648580960286) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 13503584176538181550126) (lf 138553766936676) (lf 10847144912193109417990)) (node (lf 7084382990303170461848) (lf 141303956250817) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 7449747535) (lf 3285391) (lf 7449747535) (lf 7449747535))) (node (node (lf 10537345173) (lf 1612349146718330918) (lf 105564391079976) (lf 10537345173)) (node (lf 3288719399) (lf 8892402629997261095088) (lf 3288719399) (lf 3288719399)) (node (lf 106115691372703) (lf 3473689) (lf 106115691372703) (lf 106115691372703)) (node (lf 101553901350691461298487312) (lf 3441023) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 1253401) (lf 66528037642341) (lf 136351522422836) (lf 1253401)) (node (lf 103366442524820) (lf 16980599003) (lf 103366442524820) (lf 103366442524820)) (node (lf 15369609413) (lf 3522881) (lf 15369609413) (lf 15369609413)) (node (lf 1843415) (lf 105563317338136) (lf 1843415) (lf 1843415))) (node (node (lf 6509797393) (lf 136904835899561) (lf 136352327729216) (lf 6509797393)) (node (lf 101717107974313) (lf 1153061709118423230) (lf 101717107974313) (lf 101717107974313)) (node (lf 745551) (lf 3211601) (lf 745551) (lf 745551)) (node (lf 12839492374438441861196) (lf 109961632350236) (lf 12839492374438441861196) (lf 12839492374438441861196)))) (node (node (node (lf 40134926082057) (lf 1843297) (lf 1572928) (lf 40134926082057)) (node (lf 10920940892388331929608) (lf 140203773452495) (lf 139653412798566) (lf 10920940892388331929608)) (node (lf 139101174472885) (lf 3195139) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040714439) (lf 3482023) (lf 16040714439) (lf 16040714439))) (node (node (lf 47830433718291) (lf 15571148998) (lf 126455112319016) (lf 47830433718291)) (node (lf 35737416605737) (lf 2048210) (lf 35737416605737) (lf 35737416605737)) (node (lf 105565935550622) (lf 3178789) (lf 105565935550622) (lf 105565935550622)) (node (lf 1794259) (lf 1179664) (lf 1794259) (lf 1794259))) (node (node (lf 828746454143238280) (lf 66528037642281) (lf 109963377180726) (lf 828746454143238280)) (node (lf 1499191) (lf 1153060609606910172) (lf 1499191) (lf 1499191)) (node (lf 56630687899719) (lf 3342661) (lf 56630687899719) (lf 56630687899719)) (node (lf 1843401) (lf 125354526933016) (lf 1843401) (lf 1843401))) (node (node (lf 6510092313) (lf 9150666052579047833768) (lf 126457259802696) (lf 6510092313)) (node (lf 136902151184567) (lf 141304359002353) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794255) (lf 3539287) (lf 1794255) (lf 1794255)) (node (lf 16980353229) (lf 131951865233436) (lf 16980353229) (lf 16980353229)))) (node (node (node (lf 936845489248256136) (lf 1876069) (lf 1867876) (lf 936845489248256136)) (node (lf 127555698237576) (lf 1974385) (lf 138555109113976) (lf 127555698237576)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735)) (node (lf 1712209) (lf 3449251) (lf 1712209) (lf 1712209))) (node (node (lf 47832446984211) (lf 66527500755045) (lf 139649252048936) (lf 47832446984211)) (node (lf 62125695639569) (lf 1024101) (lf 62125695639569) (lf 62125695639569)) (node (lf 869299194305118384) (lf 3244331) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 120960373522580) (lf 131951059927056) (lf 120960373522580) (lf 120960373522580))) (node (node (lf 999903581552459926) (lf 136904835916005) (lf 131953610063926) (lf 999903581552459926)) (node (lf 170427993604118) (lf 1153060608667254972) (lf 170427993604118) (lf 170427993604118)) (node (lf 127008023109831) (lf 3490121) (lf 127008023109831) (lf 127008023109831)) (node (lf 1646745) (lf 138548666662936) (lf 1646745) (lf 1646745))) (node (node (lf 55528357437477) (lf 139104396091621) (lf 131955757547606) (lf 55528357437477)) (node (lf 106115288703145) (lf 141304358969537) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755205) (lf 3375457) (lf 6241755205) (lf 6241755205)) (node (lf 69825498701915) (lf 92369580261406) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 29138736029715) (lf 129757943210180) (lf 2064508) (lf 29138736029715)) (node (lf 7315267629) (lf 13577312604388730732592) (lf 7315267629) (lf 7315267629)) (node (lf 69823350956063) (lf 3383707) (lf 69823350956063) (lf 69823350956063)) (node (lf 62128917192781) (lf 3187075) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 100615985504407) (lf 62129454243913) (lf 123157382692916) (lf 100615985504407)) (node (lf 132503030800529) (lf 25233924200) (lf 132503030800529) (lf 132503030800529)) (node (lf 1613893) (lf 3473719) (lf 1613893) (lf 1613893)) (node (lf 188022797295638) (lf 1245208) (lf 188022797295638) (lf 188022797295638))) (node (node (lf 6509813785) (lf 136904835915945) (lf 123158187999296) (lf 6509813785)) (node (lf 12349530262) (lf 210015244501054) (lf 12349530262) (lf 12349530262)) (node (lf 12101532526851584983048) (lf 3260747) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1558297154291458074) (lf 92369446043676) (lf 1558297154291458074) (lf 1558297154291458074))) (node (node (lf 30239724216359) (lf 138554371768524) (lf 139653010145376) (lf 30239724216359)) (node (lf 136901614280873) (lf 141304224751809) (lf 136901614280873) (lf 136901614280873)) (node (lf 15906513101) (lf 3457383) (lf 15906513101) (lf 15906513101)) (node (lf 69825498701855) (lf 109961766567966) (lf 69825498701855) (lf 69825498701855))))) (node (node (node (node (lf 4764917767) (lf 140202833862815) (lf 1376296) (lf 4764917767)) (node (lf 1384489) (lf 140203907735783) (lf 139653278580836) (lf 1384489)) (node (lf 9150449853405299277976) (lf 9482770504547611443392) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 5302181903) (lf 3342703) (lf 5302181903) (lf 5302181903))) (node (node (lf 12147957909) (lf 1612345848116068390) (lf 109962437656616) (lf 12147957909)) (node (lf 7449600047) (lf 9445818464107209818288) (lf 7449600047) (lf 7449600047)) (node (lf 140200686117047) (lf 3522841) (lf 140200686117047) (lf 140200686117047)) (node (lf 132506252353743) (lf 3539327) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1677910037) (lf 62129454227529) (lf 138550545711156) (lf 1677910037)) (node (lf 12349513876) (lf 17114816731) (lf 12349513876) (lf 12349513876)) (node (lf 125358017413317) (lf 3547567) (lf 125358017413317) (lf 125358017413317)) (node (lf 1761481) (lf 109961363914776) (lf 1761481) (lf 1761481))) (node (node (lf 6510092317) (lf 128108474212521) (lf 138551351017536) (lf 6510092317)) (node (lf 101717107974297) (lf 1153061708313116862) (lf 101717107974297) (lf 101717107974297)) (node (lf 181425459019852) (lf 3359063) (lf 181425459019852) (lf 181425459019852)) (node (lf 12839492372788972978204) (lf 123155772080156) (lf 12839492372788972978204) (lf 12839492372788972978204)))) (node (node (node (lf 79790579942186610048679940) (lf 6510338129) (lf 1638472) (lf 79790579942186610048679940)) (node (lf 10920940892388331913224) (lf 131957436235982) (lf 136355548954736) (lf 10920940892388331913224)) (node (lf 139101174472861) (lf 3227907) (lf 139101174472861) (lf 139101174472861)) (node (lf 13893165199) (lf 3252619) (lf 13893165199) (lf 13893165199))) (node (node (lf 47830836387863) (lf 15973802182) (lf 131952670539816) (lf 47830836387863)) (node (lf 62125695672361) (lf 1024121) (lf 62125695672361) (lf 62125695672361)) (node (lf 1581121) (lf 3211559) (lf 1581121) (lf 1581121)) (node (lf 14698602707) (lf 98965710602256) (lf 14698602707) (lf 14698602707))) (node (node (lf 1269787) (lf 62129453998121) (lf 123157516910646) (lf 1269787)) (node (lf 34638307581975) (lf 1153060609606910140) (lf 34638307581975) (lf 34638307581975)) (node (lf 47833655336967) (lf 3227975) (lf 47833655336967) (lf 47833655336967)) (node (lf 2040033) (lf 126454038577176) (lf 2040033) (lf 2040033))) (node (node (lf 6510092305) (lf 1941613) (lf 131954818023496) (lf 6510092305)) (node (lf 101717107875993) (lf 141304359002337) (lf 101717107875993) (lf 101717107875993)) (node (lf 14631420108) (lf 3440987) (lf 14631420108) (lf 14631420108)) (node (lf 16980353181) (lf 136349911810076) (lf 16980353181) (lf 16980353181)))) (node (node (node (lf 1543675923) (lf 15839592677) (lf 1884262) (lf 1543675923)) (node (lf 385069) (lf 13577312605488510992464) (lf 139654620758136) (lf 385069)) (node (lf 69823350956091) (lf 3449251) (lf 69823350956091) (lf 69823350956091)) (node (lf 62127843434569) (lf 3473785) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 47832447049751) (lf 57731273498697) (lf 100067638165556) (lf 47832447049751)) (node (lf 62126769446929) (lf 1024053) (lf 62126769446929) (lf 62126769446929)) (node (lf 1153027620231151800) (lf 3309867) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1761367) (lf 139647641436176) (lf 1761367) (lf 1761367))) (node (node (lf 4362330141) (lf 128108608659657) (lf 136351656640566) (lf 4362330141)) (node (lf 1396149973036613654) (lf 2089087) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 117661570236615) (lf 3162443) (lf 117661570236615) (lf 117661570236615)) (node (lf 2039961) (lf 139648178307096) (lf 2039961) (lf 2039961))) (node (node (lf 29139809902597) (lf 139104396091597) (lf 125359358771296) (lf 29139809902597)) (node (lf 106115288703129) (lf 141304358904001) (lf 106115288703129) (lf 106115288703129)) (node (lf 7315497029) (lf 3490145) (lf 7315497029) (lf 7315497029)) (node (lf 53332690001999) (lf 98966650126366) (lf 53332690001999) (lf 53332690001999)))) (node (node (node (lf 29139004497941) (lf 1892455) (lf 2080894) (lf 29139004497941)) (node (lf 7315234853) (lf 141303419363565) (lf 7315234853) (lf 7315234853)) (node (lf 69823216705591) (lf 3211529) (lf 69823216705591) (lf 69823216705591)) (node (lf 62128917192777) (lf 3219847) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 118209782161559) (lf 66527500755017) (lf 125356405981236) (lf 118209782161559)) (node (lf 1482805) (lf 17249018041) (lf 1482805) (lf 1482805)) (node (lf 55530236715013) (lf 3522871) (lf 55530236715013) (lf 55530236715013)) (node (lf 188022327394326) (lf 92369177608216) (lf 188022327394326) (lf 188022327394326))) (node (node (lf 6510092319) (lf 136905372803301) (lf 125357211287616) (lf 6510092319)) (node (lf 104465954168982) (lf 1720444884026638398) (lf 104465954168982) (lf 104465954168982)) (node (lf 12101532530700077023240) (lf 3293515) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1810525) (lf 98966515908636) (lf 1810525) (lf 1810525))) (node (node (lf 56628003282983) (lf 1957999) (lf 126459138850916) (lf 56628003282983)) (node (lf 106115288604825) (lf 141304224686305) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906480325) (lf 3195245) (lf 15906480325) (lf 15906480325)) (node (lf 69825364451415) (lf 125354929586206) (lf 69825364451415) (lf 69825364451415))))))
set_option maxRecDepth 65536 in
private def p1881794 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31224dc14d0375 0xd9a24ec10b01ee 0xdf4113449f8746 0xce218cc36b0632) (w 0x1f406843398746 0xcd403d809b0242 0xc3c1858311065a 0xb7203dc0010612)) (q (w 0x1f61b48317074a 0xe82090c2c30599 0xbec22e43178746 0x3dc21242fb85fa) (w 0x74c1e3432d81f6 0x12860ea843a8743 0x128e16182f105a1 0xbd617a82eb08cd))) (q (q (w 0xbd424c82fd08d1 0x117c13a812085eb 0x1296233846908c6 0x128a253c2c305a1) (w 0xf541eb84a9821a 0xbc423244ab878a 0xbd617a8495092e 0x116a24bc12b01bd)) (q (w 0xde41bb44ad83aa 0xefc07a83c486ef 0xb0c16744af865a 0x12c608c82dc859f) (w 0xf7a253c2ef094d 0x9d416a44b3804e 0x10e407f8420896b 0xdcc1af40ff865a)))) (q (q (q (w 0xcb604d8167066e 0xb420c3c1870375 0x9425943378222 0x10840778436804b) (w 0x3ec07384228967 0xc5419044b38966 0xf4412283cc8643 0x12e608880c4896f)) (q (w 0xe4a25dc0fd0581 0xc0409d4393872a 0xe8c1bd413b8176 0x7ae0f5833686f7) (w 0xcde18e83670379 0x11aa25ec0dd0815 0xad41e644bf8572 0x130e08c80d08983))) (q (q (w 0xf32262c1430431 0xe541b444c78572 0x13260dd83a506d3 0xc7618e83670375) (w 0xcea170c2c305c1 0xb7406883a5072a 0xcd41c7830e81a3 0xc54189433b8002)) (q (w 0xc5608a82dc8627 0xd521b3c2c50559 0xc6c193435586f2 0xc441878000864f) (w 0xaa40be827c861f 0xc6c199417d8546 0xa8e18d833e84fb 0xaa60cf824f02bd))))) (q (q (q (q (w 0x2e409a4311801a 0xcce19d809a8637 0x57204dc3350135 0xd6c0b34335801a) (w 0xcfe1c6838a8677 0xf8a1a9c38d06a5 0x21adc06d00c6 0x4d2184c30b0612)) (q (w 0xb0c171430b824a 0xe2e15c845e86f3 0xb0200ac0090029 0x5fc10b439581d2) (w 0x47416e44cb8432 0x34046411d8406 0xa0416c408d849e 0x133e12a822c899b))) (q (q (w 0xa6a148c18d0521 0x9c06343898712 0xdf61c6837c89a3 0x11b21c6c1e905a9) (w 0x11ba269c2510482 0x58223ac475029a 0xc4c00044d5827a 0x135e14082988627)) (q (w 0xba608a827f05d1 0x89a1a2c3470689 0x93423744d9829a 0xf424b425184a2) (w 0x1272073c0e7092f 0x8dc26c40238046 0x61e1008186846f 0x59a000c30d0001)))) (q (q (q (w 0xd640b3430d86ae 0xd661ae816686af 0x59a1aec35f02cd 0xd8c0c4416786c2) (w 0x7761b781dc8313 0xca20c4c3a30311 0xe741864329868e 0xd1e1cf837e861b)) (q (w 0xd5a000c39f0001 0xe3c1a54357873e 0xd3e1c7834e8697 0xd721acc38506b1) (w 0xd0c1a0435d86e6 0xcae1a1832a8683 0xd0e1d382a301a5 0x91611a82450911))) (q (q (w 0xd7e15782b10909 0xd8615882b3087d 0xcca1b1c19f02c1 0xb9203fc07f0106) (w 0x7d416e43338586 0xd741c0827283eb 0x116409483f886bb 0x494093840486df)) (q (w 0xa4064436f86de 0x18c15883e906e7 0xe06158845086ff 0xfba1c2c2b108bd) (w 0xdfe1bf806306e6 0xd6a1c7c2810445 0xdfe1bf810d0222 0xcca1cec28305b1)))))) (q (q (q (q (q (w 0x4a409c439f85e2 0xe9e18b82dc8747 0xd7a202c1150271 0xad4241435f86fe) (w 0xd7e1bf835f092a 0x30a095c12b0665 0x3221bfc0e3021a 0x45c16e443f821a)) (q (w 0xbb41788462890b 0x11a41808492892b 0xbdc24c4495892a 0xbde24a849108ce) (w 0x57a233c1ab0369 0x43420e4491801a 0xa408880c8892b 0xd7e0e4835e8933))) (q (q (w 0x34a24ec13d02b9 0xa41ed44d98232 0x137615a841489b7 0x4821b3c36702dd) (w 0x3220f6c27703da 0xd7c20840c98366 0x6140c082228367 0xd7e17f82cc830b)) (q (w 0x87226fc2750599 0x8fc216421d84de 0xacc21044e1884e 0x1396125842e89c7) (w 0x128a273c25f0581 0x8aa251c10f03de 0x61c0c444e984aa 0x61e24f82830296)))) (q (q (q (w 0x6fa0c4c49f037d 0x46403e44eb8066 0x7bc16944ed83f2 0xe4424f84ea89df) (w 0x136008804c89e3 0x85a279c2eb0665 0x7e425844f584ea 0x13de08c81328963)) (q (w 0xa6a26cc03309b1 0xa6a05bc0b70342 0x3e416041a18166 0xb4c137829c89f3) (w 0x7c40ca821285a7 0x13f617f84b489f7 0xb0c13a82ed0599 0x13fe17c82c0859b))) (q (q (w 0x4860f482ef0241 0x31227fc25b09fd 0x39406340c581ca 0x140e0d882188a03) (w 0xb52282c11107c5 0xaf2283c10f0602 0x92c24445098496 0xcc069423f847e)) (q (w 0x142e0fc81bc81a7 0x6f2286c3170239 0x7e416c450f83e2 0xcf41be82248a23) (w 0xcf617982c0844b 0xc14160451384d2 0x8ac0c681568a2b 0x145e13f8296831b))))) (q (q (q (q (w 0x142a28cc18d0459 0xac0de451b89da 0x89e11a82268a3b 0x1292119c233071d) (w 0x8040c3423585ee 0xbde12f84f4830f 0x13820c3c197030d 0x3c4160438f89a6)) (q (w 0x73c1ad845c894b 0xd6e0eb83c50932 0x134e0a6802d037d 0x24a270c2690949) (w 0x534111451f84ca 0xc7618e83908a43 0x6fa291c0330095 0x3dc2684525829a))) (q (q (w 0xdc10181bc89a3 0x80e17582e0806f 0xa5c14d809d06b9 0xb660ff82d8813b) (w 0xb860ff82010659 0xf22095c2ef0255 0x1382196c1c903ae 0xd641b844e185f2)) (q (w 0xa4e14982a48a4f 0x6ea14dc19f0535 0x94c115414b8296 0xcec1a78152854b) (w 0xd3e0a482a882a7 0x7060fc84ed0381 0x130a276c49f0935 0x130e1cd82a30102)))) (q (q (q (w 0x6fa294c077011d 0xaf201cc1510072 0xd0c16f452b8986 0xb7e0fc80330232) (w 0x7e40e0822101a1 0x346019811905be 0x14441d283690935 0x7e410841c183f2)) (q (w 0x132426642df833e 0xd340a04343829a 0x2b4047434d8626 0x544113407580ea) (w 0x6040dd40ad8106 0x586006816082a3 0xb601680310625 0xe44018c3170999))) (q (q (w 0x4aa113c2bd0303 0x7fc242412b840e 0x434282436982ce 0xfec0958468874b) (w 0x212242c45d0896 0x216045808f014a 0xfc2045c111094d 0x12d426f81110586)) (q (w 0xb6c11080d6814b 0x10f4095844881af 0x88621b83f7088e 0x36a09bc315026d) (w 0xbbc0f540db862a 0x7ae161844f07c2 0x1ee03c807300f5 0x11dc243812b07fd))))))) (q (q (q (q (q (q (w 0x43c225431588a2 0x49c20643ff87c2 0x2bc055809a888f 0x2be0bc82728137) (w 0x9ce07b84950195 0x1172228c2750435 0xe7a24ac2ff0602 0xc0c23e439f824e)) (q (w 0xbc4177845c8993 0x141426484688a0b 0xd601a81be8993 0xb920dfc2870549) (w 0x10dc21c82c3024e 0x39c1fd41278892 0x49a073c3c508d2 0x49e224843905e2))) (q (q (w 0x107c20c81bf082d 0x2ac14e41bf882a 0x112a055c297050a 0x2cc14e40e781ce) (w 0x2260678088850f 0x862067c44705c9 0x10c06e42a584b2 0x37607784968087)) (q (w 0x10cc211812b07e9 0xb961bf841c81df 0x125e17f81a70425 0xb02282c25d0a31) (w 0xc64275451184ba 0x81610284968633 0x85a26fc2ff09bd 0x10e2275c27504c6)))) (q (q (q (w 0x1032296c3df021e 0x53411942e585ca 0x87609e821c8467 0x1292297c1f90685) (w 0x7e423d44a584ca 0xb2423282f50606 0xc2e05c830a8a63 0x1ea299c29109d1)) (q (w 0x644199407b80ee 0x1052171c2c305c6 0x8c4203824909ea 0xcce12884268493) (w 0x106206ac22501a9 0x89612680870492 0x11fa124c12501b1 0x5ba240c4810476))) (q (q (w 0x9dc162822b0512 0xa2603083e684ef 0xde2129c253042d 0xe22147c2e3051e) (w 0xa0e0cb81870506 0x135a1bcc03d0815 0x3d406143898476 0x9de12d827689af)) (q (w 0x32a0a8c18302a1 0x135a0c1c1110052 0x3429144d7821a 0x19c03683b88a47) (w 0x954146822a8a6b 0x10a412084788457 0x9442728332851b 0x896112840684a3))))) (q (q (q (q (w 0x1202129c27504a5 0x8ec2364245848a 0xae4241433388de 0x10ea272c4450903) (w 0xae423b44bf897e 0x14e615c842a8a6f 0x1b429dc1cf0825 0x1b421e453d8836)) (q (w 0x150629e83bc8a7f 0x10242a1c2b90829 0xb04076840a8a8b 0x151412a840d05fa) (w 0x95c26245418a82 0x15062a0841a84af 0x10e221bc2b3086d 0x7bc1ed45458566))) (q (q (w 0x152615984488a8f 0xf022a5c15903b1 0xbb423e454d8566 0x7341f2447d85fe) (w 0x9e40a2821a8a9f 0x15460e6840e84f3 0x15042a9c2b30811 0x6dc0e985048a83)) (q (w 0x155e29f84388aab 0x144213bc27705a1 0x7722acc10105fa 0x127c28541dd83fe) (w 0x10e12480428ab7 0x4c6084813105a5 0x154c124c1cf0835 0x1576019833685a7)))) (q (q (q (w 0x13ca29ec5530a79 0x14f420644f38a1e 0x157e0fc855c8a7b 0x154c29e85590835) (w 0x155e0e785568ac3 0x133a2b1c5530835 0x11dc12a818d831a 0xd3c249447782b2)) (q (w 0x13cc24382f7099e 0x34c08a84770a16 0xce424f83530572 0x148c0068323064a) (w 0x158401981b7080e 0x34e16985630a82 0x34c169c1d3081d 0x155c22240d38ac6))) (q (q (w 0xf7a192c0d30aa6 0x157c22484a300c6 0x148c19181cf087a 0x108419281d30876) (w 0x154c2b080d3088a 0x12c41eb40d38a82 0xc9603383b88647 0xa5a069c0d30779)) (q (w 0xacc20d43398496 0x11de159847a869f 0xfa2243c14502dd 0x1e404244b18572) (w 0x2160db81d880f3 0x15640ecc06d0819 0x142e2aa856289e7 0x5022a0c53b0ac5)))))) (q (q (q (q (q (w 0x41a4832f00f2 0xb7c0a781750612 0x34127831106c6 0x1e61ba83510662) (w 0x11e023855b0a75 0x5d60db80ed0085 0x87c0ba80790845 0x14ec023840f0832)) (q (w 0x11e0e9801d0042 0x7bc03cc2770a0d 0x13fc07683e107fe 0x14f409782fd008e) (w 0x142c069801f0ac6 0x1ec04d808e808f 0xdb403e82a3023e 0xc440a781bd061e))) (q (q (w 0xd44006824f00f7 0x118c2ad84250662 0x146c0fc801d0042 0x1ea03ec4f30066) (w 0x7e4019833106a2 0xcc19b800d049e 0x101a03dc3dd03f2 0xd440248363049e)) (q (w 0xaac0da813d0abe 0x1ec0f7810f05a2 0x74010801f0036 0x106403e82fd09e6) (w 0x34c2b1854105a6 0x1564206401d808e 0x7bc08780788043 0x41417b84b105f2)))) (q (q (q (w 0x13fc29d851b0042 0x34c00f8563003a 0x10240238033019a 0xf9c09583d8803b) (w 0x152a010c3e107e2 0x7420f4047836e 0x7e00f83da803b 0x104c00f84a303b1)) (q (w 0x824101401f839e 0x34c00f801c80f3 0x7e204801d869e 0xef203dc09f06b9) (w 0x74423b401f803e 0x74400f407d803e 0x7c0eb807d087a 0x14c0c9820a80fb))) (q (q (w 0x434204405380aa 0x26e139840880ab 0x11fa066c2b10829 0x32410d40d38562) (w 0x5bc0d682ac8193 0xfac03183ce820b 0x1e61458078823f 0xf6c0a7c0630779)) (q (w 0x64e0eb84a302eb 0x150a0d6c2b908fd 0x3e406141b585ee 0x80e1ad80f9821a) (w 0x69c24b8191054d 0x7a416685488323 0x8260408236834f 0xf5a105c2b10855))))) (q (q (q (q (w 0xb24052823500c2 0x4341668215052a 0x87e0f481d109fa 0x8d60f484a906c1) (w 0x154a127c0810631 0xc62139c1e90952 0xc6213bc081029a 0xa2e0db808108ea)) (q (w 0x143a11fc23f0665 0x112c24280cf005e 0x11c2067c2c305ae 0x90c13b42a784ee) (w 0x12d408684e28557 0x103402a84b485ef 0x32420443098566 0xacc206827500aa))) (q (q (w 0x292064c0cd0612 0x296166844900ce 0x108424c806707b9 0x13b425042cd8566) (w 0xaf41c8806d0782 0x7e412984410482 0x29616682b3014a 0x29424c806707b5)) (q (w 0x2940338546814b 0x29620980cd0192 0x1961dc80650751 0x14b2064c49907b5) (w 0xb361598241874a 0xc2615980550819 0x9fc14c80a90745 0xef2187c12905ce)))) (q (q (q (w 0x8440cf840f03aa 0xc4603181df03e2 0x164188830f07e5 0xb0c16882cf04de) (w 0xb0c16881ef07b6 0xb460528418859f 0xe5c1bb833f059d 0xb4412682bd0732)) (q (w 0x107c2068309080e 0xb460868552859f 0xb74187c0a90809 0x77c16a826f053a) (w 0xb560fc819f05be 0xb5409b80f70941 0xe5c18b8377067e 0x93415e83910732))) (q (q (w 0x4de0fc82b3080e 0xc5c00f84cd082d 0x12640ba42d583f2 0x93415e839105aa) (w 0x29420c8137080e 0x1022052c309059e 0x29420641378186 0x35604080d4814b)) (q (w 0x29403380c90aa5 0x3260ea8472814b 0x352052c0a50825 0x149c0f340d58502) (w 0x83415d804683cf 0x9361b98438808f 0x6760ce81e30421 0x54a0f1c1d508dd)))))))) (q (q (q (q (q (q (q (w 0x1e0dd81bd000e 0xaa40ad800b0281 0x25c1ae400b833e 0x2c0a680ab050a) (w 0xc341ab83490706 0x322005c19f013a 0xd54005409785e2 0xaf41cb833f0732)) (q (w 0x27607b81828017 0x274055c2b30875 0x106204ec1d507ca 0xb2404d40c98602) (w 0x26c01384088137 0x7e420f409b8566 0x11c04d840c81ef 0x12b418081e2808f))) (q (q (w 0x26e023820d014a 0x127c0f0839d000d 0xddc0ce8391062e 0x14a0a9c2bd0732) (w 0x7d40ee8115009e 0x8440cc800703b6 0x6f4015820d036e 0xe4c1fe803102a6)) (q (w 0xc5c1788059093e 0xe641bb819d0722 0xacc2204007857a 0x25c0ea8006809f) (w 0x83405280470136 0x1c0fc8096800f 0x27410680a5008e 0x1e02384ad008e)))) (q (q (q (w 0x292023c1f90061 0x107a029c20d0192 0x25e10680a505e2 0x11c1b9801f009d) (w 0x14c04b83db021e 0xaf41c88007029e 0x79a003c225081a 0xbb420f40478296)) (q (w 0x534129841680a7 0xe44066849f0376 0x10640ea840f057a 0x27c0448122812f) (w 0xd1c1a080af0132 0x126c1428383070e 0x4cc0b280a7037a 0x77c0bc8131008e))) (q (q (w 0x67c14d8211050e 0x2cc033805f0592 0xc1c16b82c3081e 0xaec106812f052a) (w 0xe641bb8397067e 0xd1413e8391093e 0x75410a82bd0736 0x101c04b820d014a)) (q (w 0x1b41de80cd000e 0x7e40294047800e 0x53411783ea80a7 0x9fc0bb815b0292) (w 0xfb40d082870016 0xe641aa821507ba 0x7e415e8397067e 0x4ca005c1f303ee))))) (q (q (q (q (w 0x2cc0d0813105d2 0x2c0f784070832 0xcfc1cd83450592 0xc1c16181f1072e) (w 0x19c023820f00a6 0x1c09780cd057a 0x2e10680a50576 0x2c029c1d5081d)) (q (w 0x13bc088854c8017 0xbb41e8828704de 0xefc1dc83d70586 0x11c0fc820f0016) (w 0xe5c19f806d00ce 0x1c10680a5057a 0x2e40484007844a 0xe1426883608017))) (q (q (w 0x17e158846a808f 0x31a01ec03d0099 0x1c159840901f6 0x22401383608113) (w 0xeac01e83d8804f 0xde4026403d87c2 0x10342688552809b 0x4da048c0670113)) (q (w 0x21c15980ff0482 0x12e204bc0070122 0x96404a409981f6 0xf7c1f5801101f6) (w 0x26420440118756 0xc740a680118022 0x25c03782b3004a 0x9c15e80070122)))) (q (q (q (w 0xfe402683b08123 0x4d408a83a6809b 0x14e0488052812b 0x1022048c5010899) (w 0x39c093409789a2 0x26e07d81828133 0x3c18f80350001 0xe40ad815f0006)) (q (w 0x127c1aa8011029a 0x9415e83910732 0x25c206806700de 0x1c04380270566) (w 0x6029820f008a 0x1341fb80dd0891 0x1bc012803d0306 0x12cc04b809900ce))) (q (q (w 0x1c04380010566 0x7ec0fc81f1008a 0x26c1f2400180a6 0xacc03381d50876) (w 0x600080070112 0xfec03184a307b1 0xcc29240038776 0x4e405c83aa801f)) (q (w 0x4609482f10946 0xc008824d07c5 0x18c02e806b0482 0x400382b3077a) (w 0xf0424c83b88007 0xc159806d00ce 0x2e404a40038002 0x434257818300ca)))))) (q (q (q (q (q (w 0xaf41c882b30782 0x7e41e28007010e 0x46000800307ae 0x4415e855d0721) (w 0xc8a008c00301ee 0xaf41c883170006 0x4403680010022 0x99c0a181628007)) (q (w 0x9600083bc8023 0x1312013c0e50305 0xc205403584ce 0xf6c25185448073) (w 0xf6012806300da 0x3ac201830b0769 0x3ac0ba810f0276 0x1b40008007081a))) (q (q (w 0xe4012806b00ba 0xedc1b7831a809b 0xfdc18583ae80a7 0x19607582cd0566) (w 0x134032822708d1 0x18c0368007007a 0xe4012806b00ba 0x1361cf840c807b)) (q (w 0x11a408780eb00a5 0x7c40fc804d07e2 0x43c075830a809b 0x47c23083b30802) (w 0x1c00f804d007a 0x18c03680030002 0xe4012806b00ba 0xe9426d80c48003)))) (q (q (q (w 0x1b403180390002 0x8fa000c007004a 0x103a001c245006a 0x95c012c4190496) (w 0xf4201cc003006b 0x33201ec3cf0476 0x1a026c00709d6 0xe02680010006)) (q (w 0x117c1f480f50305 0x7c25b80630562 0x1340008007008e 0x400380390006) (w 0x75401e4003809a 0x7540124007847e 0x12da012c001009a 0x1b40038025006a))) (q (q (w 0x6000804d0006 0xe1f180630789 0xf32003c52b08f9 0xefc1e183cf0412) (w 0x1841f54025878e 0x113c0038494806b 0x11e40528429051a 0x15340e880078002)) (q (w 0xf617b84248073 0x11e1fe82770801 0x86c026c205090d 0xdc01c803d008e) (w 0xb1415e8391093e 0x9d41af81cd071e 0xbfc06681a703d2 0xf1201bc437000e))))) (q (q (q (q (w 0x112c230845b04ee 0xdc08681d1084a 0x7341c782ff071a 0xde00380cd04ea) (w 0x2a40c8848708a1 0xaf41cd834509ee 0xb1417f838d0212 0xe60f4827506be)) (q (w 0x10da023c13d0669 0x7341c781a70072 0xe601b8007019a 0xbfc27b80a90321) (w 0x14e15e839b068a 0xf0c032c14d0669 0x14c2118453089a 0x121c15e839906aa))) (q (q (w 0x87c0e8821b027a 0x7341c780370072 0xe341af8109058a 0x9d400381e905fe) (w 0x2c42944007819a 0xd941a581a50282 0x57c0b883570676 0xde10081ff02ba)) (q (w 0x13f201cc0010825 0x1142029c1e905a2 0x116c0a6800d093a 0x1534271836100a6) (w 0x74415e839906aa 0xe12029c38f0072 0x1e003805306fe 0xf1410d814d008d)))) (q (q (q (w 0x13f401e810d08b6 0xe641aa800704ea 0x7a402981d1057a 0x105c1c7803905fe) (w 0xde01b849a800f 0xb141fa804d08a1 0xff201ec1e909be 0x4f42438065040a)) (q (w 0x11e0f484df058a 0x121c02382050801 0x47401e854d0436 0x9d426f81a7058a) (w 0xe6418b835506c2 0x7a40e882bd0722 0xf6003838f0072 0x61403f831306d1))) (q (q (w 0x2b411b8075027e 0x1841f4404d82e2 0x134c0328491009a 0xe6c13e814d001a) (w 0xe4418b837b093e 0x13615e839906aa 0xd2029c2050775 0x121c2038053008e)) (q (w 0x87c162821b023a 0xd54066827509be 0xaf41c88399062e 0x1c01e849903a2) (w 0xe417f81e9071e 0x1482003c039039a 0x8cc21a403d86f6 0xe441bd842b046a))))))) (q (q (q (q (q (q (w 0x1482023c42f0a12 0xf2029c4350502 0xaf41c8803d8502 0xa5c137821680cf) (w 0x6040f88213032a 0xe5c19f84190502 0x9441398549057a 0x33c234406f83d2)) (q (w 0x7441e2827700ce 0x116c15e8391093e 0x944000806f08c6 0x1c1368361009e) (w 0x13e27180390576 0x1184231806708b5 0x13c037c3030992 0xe400382510002))) (q (q (w 0x11e0238426809f 0x9dc01980d508e5 0x9402383810516 0x43425480c301c6) (w 0x74415e839106f6 0x1c128803903d2 0xe2418782da804b 0x862023c4ab0502)) (q (w 0x11c2a88065027a 0xb240128419080e 0xe3413782bb04da 0xd541c88317021a) (w 0xaf41cb833f0732 0xe402781e903a2 0x103420b800704a2 0x1c128800100de)))) (q (q (q (w 0xac418a40258072 0x17c026827700b6 0x126410581d1077a 0x1c128800106c2) (w 0x1532023c0250072 0xbc0c4404d83a2 0xe4416484f101de 0xe441bd842f00a6)) (q (w 0xdc249404f829a 0x110c22a84030256 0x1dc1a64037829a 0x23404782210106) (w 0x5c401b80b300ce 0x34032849100b6 0x534269804f04ee 0x9f410a80010592))) (q (q (w 0xd541c8849f0736 0x11c02682bd0732 0x1c1288039004a 0x7441df40378156) (w 0x17e0e883d0809b 0x15c17382070775 0xa64099827f022a 0x484253826f0212)) (q (w 0x7a40e883b907ae 0xcfc1cd83450932 0x68202bc0b3072e 0x15c140834309f6) (w 0xcfc0f4804d00be 0x1ea026c2bd072e 0xa041c4808f05b2 0xfb401080b3032e))))) (q (q (q (q (w 0x124402d817100c2 0x13c13b800d00ca 0xc5c1aa833f009a 0xe441cc839704fa) (w 0xb240a682bd0736 0x13624c82150002 0xf940e88061078d 0x11c01b8499009a)) (q (w 0x9401c800704a2 0xdec029842e806f 0x20c002834c809b 0x1244046808f0336) (w 0x534269800d00ca 0x140e883d6800b 0x9f410a84930166 0xd541c8849f0736))) (q (q (w 0x1c2027c2bd0732 0x79400b801900a2 0xdc405080a30076 0xd641ae83210656) (w 0x6840b9808302ce 0x2dc0c4822905b2 0x61c1408389000a 0x143426184190166)) (q (w 0xd5419f804d009e 0xca424f837b062e 0xe441cc839704fa 0xb240a682bd0736) (w 0x85417782510002 0x68c009808e800b 0xd5c1ae8365013e 0xe240d0817302a2)))) (q (q (q (w 0x127c18b833f05b2 0xe6c1c8839704fa 0x11cc14080b3057a 0x854002842708de) (w 0xb2401b82ef008e 0xe400382510002 0x4e0698005804a 0x16c10982070801)) (q (w 0x74414383cf032a 0x7a409082ef04de 0x140e883ce802f 0x8740b040198072) (w 0xb8428e4037850e 0x45408b811b01be 0x59c0ff80da8077 0x304025802b005a))) (q (q (w 0x1364229803b0266 0x41c220807700e6 0x1140598283025e 0xd2016c42d001a) (w 0xdc0cd802d0932 0x123400c800d011e 0xd5419f8013002e 0xc9c13e849f062e)) (q (w 0xe641cb83450546 0x2cc15e839b0722 0x14216848908da 0x9441368039004a) (w 0xe2002c0070576 0x1022002c005039a 0x4e159800789ae 0xcc08c80d709e1)))))) (q (q (q (q (q (w 0xe4418b839b0546 0x9c03083ec802f 0xe200cc4550886 0x1032012c3bd03a2) (w 0xb600282b3000e 0x3a01ac1cd047d 0xbc292400f893e 0x9c0f58458805f)) (q (w 0xbc11080610042 0x127c00082c9001e 0xf92007c2bd0722 0x73421d84730116) (w 0xe400781e900c2 0x734048843a801f 0xebc0d480108043 0xa42a740118876))) (q (q (w 0x52400480690022 0x6c0c480610096 0x88c0dc80308023 0xa0401e80210022) (w 0xacc00780170032 0xe6c1c8832706f6 0x33401c84eb057a 0xd4012802d000a)) (q (w 0x14066803909d6 0x1841ed4005882e 0x14000807c801f 0x6c19385228003) (w 0x103415e843f0736 0x7441128407077a 0x102a008c0390002 0x4164801105ca)))) (q (q (q (w 0x12640074011881e 0x4400081d1077a 0x6dc28c40018072 0x14066800104b2) (w 0x6066800504ae 0x1617c830108c9 0x3e00081d709c9 0xd0a008c34308c5)) (q (w 0x11c4245848f0a62 0x5e00282c905ea 0x7e4230801108b5 0xbd400b82fb05fa) (w 0x131a002c0050592 0x12fc0d6824304ee 0x1082008c00f0a72 0x11041e0843b0556))) (q (q (w 0xe2a008c00f0022 0x104c00780850326 0x660008480802f 0x8622a852f08b1) (w 0x3b4234852f08c5 0x6d413580210582 0x4400080050032 0xb0200bc537002e)) (q (w 0x114c0da80ed04d6 0x1400b848b08c2 0x102420780110002 0x14dc03684c6800b) (w 0xf02008c00f000a 0x3c00280110a7e 0x40e78480800b 0x73c222400f800a))))) (q (q (q (q (w 0x160008005001e 0xf2a007c0010835 0x3c0eb8203064a 0xfba008c0050932) (w 0x1264000847b00c6 0xa2200bc011000a 0x80c008849900da 0x1192008c005002e)) (q (w 0xa9c22b837f00c2 0xfbc11c81d107a6 0x424184310916 0x73c00284990022) (w 0x126429a40058022 0x4600281d7003e 0x126400882890795 0x3c00281d7003e))) (q (q (w 0x5e0eb801e8023 0xafc0c140198932 0x3e400140218a6a 0x3c00c8011003e) (w 0xe00781d7000a 0xc22e80f9002d 0x73c002800f0022 0x382002c00f0007)) (q (w 0x4208400f807e 0x5e157841c8023 0x660b4817b0525 0xab2012c0bb0125) (w 0x12f2013c2c30356 0x102c01f840b01e6 0xbe15c8408805b 0xa3a018c533099d)))) (q (q (q (w 0x75c20d403585d6 0x5a01cc3bd006f 0xf6208803b8002 0xe201fc2c70209) (w 0x72c20840398076 0x1360d7816e808f 0xe61de8039008d 0x9ea023c2610989)) (q (w 0xe2027c2170996 0x1341b3405180da 0x44a026c22f02aa 0xa609b80c70052) (w 0xfca029c1c90821 0x3c02083bd00ba 0xf420d400f81c2 0x103400780d901da))) (q (q (w 0xb942a9400f80a2 0xef201ec051055e 0x4941f9802d00ba 0x106c028840d001e) (w 0xba016c40b007a 0x105402c83db0046 0x10c1a184170062 0x106c076802d0822)) (q (w 0x107c1f981fd007a 0x102c0078447024a 0x3e028840d052a 0x91c0cf8517045d) (w 0xaa40c780148047 0xeb40a481570316 0xa7405480b50046 0x101c001841d04e2))))))))) (q (q (q (q (q (q (w 0x6dc0cf81590a0a 0xdac19f8353042a 0x5612382b10836 0xeb400481010015) (w 0x824035815f080e 0x5420b8039029a 0xd4c028840d033e 0xac420d836b06fa)) (q (w 0x260de800f048e 0xc4267822b02ad 0x2e4080851e8017 0x1ac12783ad080e) (w 0x105c11e8039029a 0x10340ac82950016 0x10540db800f00a2 0xabc20d40098012))) (q (q (w 0x1072011c009002b 0x2420d80230002 0x156400580028013 0xe0db80010836) (w 0x3c00480330071 0x2e02880888013 0x6c02484d508cd 0x102408583728037)) (q (w 0x103400581750566 0x24029400b80a2 0x1072004c00b0836 0x72400a400b89ba) (w 0xfa011c41d0822 0xe2016c16d02d6 0x99420b840704ee 0x8c00b841b04aa)))) (q (q (q (w 0x2c0278231001e 0x6c025400b852a 0x18c19383550a8e 0x3415e839b0732) (w 0x96401583bd080e 0xa4411681c30396 0xc420d804d0496 0x9e40f8819f052a)) (q (w 0x7e420881ab0016 0x9b2006c009083e 0xce413782170026 0xaec15e8397067e) (w 0x10340cf8159052a 0xa0411e800b00a2 0x3620f800d082e 0x34007c1c90835))) (q (q (w 0x2420f81f90822 0x106c0948034801b 0x7ec000800307e6 0x332001c0270822) (w 0x1442068003001a 0x2c004829502b2 0x107c0fc8411001e 0x56414a800b0006)) (q (w 0xe0048051081a 0x104400181c7081d 0x106c00b841b0002 0x2400182d28013) (w 0x1022004c53b0007 0x714209400b8052 0x106c00084110006 0x2420d80170012))))) (q (q (q (q (w 0x2603583ac8007 0x1452006c2b70839 0x7b200dc2690202 0x40c1ea402385da) (w 0xc20c40278866 0xe00181be8053 0xa2015c4510051 0x940144031808e)) (q (w 0x660bf8018804b 0x1022019c30509f1 0x140c0654035856e 0xd625d8034807b) (w 0xfe15b801f07a9 0xca020c1b30811 0x6cc017403384b6 0x11e15284c0805f))) (q (q (w 0x3f402381b1018d 0x1072023c2b70812 0x1072024c559056a 0xf2c28880470042) (w 0x8602483c5039e 0x85c14f82cb04f5 0x13a4152803d028a 0x144412e8021079a)) (q (w 0x8401f84088043 0xcb2010c1c90792 0xadc013401f803e 0x3f42048103003e) (w 0x75c010401f810e 0x6dc0c6401f803e 0xf52010c25502b2 0x841e68005056a)))) (q (q (q (w 0xcb40ac81d7003e 0xa200fc1d70742 0x14ea010c4090066 0x86010801f03b2) (w 0x8405f801d0821 0x760e4801f008a 0x107200fc2b70041 0x102200ec01f003a)) (q (w 0x31c204401f81fa 0x9e07484088043 0x922019c3950811 0x14208403d8566) (w 0x1c01481c509fa 0x7a401e8055039a 0xf60e9841a800f 0x714208803b0491))) (q (q (w 0xfe066800e8077 0x33401e40478822 0x9c021800a8093 0x105c155840b0572) (w 0x11c0db8415003a 0x107400a8039008a 0x21c024840f000a 0x2f40044015808e)) (q (w 0x9a401c81470032 0x7400a84070052 0x104c16b80cd0836 0x33420d81d30076) (w 0x144c08081d88013 0x33420d8009083e 0x104c0148015080e 0x5a004c0390076)))))) (q (q (q (q (q (w 0x8c4004802909ea 0x5e0808024802b 0x7420b80d100a5 0x3c4150851e8033) (w 0x103400c840b094a 0x105c1218407002e 0x5420d801d0072 0x104c0188217081e)) (q (w 0xa400482310076 0x90c01a8406802f 0x106c1798031081e 0x5c20f8003002a) (w 0xa411884f5083a 0x32001c009042a 0xa4004825f09ea 0x560d88020801b))) (q (q (w 0x2c06880270815 0xc14006841f081a 0xe401d841305e6 0x724208801d082e) (w 0xa4004825f09ea 0xc640408406802f 0x54019801f0816 0x10440a680390006)) (q (w 0x105c014825f0392 0x24018840f003a 0x141a001c00d002e 0x18c0ba840d0a8e) (w 0x9d401d841300da 0xe40228029083a 0xc20d82af0012 0xc015803e8007)))) (q (q (q (w 0x4401e80048013 0x24001802b0822 0xac0664009883a 0x36007841d0006) (w 0x5bc03c812d05c5 0x3e17c8023005a 0x3c20f80d10a75 0x7427084170816)) (q (w 0x3420880110836 0xa401c840d0012 0x4c20d4009883a 0x107400480290036) (w 0x564002802e801b 0x104c001802b082a 0xacc0204005800e 0x14169841b0002))) (q (q (w 0x1c20980030056 0x25c0eb834e8003 0x10740068001077a 0x9a420340018012) (w 0x1e05d8406800b 0x101a004c263080d 0xabc000400d803e 0x4615b8000801f)) (q (w 0xda004c0090431 0x9fc0be4013801e 0x1c16983050382 0xcf420f80d1081a) (w 0xa4002800d0012 0x4400082c90006 0x4c1de801d082e 0xc15582d28007))))) (q (w 0x7420b8013077a 0x139c26e40038a76 0x102c00880270002 0x2a002c0290006) (w 0x102c0138005060a 0x416480290006 0x106c02980110836 0x1e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881794 : (runProg 5 (evenMask 217) (s1881794,get4 s1881794 0) p1881794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h81 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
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
  have good : Claims4 f s1881794 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2399,Z3974,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z945,Z2811,Z4144,Z945⟩,⟨Z1438,Z3305,Z1438,Z1438⟩,⟨(R u37 Z1959 37),Z3816,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z473,Z2613,Z4017,Z473⟩,⟨(R u21 Z1085 21),Z2900,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1571,Z3430,Z1571,Z1571⟩,⟨Z2030,Z3880,Z2030,Z2030⟩⟩,⟨⟨Z557,Z2656,Z4043,Z557⟩,⟨Z1305,(R (R Z3100 u122 122) u123 123),Z1305,Z1305⟩,⟨(R (R Z1737 u33 33) u42 42),Z3612,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3923,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z789 16),Z2685,Z4072,(R u16 Z789 16)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R Z3258 u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R Z1844 u44 44),Z3670,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2333,Z3945,Z2333,Z2333⟩⟩⟩,⟨⟨⟨Z141,Z2428,(R u81 Z3984 81),Z141⟩,⟨(R Z1011 u28 28),Z2838,Z4150,(R Z1011 u28 28)⟩,⟨Z1500,Z3317,Z1500,Z1500⟩,⟨Z1983,Z3826,Z1983,Z1983⟩⟩,⟨⟨(R u106 Z504 106),(R Z2619 u59 59),Z4025,(R u106 Z504 106)⟩,⟨Z1182,Z2910,Z1182,Z1182⟩,⟨Z1589,Z3458,Z1589,Z1589⟩,⟨Z2055,Z3895,Z2055,Z2055⟩⟩,⟨⟨(R u16 Z576 16),Z2662,Z4049,(R u16 Z576 16)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3158,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1765,Z3632,Z1765,Z1765⟩,⟨(R u108 (R u106 Z2252 106) 108),Z3930,(R u108 (R u106 Z2252 106) 108),(R u108 (R u106 Z2252 106) 108)⟩⟩,⟨⟨(R u16 Z794 16),Z2691,Z4078,(R u16 Z794 16)⟩,⟨Z1424,(R Z3263 u123 123),Z1424,Z1424⟩,⟨(R u101 Z1889 101),Z3719,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u106 Z2367 106),Z3953,(R u106 Z2367 106),(R u106 Z2367 106)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z2456 u44 44) u64 64),(R u81 Z3998 81),Z184⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R Z2856 u87 87) u117 117),Z4163,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1545,Z3322,Z1545,Z1545⟩,⟨(R u101 Z1998 101),Z3858,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z521,Z2647,Z4031,Z521⟩,⟨Z1199,(R u58 (R u57 Z2948 57) 58),Z1199,Z1199⟩,⟨(R u16 Z1620 16),Z3508,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u108 (R u106 Z2158 106) 108),Z3902,(R u108 (R u106 Z2158 106) 108),(R u108 (R u106 Z2158 106) 108)⟩⟩,⟨⟨Z696,Z2667,Z4057,Z696⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z3207 u122 122),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z1785,Z3652,Z1785,Z1785⟩,⟨(R u108 (R u106 Z2262 106) 108),Z3936,(R u108 (R u106 Z2262 106) 108),(R u108 (R u106 Z2262 106) 108)⟩⟩,⟨⟨(R u16 Z799 16),Z2764,Z4111,(R u16 Z799 16)⟩,⟨Z1429,Z3294,Z1429,Z1429⟩,⟨(R u37 Z1906 37),Z3746,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2382,Z3960,Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R (R Z2591 u82 82) u113 113) u122 122),(R u81 Z4010 81),(R u1 Z417 1)⟩,⟨(R u21 Z1046 21),(R Z2881 u64 64),Z4167,(R u21 Z1046 21)⟩,⟨Z1560,Z3335,Z1560,Z1560⟩,⟨Z2019,Z3863,Z2019,Z2019⟩⟩,⟨⟨Z532,Z2651,Z4035,Z532⟩,⟨Z1225,(R u58 (R u57 Z2955 57) 58),Z1225,Z1225⟩,⟨(R Z1656 u80 80),Z3572,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2188,Z3918,Z2188,Z2188⟩⟩,⟨⟨(R u16 Z781 16),Z2677,Z4064,(R u16 Z781 16)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨Z1818,Z3663,Z1818,Z1818⟩,⟨(R u108 Z2274 108),Z3940,(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨Z898,Z2796,Z4134,Z898⟩,⟨Z1433,Z3301,Z1433,Z1433⟩,⟨(R u37 Z1913 37),Z3763,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2388,Z3965,Z2388,Z2388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2401,Z3977,(R u1 Z39 1)⟩,⟨Z946,Z2814,Z4145,Z946⟩,⟨Z1440,Z3306,Z1440,Z1440⟩,⟨(R u37 Z1960 37),Z3820,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z497,(R (R Z2615 u49 49) u59 59),Z4018,Z497⟩,⟨(R u21 Z1086 21),Z2907,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1579,Z3432,Z1579,Z1579⟩,⟨Z2033,Z3881,Z2033,Z2033⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2657,Z4046,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R u121 Z3132 121),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R u106 Z1752 106),Z3613,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2222 u123 123),Z3924,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u16 Z790 16),Z2686,Z4075,(R u16 Z790 16)⟩,⟨Z1421,(R Z3259 u123 123),Z1421,Z1421⟩,⟨Z1867,Z3680,Z1867,Z1867⟩,⟨Z2344,Z3946,Z2344,Z2344⟩⟩⟩,⟨⟨⟨Z157,Z2429,(R u81 Z3986 81),Z157⟩,⟨(R Z1013 u28 28),Z2840,Z4151,(R Z1013 u28 28)⟩,⟨Z1538,Z3318,Z1538,Z1538⟩,⟨(R u101 Z1985 101),Z3829,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z512,(R (R (R Z2642 u83 83) u113 113) u123 123),Z4026,Z512⟩,⟨Z1189,(R u121 Z2940 121),Z1189,Z1189⟩,⟨Z1598,Z3475,Z1598,Z1598⟩,⟨(R u121 (R u106 Z2093 106) 121),Z3896,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z2664,Z4050,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1340 u82 82) u122 122),Z3199,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z1770,Z3635,Z1770,Z1770⟩,⟨(R u108 (R u106 Z2253 106) 108),Z3931,(R u108 (R u106 Z2253 106) 108),(R u108 (R u106 Z2253 106) 108)⟩⟩,⟨⟨(R u16 Z795 16),Z2696,Z4106,(R u16 Z795 16)⟩,⟨Z1425,Z3291,Z1425,Z1425⟩,⟨(R u101 Z1891 101),Z3721,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2371,Z3954,Z2371,Z2371⟩⟩⟩,⟨⟨⟨(R u16 Z371 16),(R Z2485 u80 80),(R u81 Z4000 81),(R u16 Z371 16)⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R Z2858 u87 87) u117 117),Z4164,(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1550 u86 86) u93 93),Z3327,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u101 Z1999 101),Z3860,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨Z522,Z2648,Z4032,Z522⟩,⟨Z1200,(R u58 (R u57 Z2950 57) 58),Z1200,Z1200⟩,⟨(R (R Z1628 u28 28) u64 64),Z3515,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u106 Z2161 106),Z3911,(R u106 Z2161 106),(R u106 Z2161 106)⟩⟩,⟨⟨(R Z771 u80 80),Z2674,Z4058,(R Z771 u80 80)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z3209 u122 122),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z1788 u33 33),Z3656,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u108 (R u106 Z2263 106) 108),Z3937,(R u108 (R u106 Z2263 106) 108),(R u108 (R u106 Z2263 106) 108)⟩⟩,⟨⟨Z894,(R Z2778 u53 53),Z4113,Z894⟩,⟨Z1430,Z3295,Z1430,Z1430⟩,⟨(R u37 Z1908 37),Z3756,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2383,(R u81 Z3962 81),Z2383,Z2383⟩⟩⟩,⟨⟨⟨Z459,(R (R (R Z2592 u82 82) u113 113) u122 122),(R u81 Z4012 81),Z459⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2884 u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1562,Z3339,Z1562,Z1562⟩,⟨Z2023,Z3864,Z2023,Z2023⟩⟩,⟨⟨Z533,Z2652,Z4038,Z533⟩,⟨Z1226,Z3052,Z1226,Z1226⟩,⟨(R Z1658 u80 80),Z3575,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z3919,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z783 16),Z2678,Z4067,(R u16 Z783 16)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R Z1839 u44 44),Z3665,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2276,(R u81 Z3942 81),Z2276,Z2276⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z2803 u86 86) u117 117),Z4138,(R Z906 u17 17)⟩,⟨Z1434,Z3302,Z1434,Z1434⟩,⟨(R u101 Z1932 101),Z3784,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2389,Z3966,Z2389,Z2389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2417,Z3980,(R u1 Z45 1)⟩,⟨(R Z962 u17 17),(R Z2832 u53 53),Z4146,(R Z962 u17 17)⟩,⟨Z1441,Z3308,Z1441,Z1441⟩,⟨(R u37 Z1961 37),Z3823,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z2616 u49 49) u59 59),Z4019,(R u106 Z498 106)⟩,⟨(R u21 Z1130 21),Z2908,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1585,Z3436,Z1585,Z1585⟩,⟨Z2035,Z3883,Z2035,Z2035⟩⟩,⟨⟨Z565,Z2658,Z4047,Z565⟩,⟨(R (R Z1337 u89 89) u122 122),(R u121 Z3137 121),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u106 Z1755 106),Z3619,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u108 (R u106 Z2250 106) 108),Z3925,(R u108 (R u106 Z2250 106) 108),(R u108 (R u106 Z2250 106) 108)⟩⟩,⟨⟨(R u16 Z792 16),Z2688,Z4076,(R u16 Z792 16)⟩,⟨Z1422,(R Z3260 u123 123),Z1422,Z1422⟩,⟨(R u37 Z1879 37),Z3690,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2350 u42 42),Z3949,(R Z2350 u42 42),(R Z2350 u42 42)⟩⟩⟩,⟨⟨⟨Z161,Z2435,(R u81 Z3988 81),Z161⟩,⟨(R Z1014 u28 28),Z2849,Z4153,(R Z1014 u28 28)⟩,⟨Z1539,Z3319,Z1539,Z1539⟩,⟨(R u101 Z1996 101),Z3830,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z516,(R (R (R Z2644 u83 83) u113 113) u123 123),Z4027,Z516⟩,⟨Z1193,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z1193,Z1193⟩,⟨(R (R Z1600 u87 87) u93 93),Z3488,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 (R u106 Z2096 106) 121),(R u81 Z3899 81),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨(R Z612 u80 80),Z2665,Z4053,(R Z612 u80 80)⟩,⟨Z1341,(R Z3205 u122 122),Z1341,Z1341⟩,⟨Z1773,Z3641,Z1773,Z1773⟩,⟨(R u108 (R u106 Z2260 106) 108),Z3932,(R u108 (R u106 Z2260 106) 108),(R u108 (R u106 Z2260 106) 108)⟩⟩,⟨⟨(R u16 Z796 16),Z2698,Z4107,(R u16 Z796 16)⟩,⟨Z1427,Z3292,Z1427,Z1427⟩,⟨(R u101 Z1895 101),Z3724,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u106 Z2372 106),Z3957,(R u106 Z2372 106),(R u106 Z2372 106)⟩⟩⟩,⟨⟨⟨(R Z404 u80 80),Z2541,(R u81 Z4002 81),(R Z404 u80 80)⟩,⟨(R (R Z1039 u82 82) u83 83),Z2859,Z4165,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1553,Z3328,Z1553,Z1553⟩,⟨Z2011,Z3861,Z2011,Z2011⟩⟩,⟨⟨Z528,Z2649,Z4033,Z528⟩,⟨Z1201,(R u58 (R u57 Z2951 57) 58),Z1201,Z1201⟩,⟨(R Z1653 u80 80),Z3521,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u106 Z2168 106) u122 122),Z3914,(R (R u106 Z2168 106) u122 122),(R (R u106 Z2168 106) u122 122)⟩⟩,⟨⟨(R Z773 u80 80),Z2675,Z4061,(R Z773 u80 80)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z3210 u122 122),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z1808,Z3658,Z1808,Z1808⟩,⟨(R u108 (R u106 Z2264 106) 108),Z3938,(R u108 (R u106 Z2264 106) 108),(R u108 (R u106 Z2264 106) 108)⟩⟩,⟨⟨Z896,Z2790,Z4129,Z896⟩,⟨Z1431,Z3297,Z1431,Z1431⟩,⟨(R u37 Z1910 37),Z3758,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2385,Z3963,Z2385,Z2385⟩⟩⟩,⟨⟨⟨Z462,(R (R Z2593 u82 82) u122 122),(R u81 Z4014 81),Z462⟩,⟨(R u21 Z1080 21),(R Z2885 u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1563,Z3341,Z1563,Z1563⟩,⟨Z2025,Z3866,Z2025,Z2025⟩⟩,⟨⟨Z544,Z2653,Z4041,Z544⟩,⟨Z1227,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z1227,Z1227⟩,⟨Z1712,Z3577,Z1712,Z1712⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),(R u81 Z3921 81),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z784 16),Z2682,Z4070,(R u16 Z784 16)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R Z1842 u44 44),Z3666,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2299 u41 41) u61 61),Z3943,(R (R Z2299 u41 41) u61 61),(R (R Z2299 u41 41) u61 61)⟩⟩,⟨⟨Z941,(R (R Z2804 u86 86) u117 117),Z4140,Z941⟩,⟨Z1435,Z3303,Z1435,Z1435⟩,⟨(R u101 Z1934 101),Z3789,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2392,Z3969,Z2392,Z2392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z2418,(R u81 Z3982 81),(R u1 Z103 1)⟩,⟨Z989,Z2837,Z4147,Z989⟩,⟨Z1446,Z3315,Z1446,Z1446⟩,⟨(R u37 Z1971 37),Z3825,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z2618 u49 49) u59 59),Z4022,(R u106 Z501 106)⟩,⟨(R u21 Z1144 21),Z2909,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1586,Z3439,Z1586,Z1586⟩,⟨Z2045,Z3886,Z2045,Z2045⟩⟩,⟨⟨(R u16 Z566 16),Z2659,Z4048,(R u16 Z566 16)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u121 Z3143 121),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3620,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u108 (R u106 Z2251 106) 108),Z3928,(R u108 (R u106 Z2251 106) 108),(R u108 (R u106 Z2251 106) 108)⟩⟩,⟨⟨(R u16 Z793 16),Z2689,Z4077,(R u16 Z793 16)⟩,⟨Z1423,(R Z3262 u123 123),Z1423,Z1423⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3716,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R Z2354 u42 42),Z3952,(R Z2354 u42 42),(R Z2354 u42 42)⟩⟩⟩,⟨⟨⟨Z162,(R u16 Z2444 16),(R u81 Z3994 81),Z162⟩,⟨(R Z1015 u28 28),(R (R Z2855 u87 87) u117 117),Z4162,(R Z1015 u28 28)⟩,⟨Z1542,Z3321,Z1542,Z1542⟩,⟨(R u101 Z1997 101),Z3854,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z519,(R (R (R Z2646 u83 83) u113 113) u123 123),Z4030,Z519⟩,⟨Z1195,(R u58 (R u57 Z2947 57) 58),Z1195,Z1195⟩,⟨Z1606,Z3500,Z1606,Z1606⟩,⟨(R u121 Z2102 121),Z3901,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z618,Z2666,Z4056,Z618⟩,⟨Z1358,(R Z3206 u122 122),Z1358,Z1358⟩,⟨Z1774,Z3645,Z1774,Z1774⟩,⟨(R u108 (R u106 Z2261 106) 108),Z3933,(R u108 (R u106 Z2261 106) 108),(R u108 (R u106 Z2261 106) 108)⟩⟩,⟨⟨(R u16 Z797 16),Z2753,Z4110,(R u16 Z797 16)⟩,⟨Z1428,Z3293,Z1428,Z1428⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3737,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨(R u106 Z2374 106),Z3958,(R u106 Z2374 106),(R u106 Z2374 106)⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z2589 u82 82) u113 113) u122 122),(R u81 Z4004 81),(R u1 Z408 1)⟩,⟨(R u21 Z1044 21),(R Z2880 u64 64),Z4166,(R u21 Z1044 21)⟩,⟨Z1557,Z3333,Z1557,Z1557⟩,⟨Z2017,Z3862,Z2017,Z2017⟩⟩,⟨⟨Z531,Z2650,Z4034,Z531⟩,⟨Z1202,(R u58 (R u57 Z2953 57) 58),Z1202,Z1202⟩,⟨(R Z1655 u80 80),Z3524,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2170,Z3917,Z2170,Z2170⟩⟩,⟨⟨(R u16 Z780 16),Z2676,Z4062,(R u16 Z780 16)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3211,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3661,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u108 (R u106 Z2265 106) 108),Z3939,(R u108 (R u106 Z2265 106) 108),(R u108 (R u106 Z2265 106) 108)⟩⟩,⟨⟨Z897,Z2793,Z4133,Z897⟩,⟨Z1432,Z3299,Z1432,Z1432⟩,⟨(R u37 Z1911 37),Z3762,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2387,Z3964,Z2387,Z2387⟩⟩⟩,⟨⟨⟨Z471,Z2594,(R u81 Z4016 81),Z471⟩,⟨(R u21 Z1083 21),Z2887,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1566,Z3352,Z1566,Z1566⟩,⟨Z2028,Z3868,Z2028,Z2028⟩⟩,⟨⟨Z548,Z2655,Z4042,Z548⟩,⟨Z1288,(R u108 Z3097 108),Z1288,Z1288⟩,⟨Z1728,Z3579,Z1728,Z1728⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z3922,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u16 Z787 16),Z2684,Z4071,(R u16 Z787 16)⟩,⟨(R (R Z1392 u83 83) u123 123),(R (R Z3236 u59 59) u64 64),(R (R Z1392 u83 83) u123 123),(R (R Z1392 u83 83) u123 123)⟩,⟨(R Z1843 u44 44),Z3668,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2329,Z3944,Z2329,Z2329⟩⟩,⟨⟨Z943,Z2806,Z4141,Z943⟩,⟨Z1437,Z3304,Z1437,Z1437⟩,⟨(R u101 Z1937 101),Z3811,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2394,Z3973,Z2394,Z2394⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881794 ok1881794)
