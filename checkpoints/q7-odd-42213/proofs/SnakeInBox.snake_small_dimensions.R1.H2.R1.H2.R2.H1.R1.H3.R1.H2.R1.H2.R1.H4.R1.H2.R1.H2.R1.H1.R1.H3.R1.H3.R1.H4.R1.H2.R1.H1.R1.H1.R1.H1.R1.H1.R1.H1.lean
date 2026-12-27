import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3506553) (lf 141838207991812) (lf 141838207991812)) (lf 95119098552453) (lf 15369543813) (lf 9150634525732254580904)) (node (node (lf 110512261111941) (lf 131953610063926) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 5436465167) (lf 1126035161941164210)) (node (lf 47830433718291) (lf 1482805) (lf 1108007568553951382) (lf 3514795)) (node (lf 51129237020685) (lf 33538661785629) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 127007083520135) (lf 1135039063399170220)) (node (node (lf 96216999387271) (lf 136352864600136) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 53331750412305) (lf 16712130743)) (node (lf 118207768879251) (lf 30239992635415) (lf 6376087635) (lf 3490073)) (node (lf 86441664369572614550765582) (lf 139101174472861) (lf 9076870068535266394310) (lf 3473751))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 128106595147913) (lf 132507191877809)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 132506252353737) (lf 2072701)) (node (lf 7896026205551422750854) (lf 31339772813353) (lf 123710025195735) (lf 3522857)) (node (lf 35736342700049) (lf 106115691307167) (lf 57731273269289) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 792726454291169416) (lf 7315529805) (lf 1007699)) (node (lf 10182836931262867980292) (lf 132504104607913) (lf 14094467220) (lf 8120967233)) (node (lf 87971199107220) (lf 66524279021593) (lf 15101313184) (lf 3359031)) (node (lf 106113677861009) (lf 106115624206496) (lf 132506789404841) (lf 3309933)))) (node (node (node (node (lf 9798992004) (lf 3391869) (lf 9798992004) (lf 9798992004)) (lf 125905424130181) (lf 56630687899719) (lf 68726792429613)) (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 7449862223) (lf 8389566565)) (node (lf 30238247673863) (lf 93091568025198314593337380) (lf 53332287348809) (lf 3244301)) (node (lf 103914654638229) (lf 95509714830349899516968988) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 127008023044231) (lf 62129856897071)) (node (node (lf 96217938911367) (lf 125358687682646) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 62127843385361) (lf 2039929)) (node (lf 100615582834823) (lf 93696104730989123407855638) (lf 14967070875) (lf 3522845)) (node (lf 8191210140627843072142) (lf 7084401006900703232156) (lf 9076870068535266164902) (lf 3391835))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (lf 1035927981531652230) (lf 1044945627757707400) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 8855378520966094717072) (lf 139105000063164)) (node (lf 18143619751945) (lf 35737953558553) (lf 123710025097375) (lf 3309867)) (node (lf 123705863954589) (lf 860289795624386718) (lf 66527500738633) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 7315628109) (lf 679987)) (node (lf 10537345173) (lf 8855234388183685070992) (lf 48934106488855) (lf 3187075)) (node (lf 32437673615379) (lf 12819341499) (lf 6913040483) (lf 3522871)) (node (lf 7084274890716363292816) (lf 55530236715013) (lf 136905372803301) (lf 3244399)))) (node (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (lf 125906229436549) (lf 56630687883271) (lf 132507057823917)) (node (node (lf 9887797121270329483268) (lf 131954281152576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 14027448463) (lf 8121147495)) (node (lf 47832446984211) (lf 93091568025198314593222676) (lf 48934106505241) (lf 3326223)) (node (lf 846763051944411276) (lf 103916399665309) (lf 57731273252903) (lf 3490121))) (node (node (node (lf 1543577607) (lf 1245208) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 1646665) (lf 132507191861423)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 132506252353743) (lf 2040054)) (node (lf 118208171532435) (lf 135801968320663) (lf 53332555702301) (lf 3162407)) (node (lf 35736342749213) (lf 34638576148511) (lf 66527500755045) (lf 3211615))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 26940786647049) (lf 745549) (lf 958563)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 6107586579) (lf 8389599345)) (node (lf 84628054252200188107210772) (lf 35737953542185) (lf 1843297) (lf 3244337)) (node (lf 106113677910161) (lf 106115691421873) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 136351522422836) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 15906480325) (lf 2023635)) (node (lf 99516339626117) (lf 3557187603) (lf 103367511432038939215151126) (lf 3260675)) (node (lf 102815008792731) (lf 12550824091) (lf 1876069) (lf 3162431)) (node (lf 29140078370853) (lf 13758963909) (lf 136904835899561) (lf 3359091)))) (node (node (node (node (lf 9463472261) (lf 117657408552976) (lf 9463472261) (lf 9463472261)) (lf 1026919682362613892) (lf 127007486189767) (lf 139104127590605)) (node (node (lf 17043571204103) (lf 117661166649416) (lf 17043571204103) (lf 17043571204103)) (lf 1433647) (lf 14966972559) (lf 7986798647)) (node (lf 47832446984199) (lf 99517749035156) (lf 66526426767385) (lf 3277079)) (node (lf 34636696870935) (lf 106115557138589) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 99135754527523827993837576) (lf 7584211053)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 132505178579145) (lf 16980599003)) (node (lf 118209782210711) (lf 1107986125593821334) (lf 52232909938719) (lf 3375401)) (node (lf 53328528793625) (lf 106115691405495) (lf 62129454243913) (lf 3342687))) (node (node (node (lf 40133852209159) (lf 109962437656616) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826477860678565896) (lf 1794253) (lf 974947)) (node (node (lf 15944596496389) (lf 2064508) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 14698602707) (lf 8389533761)) (node (lf 88520954929301) (lf 66524279119913) (lf 6510321745) (lf 3391797)) (node (lf 123705863938201) (lf 869299194305052832) (lf 136904835916005) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 1695823) (lf 2056371)) (node (lf 6641530511650192507012) (lf 12550840499) (lf 122609976533143) (lf 3350935)) (node (lf 981871590655615122) (lf 33539064504349) (lf 107598678058756990325784612) (lf 3375425)) (node (lf 55528894341157) (lf 13490495621) (lf 132506789159081) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 1026932878649892996) (lf 1941613)) (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 6375989319) (lf 8389599349)) (node (lf 17044108140551) (lf 33538661834789) (lf 1108003719927611542) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 68723570810925) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 127008023109831) (lf 1135037413527748780)) (node (node (lf 113809185431687) (lf 138551887888456) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 53331750395921) (lf 16577781975)) (node (lf 87421443301511) (lf 34638307581975) (lf 6376087579) (lf 3522841)) (node (lf 87421577519247) (lf 139100905971885) (lf 9076870068535266394278) (lf 3490135))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 1044949476249747652) (lf 1085498367919587536)) (node (node (lf 1812111379) (lf 136354743648356) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 123709085524113) (lf 114852565098911132447113276)) (node (lf 1253401) (lf 31339772813337) (lf 123710025195679) (lf 3162411)) (node (lf 53328528744465) (lf 105015911309471) (lf 66528037642341) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 5436448781) (lf 1007667)) (node (lf 10268876947) (lf 132503030800529) (lf 14094467220) (lf 7584096321)) (node (lf 84122707067016) (lf 4228358203) (lf 123709957996704) (lf 3408183)) (node (lf 123705863905425) (lf 106115489988768) (lf 136904835915977) (lf 3342701)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 47833655336967) (lf 13429788193594314162220)) (node (node (lf 7379454313395251101828) (lf 123158187999296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 14027448519) (lf 8389566517)) (node (lf 47830433718279) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3162383)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 963883583378350214) (lf 1648379043718479918)) (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 101553901283135817486237712) (lf 113643491687329514818043960)) (node (lf 118207768879239) (lf 93696104703966975552176150) (lf 16846119067) (lf 3359007)) (node (lf 8191210140077751713934) (lf 9298010295745849426076) (lf 9076870067985174806694) (lf 3539291))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1044949476249747592) (lf 1085498367650955440)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 1728595) (lf 16980590780)) (node (lf 31338296188949) (lf 31339772715033) (lf 122610245099679) (lf 3326251)) (node (lf 88521357598865) (lf 1581121) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 84122371432583) (lf 105565196386356) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915941000) (lf 14027432133) (lf 111830139851395718072385586)) (node (lf 99516071190661) (lf 1466419) (lf 52232641372183) (lf 3195139)) (node (lf 50031738740763) (lf 12685107379) (lf 194620404039779) (lf 3440955)) (node (lf 8264866511433774596240) (lf 55530505150469) (lf 132506789388489) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 12027736546106405347334) (lf 139104396091597)) (node (node (lf 9887797121271134789636) (lf 136352327729216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12684992653) (lf 14966972615) (lf 8121147479)) (node (lf 30238650327047) (lf 103915996881045) (lf 66526426882073) (lf 3522833)) (node (lf 846764701413179532) (lf 139100906021045) (lf 108203214782563847118798918) (lf 3162443))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 40136939708425) (lf 131407143362735)) (node (node (lf 44533509398543) (lf 125359358771296) (lf 44533509398543) (lf 44533509398543)) (lf 16040452263) (lf 123709085573265) (lf 16712122600)) (node (lf 118209782145171) (lf 855784546461073558) (lf 12839492372788972978204) (lf 3211559)) (node (lf 53328528793629) (lf 34638307647519) (lf 57731273498697) (lf 3244383))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 745551) (lf 958547)) (node (node (lf 15944596496403) (lf 1966192) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 1761491) (lf 8389599329)) (node (lf 84628054252196339615170568) (lf 35737953542169) (lf 6510338141) (lf 3260721)) (node (lf 123705863954577) (lf 106115691421857) (lf 62129453998121) (lf 3408231))) (node (node (node (lf 110511187370119) (lf 1474612) (lf 110511187370119) (lf 110511187370119)) (lf 163831125229612) (lf 13758931085) (lf 2023603)) (node (lf 10537312389) (lf 3959873587) (lf 103367511405016791359471638) (lf 3285391)) (node (lf 120407194837147) (lf 16845856923) (lf 59930162274341) (lf 3244351)) (node (lf 29139809902597) (lf 125907840344261) (lf 128108474212521) (lf 3539315)))) (node (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 113812943986823) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 125357748158536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719399) (lf 8781650092566125265038) (lf 7986667575)) (node (lf 84023517438318590189256710) (lf 846776247694688404) (lf 1794139) (lf 3375385)) (node (lf 86441664234464075638292494) (lf 139101174472885) (lf 131407277777095) (lf 3178833))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 99135754527527676485877768) (lf 7584211025)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 132506252353741) (lf 16980598971)) (node (lf 118209782145159) (lf 1107989974220062870) (lf 52232641437727) (lf 3408169)) (node (lf 18143888220177) (lf 106115691405471) (lf 62129454243881) (lf 3408225))) (node (node (node (lf 40134925950983) (lf 117659019165736) (lf 40134925950983) (lf 40134925950983)) (lf 97318121808009) (lf 1794255) (lf 974931)) (node (lf 29139004497941) (lf 132504104607917) (lf 14430134419) (lf 8389402689)) (node (lf 88520954929289) (lf 66524279119897) (lf 106389051217826615441096736) (lf 3473717)) (node (lf 106113677893777) (lf 106115624304816) (lf 128108608659657) (lf 3195245))) (node (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 12483674284) (lf 5436465223) (lf 1859795)) (node (lf 1237015) (lf 12148170899) (lf 135804653068439) (lf 3391749)) (node (lf 981886983818403986) (lf 68723570860085) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 55528894275589) (lf 125907571875973) (lf 136904835670185) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 1630279) (lf 68727060930661)) (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 7449731143) (lf 8121131109)) (node (lf 30238650343447) (lf 33538661834773) (lf 1108007568553853078) (lf 3358983)) (node (lf 85837127663781805736230924) (lf 68723570810909) (lf 1062977070778040516) (lf 3293509))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 118211393151111) (lf 1957999)) (node (node (lf 96217938927759) (lf 1638472) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 62128917192777) (lf 16577781943)) (node (lf 100615985504407) (lf 93694038668630720082395158) (lf 104576584825608357357961242) (lf 3244315)) (node (lf 7010483411371519295630) (lf 139100905971869) (lf 8781695141208057757862) (lf 3539287))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 936859236700815496) (lf 1085498367919587504)) (node (node (lf 5570207763) (lf 138553766936676) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 132505178546321) (lf 139105067180221)) (node (lf 18143619768341) (lf 66524279136309) (lf 123710025162959) (lf 3244331)) (node (lf 88521357631633) (lf 105015642808479) (lf 62129454227529) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 136350717116456) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 6241755205) (lf 811091)) (node (lf 10537312403) (lf 132504104607889) (lf 1605780) (lf 1729450434148171840)) (node (lf 87971199107208) (lf 4228341787) (lf 123709957996704) (lf 3473719)) (node (lf 123708011454617) (lf 1613893) (lf 136904835915945) (lf 3162479)))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 56629748359175) (lf 139104396091621)) (node (node (lf 7379454317793297612932) (lf 125357211287616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992677) (lf 14966989007) (lf 7852564533)) (node (lf 47832447000599) (lf 93091568007182266614972436) (lf 53332287348761) (lf 3244303)) (node (lf 846764701413228692) (lf 106115557187741) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012546469894) (lf 1035941177416278150) (lf 132507192058063)) (node (node (lf 783713206245908614) (lf 131955757547606) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040468655) (lf 123709085573321) (lf 16712122600)) (node (lf 118209782161559) (lf 93696104730989123407757334) (lf 1126021967331868826) (lf 3522847)) (node (lf 1318945) (lf 1564735) (lf 1908841) (lf 3277149))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 1044949476249731208) (lf 1085497268139327664)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 6107619411) (lf 139105000063164)) (node (lf 84626873552489231146975240) (lf 66524279136297) (lf 1008928926708908190) (lf 3178801)) (node (lf 106113677910169) (lf 4362592317) (lf 57731139051561) (lf 3506533))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 15906513101) (lf 2056439)) (node (lf 10268876933) (lf 3691421747) (lf 103367511432038939215151174) (lf 3227907)) (node (lf 10404369013426366930962) (lf 12685107355) (lf 15504023779) (lf 3244349)) (node (lf 8265006124671624773776) (lf 1459208065542299652) (lf 132506789388457) (lf 3342703)))) (node (node (node (node (lf 4630683653) (lf 100065222246416) (lf 4630683653) (lf 4630683653)) (lf 1026919682631073957) (lf 12027736550504854511622) (lf 139104396091565)) (node (node (lf 918828891648401540) (lf 138551351017536) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 16040714439) (lf 8121147447)) (node (lf 47830836371463) (lf 103366241173668) (lf 66526963769417) (lf 3391763)) (node (lf 1302559) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3195211))) (node (node (node (lf 4764803079) (lf 92369446043676) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 57729259986953) (lf 131407076245678)) (node (node (lf 82209907356971112272592904) (lf 126458870415456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819226767) (lf 132505178595473) (lf 2040040)) (node (lf 100615985488007) (lf 1107989974220161190) (lf 1826911) (lf 3227943)) (node (lf 18144022437905) (lf 11732417495893935570990) (lf 57731273498665) (lf 3277151))) (node (node (node (lf 22541129293831) (lf 138549069316126) (lf 22541129293831) (lf 22541129293831)) (lf 89464347826474012186542088) (lf 181425459019852) (lf 958515)) (node (node (lf 29138736029715) (lf 138555109113976) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 1794259) (lf 8389599297)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 6510338129) (lf 3326257)) (node (lf 123708011454623) (lf 106115691323553) (lf 66527500509225) (lf 3457383))) (node (node (node (lf 110512261111943) (lf 105565330604086) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 15906480269) (lf 2056419)) (node (lf 12147990677) (lf 3691405331) (lf 103367511432038939215052822) (lf 3293443)) (node (lf 120409073901723) (lf 9224227824150620029082) (lf 107598678076773038304280644) (lf 3277119)) (node (lf 55528894308389) (lf 112713432342661) (lf 136905372803273) (lf 3252619)))) (node (node (node (node (lf 11074084997) (lf 1179664) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 127008023060679) (lf 139104127393965)) (node (node (lf 9961593105864873598982) (lf 126457259802696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228259887) (lf 1712209) (lf 16712130791)) (node (lf 87421443301523) (lf 103366241058964) (lf 8255152219) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 106115557073053) (lf 128108608413863) (lf 3244369))) (node (node (node (lf 79187223900077411688054791) (lf 117658213859356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127004935774343) (lf 99135754527527676485861384) (lf 7584210993)) (node (node (lf 7674638256168252850312) (lf 1835104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 123709085556881) (lf 16846119099)) (node (lf 6715326495144419672198) (lf 9076653868811560468630) (lf 12913153249393756454942) (lf 3457321)) (node (lf 35736342732825) (lf 106115691372719) (lf 66527500755017) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289445) (lf 14631420108) (lf 974899)) (node (lf 29138736029701) (lf 132503030833297) (lf 1720516) (lf 8121098337)) (node (lf 88520954912905) (lf 66524816023593) (lf 15101313232) (lf 3506485)) (node (lf 123705863938193) (lf 106115624304800) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 6376005711) (lf 1859763)) (node (lf 17044108140563) (lf 12550856883) (lf 1108007568553951430) (lf 3416479)) (node (lf 981886983952621714) (lf 35738221977629) (lf 130307766132933) (lf 3547567)) (node (lf 10773348923201055662084) (lf 15369609413) (lf 9150666052579048063176) (lf 3449251))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 56630151028807) (lf 68726792429645)) (node (node (lf 6198790635083801870468) (lf 1490998) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 5302181903) (lf 8121131061)) (node (lf 47830836387863) (lf 93089501971846011145191444) (lf 9076798001593970114710) (lf 3383707)) (node (lf 88521223397525) (lf 95509714830349899919687724) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 127007486173319) (lf 62129856897103)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 53331750363153) (lf 16577650871)) (node (lf 118208171548823) (lf 93696104730989123407855654) (lf 16846151899) (lf 3391773)) (node (lf 8191210140627843104918) (lf 139100905906333) (lf 9076843046387410583718) (lf 3359067))) (node (node (node (lf 10134610055) (lf 1277980) (lf 10134610055) (lf 10134610055)) (lf 1035923583082487942) (lf 8560226109437932765320) (lf 8892402629997261095088)) (node (node (lf 82814444134824463330082835) (lf 1867876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695639569) (lf 132506252353681) (lf 16980590828)) (node (lf 13745439023113) (lf 35737953558569) (lf 123710025162911) (lf 3260715)) (node (lf 106113677910173) (lf 864796144299262110) (lf 62129454227497) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 1376296) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 7315497029) (lf 811059)) (node (lf 12147925139) (lf 7084346957107568115856) (lf 1761367) (lf 3162371)) (node (lf 87971199090824) (lf 94905178124558541550665754) (lf 15101198496) (lf 3506487)) (node (lf 123708011454609) (lf 55530505183301) (lf 128108608430249) (lf 3211631)))) (node (node (node (node (lf 4630585349) (lf 3178881) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 56630687948871) (lf 132507057823949)) (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 16040730831) (lf 2023543)) (node (lf 30238650327059) (lf 93091568025196665124454420) (lf 66526426882121) (lf 3260687)) (node (lf 846764701413228684) (lf 139101174472891) (lf 1892455) (lf 3457353))) (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 10847144907794660253702) (lf 1035945575865442438) (lf 132507192058031)) (node (node (lf 927837191354310790) (lf 136353804124246) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 132505178595529) (lf 16712122600)) (node (lf 100615985488019) (lf 105015642742935) (lf 53332555816989) (lf 3227941)) (node (lf 18144022470681) (lf 35738356211743) (lf 62129454243941) (lf 3162463))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 647245) (lf 974965)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 5839151123) (lf 16980476092)) (node (lf 84628054144109948558278664) (lf 66524279136281) (lf 1004422578034032798) (lf 3211569)) (node (lf 123705863954585) (lf 96716463925156082222497824) (lf 66528037642313) (lf 3539301))) (node (node (node (lf 110510650499207) (lf 125356405981236) (lf 110510650499207) (lf 110510650499207)) (lf 483373) (lf 14027432077) (lf 2023651)) (node (lf 12147957909) (lf 3959857203) (lf 103366625961301253300994070) (lf 3252619)) (node (lf 10404369013426501148690) (lf 12819325083) (lf 15436906723) (lf 3326269)) (node (lf 1351717) (lf 1459221259950268420) (lf 136904835899593) (lf 3482023)))) (node (node (node (node (lf 78582687194285503361908741) (lf 105562780467216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284316102788) (lf 118211393167559) (lf 132507057627309)) (node (node (lf 918828892453707908) (lf 1572928) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 16040845519) (lf 7986798679)) (node (lf 47832447049751) (lf 103366241173652) (lf 66526963769369) (lf 3277077)) (node (lf 52231030448159) (lf 106115557138605) (lf 108203214755541699262988326) (lf 3244363))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 99135754527527676485877828) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 123709085556937) (lf 8255135803)) (node (lf 118208171532423) (lf 1107989974220161174) (lf 53332690001951) (lf 3309863)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 1294366) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678582280) (lf 1695949) (lf 1007735)) (node (node (lf 29139004465171) (lf 2031736) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 1728659) (lf 8389533793)) (node (lf 84628054252200188107194376) (lf 31339638497305) (lf 6510338081) (lf 3375413)) (node (lf 106113677893785) (lf 106115557105825) (lf 132506789404901) (lf 3539303))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 1062963875027648652) (lf 2056403)) (node (lf 12147925125) (lf 12282405043) (lf 103367511432038389123694614) (lf 3326211)) (node (lf 837756402579759250) (lf 1548349) (lf 107598678076773038304280612) (lf 3350935)) (node (lf 55528088969221) (lf 15369576645) (lf 136905372803241) (lf 3375481)))) (node (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 118210990497927) (lf 1080994217999302828)) (node (node (lf 87420906365063) (lf 131954818023496) (lf 87420906365063) (lf 87420906365063)) (lf 3288719375) (lf 53331750412361) (lf 16712130775)) (node (lf 100615582834835) (lf 1499191) (lf 6241869851) (lf 3473689)) (node (lf 86441664369572614550798350) (lf 139101174472877) (lf 131407143526599) (lf 3359063))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 110514274869385) (lf 7584194609)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 132505178579089) (lf 138555311210682)) (node (lf 7895918115861830975622) (lf 35737953558581) (lf 12913148743045081579550) (lf 3506473)) (node (lf 53328528777241) (lf 106115691372703) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289417) (lf 5436448837) (lf 1007715)) (node (lf 29139004465157) (lf 106114751733905) (lf 1720468) (lf 8121098305)) (node (lf 720660063086346376) (lf 66524816023577) (lf 123709957996704) (lf 3522869)) (node (lf 123708011454621) (lf 869299194305052832) (lf 132506789404873) (lf 3260781))) (node (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 7449747535) (lf 1728691)) (node (lf 30238247673875) (lf 12282388627) (lf 999917328870719638) (lf 3482023)) (node (lf 1286173) (lf 68723839311925) (lf 130307766132901) (lf 3178821)) (node (lf 99517413531813) (lf 13758931077) (lf 8855486620552901755048) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcce19986730675 0x1f2219dc2f7066d 0x196c27747c99016 0x1c1c3cf84ef89ea) (w 0x25227ac1550e36 0x143427748db88e6 0x20343cf48dd8a6e 0x165c333832a8f3f)) (q (w 0x1bfc38087d50ece 0x89427787a10f46 0x1bfe34d84090b82 0x1c6c380c80d0ec1) (w 0x237e17681510652 0x168a404c80b1011 0x2e2470c6730cfa 0x28e22e80970146))) (q (q (w 0x137c30680290805 0x135435c86c709ba 0x61c065817691c7 0x13c43cf871a830f) (w 0x197433484f091cb 0x23a633b84de91cf 0xbb419448eb8d8e 0x48c00448ed822e)) (q (w 0x19c428248ef823a 0x151420b84ff89fe 0x3dc1fc84e08a0b 0x23ce06d830a91e3) (w 0x19a4329835306fa 0x237608388dc86a7 0x9ea47ac66d0d8d 0x59247bc3bb0782)))) (q (q (q (w 0x15a42c948f9839a 0x1c9e405872691f7 0x236247ec0ef09bd 0x23fe358866d0d92) (w 0x1ad445285f511a5 0x240e40387949203 0x1eb63d687eb0fbd 0x19aa3efc4c10ab9)) (q (w 0x1ab23f8c7070fe2 0x1e822f1c69d0bc6 0x1d5a3d0c7d50fde 0x17ec35a49058e02) (w 0x241e2f985848bf7 0x1efa484c3450619 0x1d6418647bf8f82 0x1074281490b8dfa))) (q (q (w 0x243e1f884dc921b 0x1c3a488c41f09fd 0x1c043bc46f38de6 0x244e2fa86b48e1f) (w 0xc9a48ac2d504f5 0x13042b349178ec2 0x242617689089233 0xc1e1888655060d)) (q (w 0x1b3a188c69f1161 0x19e4364491b8c1a 0x21cc1cd86ce923b 0x24860778872923f) (w 0xce2491c69f0d61 0x1a8435849258472 0x39c17d8316924f 0x24ae07380089253))))) (q (q (q (q (w 0x22496c2e107b5 0xe6c365492f883e 0x9cc37c874a9263 0x1d6440587f88e97) (w 0x24d626984de9267 0xefc49bc2390665 0x24ee33385789273 0x9ea49ec3a50d95)) (q (w 0x11ac225493f8d76 0xa1c13d49418892 0x251640587589287 0x1d724a3c6130d9d) (w 0x107c28149498f82 0x8cc199494b8cda 0x253e30186ce929b 0x57a3fdc7fd0ff5))) (q (q (w 0x20343e8415f83b2 0xce24a8c7c70ffb 0x165a4a9c6710cfe 0xbac19c495192a2) (w 0x1d263a4827292ab 0x255e1b482af0791 0x179e2f3823d04d1 0x190a4acc4950c69)) (q (w 0xb5c326495b88e2 0x19b4365495d8c2a 0xca437e876292bf 0x24241a282ed0eb2) (w 0x2237ec6950d0e 0x13ba4b0c129023e 0xb8413449638a16 0x258444349658bf2)))) (q (q (q (w 0x25a607b892a92cf 0xf624b5c4d30a01 0x1ab24b6c2af0552 0x1cea2cec59d0d3a) (w 0x25be12987591016 0x1bb24b8c3f70b11 0x43a289738fea 0x1624148862092eb)) (q (w 0xe8c13d49778b0a 0x25cc3cb43938726 0xc224b9c4550002 0xbdc18c497985da) (w 0x25f6176832692f7 0xe561ca83a704f5 0x9ea1d3c6f90ded 0xc6418b83c3051a))) (q (q (w 0x1e8a37bc2f70676 0x1e8e3b386f98f82 0x9ea4bfc1f504a5 0xee41ee498185fa) (w 0x192c14586429307 0x261e3d184ee930b 0x188a476c69b11d9 0xcaa4c2c643130a)) (q (w 0x1f043c847a38f46 0x1c8e38187228f23 0xf8c1f0839d11ed 0x1bb40004989838e) (w 0x1c1c48b46ed8dde 0x245e031881c8ddf 0x262e15782a907b5 0x1914325846d0c45)))))) (q (q (q (q (q (w 0x263e0318154931b 0x26461208981066d 0x1d024c9c2f70629 0x1c0c3b447418e06) (w 0x265611b827a8ed3 0xf62381c7030ebd 0x25d4139475f85be 0x1d163a2827292eb)) (q (w 0x10e24cbc667064d 0x1e5c22a499980d2 0x266e1c5827a8f2f 0x1d663ac880b0e39) (w 0x1f243c6499d82ae 0x267e3e4873a8f1b 0xc5a046c01d0119 0x1fbc3c749a1851a))) (q (q (w 0xc6a4d1c71f0f1f 0x186c2c349a585d6 0x1ba43738000934f 0x1ba63f7873c8dcf) (w 0x1e8c279473d8e3e 0x26a60e883d88f47 0xc924d5c2fd06e9 0x212a192c32d0cba)) (q (w 0x17c0ab432d820e 0x26be176832a935b 0x224d8c4010b11 0x3740ab49b38056) (w 0x7d42e68254936b 0x1c1c3b0832a936f 0x1c844a4830a8e0f 0x552327c64f0ec3)))) (q (q (q (w 0x100427249499346 0x26ee06884e29373 0x1a024dec069136d 0x1ce24dfc4d705fe) (w 0x1a6c3d149c1901a 0x270e06881608f47 0xdc61b983710d01 0x14fc22a89030f61)) (q (w 0x271604281669207 0xc2a4cdc3971335 0xf9427249c7920a 0x272e3a082529393) (w 0x15da4e6c4d309c1 0x19124e7c30d0cce 0x2ba4e8c64b08da 0xd2c44342b18562))) (q (q (w 0x19942c949d3924e 0xb3c4cd49d589e6 0x1ad24ebc3e107ba 0x19c426e49d98bd2) (w 0x19e4143831493b7 0x137a4eec28b0d92 0x249c44349df81ce 0x278e1b088d693c3)) (q (w 0x278a4f2c3f709b9 0x177435749e393a6 0x1a7435845dd8d3a 0x14001813e93cf) (w 0x27a62a284fc827f 0x27ae26c854109f9 0x1a9c09984db0a05 0x27be269850293db))))) (q (q (q (q (w 0x5ea4f8c1330011 0xe7413d49f389aa 0x201c3c0438d871a 0x1e062f786b2873b) (w 0x9dc17c82170629 0x27de49388d693eb 0x53e21d89a3029d 0x268e02780510671)) (q (w 0xcdc4fcc2af048d 0x5924fdc67f12a6 0x268c4fc49fd8086 0x4b42818339066e) (w 0x59c00e831893f3 0x3bc0b049ff81d6 0xf8c1de838c9403 0xe344c14a0387c2))) (q (q (w 0x280c16d82d104f6 0x281607783189307 0x221a503c4b70acd 0xb6c47b4a098d42) (w 0x1f52505c3dd07c6 0x160427047d58fde 0xc6418b828d042e 0x79449089ff0496)) (q (w 0x1592506c6730ce2 0x28344394a0f8962 0x20c435a8a090682 0x1592504c89713c6) (w 0x15142b24a0d8a8e 0x15042b04a118962 0x1f464e087d09427 0x2706443834110e5)))) (q (q (q (w 0x1f2a504ca090d61 0x6c0b047cb8fde 0x7c27047ef82ca 0x285e0768167142b) (w 0x286634e85d90d65 0xc5a50dc0ef062d 0xb6c13d4a1d8cf2 0xf741f183b9077a)) (q (w 0x28861208334943f 0x20c2511c3b904f5 0x1344fe49e393c6 0x17542df889c93fb) (w 0x289e0f28160944b 0x250a514c60d0d91 0x1142d349438556 0xc7417c89429457))) (q (q (w 0x28024a1c3e3062e 0xbdc4ff896103ca 0x3bc270496183ca 0x28b61e483d89403) (w 0x159a517c3e50879 0x13043254a3188da 0xe9c0004a338bd6 0xf2c50488d6874f)) (q (w 0x28de2a084fe946b 0x221a51cc2d11335 0x25864b08a35069a 0x28d62e885cb1181) (w 0xf8c1f083bd1335 0x234c163881c9477 0x16062c08216947b 0xf1a04fc09f0179))))))) (q (q (q (q (q (q (w 0xacc19a43c786d2 0xcec1578338947f 0x18343634a4185ee 0x1aec520827a9487) (w 0x15a42ca4a458cda 0x29263528a20948f 0xf1e19d8a41078d 0xc62525c67111f9)) (q (w 0xd7444b49a19342 0x5021aec96111ae 0x1ac24b0c0050006 0x28241ae4a4d92be) (w 0x293c1a38886949f 0xd1e1ae86b10d42 0xcca1aec77d0ef5 0x8c0c9477b8552))) (q (q (w 0x29462b48596949f 0x1bdc1e34a538812 0xf1e17b83171482 0x278a37bc69714a5) (w 0xfdc10b4347868e 0x290618c84e113c7 0xf82529c5111141 0xcd252ac1d511ee)) (q (w 0xd1c4394a57809a 0x9ea52dc35914b3 0xeaa52ec39f071e 0xf8252fc27504f2) (w 0x235a3bdc3bd0ef6 0x19c450b4a5b94b6 0x298620484ec942f 0x1cb252dc92714b5)))) (q (q (q (w 0xd34434472d8efa 0xd04441486990e2 0x2822434c86906b2 0x296c1a3886906a2) (w 0x1a4c46b434794b2 0x21c636f88d290d3 0x282636a86df11a1 0x29662ea85d1113d)) (q (w 0x28ee51d8a39143d 0x296e1cb82db07c5 0x298e36386750b15 0x250e1cd894307b9) (w 0x85a532c6d111b1 0x236a533c023051e 0x12415848db804a 0xac6350833a8093))) (q (q (w 0x1aba534c69f0d59 0x1a1c4844a6b8d42 0x24e609a89389213 0x1bda2f3c0750bcd) (w 0xe8c4ee46f78b66 0x2646352899093bb 0x24fdc67113f5 0x1bac00046f58dea)) (q (w 0x637880008dd7 0xf200bc6fb002d 0x1c54063403d8e0a 0x1bc63a18272818f) (w 0xd9a139c74704e5 0x1e4c22a43678ed6 0x1c163ca84548df7 0x149222ac79908a9))))) (q (q (q (q (w 0x1ea429247158f4e 0x14963d585248e87 0x19aa2b5c7c50ad5 0x2034395466b8fe6) (w 0xf6406803c8e57 0x5a38ac80d0e29 0x202c06340179016 0x1d0e4058742818f)) (q (w 0x1ca2390c7c10e41 0x1df438947298efa 0x1d1e40287708e27 0x1cc2385c8050e15) (w 0x20143d74731900a 0x1dc640287e48ed7 0x1bea378c8050de1 0x201c3ed46fb900a))) (q (q (w 0x1bae40386ea8efb 0x1cba382c8070e09 0x1fd439a472f8fea 0x1e0e3fa87828e6b) (w 0x15aa3c4c7f50f11 0x1fac3a9456b8fea 0x63f580008ea7 0x1e12139c7eb04e5)) (q (w 0x1edc37a47858f6e 0x1c463bb87108deb 0x1d523b7c7770edd 0x264419947558eee) (w 0x1e4e22c88e28eef 0x28a3cac6a713f1 0x7d44e740a38006 0x23b438783ce8f33)))) (q (q (q (w 0x7d42bd470f875e 0x7d449d83088f4f 0x17542e5889a8f53 0xbc417789748f57) (w 0xc1c18581f30f5f 0x17ac1fb844c8f6f 0x1f243d447c18982 0x11323d4c68d128a)) (q (w 0x1f162f584c107f6 0x1f6e1d781170651 0x8ec3f2c6a50b4d 0x187c14a86ca8fd7) (w 0x1fd6499830a8fe7 0x22402c3e509c1 0x202e071880781da 0x203626085f90895))) (q (q (w 0x13bc267840b0dd9 0x81418c48e389e2 0x231c2e188d29323 0x22942e488c6939f) (w 0x170c2e7889a93f3 0x21f42e4887694db 0x1b5636a88d894df 0x254c538c2390011)) (q (w 0x1fce3f986c694e7 0x231634186851189 0x2253ac4b10ab9 0x21ba53bc8fd09ae) (w 0x1c3a437c6850d0e 0x23b2387c37d067e 0xebc19f82ed138e 0x1d6c3e5857694f3)))))) (q (q (q (q (q (w 0xb3c16c8a2294f7 0xf82511c3e307ba 0x29741678a7d877a 0xbac1944a239446) (w 0xaac15a80b694ff 0x2a0e01383149503 0xaac13d89f505f2 0x250c1f183dd13ba)) (q (w 0x1b2c145893e9287 0x89c4ba493f8d9e 0xe6c4a149f58442 0x9c14882169287) (w 0x1b2c33c8315062e 0xb3c13d4a858d9e 0x3fc37642d985b2 0x2a2633b8502950f))) (q (q (w 0x25ca545c225148d 0x29fc18d4a8d81fe 0xe9a0a2c0d1028a 0xbd41944a7f8212) (w 0xcda548c0ff151f 0x1a9c17b8139077e 0x2a4e37487fe8273 0x2a562e885c71185)) (q (w 0x2a5e44383bf10ad 0x2a6642381db1039 0x1b2a54dc6690651 0x438b4a9d8d76) (w 0x2a862398096953f 0xfb2495c41f1255 0x1a142ba857703ee 0x205c0e288389547)))) (q (q (q (w 0x205e0158402838b 0x134c552c0f509bd 0x2aa607b8008954f 0x2aae07f80d302a1) (w 0x1bd2556c2250b2d 0x1b7446b4aaf81a6 0x2ace111832a9563 0x2ad602b810302a9)) (q (w 0xca2543c109150d 0x4dc4884ab7820a 0x55406c8a7e9223 0x26ea53fc1571556) (w 0x18142ba4aab87ca 0x2dc0d1818a9573 0xedc13987748347 0x34426f4abb86c6))) (q (q (w 0x2afe1d683de957b 0x138c23980250805 0x20e2560c0f50326 0x27c241cc4d3154a) (w 0x3440ab49f18276 0x55401b82549587 0x2b163a0872300ae 0x1d3a563c13910a9)) (q (w 0x2b26164860b0efa 0x182a565c28508c2 0x1184566c6fb0fb2 0x17412a4acf850a) (w 0xb241f6829b15a3 0x1f8c3f087550f0a 0xa142b984670c16 0x1d5647b83de8ae7))))) (q (q (q (q (w 0x1d32566c2851599 0x15ea569c2c90de2 0x9341934ad5802a 0x1da42ba857b0cce) (w 0x2b5e3fc87c91006 0x1e1a56cc2850c15 0x5456dc3ed074e 0x2b7e17b831695bb)) (q (w 0x2b862698aa5108d 0x29fe30587e314fe 0x1da40aa824f0655 0x540ab4ae38e46) (w 0x7dc02e857b15cb 0x2b9e07f81090dd6 0x2ba614e829b0649 0x1bb2575c29d064d))) (q (q (w 0x95407e810303ee 0x1e6c255806902aa 0x3823cdc6fb0f2e 0x1a8c4b54a9f953e) (w 0x4e442b4aed919a 0xe601c85968273 0x4e64438139112d 0x2bbe150829b148d)) (q (w 0xbcc375810915c5 0x2bc61648ad30e9e 0x15dc579c7cb0ffd 0x1a1434885690d56) (w 0x2bde4cd831c95eb 0x291c56c824d15e9 0x2bbc29f862b08a2 0x1a1435587f70ffa)))) (q (q (q (w 0x12242c94af98d22 0x1dac3b88af90906 0xb243a7874d0efa 0x1aac3fb87fd15de) (w 0x1dae34286910ad2 0x1bb40fb83eb0af1 0xfae29f87b31206 0xfaa481cad915ad)) (q (w 0xc9419381090cce 0xb2414e829b1522 0x1da429f87b50ea6 0xfae3fc87c91006) (w 0x1df45718ad915cd 0xb24569874f05e6 0x2a8a3a9c4510e46 0x1f8c20a8ad90876))) (q (q (w 0x7dc1d387870f16 0x1a42b94aa384a2 0x2b9e2bb857904aa 0xc9c08486671546) (w 0xa7414d8a91064a 0x1f2440187410ed2 0x1aac40087910ff2 0x11443a986850d2a)) (q (w 0x1f24401876b07d6 0x1a1434a86ab0ff2 0x55c21d8adc87d7 0x1bac0fb805d0af6) (w 0x2b8c56c810901fe 0x2b4c3a782f30efa 0x240a3a9c7230592 0x10ec1d38add0fc6)))))))) (q (q (q (q (q (q (q (w 0x1c8c12881f702ae 0x1da454888010f22 0x4243338ae71006 0xa7414d8325064e) (w 0xfac22784830ea6 0x1da43a087c90f22 0x1aac40187f91002 0xfae34281390d2a)) (q (w 0x55c3a9c06907d9 0x1dae1d38a9f0f0e 0x1daa481c05d15c9 0x240c22885230306) (w 0x60c227876a8a47 0x1c94291816f0a7e 0x240c1d386ed0f72 0x15ec3338ae301fe))) (q (q (w 0x1ca456287c90aee 0x1aac40187f90e46 0x9fc14081390d2a 0xfac13782850506) (w 0xe9a0b7c6850602 0x7dc0ab81550182 0xe64422418384a2 0xe6c56f43eb8736)) (q (w 0x85c148891e8a47 0xe6c2918315004e 0xc0444382f711b2 0x15da3dcc24b112e) (w 0x1a412885790ae6 0x2b8c3e481550cce 0x200c3fc87230e82 0x1ee434a81050d56)))) (q (q (q (w 0x155c342851702de 0x2ac437086d30aaa 0xe601b803882df 0x1bcc008809d0169) (w 0x15ce3d887b50dd6 0x1f743f48af915d9 0x1c4c2b985350dda 0x1a1434a86ab1006)) (q (w 0x1c443f147b1857e 0x15ec05a860b013a 0x1ec40fb80150022 0xb042b9853f08a2) (w 0x1f244018713057e 0x1a1434a86ab0ff2 0x12245458aec8023 0x3ec08480ff0022))) (q (q (w 0x1c8c3fe815502ae 0x1a5435588030fee 0x18c29a86850272 0x27639188028023) (w 0x41429fc6ab02aa 0x18c00887b90d2a 0x2ac42ab855502de 0x1b4c37086850a2e)) (q (w 0x5be0df8ae08023 0x9443338acb0aed 0x1da40aa8ae315d2 0x117c1f645738e46) (w 0x1ec62308ad88e23 0x1f743c387110af6 0x9443dac6ed074e 0x1f243dcc06900ba))))) (q (q (q (q (w 0x1a1434a86ab0ff2 0x2a4636988d8908b 0xb2414e89a5064d 0x9340fb86ed0ea2) (w 0x1d524d2c1ef04fe 0x1d5640e885703a2 0x15ec4818af104fa 0x269412a829b1596)) (q (w 0xaf444b88d90736 0x3fc08487410ed2 0x1b4c3fc87c90ae6 0x1c8c0ab80d10dc2) (w 0x145c34a86ab1006 0x3fc08488450d0a 0x1fe43e4816f0ae6 0x1b4c34a86ab1006))) (q (q (w 0x211628b86850dc2 0x1d0a4d2c5690ae9 0x1bb422a874506ca 0x7dc0c1865f0cca) (w 0x29fc2bd8ad70aea 0x55c08480ff15ba 0x129c25084a302aa 0x211403182c1057e)) (q (w 0x1f243df816f0ab6 0x200c3fc88010e46 0x145c09c86950d56 0x128e36986e10d0a) (w 0x1ee23a1c6ed0fb9 0x2ad40a8815701fa 0x8c403482548f73 0xb2413f8af50f6a)))) (q (q (q (w 0x1bb437587510e66 0x2b523dacacb0d0a 0x1c543cd484583ee 0x15dc2bd865f08be) (w 0x66c128824f0902 0x31406180fd02aa 0x1ee44228ab50f6a 0x2b42062c6851596)) (q (w 0x1f643f186e70306 0x22541c9831a8cbf 0x221c38ac2f715ee 0x51c12a81ef0f37) (w 0xa7c0d087b901a2 0x31414c829d0536 0x1cb43e487bf0ab6 0x1fdc40087230e82))) (q (q (w 0x145c35588030ff2 0x1baa062c1b90d0a 0x1ee60aa87b581fa 0x119c2bc825103ee) (w 0xb243a7877d15b2 0x2ad43dd87c9050a 0x1d3a3bec7c30e46 0x7dc16481550f6a)) (q (w 0x1df42bb827f04a2 0x1c8c55a87bb0f92 0x3443cd477d8f86 0x15e40f7825102ae) (w 0x1f0c3918ad908ce 0x1c523cdc7bb0f92 0x7bc12887b59586 0x3f432f879b0aee)))))) (q (q (q (q (q (w 0xa7414d829f0342 0x1cb43a0877d0532 0x1c8c55a87bb0f92 0x2ad43dc477d8f86) (w 0xed404d81a08f37 0x31c3888169093e 0x66c24f809a818f 0x3f406380c30e22)) (q (w 0x31e1ce81b90dd6 0x14920b4c39b1325 0x1d3456986fb02d6 0x120401e439d8592) (w 0x31c081839d08f6 0x1c7438d87230e56 0x1d343a3870b0f36 0x7dc22f82c90e9e))) (q (q (w 0x15d413f8251049a 0xf60dc8acb0aee 0x1bb2063cab50305 0x6840c1c0fd0206) (w 0x7dc063871b0e56 0x552063c7dd0fc6 0x240c37380fd0ea6 0x174376439d956a)) (q (w 0x68412a80fd0206 0x1c6c38f872b0dd2 0x1e140638579073a 0x1ec43ec87e10fba) (w 0x5a446c40c788c2 0xe1c0c28839073b 0x344384876d0122 0x3f408187150dda)))) (q (q (q (w 0x1c6c393872b0342 0x7dc22f87b50e3a 0x15dc2ba81ef04a2 0xa7414d829f018e) (w 0xf414c827104da 0x6e43be855b0602 0xa643a782c8807b 0x9440fb87b50f36)) (q (w 0x26a230c1ef04fe 0xed40d086fb8902 0x1c343a882c904de 0x9bc1da47158ee6) (w 0x1bcc3a687750592 0x66c240809b0e16 0x1c5437680c3033a 0x2ad40aa815100ba))) (q (q (w 0x114c22884aa8137 0x5b437d819e8187 0x1a40a381850186 0xa0c1408255076a) (w 0x1cdc164823104de 0x1c3439287510f3a 0x3f437686f50ee6 0x95410e8338833b)) (q (w 0x26c07d819d00ba 0x26e55a888705ee 0x5b40c284630121 0x1db43ce83870186) (w 0x3f437687090e4a 0x67c034805d028e 0xa6c14f82550342 0x26c138826d053a))))) (q (q (q (q (w 0x2ad4443830108c2 0x1c8c3a0872d0e52 0x1df42ad803d0f9e 0x196c34888870372) (w 0x1a3c32e86570cb2 0xf63428517018a 0x1cda048c39d112d 0x240c118809b8dea)) (q (w 0x2440f7857904aa 0x3f432c8691110e 0x1fec55a81550d56 0x1ef439187410f92) (w 0x30e34287c30f76 0x1492062c2f70671 0x31e56780c70332 0x195c32c865b0aee))) (q (q (w 0x1d043e487ff0d56 0x87412a873b0dd2 0x3ec04881ef018a 0x221c353868502aa) (w 0x9cc3ba83b4828f 0x5b60d0819b06ca 0x1b9c2ba877f0e21 0x5b407e8103018e)) (q (w 0x1bc2063c24d03ee 0x2b3c3ec852502d6 0x196c06385770f62 0x200435586570cb2) (w 0x1c8439187c90e56 0x12840a3871d0e36 0x30c2ad84a70166 0x18c0dc86850a2e)))) (q (q (q (w 0xf601e82bf0582 0x5542ad80630ae5 0x200439187c90f7e 0x41435588030ff2) (w 0x128c0dc803d0d2a 0x2ac437086d30022 0x15ea008c6850a2e 0x2b2201ec46508d2)) (q (w 0x2a3457140b3850a 0x15dc2bd86671206 0x1c8c562803d159a 0x24e0c080928187) (w 0x31e1f684150875 0x1b2a0a3c61511ed 0xe6c0b5c31b0cf2 0x2b643a587e2830b))) (q (q (w 0x38629780e08333 0x1bb405a87090125 0x304389810915e2 0x24e391815502ae) (w 0x31a0cdc6670ae9 0x31e1d387870f16 0x682048c091110d 0x2a7a0cec29d053e)) (q (w 0x1c5c07084550a62 0x3fc08483a70002 0x200c391815502ae 0x38628b86950d56) (w 0x34444b818511b1 0x1aac401872302ae 0x7bc12880910d2a 0x952084c6850a2e))))))) (q (q (q (q (q (q (w 0x1cc403180990462 0x6743ec816d0166 0x15dc09c828515b2 0xf435586590d22) (w 0x1f2439586e91002 0x1c7438d871f0e42 0x148c56340998d0a 0x34449a40b3912e)) (q (w 0x26628b809902a2 0x1a442bc8903018d 0x1aac55a85590cb2 0x1e443ff80b3007a) (w 0x1ba406880c10f92 0x9540ab873b0e7e 0xcda059c6850a2e 0xbdc3538897152e))) (q (q (w 0xfac54c83e2818f 0x5b629781399072 0x5b422a85310271 0x2cc02e8063074e) (w 0x3ec0638ab501fa 0x1d0c56c40b38a2e 0x19642bc85771206 0x1ba43e487ff0d56)) (q (w 0x2e209cc6850e76 0x234c452881d098a 0x954029806900c6 0x11e422780490272) (w 0xaf428b8ab50166 0x65435380c5043a 0x221c07d80c701fa 0x15dc3ee8ad88093)))) (q (q (q (w 0x1aac02e86590dda 0x1ba4400803d04aa 0x1c7438f87210f92 0x31c07e80490206) (w 0x24453380c5043a 0x221c353809901f6 0x42434285170496 0x2b742bc40498aa6)) (q (w 0x54433382f500d2 0x2b143918ae302aa 0x1dbc1c44091807a 0x2b640cc87e306ce) (w 0x36428f851d050a 0x1fec07080c3108a 0xa6c3918157007a 0x1d0412a83210646))) (q (q (w 0x200c3fc87c90122 0x145c34286950d56 0x23641cd87548133 0x121c05a809304fa) (w 0x1dac24f843b0302 0x1f7456c857b15ba 0x1c4c15e83010dda 0x41407f803d158a)) (q (w 0xa6c39181570122 0x14ca049c74104aa 0x211406c8ad90f5a 0x55c04c84530126) (w 0x20043c887230602 0x1fe43e48897007a 0x1a1428b86ab1006 0x9bc57840938d2a))))) (q (q (q (q (w 0x199c193829d076e 0x197c3ba8ad90aee 0x174031824f0002 0x24407f81050126) (w 0x1d0456287c9007a 0x200c3fc87690e46 0x42402486950d56 0x44342851702de)) (q (w 0x15a401c40119562 0x1a4452840498d22 0x4637080108123 0x55a049c0690875) (w 0x1b4c008409980d2 0x2ce00982548023 0x140a008c011118d 0x1a9c47884df1256))) (q (q (w 0x2d643a888909a6 0x28a061c6a70675 0x1b2c00486150d72 0x3dc073890f0d9e) (w 0xb9426284d30736 0x20544428877126a 0x28e05a80c31102 0x324443813b1551)) (q (w 0x1a403180a3126a 0x1ba412b40a380a6 0x1cf412c40b58e3e 0x247c46c40c582ae) (w 0x264c01382170522 0x28c1de899b15be 0x27a051c24b0602 0x215426282e503a2)))) (q (q (q (w 0x228c468881b1552 0x1964355409f8736 0x1ba43e487ff0af2 0x5f2063c2590e76) (w 0x1a1406340e1838e 0x3fe3708896818f 0x2364365894b0011 0xf2c05188868213)) (q (w 0x42445240a38da6 0x3ec082809f09a6 0x1aac401872302a2 0x14c03180a30d2a) (w 0x39c07b80d10a2e 0x221a04fc6d3126a 0x1aac0f78695073a 0x1c84374880104b2))) (q (q (w 0x34404f81570e3e 0x1a1428b86d3126a 0x5ac46c409f82fe 0x27341f280c703de) (w 0x221a051c15701a2 0x1aac0f786951326 0x1c84374880104b2 0x28e34280a30e3e)) (q (w 0x1b4c051839b11b1 0x2b8404f80690a2e 0x5bc558801101fe 0x207417288d28023) (w 0x28e082832a813f 0x1932008c011118d 0x231a063c3df028e 0x4600881098b96)))))) (q (q (q (q (q (w 0x4e631782410b45 0x22c20b5c3bf07b5 0x27c428040118022 0x2684520416d8d4e) (w 0x5be47882fb01ce 0x1a9c20f813b0a05 0x4600888d682fb 0x10f20c0c6991515)) (q (w 0x13720ccc71f0f1e 0xfa421c419d8cee 0x15e44cf8254833f 0x2b7a0d0c569044a) (w 0x1b3a0fbc39901ea 0x89412a424d8c2a 0x94617289a8849f 0xb9426281d1018d))) (q (q (w 0x2a2c2428596818f 0x89434c85690b6a 0x1684159827a84db 0x185433a86bb0b4e) (w 0x112a137c6cf0d96 0x1172138c5df083a 0x243a139c4af0972 0x1aec364428389a6)) (q (w 0xe4c30a86c8853f 0x248c00842bf84f6 0xb063b487d68023 0x9ea164c6ef0e71) (w 0x140a16dc2db05a2 0x105c22e43218852 0xcee34c8aac864f 0x110a1b2c3f50899)))) (q (q (q (w 0x13821b3c44b003e 0x2a0c18b438781ce 0xe7626d80088713 0xed616980a50175) (w 0x22c21dbc3c51441 0x19fc18d40118022 0xc4435643eb94ce 0x114e0828850882b)) (q (w 0x15d2230c39b1499 0x118e34483e70c0e 0xcaa232c4710805 0x1d1437a8a870456) (w 0x11ec2c9422b8e92 0x1f9c315446988fe 0x1206119833488ff 0x121608283af0649))) (q (q (w 0x168a115c6990455 0x10b2243c5a10b3a 0x138a24fc59b092a 0x6404b44a18b06) (w 0x159200cc0bb017a 0x12ae2a484a3895a 0x2ba28ec0e302c1 0x124c21740af808e)) (q (w 0x149603980088a3f 0x14be03f80eb02cd 0x29f2298c7930991 0x287c1c78a5d05b6) (w 0x154e33f8a008a67 0x1b0a2acc9ff003e 0x10c515455b8c0e 0x166e33886b08ae7))))) (q (q (q (q (w 0x137a2ceca170d61 0xf9426e465789ae 0x217c2e188628cb7 0x8fe11f83328b87) (w 0x140a03bc07702cd 0x10b232fc12d12a6 0x48c0b246c38926 0x164a091c06b0396)) (q (w 0x2182203c627080e 0x1602373c8590b7a 0x1040b345818056 0xfe44f146ef82c2) (w 0x1bce4d082168de3 0x135427146fb8632 0x184410685868e13 0x1c362e788628e17))) (q (q (w 0x1aba388c56d0b0d 0xadc51f47138bd2 0x1c5e37884e48e2b 0xbdc3508a570561) (w 0x1c9620484ee8563 0xe9a393c04d048d 0x238c394c1010216 0x2ae2395c79708aa)) (q (w 0x1b1a396c5690d12 0x1e842cb47318cf2 0x1cfe26984dc8e7b 0xc623a1c9a10b01) (w 0x1ff44ea47178e2e 0xaa412347478f3e 0x1304326474b8666 0x1d3e0f38a228e9b)))) (q (q (q (w 0x15723a8c13b13dd 0x15923a9c545095a 0x434279476b8982 0x1dbe38087f68edb) (w 0x1dce26e802909bd 0x26ca3bac1e50ac1 0x1df618e831705f6 0x13923bfc0db02a1)) (q (w 0x158a3c5c0f307f2 0x10642d0479b898e 0x1aac57985788f3b 0xc5c3be85528f43) (w 0x1df635185028aa7 0x1b3a3d6c2910425 0x2140b147b18742 0x1ee6351890c8f6b))) (q (q (w 0xc723ddc3a10d95 0x128436747bd840e 0x1efe1fb84e08943 0x1b2a3e1c41d0891) (w 0x272c3e747d991d2 0x1f8e25985648fbb 0x13823fdc7030f9d 0x124c28147ff8ce2)) (q (w 0x1a7c280481b8a02 0x140c249854c9073 0x4141a18328908b 0x1e3c21c485185da) (w 0x21561d683e08f1f 0x13f2431c5ad0d69 0x13c280488189a6 0x11c430f488589fa))))))))) (q (q (q (q (q (q (q (q (w 0x109621284fe9147 0x240e34f84d31109 0x140a486c60d0b0d 0x14d42ae491f809a) (w 0x183430984029257 0x254e03281549297 0x137a4cfc07104d1 0x272e26989a981d2)) (q (w 0x1aaa4eac4af0899 0x19dc44249e38baa 0x28c436749ff8cda 0x24462a389109443) (w 0x1932511c2ed0615 0x134c4f24a2b85c2 0x28fe26988fc9463 0x3bc520c3f709c9))) (q (q (w 0xd342e586aa94a3 0x2a0e26987b894ff 0x2a1e13182af07c1 0x29fa14fc60d053d) (w 0x4ac2124a7f8d2a 0x1f1603f87c4884b 0x1b1a545c4d70f7d 0x2a6626e8a8d8cee)) (q (w 0x153a551c46b08da 0x166c26f4aa9839e 0x2ab64ff852c8b37 0x1802558c6310c89) (w 0x87412b46018496 0x2ae626c8500956b 0x25aa561c0ed02c5 0x16124b5c6a7025a)))) (q (q (q (w 0x1eb42c24ac58cf6 0x1132563c67b0b12 0x38c5454ac98982 0x2b36152862a9597) (w 0xce22fac5f50d65 0xa40b14acf8476 0x11432f4ad1803e 0x153232fc6a70086)) (q (w 0x3bc2914ad588b2 0x2b66042816495af 0x179a570c28f0425 0x1ec2224ae385c2) (w 0x224c36c88d495cb 0x239c1954ae7919e 0x1404214839c95db 0xc521cec6a309fe))) (q (q (w 0x2452578c20705f2 0xb3413449158596 0x1a9419a4af3846e 0x1254022842e95ef) (w 0x10aa57cc443089a 0x2bee2d185a50d46 0xa3457ec02b0425 0x2c062c38aff8b0a)) (q (w 0x164c2cb82a50459 0x101e2dc8406845b 0x2c0e25684b708b9 0x2c162de85cf1191) (w 0x2c1e1ad86870d55 0x1a6c584c8e70651 0x2c2e3cf8701021a 0xc2a3bfc1af0efd))))) (q (q (q (q (w 0x2acc0fe47af8f5e 0x1d1437a872f0232 0x27435541fd8e92 0xef4240472f82a2) (w 0x2c3630285768903 0x24924c8c0f71321 0x160427049258276 0x27604e8156961f)) (q (w 0x1c5a588c2f71321 0x197c0b247179342 0x1d943ea85948cbf 0x2c5633f83189627) (w 0x137a58bc76f0655 0x1ad258cc0d10996 0x19c43df4b1b8be2 0x2c7e10689a6963b))) (q (q (w 0xf6a590c1cd07b9 0x7fc1314b238736 0x1abe2fb86ae964b 0x2812593c1e507c1) (w 0x5ba594c6b30ce6 0x122c57d416f89ae 0xe2c5784afb8b4a 0x2cae0dd815695e3)) (q (w 0x1fac2d184950855 0x13040ef8566965b 0x2cc6100826a965f 0x1aaa599c46d0b09) (w 0xddc4a74b35868a 0x11d414b861e929f 0x2ce633b84e2966f 0x1cea4e4c0d11391)))) (q (q (q (w 0x1ffc358490b9216 0x123624685669677 0xcca59ec1e50eea 0x1f40b34b3f877a) (w 0x193424786349683 0x12ec3264b438c8a 0xe844a34b458c26 0x2d1e3838756928f)) (q (w 0x24241cc4d31071 0x16c402440918b62 0x12161a484848093 0x29fa1dbc6a5076d) (w 0x1a9c3a84a7f8d0a 0x249635389248ea3 0x1f6a579c5e115e5 0x1a343d347db8d36))) (q (q (w 0x6c60d8870e8f4f 0x1db2387c5b115e9 0xb2c543476d8d36 0x1d1e34b8746950f) (w 0x6823ccc68d0f31 0x1a6c57641a18b6a 0x5160a5814495db 0x52e2d2866f0b51)) (q (w 0x277a0c0c5b50301 0x172c45f45a589ae 0x29cc28145a98b7e 0x5a24efc9ed0d4e) (w 0x1a342bc4a7383fe 0x2aba57ac56903ea 0x23a449e4aaf81b2 0x289437348e981ea)))))) (q (q (q (q (q (w 0x24f659b81928dcf 0x1a1c583835b0fe9 0x30401c89748feb 0xc34184829d06c6) (w 0x1c0c4be832b04a6 0x1a6417687690e82 0xa041844363844a 0x1d04381836304a6)) (q (w 0x94a140c22505da 0x16d457782a70592 0x6060c082250d32 0x5401c80c10de9) (w 0x1c0418685790656 0x1cec39c89450f92 0x1a642b482ed0d1a 0x5611285b503ea))) (q (q (w 0x1c0c140800d0619 0x119c1f6403985da 0x15e42bb800f0866 0x5412a80390f9e) (w 0x165c34687490f0a 0x15a434c82250b6a 0x560fa82ed0302 0x30635b84d10cd5)) (q (w 0x119c3cb878307d9 0x6040608ada8303 0x10cc2338285002a 0xe43e785790aee) (w 0xd4129826d0d1a 0x8942da859704aa 0xc3200ac5690d32 0x15c12a403983f6)))) (q (q (q (w 0x11c436740c1844e 0x28043a18a048303 0x3bc35886710ce6 0x1c043cf8aec84db) (w 0x133c08084f28503 0x40634b84090a22 0x1a3418687fb0af1 0xa744cb8594850b)) (q (w 0x10242c9429d8542 0x54a153c5690543 0x299446942c9821a 0x18541d186ce86c7) (w 0x1c411c82668747 0x4ac090800887db 0x164e2e5886689a3 0x23f2335c6dd11a5))) (q (q (w 0x13ca35bc3170cfe 0xcaa39cc6970812 0x1d0e34d86f70582 0xbd608882f50655) (w 0x1fda03bc0eb00ed 0x144c0868a7f0502 0x1bcc50240eb869a 0x7940b346f381de)) (q (w 0x215c29b88b08f07 0x1e1636e88d08a6f 0x227a468c695110d 0x230653688c10b92) (w 0x21e23c2c6d30f09 0x22ba4bac6930d2a 0x25d64ba88830d36 0x1ac235bc0ef0d6d))))) (q (q (q (q (w 0x137a4cbc8d71496 0x2a4445e4a018cfe 0x1adc4cb839b144b 0x123624685608d6f) (w 0x13fa4cbc7c90f31 0x13fa525c04d00a2 0xe72536c041008a 0x2b6e00285470262)) (q (w 0x27ae351841d13d5 0x1172572c3f915c9 0x1b1a259c4bd0966 0x552576c7f30c36) (w 0x1932577c107036e 0x1cdc1174b37893a 0xd4443347378dea 0x103620685969693))) (q (q (w 0x216a5a5c6ed0fd1 0x191a5a6c8a903ea 0x2332323c291050e 0x1b8c469469d8d3a) (w 0xd644f146e3917a 0xcac333859493c7 0x200c3fb87690ffa 0x1a9c0998500969f)) (q (w 0x7d418644db89b6 0x2cd634a8b3496a3 0x2d4e134801d04c5 0x2d560da81bb1065) (w 0x1fd45abc6911199 0x2d6e0f2856696b3 0x2d7614b82950325 0xcda067c0cf13e5)))) (q (q (q (w 0x27ce33f8671025a 0x2d7e1ce842d09fd 0xa2e14a828b07bd 0x2d8613a82790751) (w 0x1a8c11e84290b4d 0x1b7c368889496c7 0x22563528ace8dbf 0x2b3e1fc80ed09c9)) (q (w 0xfe4272801b0889 0xd0c086832896cb 0x10aa5b3c2ed0d36 0x1bbc2a9442b808a) (w 0x1e24209455381de 0x19cc1c444138f2e 0x1aac54982568f13 0x59406481668f2f))) (q (q (w 0x2da6112897c9527 0x1ad25b5c1b502a9 0x8940754b6d8bde 0xcd4393833681d7) (w 0x1f763ee85768e4f 0x1e0a5b7c26d0d69 0x1c843bf4b7181da 0x79c2b34b738eba)) (q (w 0xcac334876c96eb 0x2de608884f096ef 0x58a5bdc34710cd 0x1ad2090c12101c6) (w 0x32c00445e58bca 0xbdc37940298052 0x43454d876c8197 0x1fdc3cf88030ed2))))))) (q (q (q (q (q (q (w 0x2a6e26987728de7 0xc925bec2f70669 0xbc44fa44eb89d6 0x4b41994b7f85de) (w 0x2e0e33983149703 0x247a5c2c06904b1 0x144216491f80a2 0x25fc3e88a4680a3)) (q (w 0x26e04d822c885b 0x13725c3c1ef060d 0x1e3421b4b898806 0x3a40b044378aea) (w 0x2e2e03581648f1b 0x2e360fa868d0611 0x1a2c2b481f51619 0x2e3e4fa8596961b))) (q (q (w 0x89e11384110121 0x1bb221ec0690879 0x10da5c8c7450446 0xcc5bb4b9387ce) (w 0x2d625bbc10d006a 0xefc1f04b9585d6 0x3ce07989b8877f 0x1e325cbc4c70c91)) (q (w 0x42c0a9478d83ae 0x41c397405780ae 0x13ca5ccc693036e 0x104639483a70822) (w 0x8c25cdc1d30acd 0x8c612a82590536 0x95214dc06304b1 0xe6c5424b9d8076)))) (q (q (q (w 0x71c0ef8852973f 0x246c1d2884690a7 0x24fc4b6833c874b 0x25b636583df0cda) (w 0x2e862ef84c10885 0x9ea5d1c39b07c5 0xcdc5d2c3b9077a 0x2ce00680b2974f)) (q (w 0x16aa118c7330461 0xe8443a47338c5e 0x289c45e4837906e 0x221a513c831112e) (w 0x260a291c8730a46 0x211c44388d303ae 0x148c46c41d79062 0xddc5c38a628a47))) (q (q (w 0x11725c3c60d1236 0xd45ce4ba98d72 0xdc0188254973b 0x2b82018cb9d09e6) (w 0x2e762c58ae18046 0x2eae0f88381060d 0x225d6c2250b31 0x19d42c24baf8252)) (q (w 0x2ece33785849763 0x2a3a5dac5d70b09 0x15b45da4a8f8222 0x47608e8008976b) (w 0x7140e881c71021 0x2ede17083be838b 0x2b225dcc6250c95 0x20ca5ddc0850bf2))))) (q (q (q (q (w 0x20ce429883f03aa 0x23b2429c0710491 0x14f25dec8030ed2 0x2452227c44f08a2) (w 0x24541f04451871e 0x2f06165893e977f 0x24525d1c39b1746 0x2f0e1f183dd0772)) (q (w 0xe3c52e891514f9 0x15a42bb4a7d9786 0x2f1e042880c978b 0x2e625e4c5f90e99) (w 0x4a449b4b9986be 0xb3416b827a926f 0x2f36083877e9797 0x1cba425c1d51095))) (q (q (w 0xd6c5e7c107035e 0xf0c13d4bd18d26 0x11441df43c3878a 0x13042fc864a877f) (w 0x225433e87ea878b 0x19f6301857688a3 0xf123f5c84b10f5 0x212e17085f915f2)) (q (w 0x24c21dfc3bf1785 0x98243dc39b143a 0x7541df4a1d80a6 0xf8c16a88f6877f) (w 0x1c41304af99642 0x17b410d4b21846a 0x11425e9c26104d2 0x18345d844518bc2)))) (q (q (q (w 0x98a5d8ca430bda 0xf7a5eacb530436 0xb2c1c64bd785b6 0x22501cbc31406) (w 0x111209ac135025e 0xf1a1fac4b707ea 0xf1e17b89a1174e 0x266a5ecc1df1405)) (q (w 0x9a2240c2f70902 0x80c4d3442b8856 0x168e31785a2934f 0x1db225ec4bd08b9) (w 0x152422e473d8e7a 0x2f76309845c97b7 0x19225efc6cf0d72 0x186c13d4be18c62))) (q (q (w 0x2f962fb86b497c7 0x15725f3c0710011 0x116423685671552 0x2aa63f986c708ae) (w 0x10da0cdc19b0651 0xf8a21bc4a50c0a 0x75452a8be9851a 0x2fb60a588ca97d7)) (q (w 0x2b420ccc19902a9 0x1b6c46c496192c2 0x9ec4ca85a28db7 0x23da568c6750d76) (w 0x2fbe36483dd0c36 0x238424a8bcb0855 0x8ec44a845105fa 0x114633785888857)))))) (q (q (q (q (q (w 0x922470c75902a1 0x2fc613582670552 0x1aca5f9c21d0655 0xa8c55d4bf58be2) (w 0x1e3e204878e97ef 0x5425fcc4bb0acd 0x1b6446941b7836e 0x1a5c34d887e97f7)) (q (w 0xeb40d683dc97fb 0xe3c47b8bbe97ff 0x2be60e68af9073e 0xb8430a8ba507b5) (w 0x6de08381b6977f 0x24fa600c7fd0029 0x17bc43e4c038556 0x1d046004c0590ee))) (q (q (w 0x7d42bb87cf0f8e 0x211a600c2ed0ad2 0x301e358866d0f76 0x219a0e1c1c3131d) (w 0x262c393498f86ae 0x2eac3db4c09866a 0xc1a605c7030f6f 0x253c3cc4c0d8e06)) (q (w 0x1a5c1504799860e 0x253e3ac81528543 0x303e364814707b5 0x161c1cf839b15f9) (w 0xa341094c118b0a 0xfec10885889827 0x1174257864c87f7 0x161435c82db07e6)))) (q (q (q (w 0x305e1ac8866982b 0x21622e1ca350b85 0x56c2154a3594b2 0x10ae11d8269010a) (w 0x28a414f86751829 0x164c4634c158c1a 0x219c2e888d28b27 0x191430688c69833)) (q (w 0x2974433862f0b96 0x306e1c785ad05b6 0x269c48a899504c5 0x2bc62b68af1040e) (w 0x22944338c150211 0x4943bd41098b5a 0x17ac60a4125839a 0x1944589832a982b))) (q (q (w 0x29cc5d246518caa 0x2f5e47b8bd69627 0xf7a60ec1ad07bd 0x41c3f54bc19782) (w 0x305445247eb821a 0x6b455f4c15918e 0x273c57888cc957f 0x2bc646985b70b5a)) (q (w 0x200a60fc62f0789 0x8cc5ea4c0d981a 0x30863ac830697ab 0x2bda611c29f05b5) (w 0x30965e5836b06d2 0x1932613c3451445 0x18bc13d4c298c26 0x30b6316845c9857))))) (q (q (q (q (w 0x1b3c617c61504f5 0x1b2c33a86bb0272 0x1e76316879c9863 0x2f12154c2a90c89) (w 0xacc1544bc58b6a 0x19bc5808a288553 0x28a62f4860d0cda 0x2c0617882ef171d)) (q (w 0x1572388c5d70e21 0x2f8a256c4ad0a92 0x11b43f94b8f8d76 0x1b2c5c786ce97c7) (w 0x1a5c5304b8f872a 0x30ce1b483a894c3 0xc225f1cbe30d8d 0x16c12b4c3583e2))) (q (q (w 0x2a860128aa080b7 0xbd257ac5b515e9 0x1a1c59a42f58d36 0x2a3e34d8a8e966b) (w 0x4e2613c687184d 0x177c3ce41398d4a 0xe634680388f3b 0x278a153c697054d)) (q (w 0x1a645b449e38d0e 0x2eb634c8bac96d3 0x260a586c5af1619 0x1a6c3794c3783be) (w 0x2e662898b988de7 0xa72328c6990ca1 0x16d421642298452 0x10b634d8b76853b)))) (q (q (q (w 0x30025bbc0db17a1 0x7d400a4bd18b6a 0x104634b8410802b 0x7f2395c5110e55) (w 0x244c30f41fd8d36 0x1dcc20186cb052a 0x137423886b50afa 0x300633686c70ce2)) (q (w 0x16cc1534c398d62 0x2da61a08b68854f 0x2dda114c6990451 0x1a345e84b778a26) (w 0x2bc65788c1897a3 0xb2200ac3410029 0x19b435642c980d2 0x30f62a1855c9877))) (q (q (w 0x30ba364c2910d91 0x30fe36586cf0d76 0x18c43254c41872a 0x1940ab4c43895e) (w 0x231a623c1c1188b 0x2aa2624c8a50bde 0x1ba400a4aa98d72 0x13a45d64c4b8ffa)) (q (w 0x8943b187d30656 0x313e2a18bda989b 0x262628c0730895 0x165a04cc86516f6) (w 0x5d41ba42c18582 0xdd6383871a82eb 0x1e8a383c1f30619 0x43434d873d0cce)))))))) (q (q (q (q (q (q (q (w 0x117431984868e7b 0x158425d8c4e890f 0x31560e78c538ace 0x218242cc7ab10b1) (w 0x16a62d4885f0b62 0x1eac42c85c910bd 0x219c2df88cc8f57 0x29643868a3490b3)) (q (w 0x1ae43ce845c8e1b 0x150c2b0485f8cda 0x296633685a2946b 0x2bfe2b68aff0e21) (w 0x315e46385b11199 0x9ea62cc1cf1231 0x22721c9c393153a 0x22fa54ec5c90b62))) (q (q (w 0x226e54e889b0b7a 0x227254ec6750d95 0x239262dc89f0b6e 0x1e620dbc1b7020e) (w 0x1e660fa89450f92 0x1392472c945132d 0x2bfc48d4997804e 0x195a62ec5d70c1a)) (q (w 0x18bc3254c5f81ca 0x31c1728a5d18c3 0x10044cb89b0818f 0x281c62785608803) (w 0xf7c167893e989f 0x13142ef80c698c7 0xf7a063c81d11a6 0x31961d08c4105a2)))) (q (q (q (w 0x229440e84c31735 0x2392261c8bd10ae 0x29c0d44b9b8b96 0xff42c540a78a92) (w 0x3e426f4c678c32 0x2124031881298d3 0x300c1f14813820e 0xa4410d484987ba)) (q (w 0x9ea601c26316a6 0x1a9459642ab8556 0x2efc3264b2d8476 0x8244d84c6b85c2) (w 0x131c6304c6d8ada 0x1d22630cc4105c6 0x1eba637c3790702 0x24ea0fcc30703f2))) (q (q (w 0x24ee0fd803907d2 0x15e2638c46b0805 0x2a34487400f801e 0x51c6324a8d8c26) (w 0x1eec07c41478f62 0x2794272867709ae 0x1a345a84c6587ee 0x294e2898a5296a3)) (q (w 0x11720eec1dd0f35 0x77c424479b87fa 0x8c637582309093 0x2d7446d8ba518c5) (w 0x1b2c59c83a10326 0x236e1d081df0f62 0x7f60fa81f103f9 0x7f2424c3a11091))))) (q (q (q (q (w 0x212445e41fd85da 0x17846304b5d908e 0x1a40328867103a 0xcb6086832c98c3) (w 0x2da5bcc4cf16f1 0x46455940a18142 0x1e4c25d845c9567 0x318e48c8567091a)) (q (w 0x318c6188c250855 0x309635285e10476 0x2aae3cc8aab0f51 0x1ea44e4c9c9060d) (w 0x1784170842a9863 0x31ce5d287768857 0x1b3c35d861517ad 0x37c37a4bd78d96))) (q (q (w 0x2e32637cc6f01ae 0x142c46b4c7585da 0x137a63cc9e718ef 0xabc52e4c7b89aa) (w 0x8fa157c3e107c6 0x25fa11fca5d07a6 0x25143748c4d0c7a 0x89417685bb0eb6)) (q (w 0x31363018bd08c7b 0x23fa63ec5fb10cd 0x2d441bb80df189a 0xd04624863d171a) (w 0x1a7435a890105da 0x1ac46038bfd110e 0x142444b86c1124e 0x1b8c63b8c7d18f2)))) (q (q (q (w 0x229463b89130aa2 0x2b143df463d8a12 0x2b1630683f70bd6 0x9b635a826d10e5) (w 0x9b4603c5fb1149 0x244c412426d9062 0x18f41368c76989b 0xe2136c50d0a12)) (q (w 0x18e43ee403981be 0x15a40fa868d053a 0xa7626a84dc81bf 0x2aea286c66b11ad) (w 0x89414046398702 0x8941ba81508c7b 0x2fda63bc10d05da 0x309c5b3832b0702))) (q (q (w 0x1c7438d89450e02 0x1a4c08682ed02a2 0xd4a5fbc0db06b6 0x2f340db871d128a) (w 0x1d6461341b781b6 0x2cd21a9c34502a2 0xa043fc84ef0b22 0xd143ab89450f3e)) (q (w 0x89458b8b068b23 0x2c5e1a282ed0b7e 0x259263cc0d1184d 0x14a40bd4c7f810a) (w 0x2405481a9034a 0x2a63b984df01c6 0xc2a0bdc02b09c9 0x1e7c27888e70ca6)))))) (q (q (q (q (q (w 0x6a638e871b128a 0x24fa329cbbf0d9d 0x9345d24bbf85a2 0x2efe5df83db049b) (w 0x14ca0d4c1a902a1 0x175c57f4c81839a 0x71c5eb4aff8c1a 0x41c06d81a897af)) (q (w 0x25840044c8386b6 0x2c8426f84e509ae 0xc2c18480d103de 0xbb41a281170b22) (w 0x139c29b8687063e 0xcd22c8c37710ae 0x26cc27086710cfe 0x47c0ad815904c2))) (q (q (w 0x2e941198937129a 0x20c42c8888714fa 0x297442381b31906 0x14dc1bb83a1073e) (w 0x566170885709ce 0x16462d885bd1829 0x24de1a28bbd1669 0xeb449b8653110d)) (q (w 0x5642c88857125a 0x18f608b863c82b3 0x239c2788b190615 0x1edc4fd8abc8ca7) (w 0x194c07d8115047e 0x297442382990a66 0x200c38183770742 0x1fdc31e88870f3e)))) (q (q (q (w 0x305c34388590d56 0x215c466815910ce 0x221c5df84e70a6e 0x216435587f70c7a) (w 0x23340ac8867182e 0x139c29b868704da 0x1834601415990ae 0x25862f089950c8a)) (q (w 0x7d43d487031391 0x1aac46388030ff2 0x219c60b8c1b15fe 0x297416d862f12c2) (w 0x9b41bb839f071e 0x25860ac86870602 0x1014365866d04dd 0x1c6c3cf88dd04df))) (q (q (w 0x258a46ec35b179a 0x23b43b386f904de 0x10ac4438345022e 0x20c449683ad07c6) (w 0x178417084e711ba 0x2a7411b8a5884df 0x9bc4238c410d96 0x1754084426f8bc2)) (q (w 0x137c06887988213 0x1b2c48d8677118e 0x42608486ab0ff2 0x25841378867182e) (w 0x139c29b885702b2 0x2d4a0acc68704da 0x4bc39780090b5a 0x24e4119894d01f6))))) (q (q (q (q (w 0x36c0df8bf7110e 0xe7c52e884711ee 0x65434383cb0742 0x2a5c1ed412f86b6) (w 0x2f5c42381bf17ee 0x2be41708831025e 0x1eda097c1950796 0x231a085c0db0216)) (q (w 0x19dc1768a43171a 0x73464080a9110e 0x194c07d810b1062 0x4bc60b88670d0e) (w 0x211c1c7837704da 0x5641cf88f70742 0x200c3818a5d0532 0x1cba137c7f70f3e))) (q (q (w 0x200c38180db0216 0x23aa215c6870d56 0x2e3406888c70c1a 0x320444382ed184e) (w 0x9bc2ab842b1062 0x216435588030e06 0x4bc60b88670d0e 0x211c1bb826d02b2)) (q (w 0x1be652e82990742 0xbb44188c81110d 0x1c0c2ab83090856 0x231c401826f03ea) (w 0x1be460d8aff0d56 0xe8452e88470532 0x219c343830106ee 0x9b40ac812f182e)))) (q (q (q (w 0x219c343810884df 0x9bc136812f182e 0x21a428688d702b2 0x3fe07f88d68213) (w 0x6fc63b41098212 0x1e6438e412f81b6 0x45c4c387da82b3 0x1fda137c2ed067e)) (q (w 0x10ae1a68a7f0c7a 0x30522abc0d10e5d 0x45c1a6842b0dfe 0xe4c33687328857) (w 0xe6c49883a3153a 0x1a143de88c68c7b 0x1fdc0a886ab01a2 0xeb41a78b0b0e36))) (q (q (w 0x219c35b892d1062 0xe6c34985910856 0x101431e442b822e 0x1e7c14084ef043a) (w 0x21cc1a68a7f0fee 0x544068887a8b23 0xeb41a78b0b0e36 0x154435b892d1062)) (q (w 0x2c7c615463d8736 0x175c611829f0c8a 0x1644463860d0ada 0x10ac466863d10ce) (w 0x6cc1cd8551022e 0xa7e43988e9108e 0x164c1b086850e5d 0x2c4c1068867118e))))))) (q (q (q (q (q (q (w 0xb9408383db174a 0x2b5c06881eb1062 0x221c29181691476 0xe6c42381b3053e) (w 0x143429b885711d2 0x154427386c110e6 0x6ce349810904da 0x1fdc3b4879f1611)) (q (w 0xa7e34986ab1006 0x1aaa0d9c1b301fd 0x21ca215c651169e 0x4340e145918d6e) (w 0x200c39185911062 0x219c40e834d14fe 0xe6c2a8892d04a2 0x7fc18a463d90e6))) (q (q (w 0x3ac2c888308ca3 0x1ff404884eb0aa2 0x29fc40187f70ed2 0x1944433834d044a) (w 0xeec1e082bf0cf2 0xe6c31e83ad11ee 0x246c46340eb90e6 0x21cc1cd80eb0777)) (q (w 0x23dc33c865081d7 0xe6c170892d181e 0x13ae0e689428783 0x55406380691149) (w 0x20c408681c3037e 0x29fc401872309d6 0xeec433834d0ae2 0x211c1cd80eb119a)))) (q (q (q (w 0x31e43983c111d2 0x3dc4ee8c23042d 0x221c291816902d6 0x14341cd83c1018e) (w 0x42413686c110e6 0x31e07f81b30dba 0x3ae1cd8bdf1261 0x1192063c0c711ad)) (q (w 0xa243244109800a 0xd04433416b8c2a 0x45c086881e8367 0x54432e864e8777) (w 0x186422e41a98352 0x1dcc23284dc8783 0x19b433884eb8d8e 0x2d4231ec9130d62))) (q (q (w 0x1f3c3a087030166 0x16d40fa8bd1178a 0x2ce11282ed0d1a 0x1ab2327cba51811) (w 0x2d4235bc5e91452 0x1be606d81bf11c2 0x21da0a3c1c7028d 0x18f406347339226)) (q (w 0x2e3231ec0c70d6e 0x1da43818b69079a 0x1f444db43cd85da 0x30840ab46b78dee) (w 0x221c1a188308ecf 0x10ee4a4843a8f7b 0x18f60638be50c79 0x17d61fb8bb30be9))))) (q (q (q (q (w 0x290c5d886b90f35 0x2cc31f80de8fa3 0x199416040df844a 0x2a2160c7a30656) (w 0xe7c1c78a5d11ee 0x45c42b81cd17de 0x312420482c101f6 0x89417680df118e)) (q (w 0x221c4e085ad0f76 0x19b4338868f0d3a 0x20c435889270d6a 0x225c46980c704da) (w 0x219c2a8863d0dc6 0x19b462486ac8153 0x211c16087bb0812 0x16ec097822501be))) (q (q (w 0xbb434d80c704da 0x564164412f821a 0x6b41f2819882b3 0x564068893d09c6) (w 0xe843d887bb0cee 0xbb446386f9108e 0x129403485d3021a 0x2fcc2d3415991a6)) (q (w 0x10ec38d84050e02 0x1a6c06d81bf0592 0x666034810d05da 0x1eec30c86b9090d) (w 0x66442387b1171e 0x12940ac856d0bb2 0x1a742f188a50ba6 0x31c136812f119a)))) (q (q (q (w 0x18f4371889711a6 0x2a44c789e10aa2 0x13aa054c0c710ce 0x1ad433686710be2) (w 0x2a406386b10bf6 0x2dbc41840a990e6 0x1bfc2aa843a825f 0xd2c086840900d2)) (q (w 0x1cf433482c082b3 0x121e48988a48333 0x18342fa415982b2 0x16d42e088c7114a) (w 0x31c13681590b5a 0x2a44748847037e 0x9b62ee88cc82b3 0x219c4f080c702b2))) (q (q (w 0x4be06380a9025e 0x5663718461112d 0x31c0548551025e 0x225a097c0c717ca) (w 0x15440ac44618dc6 0x2a609780a9018e 0x34406d88db108d 0x211c5bb8856818f)) (q (w 0x77c0ea8831025f 0x164c4378c6303ca 0x56646b8873117a 0x1c8c38180570f6d) (w 0x79463140579006 0x215c5bb8831094b 0xe3c42c82db14aa 0x1a1c3678c5d073e)))))) (q (q (q (q (q (w 0x235c43988bd108e 0x2a40ac860d0f62 0x138c1f287a682b3 0x1b2c36786770c06) (w 0x19f436344eb86ee 0x2aac5c686770cce 0x34427581f50f92 0x1fe438187c90f32)) (q (w 0x1fec18344eb9006 0xf9430180d10f4e 0x135414e86c709be 0x2e1a2aac1f50d72) (w 0x19222d3c4e301a2 0xb6c5f045dd892e 0x22f22f1c38f14ba 0x155446345f58152))) (q (q (w 0x164c1bb8b7b10ce 0x1f7410e83328aab 0x233444389670ad2 0x192c16185df0362) (w 0x30cc42382e7103a 0x125c567885716c2 0x22940e781d903c6 0x143c631855d1062)) (q (w 0x2dec27586ab0a26 0x7d444b84b10d26 0x1174463859310ce 0x180c30986150aaa) (w 0x125c0b541b190de 0x13043ef83a908ba 0x20c445281d907e2 0x144c2878c6309ba)))) (q (q (q (w 0x1aec35c84eb0d56 0x219c46385930cee 0x21bc3498b7b0d8e 0x21cc2fa81590362) (w 0x2284529809882d7 0x5ae0b588d68133 0xbc3e7837d1815 0x26a400487a7108e)) (q (w 0x20c406880e307ca 0x144c26f84dd0ee6 0x9ec27582990d56 0x219c46388970b26) (w 0x235c4378b7b10e6 0x180c30a86770d76 0x5ac36786cb10d2 0x318a0acc5f502b2))) (q (q (w 0x19c418881d03c6 0x169c1f2843900d2 0x200c40087030f22 0x1a1c204850f0d56) (w 0x21cc43388cd114a 0x279462e86e716f6 0x21a446b8a430cee 0x1bda0acc5f502b2)) (q (w 0x6b42ab416b844a 0xb9e48c84df0363 0x56221cc513179d 0x1c040cd44eb973e) (w 0xf3c1ae87790f9e 0x1a141618117075e 0x231c2c9881d10ae 0xf941bb8603112e))))) (q (q (q (q (w 0x23ac0d681e3039e 0x3bc63184e50fb2 0x219c418869316f6 0x66e27585f502b2) (w 0x221c065802b1409 0x3bc47e84e50cfe 0x32e0ac819b1062 0x229438b867f05cd)) (q (w 0x344391815500d2 0x1a1453f872f1006 0x231c2c98847037a 0x23a40868867112e) (w 0x66e289869316f6 0x1a429a87df1149 0x6aa0f1c15509e2 0xf0c5ee80ab0a92))) (q (q (w 0x78c07d810710ae 0x132c26a80cf0d8e 0x130a055c2790cee 0x2e640ab806900c6) (w 0x1e7c05584df01a2 0x1aac40187f70e46 0x211c44381bd0726 0x1a1444b88670b26)) (q (w 0x2dec474819b118e 0x32c28986930746 0x13ac0ac85f50152 0x160418c40ab91ae) (w 0x1e6c25886310c86 0x1e3a065c67709c6 0x298c38f88cd07ca 0x34418981570e22)))) (q (q (q (w 0x6f42ea80690196 0x20c445283930a26 0x2dec1d2889710ce 0x1ae430687310746) (w 0x279447e891b0736 0x5640558a430cee 0x16b43c740cf8bea 0x161c38f88cb07ca)) (q (w 0xc4c04c871114c6 0x294c03480cb01a2 0x20bc4508393037a 0x33c43288931086) (w 0x1ae41cd88fd13ca 0x246c39886750cee 0xe8c055860d1486 0x2660ac88e90bea))) (q (q (w 0x1cba055ca5d187d 0xd6c0868b67157e 0x144c58388030ed2 0x2ac413d40cb8d26) (w 0x19d435d89a71796 0x2972067c5ed0c1a 0x1fd20acc2e11562 0x1b2c423837701b6)) (q (w 0x18e45ac419b8f76 0x211c2f080db16ee 0x1ae422e8947168a 0x200c3b48b670336) (w 0x1a4c17083cb0d56 0x1294418835b0a26 0x307c4fc41ab85da 0x2f6409741e398ae)))))))))) (q (q (q (w 0xa640d58887077e 0x4be25288310156 0x78c09780eb10e5 0x2ac17088c70d0a) (w 0xd3c0b4888681d7 0x2c1c35581ef10e6 0x1ff43e487f70aee 0x144c2b482a70fa6)) (q (w 0x20c445288cd0d0a 0x180c2d685e1118e 0x18ac1e286490c96 0x3ac23c84b10c62) (w 0x1b04372880f0ee2 0xb841e586370152 0x2ac14c8693094a 0x4be0dd895281d7))) (q (q (w 0x20920d5c0db184d 0x262161c5130a1e 0x3ae46b85f501d6 0x23aa173cbdd0d9d) (w 0x1aaa1aec79317ba 0x309c4a287f913f2 0xb9c1bb835d01a2 0x1a4c1a2886f0f26)) (w 0x225c137885685cf 0x14d462c8bc7080a 0x9be17388310fbe 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(7,881448370657337264746679836677),(8,68915449876284992429301785),(10,7261835529744121302002566739337220),(11,126033025614159698469126149),(12,515044718053547161499015979150),(20,108312298430598),(24,465555461777269711263840507267469782843399),(28,93091014604860055328366597),(30,107598678058756989990314020),(36,13208413748962577801223),(40,1035941177416278183),(43,4203848375564546449465853828763123292620136468),(45,732891938021731965830582026247),(59,815239503753126021),(70,7379454324941129851014),(72,13208413748962578186278),(73,812120101089506725772310945817),(76,1139547061341192279),(77,487303957653347351237809649368680003321860),(78,113944505377854945593819144),(79,106114751266832),(80,53199193144125146398785671),(81,767558489734897463723427094553),(83,68009715161141307633746065),(84,16979337303),(85,139104395731118),(87,927837191354376335),(89,32644797613768524266119209),(90,84930876002923001273434120),(96,732891939128536606404528775175),(97,968378385771700374),(98,17281748935912820717339926705188536328),(99,76472859994753801551814677),(101,262729227690869146111625576479468822929428),(103,9335183037310023884969),(111,2393604139115647400121797945237545),(112,65893578449967793822720146),(117,9335169526511074549847),(121,15369216133),(127,16644571233),(128,12618036865012607426579),(132,1067478469435760787),(133,419247151617253273516361230739457710432279),(142,716156463525970052),(144,118207768846472),(145,87421443252359),(146,869295345141801113),(151,693273021061321328070676889617),(154,100615985488004),(156,8892375605650314944687),(159,963857191877664901),(162,51511398377854841122684939789886758933),(163,1139543209829195933),(165,1071984270166769830),(167,17281748995341499459303909360840900616),(172,626470506366942352223598256297),(175,8301741982433502462088),(180,1139516820879220900),(181,108202661339699891323461673),(182,999917328870596740),(183,110513066672275),(186,75565944255605904046964895),(189,11074175109),(190,968389382095954055),(192,139101979844796),(193,1787946096174227460),(194,1139516820744863892),(195,837758051981418645),(204,160630559239934251580816217814849508548630),(205,42041906446980306922289037876553728025),(206,2056388),(207,812120101569158100485777981445),(208,2353014560199572512209739983388680),(209,31240428001224638872843214172353298568),(212,15620214017937585642841472216059789332),(213,93091752492638501932867609),(216,26753735793819533139935991158957875222),(217,92362802389045),(219,19608019702233995831483512048064897049),(225,693275741697817789794676293649),(226,725166955476254736),(235,869256304357769240),(238,1085491220153868433),(241,596756016009098889286661382249),(251,106115154485405),(252,51177630847315308589780836995016212484),(254,421964591512936278575584771057992102723588),(275,108203325431501441642864647),(276,886458763716739079472035536943),(277,421967249968927848407219898209318868238340),(278,59488916131983744046680402108340305926),(280,402911604467280789825864990475426308603908),(287,76471679385118692879810695),(294,9335137974922920820919),(295,732891939128536614101445804040),(296,8892199942722308792465),(310,16712081510),(311,189339092504299378131873404060698717594213406592114712),(312,8892371093253386739848),(313,132505782591689),(320,1022566885453503851782761398294),(321,14430085321),(322,2109620692288900960889202582781972),(325,1067459227310989472),(333,732891937394506634678811959313),(334,1794244),(335,20106926453280817346578104861594148886),(336,108202919607636519910301769),(339,13208364209366677250121),(340,1085497268139057319),(341,105015844151468),(343,1139516820409344160),(344,1121500773102297223),(351,9335178533707510620334),(352,160630559239934251580816217814850313961494),(353,900803496478711895),(356,5679292592766211999118377204523028),(364,106115355779217),(365,132504104681649),(378,11437373169657520111635),(387,11363464596172608667668),(392,16712130646),(400,9076838533990616055943),(402,11437260579666835849238),(403,981902929958609095),(406,819741999438700567),(409,104465886920854),(413,108202698242201285109932073),(419,15099961385),(425,2454389457624683023001919437324308),(430,1139543210701947028),(433,16913399929),(434,8560226111637156855941),(435,1044949476249747589),(440,1108009767241474203),(442,84931392511760914035556374),(451,115461875736723),(452,103366241173637),(454,106115557081245),(457,139100369043628),(458,139100905914525),(462,1040453574142902404),(465,139104395632813),(467,224851335888900),(474,72845455265533977341075596),(475,1040432131183337631),(477,711652309847171095),(479,9335065917328345866399),(480,1139541013222342862),(482,8892402623947866505385),(483,1107986125795016852),(486,1072087207587529462419015770153),(501,68916557090809215412502669),(502,8560113501852780404871),(506,8301958181607116439685),(509,8560320698774204096645),(512,127558718603397),(515,108203214796074095909396553),(518,886400735277397600362601693191),(520,8296352310013491277394380142559236),(521,30830929165428868883472390),(522,16712007766),(530,999917328669024391),(533,20106967032958327989299375140134764566),(534,6937351633872806237982882082660359),(539,170160459558577920281647469926857583411268),(540,20106967047813607870283999146502463508),(541,17281748995341499459411999600389832712),(542,812120101089506725772176728089),(551,1576312652513779742),(552,1112516666678870180),(553,7895918079571503816727),(554,224306412503116),(560,16107962560),(561,107599010100150317097787465),(562,1067478469435760772),(564,108203214755541699263078479),(575,1765472634030112814),(576,9076667382909313130665),(578,11437274089914821238809),(579,16712081480),(582,15101190304),(591,1076488417469587590),(592,9335083941073039696020),(593,1013431975842226336),(597,1013423729102028959),(598,123708951306399),(601,123709689569425),(606,1013429776953229457),(616,118207768879236),(621,122060220588179),(631,12617996333166656798742),(634,1906764406486890619787100750528520),(639,122060220711062),(642,1013428127551529110),(646,16644964449),(654,87971199107219),(655,1035950524204638342),(657,869276100264902708),(658,905307647540011140),(663,905323041642455173),(664,76472638705895165593714832),(665,1139543209829392544),(667,117658348167263),(671,20106967047813607907177487843408920584),(681,103366241026201),(684,815239503753060485),(685,940872213290279993158461399100),(693,218259904036963),(697,9076843046387410083975),(712,123158255575092),(713,125355600846953),(717,2039956),(718,136899936329861),(721,74357830281905344559308966),(722,1482899),(724,1035953269896061033),(737,1080989266169765993),(750,8892393615649570152624),(753,76473450484232698465886397),(754,16711999657),(755,1040442026653720711),(762,16980377687),(765,16711753897),(768,9150634525732254580777),(803,8892402627796626940069),(807,609136019684324926227008028840),(808,846776247694762153),(809,465557455619293101012018357534947130384406),(811,1212563),(813,1720389),(815,7932924198398115102855),(821,16107118689),(846,16712130662),(855,136905708413097),(859,2089338279360887753965761592606728),(865,1035950523265114246),(868,1139548157296091301),(874,16912425025),(877,16912228417),(879,138551350993009),(881,16107962433),(883,1035937876733272169),(884,3481897),(885,216055242866692),(886,218254266122244),(887,87971199090823),(888,905331838540906661),(889,933433389199257004003780124697),(890,222652312633348),(891,13208332683068834390054),(893,8412530547011919970436),(894,36572293687334791498874900),(896,3383607),(897,3547445),(898,216060075294796),(899,762606125114837128110189740037),(900,14698446996),(901,8892375604550803300525),(902,1080973873006977129),(903,36573991003988746660413476),(904,1085497268072390820),(905,136905708413157),(906,1108016912255041711),(912,3514649),(913,3547417),(914,103366958029716727928528918),(915,74357424264358147099312296),(916,1842020078028251140),(917,56826890376898315890425389822840610820),(918,107599010140684363347304516),(919,20106967047813607907177487843408920596),(920,16980476083),(921,1121528810580803638),(922,3252519),(923,30829305680793252013326340),(924,103366958002694580072947734),(927,1761476),(928,3547433),(929,2089338279360887753966861708214294),(930,217707194990636),(931,1022571721747150195846537592854),(932,222105241501740),(933,69520245214845237038596230),(934,8892393620598513279152),(935,1139534413736370321),(936,118210789040263),(937,123709488226505),(938,7121289985950398791696),(940,2531609),(943,7121298999746523037841),(944,84931318742799567664070676),(947,1785000614852978234564148115701768),(948,3547447),(949,1085491220154228896),(950,103366404595866019574505497),(951,3088695),(953,1720453),(954,123709957873817),(955,1040435979809554582),(957,869295345141809302),(958,1040449725517054102),(959,693273020434118519865450110998),(960,136905708314825),(961,1013416029299310728),(962,138554572218465),(964,135802303979653),(965,13490167941),(966,106113409425558),(968,3514697),(969,139104395944136),(970,69521167673649411661299865),(971,20106967047813607907177496640575815688),(972,1032518461159475436245003608084),(973,125908712800453),(974,9076883578784056991945),(975,3383639),(976,20106967047813608386982015733418360868),(980,1032473428561865710277509947433),(981,1026930677478531177),(982,1067452079008948356),(983,51177630745803016331848049084952788996),(984,139104060186781),(986,905316444102901908),(988,1040449725517078678),(989,139104999710877),(990,100065759141941),(991,125908175888532),(992,1085493419378811016),(993,8560329699926145007752),(994,8892362091551219982469),(996,3416421),(997,3481957),(1000,1139543212245500073),(1002,3481959),(1006,19275996696640531701629421660118761508),(1007,132506252460233),(1009,1013431975841890449),(1010,8560329705973257527462),(1013,58337386136381010359820311),(1015,87971199107205),(1016,124826092412252981700476978),(1017,1139548160786202828),(1018,2454463747326441678224943078383636),(1021,2924853),(1022,3383655),(1023,16577495188),(1026,14094073925),(1027,84122639941766),(1028,3416445),(1029,10268876934),(1030,8892344063958369771656),(1033,50780714243507894331039753),(1035,1026932878649893029),(1037,1108003719927685270),(1049,869283245211238428),(1051,9334903781686459678748),(1052,136904097587350),(1058,609134207402535274288973594774),(1060,139103321989277),(1061,4888630234908097343743416488960169),(1064,93696104730988573517668377),(1065,69519950026403262925840521),(1066,106114684551231),(1068,126455112474729),(1071,76473819441644816452649161),(1073,2039913),(1076,16643973207),(1079,125356406153333),(1080,16107118657),(1085,139101174407316),(1088,135254830145734),(1090,1108007568553951367),(1098,1040432131183288470),(1101,1035953272043544681),(1105,1080994217999245484),(1120,1080989268317249641),(1122,138553766912117),(1128,12214804599),(1135,19607897943394122334570776875350802452),(1137,8052963399303364421297108674592772),(1138,1032474637598514405937420509204),(1139,12617996333166656643094),(1140,16980025501),(1142,93694961032856553415680031),(1143,87421443301508),(1144,115462211281029),(1145,762606125262424593148619759641),(1146,16980566252),(1147,106115691282591),(1148,869282149525799048),(1149,108203214782563847118823494),(1150,14094344345),(1151,136905036890236),(1152,16711024712),(1153,136904097587335),(1154,2548021),(1155,8707894651363880632489),(1156,11363739315200122454036),(1157,89767022003242036384530452),(1158,9335137996365948010660),(1159,14094541001),(1160,1013428127148531847),(1161,16712081609),(1162,106115355779241),(1163,79167588868105),(1164,132506252288160),(1165,139104396026044),(1166,139104060145843),(1167,1108003719927357575),(1168,10268876852),(1169,2040023),(1170,968374537145360519),(1171,2039991),(1172,12617949331),(1173,15101198431),(1174,1085473625820594345),(1175,968384434159108228),(1176,139104999710901),(1177,3088693),(1178,1761428),(1179,299612924825390811113144623135),(1181,59156893081820205970799290523020591109),(1183,139100838830254),(1184,1044947826982305928),(1186,3416373),(1187,1139543210634780829),(1189,9335137999112780685444),(1190,855784546259771542),(1191,93392766444402401131790344),(1192,107900983300638041969311782),(1194,1107986124788383795),(1195,860291444891771038),(1196,131407076188334),(1197,8892402627796627202245),(1198,9335137996364538290345),(1199,16980566204),(1202,8892235973167320187016),(1203,84122774044726),(1204,12147925126),(1205,122060220588185),(1206,626455997559808350313472327830),(1207,93393356740225405496377380),(1208,1044961022799585444),(1209,3320765255821304053764),(1210,136353804632183),(1211,76171182117838041390874820),(1212,93091568025198314727579684),(1213,100617461989524),(1214,93696104730989123407880230),(1215,732891939054749636707565772838),(1216,100617327853740),(1217,1085473625350602909),(1218,76171219038349435975893196),(1220,106114684543133),(1221,106115489980583),(1222,76171219038349435975631020),(1223,92362802372633),(1224,99517749076101),(1225,103366375415972),(1226,1040433780048076967),(1227,13154689157),(1228,812120101089475198925517692953),(1229,106115557138606),(1230,93392766444406249623814152),(1231,8560081976655523029127),(1232,99517749108884),(1233,1107994922022486151),(1234,107598678076773038438522948),(1237,9224227824150620070042),(1238,693273021061321329719944314885),(1239,93696104703966975753502742),(1240,1044961022799282309),(1242,693273020434118520414937350149),(1244,15369142405),(1245,14094467093),(1246,732891031327367257607480066073),(1247,1126035161940942995),(1248,100067638190121),(1249,87971199107093),(1250,905316444572688532),(1251,93998262389909286474366996),(1253,14429692057),(1254,14430011540),(1255,131956697145449),(1256,1085498367650930864),(1257,136893023199257),(1258,8892375592454497796232),(1259,869299193835159697),(1260,16712081637),(1261,2023620),(1263,7932991765037983121540),(1264,2039862),(1265,113643491687314119574593577),(1266,15369650377),(1267,2040039),(1268,9076811512392852299974),(1269,1040455223679312073),(1270,118210789040275),(1271,135254360244374),(1272,118209782145156),(1273,968389931113570457),(1274,31131979875570177766735876),(1275,1499256),(1276,125357748330601),(1278,91819959591047),(1279,138003609215111),(1280,1466516),(1281,869295344739156125),(1283,123708817088672),(1284,138554572218433),(1285,1085473625686147231),(1286,1013428127618302111),(1287,1085491220154278048),(1288,1085491219684516000),(1289,123709756727456),(1290,115458654150789),(1291,135800424702085),(1292,16711999717),(1293,103366241173657),(1294,792726454291169289),(1295,1085473625686335648),(1296,1139534414541717664),(1297,93091568025198314727579668),(1298,16913268857),(1299,675621314409005080),(1301,8892393620597372362921),(1302,477901681540687221003109269662),(1303,99139185693987379016704008),(1304,15369691337),(1305,8892402626148500578480),(1306,123709756276895),(1307,1013430327111630998),(1308,1085473625753428145),(1309,1085473625350774944),(1310,131951059410985),(1311,14429888665),(1312,15369576596),(1313,139105000104165),(1314,9335183005420965167254),(1315,108203214782563847118823462),(1316,1040435979809603759),(1317,122060220457095),(1318,16980582588),(1319,6936718953624775065733),(1320,125907571744921),(1321,1117002664724062233),(1322,1013416030843011231),(1323,9076653868811560345735),(1325,1085473625216491680),(1326,139101174472878),(1327,1135011022027219100),(1328,103366958029716727928602697),(1330,16912425073),(1331,125355601207437),(1332,16712007895),(1333,16712007863),(1334,122060220211335),(1335,8412616117600708796470),(1336,824251651749724292),(1337,9334921796642577686697),(1338,132506252460239),(1339,99516071067780),(1340,287228385649131817761157406740),(1341,93393799696301145501483044),(1342,1139516820879122592),(1343,13872496534515737878569),(1344,7047444454062500708488),(1345,127008023060630),(1346,1139536062668251304),(1347,8560158541147924627616),(1348,1130538760830238870),(1349,125907571474579),(1350,139104395829449),(1351,11437373172956122243091),(1352,16912425057),(1353,87971199082632),(1354,1117018059497611305),(1355,106115690315806),(1356,16980476100),(1357,1761413),(1359,1918587496001439842308),(1360,108313439338637),(1361,16980254925),(1362,14094344349),(1363,14429888669),(1364,76473413554725100682133657),(1366,8191340775257029165191),(1367,1823973793681547270),(1369,767558490878600102642631122951),(1370,89466672332408328712167432),(1371,767558489956262898957153460249),(1372,1108007568822427798),(1373,2361467001749538963486),(1374,1720341),(1376,68916520251368112685056157),(1377,84122706968709),(1378,1139543212245459092),(1379,70126147096801536703266948),(1380,8892375602350102446216),(1381,125907571515539),(1382,1648379043718479911),(1383,13490135173),(1384,626473529050466816413817733289),(1385,33852284393686771224117264),(1386,1008928925903593630),(1388,905316444572688534),(1389,1040455223410417811),(1390,2804229396311583113222),(1391,103366375415956),(1392,98967322140813),(1393,8892371085555798450311),(1394,936859236700397701),(1395,1135043461646909560),(1396,11437233557518913232918),(1397,767558489734897463724165423142),(1398,1139548160786006189),(1399,693273021577870709375000322056),(1400,9335133471322621812841),(1401,1085494515534733448),(1402,13134545706772720951337),(1403,1040435979809603750),(1405,589329584920792349826102902918),(1406,887308094182588581),(1408,487303957653347351237809644871129435021316),(1409,123709689569481),(1410,1080990362527146057),(1411,113643491687322916674248729),(1414,107599010140683813456879657),(1415,8597128588839674486932),(1416,100617462030469),(1417,9334921801040758481065),(1418,116010624778388),(1419,2454463747024210200803287043874838),(1421,16711983273),(1422,135805055606932),(1424,6494042136800291659911),(1425,1139516821348982960),(1426,8560104498502420471974),(1427,1013416031782568089),(1428,1121523862712123545),(1429,693273020434010430175254290440),(1430,574474002033391393988452622470),(1431,1085491218744877213),(1432,8560081978854747472005),(1433,8560320698774741164228),(1434,13872496536165005320245),(1435,1085497268139065425),(1436,16845930644),(1437,16711712916),(1438,123708951240857),(1439,869295345141858454),(1440,761196308224704645),(1441,8892393620598848618670),(1442,9335137996365679403184),(1443,93393873249063318258499606),(1444,92363339276341),(1445,201761591705604),(1446,8412679160296561352741),(1448,93091014604860055328464916),(1449,1044931881915957381),(1450,711654505246302225),(1451,15436030071),(1453,123709018349721),(1454,139101173710876),(1455,67103316016415098771914884),(1456,864795044384989340),(1457,8560329705974398263431),(1458,114362699792517),(1459,11437373172956055117849),(1460,11437445230550093045801),(1461,693273020434019437374643249160),(1462,16711983305),(1464,1013416029299212421),(1465,765073542712670575809599315990),(1466,123709018349713),(1467,299616552193145460409961259033),(1468,103367511432038939214929939),(1469,15100870713),(1470,1107989974220185766),(1471,31131795439656287464644612),(1472,968378385771577497),(1473,135802303979684),(1474,732891938021731965830582009881),(1476,1026936177453236356),(1477,720660063086321799),(1478,93091014622876103306788905),(1480,143617668984422448746939432964),(1481,19275996696640531701773554442796867654),(1482,4665397427947791726105901918265364),(1483,8892402629996791070865),(1484,299616552193145467007030992916),(1485,1032478566755002106071914717204),(1486,71335072983970160288530573),(1487,1139536063003795624),(1488,8892371098750475092164),(1489,1139516820744904864),(1490,106115691372716),(1491,9076667379610442629270),(1492,139105066926284),(1493,93089354384378223936118804),(1494,108202919607636518030991401),(1495,824242854582960260),(1498,1085497268072390852),(1499,8892199938872743035039),(1500,1085495067505197167),(1501,8892344063958235553945),(1504,9334921800491338113184),(1505,869298094457823392),(1506,107598678076772488547999780),(1507,8892344063958369771673),(1508,8892393616748611764393),(1509,132503634845865),(1510,693273021577830175329086578713),(1513,596741507091464576815783280772),(1514,574473093752453557095543177385),(1516,1013416031312748701),(1517,1013432526336262303),(1521,1139548160786202833),(1522,16712081577),(1523,761192459464155268),(1524,869291496716935328),(1525,1013416030842953887),(1526,74962182511230070920511590),(1528,70126183859670450447646854),(1530,136905708314793),(1532,132506252320928),(1533,16107151425),(1534,126456051982423),(1535,106115489062945),(1536,16980582647),(1537,71637415128336662732808358),(1538,9187527987482803634230),(1539,16711491656),(1540,609136019684333936175377432744),(1542,13909115278344526790676),(1544,626468995062080380993931813032),(1545,851279296895164548),(1547,92367097372725),(1548,131952670613609),(1550,869299194305052705),(1553,9335137994714264338609),(1554,626470506182443390136730591385),(1555,11363739317949035880468),(1556,9335137996364538552496),(1558,1085498917339742412),(1559,1139543212782207150),(1560,8458527407222744183565357043490852),(1562,762606125262424593148619890729),(1563,1085491218207924381),(1564,2072825),(1565,16846364904),(1566,123709756670111),(1569,8892375592454497632431),(1570,693273021061321329719944314897),(1571,693273021061361875310730182673),(1572,136904834842696),(1573,8621046651157975999391358970568708),(1574,1121528808567537688),(1575,123708548317343),(1576,8560226109437932413063),(1577,132506251952287),(1578,132506251944089),(1579,126459139006569),(1581,8855473093254163800136),(1583,1286291),(1584,626470506182443358793266044937),(1585,139104395993248),(1586,76473007604740694329196676),(1587,1139536614974398628),(1588,7748443244663047078020),(1589,626470506219260305545947963561),(1590,1044962122512277637),(1591,2250741493063529701382),(1592,1026935627428962436),(1593,1040437629076996246),(1594,93091014622876103441031209),(1596,11363865452274042462261),(1597,1794196),(1598,16711753768),(1599,8892235973167320187033),(1600,9335137974922383712409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf4173cabd14f1 0x1174423885709aa 0x73c5dd83f1112e 0x22944188c6303b2) (w 0x21cc437826f0a1e 0xe9625d855c84df 0x73c3c9845d0a9e 0xfb421743c398c6)) (q (w 0x257410d8887184a 0x13042fc8bc7159e 0x139c13788310786 0xf0e546845c84df) (w 0x21aa1e7c06515dd 0x23321f6c35b06be 0x211c2778c610812 0x2ddc08384a595de))) (q (q (w 0x1c8c29a854310ae 0x1aac3fb879f1006 0x2072261c6930a26 0x5cc0ee8857079e) (w 0x130c296836d0752 0x135436386cb0c2a 0x1c8c43988970d72 0xfb428986ab1006)) (q (w 0xa9c46641738d26 0x2d1432485e10c4a 0x1b1c35d8bcb0753 0x5cc22e86130976) (w 0x27e435587f70ffa 0x21bc34988c7114a 0x5ce13783ed0a26 0x3441e7c1070351)))) (q (q (q (w 0x1b2c26f885706ee 0xf0c35c84d5187a 0x1f7c0d6853510e6 0xfb40b984c11232) (w 0xd720b9c26f0a26 0x1cdc195426f81de 0xf942ba86670ad2 0x364069842d09c6)) (q (w 0x434397815501a2 0x1f2440187230ed2 0x1aac3fb879f0ff2 0x55a1aec6850d26) (w 0x138c0688313143a 0x221c58882330806 0x1b1c365860306ba 0x92c22c86b909aa))) (q (q (w 0x23a442382cd0532 0x27e435588030e46 0x1a1434988a50a1e 0x12ec1d4435d918e) (w 0x1ff41ae845d0c26 0xd7c0de86ab0fee 0x1a14287826f1062 0x225c45289f9108e)) (q (w 0xb344748693118e 0x2e620dec3a30726 0x137c42b883101a2 0x135461e868511fa) (w 0x1174463889703c6 0x6f426085f9168a 0x5cc1d18393059a 0x18ac39a87e882e7))))) (q (q (q (q (w 0xa9c37b822d054a 0x309446685690812 0x194c08b8115110e 0x1fdc381879f0ffa) (w 0xd5428786ab1006 0x27e4439853506fa 0x211c4638897114a 0x73c0ec855d10ae)) (q (w 0x92c31b84e718c6 0x21bc25884790d26 0x41c0db84a4822b 0x6de29a854910ae) (w 0x211c03281dd1039 0x200c3918b7715de 0x311a0dec6930d56 0x74c423881d01b6))) (q (q (w 0x283c0de88570392 0x1fdc391879f036e 0x27e443986ab1006 0x21bc3498897114a) (w 0x454161883107da 0x19fc4c88402822b 0x6de47e80ef09ca 0x1ca4208852111c5)) (q (w 0x1f9c3f687e90e0a 0x23ec1f483e70c56 0x1e7c3fe85750202 0x1aac3fc87f70f92) (w 0x1a141af85690812 0x225c4528831119a 0x180c2d685e1118e 0xb3431886490c96)))) (q (q (q (w 0x1a4c31b83930532 0xb0c1d184b108f2 0x45622b8115036e 0xb8c49f839503d1) (w 0x124c1e28bc7059a 0x24643ef84ad092e 0x1dcc5c44115822a 0x235c08a8172836f)) (q (w 0x3ae07580990bea 0x33e52180cf0fa1 0x66204cc09901d6 0x45611280eb821a) (w 0x5ce112840901d5 0x159c5548aa308b9 0x2ea43f9419983ca 0x24c40c0819c837b))) (q (q (w 0x36c5ae41c98736 0x21ca0ecc8310f32 0x1fe40de81d90392 0x219c46386850d56) (w 0x170c5bd86930152 0x139c04c85f50332 0x72428988308393 0x17d404c84e70332)) (q (w 0x77643888968393 0x1ae004806b0141 0x297426480e305b2 0x1dcc26f8aa1071e) (w 0x1b2c3dd8aed13ca 0x117435c84d5053a 0x7740f285671546 0x1a1c02b8b068143)))))) (q (q (q (q (q (w 0x211c439829901b6 0x1eec498837714ba 0x15e28986930d96 0x9c36783131825) (w 0x1174271861918ce 0x19d433b86b90f36 0x219c60c883100ae 0x2640ee81c90142)) (q (w 0x21ca0e4c5f516f6 0x1aac3fc81d9173e 0x231c41886850a26 0x170c0ee8b3d10ce) (w 0x2dec34980990152 0x25b2054c1c90bea 0x55c0a981ad01f6 0x19dc250818483b3))) (q (q (w 0x109c2d541858d96 0x54a0f1c6330486 0x200c39187030216 0xa6406d8687160e) (w 0xe6c52e884710e6 0x144c34983770742 0x2d9c5ff81548217 0x31c0ec422d821a)) (q (w 0x1c8c1168887174a 0x21cc58388030ed2 0x186c33c85130d26 0x2294034810b0d9e) (w 0x20c402b867713ca 0x221a063cb7b10ce 0x233420481150c9e 0x3dc073800903c6)))) (q (q (q (w 0x186c13d80c7030a 0x2294034810b0d9e 0x19dc33c86bb13ca 0x15c289866d0cea) (w 0x2cf44338c191062 0x2dec0e480a903ba 0x15e34985f50132 0x40420384cd12e5)) (q (w 0x2c1462d40a98e72 0x2860508198818f 0x1fd4085c0db108d 0x32a0c2c3770742) (w 0x24540c281811376 0x6f40cd86770d76 0xbb434385130d26 0x15c27380a11062))) (q (q (w 0x21ea0ccc0990bea 0x21cc3428ba30362 0xd3c0cc81b1918e 0x20c42898693021a) (w 0x17d402b84e70142 0x2f3442341998132 0x221c1df8bd910ae 0xd6c58388030e46)) (q (w 0x220dec5130d26 0x2914073895f14ae 0xbdc5898a731622 0x221c291839b1262) (w 0x6640de86c110e6 0x15c27380a11062 0x2644e780990bea 0x1ae41e086ce8333))))) (q (q (q (q (w 0x726176819b030a 0x24c410386790629 0x7240de41d98736 0x20c4289869310e6) (w 0x76404c84e70142 0x7262fa80570332 0x22944668c6d18c9 0x16b446985cf0b6e)) (q (w 0x6640ec81c903c7 0x17d404c84e70142 0x77c42340a180ae 0x36c1d6828b0333) (w 0x1b3c0658b670c3e 0xbb440181850ed2 0x4341a781b10d56 0x231c34285130d26))) (q (q (w 0x21cc5898b228363 0x20c40d881bd110e 0x1fcc35d8915167a 0x2642fa80a108ae) (w 0x36c0cc41b180ae 0x24541d680cb1782 0x6143b486bb16ce 0x6f417688030336)) (q (w 0x1a4c4398687160e 0x28459e88310a26 0x17d402b81b103b2 0x273c57881e28197) (w 0x2640508b3d0196 0x2640ee80570bea 0x26606480f880af 0xe6c328861f0d9d)))) (q (q (q (w 0x1572050c7f30cf2 0x271c5b340cb896e 0x15e02b88d6830b 0x5aa070c0e10321) (w 0x222a0ccc3cd0fae 0xd2c08a419b8dc6 0x19dc0db41158d2e 0x6f65f18aa30363)) (q (w 0x1b3c365857d0339 0x1e6c1e08a988393 0x1b2c0e48c3a83b3 0x22242dc888e83c7) (w 0x30e402b422d9122 0x9be0f2853280af 0x5ca145c6690e71 0xe4a0b9c5110d36))) (q (q (w 0x17040b9435d8746 0x171c0d980de82e7 0xe4e1688a5c81bf 0x291a1cac1e51231) (w 0xa4c00c43a39772 0x19d460840198176 0xea63068a431236 0x2bda169c2d304f5)) (q (w 0x6743654245848a 0x2b041f58192833b 0xf060d683e0877f 0xfdc04285f30899) (w 0xf361018ba48787 0x11fa1f5cc2d0c95 0xa9c37b8705054a 0x26d40fd800e854b))))))) (q (q (q (q (q (q (w 0xe6c589892c801f 0xa9e2f9897083f7 0xfb646685bd1149 0x2b1a203c4091331) (w 0x114221441181da 0x24844184427889a 0x4341a7815088ff 0x36c39744a18a26)) (q (w 0x38c5f344a586b6 0x12de3f78165095b 0x26a0cfc05f033d 0x166204dc4090202) (w 0xc8e3fe87470646 0x130e08381af02a9 0x26aa14dc2c70535 0x26b437a44eb8772))) (q (q (w 0x12a40a74523955e 0x8ec3528b7c829f 0x233405988c68a93 0x1e7c3fe809a8aab) (w 0x155e09687b88137 0x158204ec09d0d55 0x87c5c8457583be 0x157e2a1855e8afb)) (q (w 0x1046272841109b9 0x11a423e866509d9 0xdf460686aa88d3 0x29521bec68706aa) (w 0x13b652d8a0b1472 0x14c622c845b0a61 0x14c426089e517c5 0x74c2ae84d50d72)))) (q (q (q (w 0xd1441045318ac2 0xdb40c3458186b6 0x1ae426a84df0a5a 0x14c42b086b90d96) (w 0x16660dd809c8a63 0x18542d3c39f0d9d 0x14c62a085308b57 0x1a1c5bb45c39162)) (q (w 0x170e02b85c28beb 0xba44c5895f0669 0x8345d283db1846 0x1d3c0b482f70736) (w 0x2a0c2324169973e 0xe7c123873f0d9e 0x4cc5d3833904ea 0xbfc00380050d4e))) (q (q (w 0x87459f80aa800b 0xa6c12a80fb115a 0x1e6438e873b029a 0x91e2e580db0376) (w 0x18c42488af107a 0x20644548b4d1872 0x14436882710b6 0x1d3c0b48b7b00ae)) (q (w 0xa6e20b84fc800b 0xba62698a9b18d1 0x20f45a68063048d 0x216c40c88a9115e) (w 0x2124174886d104e 0x15c3a780051872 0x762002c16916f6 0x134c54d816d0a8a))))) (q (q (q (q (w 0x140b4c5c31162 0x15c0b4400580ae 0x5b602b88b082d3 0xe6c0fd81810141) (w 0xf4c0c0845c8143 0x4cc26d83370a8a 0x2f6453e82e905fe 0x5b4353873f0142)) (q (w 0x1600285c302d2 0x2861e9894d14b9 0x2d420b4c4950c91 0x2c1c32e865914f6) (w 0xa6a123cb9b0ff2 0x8404a429b8a8a 0x213a010c18f031a 0x54c034883b035e))) (q (q (w 0x1aac39788030e46 0xba62a284a2831f 0x1172251c06316d5 0x170c50384fd891a) (w 0x153a312c00503ca 0x2974092877b025a 0x12342b384c91442 0x18940f285c30ac2)) (q (w 0x496002874f04de 0x1322137c76f12f9 0x150425e8c631546 0x7945ad8561091a) (w 0x18962a287e28b87 0xba42988a0708b9 0x1172174c1e50b86 0x18c629885c38ea6)))) (q (q (q (w 0x1b1c319c66d1511 0x18c614186308c73 0x18f646a86d71171 0x5420d5c3850355) (w 0x2fa006c155001a 0x137231fc4c505ba 0xe0c61a464f8f36 0x19f62f08ad08ca7)) (q (w 0x55401980350b2d 0x12f42b340338092 0xbf416d40498c4a 0x189639383e1097b) (w 0x118c39c85210549 0x11f43e4879f0ffa 0x55421d871d0e36 0x16cc2b4851109ea))) (q (q (w 0x7545db42a58812 0x616176818488c7 0xbdc24086511749 0x1544230447d8186) (w 0x1486306871089eb 0x4b44b586c30a05 0x1aaa361c4d30d4e 0x312c3ad45bf8b7e)) (q (w 0x2832371c2ed0eae 0x151444046e583aa 0x1be61b080108def 0x91a37fc5ef12ed) (w 0xd64343860503ea 0x1ff405445d18ba2 0x2212054c6970f3e 0x150444247058a8a)))))) (q (q (q (q (q (w 0x1c7e02b88d48e2f 0x25da2e9c5d3119d 0x131c5ba47299666 0x1cf607684e08e77) (w 0x1d3e5478b67153d 0x1d4e44382ed0509 0x2e4a3b8c9210b35 0x1e440cf80a90c76)) (q (w 0x15dc3e387cd0e8e 0x257c46c86890c0a 0x1024288810d11a6 0x229445888870bee) (w 0x248c49386b10d6a 0x2401788630bf6 0x15a42cd80e70626 0x8140f785e5119a))) (q (q (w 0x2362054c207118e 0x1a5c04d419f8dae 0x21ca04dc05f00b2 0x235c3b888310152) (w 0x236436b88d28153 0x1ad43388b0e8b37 0x235c189828d0d62 0x18ee02b86da8bf7)) (q (w 0x117461684af0c8d 0x1134262881c8c8f 0x1d1e02980630db7 0x9d414382911685) (w 0x9b40b989008ef3 0x15c0cf426d91a6 0x67e43388d704da 0x2782136c9231161)))) (q (q (q (w 0x2a4418826d033e 0x20c44e988d70ee2 0x235c3b880a910ce 0x85c2b88c48833f) (w 0x1a743c4828702e6 0x1ac41f188b1110e 0x219c1a38923124e 0x15a416387dc8ef7)) (q (w 0x312440e86890c0a 0x8940b981e71202 0x236434e85ad0ef6 0x1ac435a88b1110e) (w 0x7bc49189271872 0x1f72163c867068e 0xb1434486050ad2 0x8940b989011892))) (q (q (w 0x249c458869d110e 0x16b41a389230d62 0x225c4338c3911b2 0x20c435a82c703de) (w 0xc440b9869c858f 0x67c16388bc8d3b 0x21cc3b880a90bf6 0x5ec10c40a991ae)) (q (w 0x22c40b988cd0bb2 0xc0435684df09a6 0x5ee433898f0d3a 0x236412a868b1215) (w 0xa3446686cf044a 0x86410985d90afe 0x5ec2d680d1004e 0x7bc176869d0d5a))))) (q (q (q (q (w 0x219c034898f0602 0xac10c417b93c2 0x27920cfc4e51482 0x8642f783f7158e) (w 0x12aa0cfc19f004e 0x67c45242c783aa 0x5ee418830102f6 0x235a0cfc225135d)) (q (w 0xac4cb417b82f6 0x17661fb8ac68aff 0x76c05f8491016d 0x25e43ac815483b7) (w 0x7341f145fb821a 0x45c143828d10ae 0x102407682c10426 0x137c17682250a12))) (q (q (w 0xc4444385ad1892 0x249c35a86710d1e 0x15c443383010d62 0x2fa2188ca19119a) (w 0x1ac450b8213050e 0x249c4e0477b83ca 0x22f443382190622 0x2cea188c3010ef6)) (q (w 0xc443bdc0ed0056 0x17662ec87be8623 0x234c4bc82c512dd 0x17a4345837f044a) (w 0x1ad447f88870b5a 0xa4414688cd124e 0x1dec10c82131432 0x2d24433830103de)))) (q (q (q (w 0xb02162c311112e 0xb0634d82250812 0x5ee46b82c502f5 0xf8c50b828d0435) (w 0x7942f8825d0d62 0x58212ec8970d6a 0xb164778165095a 0xb14076801d02cd)) (q (w 0x2fec12e4311839e 0xc045f28c3911b2 0xc3c1c2884684bb 0x28b2187c0d101d2) (w 0x12b613a8277051a 0x1dee3588c0111b1 0x97445e88d30dae 0x235c5f288d702f6))) (q (q (w 0x16bc469425d82f6 0x86c2b482850ef2 0x7bc1f283f7118e 0x35439b47898602) (w 0x544195800d085a 0xbb4086869b0bf6 0x4c409b80088bf7 0xac01384e08263)) (q (w 0x1172270c4d3026f 0xf94142454b8a96 0x137c26e856901a2 0x7bc2d685f1118e) (w 0x1a8444382ed0ce2 0x1ac435087bd0d6a 0x5ec46b85e5119a 0x31aa054c0a904ba)))))))) (q (q (q (q (q (q (q (w 0xf8c46c81eb098a 0xb840bf8377070a 0x26045d3417b8bf2 0x25943bc823303d7) (w 0x55c07d80531506 0xc1c3ae87210efe 0x50c0f786a702f6 0x9762fc885701b6)) (q (w 0xd6c484810516e5 0x14dc1e745e581b6 0x50c0bd825d1162 0x5ee2a8885701b6) (w 0x12941ed83cd13f1 0xc34183865d06ee 0x1a1c3bf871d128a 0x179444380db06b6))) (q (q (w 0xef4055425d83de 0xddc1c283db11b2 0xf9c30543cd85c2 0x196436982850aee) (w 0x231c4fc86ab0cba 0x1a1c0f7827d0406 0xfb45ca43cf914a 0xf3c5d28777174e)) (q (w 0x1c843fc85230fc2 0x1d6c3ae89450f96 0x22c435383cd060e 0x3ec08380fd0206) (w 0x221c0bd88a504ba 0x19ac31b82e10bca 0x36c1ad81ef0a2e 0x1a9c5d340fd90ae)))) (q (q (q (w 0x2f3407d88b10207 0x8ec31a417b8efe 0x1a9c14d83c5066a 0x146445888a509a6) (w 0xeac1b5817b0a26 0xc045d283db14be 0x50c002817f06b6 0x1464622417b85c2)) (q (w 0x79c40e8bc9114a 0x5ec148828d07c6 0x1d74390885705c2 0x1446c8385060e) (w 0x36c07e88bd0286 0x141b1835b03de 0x1607e88bd0286 0x9c401587891199))) (q (q (w 0xd8c2fc84c11592 0x22940a680530c62 0x144c28c87211162 0x242408285e50eba) (w 0x22f4002888705da 0xd6c0f7885701fa 0x2d8c433400581b6 0x16b41f685d50ada)) (q (w 0xc845ab40fd914a 0x1504327417b8d1e 0x220bfc4d30a8a 0x175407e88670412) (w 0x81c43340fd914a 0xd6c1b0825d90e6 0x6b415e83e284e3 0x1c8c3a0815704b2))))) (q (q (q (q (w 0xf7447b885684b3 0x2ada190c1ad035e 0x234442b86ab0caa 0xeb45d288f7110e) (w 0x1c6c15e870107b6 0x200c1908157018a 0x246c36a40c584b2 0x3140abc89703ba)) (q (w 0x219c42380fd00d2 0x83407a80e70626 0x146406881ef040e 0x2a41388a31114a) (w 0x143448d88d8818b 0x2d7a12cc6a90da6 0x2641b180070962 0x160c0ef86cf01f2))) (q (q (w 0x5fc26e85610aba 0x134c0ab8259117a 0x122c5af4157804e 0x3e404c800709fe) (w 0x5fc2b0855d0312 0x1f442f6815884b3 0x1b4c28688d90c1a 0x1aa412c88bd01fe)) (q (w 0x9c0ab828d0426 0x28c40548831018a 0xf4c3658a90818b 0x268c19981650cf2) (w 0x22f428a837d112e 0x1d4448f817f008a 0x134c0bd86a712d6 0x77452186d482af)))) (q (q (q (w 0x27fc2b081e5112e 0x2cd428a88bd02fe 0x221c48489450ff2 0x3f4004884702ae) (w 0x38c268892101d2 0x7bc0688027018a 0x24d451888a50152 0x3f636988bc818b)) (q (w 0x5520abc069049d 0x8620acc059006e 0x134c2738011026e 0x4dc268424f90ce) (w 0x93e269824f1062 0xd34418812d110d 0x108c4f4425986c2 0x14640c742718d46))) (q (q (w 0x137c55388a501a2 0x96407d84d3121e 0x11744f58b88831f 0x86441888d1031e) (w 0x15fc268813113e2 0x134c12788bd04e2 0x9642c988c70d0a 0x2ab4004424f90ce)) (q (w 0x137c55380c902ee 0xc8609884d30a82 0x11c03180b91039 0x240d08b0314da) (w 0x137406483e50806 0x20c446384d309be 0x15144f8888709a2 0xa1c0c7832108ba)))))) (q (q (q (q (q (w 0x86410b883104ee 0x1a140f784d10262 0x9642c98a67118e 0x93c5ab88cd10ce) (w 0x20c2023c4d3026e 0x138426882190022 0x139c12c8047117a 0x11fc26f401190ce)) (q (w 0x139c10c83010df2 0x2a4062886709a6 0x1a40d0404789c2 0x233435388a5110e) (w 0x13fc1ce8501083e 0x1a428c809c826f 0x6bc48788a5031f 0x151c2a0885708ba))) (q (q (w 0x240bd81370a8a 0x11fc07a80e7108e 0x1a1426981ef01a2 0x2dec2c98867118e) (w 0xac10c830107ca 0x4402388bd0e7e 0x134c26f80c50152 0x11e28c8b068023)) (q (w 0x23345ab85690f41 0x225444341378d0a 0x21cc41888470bca 0x25a407180e5019a) (w 0x1a8c28184290012 0x24d401584d303de 0x315c09b40cd90ae 0x231c0f780cd026f)))) (q (q (q (w 0x1504193417b87ca 0x145c45288bd07e2 0x2554142424f8a32 0x165c10e824f08fe) (w 0x1a9c2818501080a 0x2d5c49a80d109a6 0x15a42bc87c70ffa 0x1a141f281ef119a)) (q (w 0x96605480c5118e 0x107c2828a3708b9 0x229445e83f10643 0x39c28c85170012) (w 0x24d4015887308fe 0x15a43a9437d8152 0x231c0f788cd04b2 0x31449a80d107ca))) (q (q (w 0x38c418425986fa 0x140c214824f0012 0x93e26986a3073a 0x9661278c5704b1) (w 0x4449a802b02f6 0x19220bdc0a9018a 0x267c20185fd08d6 0x2564004817d0472)) (q (w 0xa1c14889df01c6 0x86c443883104ea 0x93c180834506b6 0xac26986a906fa) (w 0x2a40628011126a 0xbac18788d8849f 0xa4414689250d9e 0xd1410d8009110e))))) (q (q (q (q (w 0x20c423f8a3f01c6 0xac463868503de 0x2a40628011126a 0x21cc353847c861f) (w 0xd7c1ad8887112e 0x1c0c187835f869e 0x315c2b485790f9e 0x5ec12780cd119a)) (q (w 0xf94463868503de 0x33605480c50022 0xb141aa81cd112d 0x5ee1af883108fe) (w 0x28aa09bc137118d 0x22f4235866b0bc2 0x4dc5418adb0806 0x5ec12c424f87ca))) (q (q (w 0xac0628935019a 0x3fa12cc0a90022 0x10a445e8009049e 0xe7428184650a8e) (w 0x96409b86a31506 0x1aa40f780cd02f6 0x24d401583e509a6 0x33605480c50022)) (q (w 0x16c407fc5690509 0x1c0439a80a3045e 0xecc3ab827d0e8a 0x2424176821b0762) (w 0xd3c0f783010dfa 0x1ae414d845c82f7 0x187c1b186cd0cda 0x229445e83f1101a)))) (q (q (q (w 0x134c39785190a2e 0x24d406888c70d0a 0x112c320814a845f 0x27e44e78c5704d2) (w 0x211c0d7822f0b5a 0x21cc0ff80f50626 0x13c026804102f6 0x215c004834f005e)) (q (w 0x32444388d11062 0x3ec4f884d10262 0xac49a80d1019a 0x31446380a907ca) (w 0x4639f80110496 0x582062c6d5112d 0x24a453840cd896e 0xbdc24083350263))) (q (q (w 0x24b418984de82f7 0x5ec338805706c6 0x21cc10281ff174a 0x22c41b0835b10ce) (w 0x26c4b288a4845f 0x1aac29f87f700a6 0xcc40d7856906c6 0x5ec42b88cd18ae)) (q (w 0x231c5d281350a92 0x92c10381ff040a 0x15c46c86830d26 0x211c07d831f0a26) (w 0x34c56e409b83ee 0x5ee29f872f00d2 0x181c0bd81ad1475 0x4dc5e28363044e))))))) (q (q (q (q (q (q (w 0x211c07d81ef119a 0x1f2404d886703ee 0x1aac3fb87fd0ff2 0x15c46c86830d26) (w 0x444588513045e 0xe220bdc8c70152 0xbdc1db81351336 0x10e406886fa849f)) (q (w 0x5ec1278857027e 0x15c46c86830d26 0x7dc42382f70286 0x44458822f0136) (w 0x2c7419a417b8152 0x22945458009009a 0x10e426180d100d2 0x8445d2813510ae))) (q (q (w 0x200c391817b041a 0x236434186930d56 0x211c17b851300ae 0x8bc04d886703ee) (w 0x5ee05480111162 0x9144cd89290011 0x8442b68ba50272 0x164c60c8859041a)) (q (w 0xbdc04d817b0b5a 0x2a4008822f1162 0x15b459688668137 0x2a2c45283ed0baa) (w 0x5ee2d680090192 0x234a122c56d0fc9 0x21641f685b712ca 0x1040278245119a)))) (q (q (q (w 0x5d2026c5ad009a 0x9ec22e82fd0d7a 0x229409c879d0c1e 0x17542b686a5176a) (w 0x219c60c8859174a 0xac104820f027e 0x16b40a1804d02f6 0x1b4c3a688bc8057)) (q (w 0x315c11d82e11806 0xac2c989f9139e 0x22c402b88d90b5a 0x20740e281a28057) (w 0x14fc2528063108e 0x18fc469404d81f6 0x524452881d0ba2 0x4e60d6806900c6))) (q (q (w 0x54c06d8193108d 0xa1c02681ad0272 0x3ec3418867042a 0x21cc58388030e46) (w 0xe14183404d918e 0x804026413981b6 0x5c414c827b041e 0x4fc37a818b0e92)) (q (w 0x50c0058023004e 0x1cbc0d68139108e 0xc1c1c182ef05e2 0x19a4279803500a6) (w 0x15c46c8683061a 0x1fdc3cf81ef0e06 0x200c39180fb02a6 0x1a4c2898873160e))))) (q (q (q (q (w 0x76c057404d9162 0x9d4143828f016e 0x2e943af8212815f 0x215c0da881d015e) (w 0x6b4029804d026a 0xf2c341872f02a6 0x4e4423872301f6 0xac58388030e06)) (q (w 0x8bc43986930a26 0x7bc458805711b2 0x2be0ef80fc809b 0x4e442382131406) (w 0x15c46c88030e06 0x144c4398b0703de 0x2bc0c941498d26 0x4e44238149051e))) (q (q (w 0xac58388030e06 0x236411786930a26 0x3440f788b100ae 0x64a057c873009a) (w 0x2bc011813f038e 0x4e4423804d01a2 0xac58388030e06 0x15c46c869303de)) (q (w 0x8bc45885130286 0x280c423402390e6 0x2c1c40187030272 0xae0f786930a26) (w 0xfbc452849d0879 0x22f42278b2f0ac6 0x1ecc3c386d306c6 0xc42b886ed074e)))) (q (q (q (w 0x14d40158867042a 0x19a417888e7038e 0x1e4409c8309108e 0x20043a087030f3e) (w 0x7bc58388030fee 0x15c46c86830d26 0x8bc07d88b10a26 0x8c146837710e6)) (q (w 0x65400580a90136 0x2e0a18011027e 0x8542ea87c11149 0xd8c45e846310ce) (w 0x4fc00588d90da6 0x22c40a18057003a 0x4404d8023051a 0x6b4002400b8152))) (q (q (w 0x2f641f08005908e 0xd8c45e82e10057 0x2c09a82130da6 0x21cc011828d174a) (w 0x22c402b88d90136 0xaa005c0a90022 0xcf2011c2e108c6 0xc2410e82eb0ffe)) (q (w 0x200c3a0870304aa 0x229403485d513c6 0x2bf400e80270f82 0x8c43382150426) (w 0x7bc1bb828d174a 0x8e439835b0d06 0x15b400e8573010d 0x9442c987c10d4a)))))) (q (q (q (q (q (w 0x2a5c45285ad10b2 0x2f344f18b0710ae 0x1d744a287210ff2 0x236434981ef0272) (w 0xc7c289814300ae 0x2a5a015c86706b6 0x1c8c1ef8153020e 0x278c1098803050e)) (q (w 0x2294068802700d2 0x211c59781df0326 0x1a4c4338ae10056 0x21cc1ad831f0a26) (w 0x2f640028bc28057 0x22f4011802b08c6 0x236434986d306c6 0x22c4439851300ae))) (q (q (w 0x15c51d8362800b 0x31ca011c0051162 0xae42c8593041a 0x215c03181d11039) (w 0x144c3498439013a 0x3f2018c1ad06c2 0x954031881d03ce 0x2b7c1e98333043a)) (q (w 0x200c3a0803101a2 0xd84011802b0d56 0x1a0c34981ef10ce 0x22c4289805711b2) (w 0x8e00281f7108e 0x2534199899b0261 0x8c0ff8205174a 0x44054800b000a)))) (q (q (q (w 0x15c4968362800b 0x2e05480111162 0x34407a8439108d 0x1da419482eb062e) (w 0x1a0c34986ab1006 0x434289805711b2 0x2b8c62b4023869e 0x215c01189f9139e)) (q (w 0x2400583ad11ee 0x4445880a91252 0x7fc1038005110e 0x26344e7400b840a) (w 0xf42ad40238b5a 0xe9c19484550cc6 0x1da43e48809006a 0x14ec29c80d901a6))) (q (q (w 0x14fc40187f90de6 0x8c355829f0872 0x23dc15b8857035e 0x23643418693075a) (w 0x231c1a7810d0a26 0x1224315402386ee 0x2b7421982a109de 0x4dc2b4870f08ce)) (q (w 0x1bac57987e7119a 0x340698053085a 0x4340f7872f0a7e 0x1c8c3b48299118e) (w 0x1fdc3fe879f1006 0x236434186930d56 0x22c4289834f00ae 0xf0431b80a90022))))) (q (q (q (q (w 0xe64423802306c6 0x7fc005899b0596 0x15c0028887040e 0x7bc05480111162) (w 0xae26b83868047 0x18bc0a58009087e 0x315c2f3899515e6 0x8c2d689f9139e)) (q (w 0x2c4cd838b0596 0x2a410381ff040a 0x211c59780fc8017 0x8e02b88d9070a) (w 0xa443698bc91179 0x273c170857f0436 0xc602b88d913f2 0x1cdc4528c1d02b1))) (q (q (w 0xe0c1bd822b0046 0xa8c06a80dd06ee 0xcac4848979075a 0x1da4391870316ce) (w 0x15c46c86830d26 0x92c1a7810d0a26 0x252011c2e105da 0x18bc32589d1098e)) (q (w 0x64c0c6836f04f6 0xf7c1d686fd01a2 0xddc1c2884703be 0xf657d864a806b) (w 0x1cdc1c6802f0c5e 0x36c06a80dd108e 0x133c3b6404d843a 0x10b402f84350e6e)))) (q (q (q (w 0x6b41ef804d02a6 0xcac1d682a30bf6 0x1d74380872116ce 0x15b401a89790eae) (w 0x1a4c45283ed0b7a 0x144c02b88d90d06 0x16b4176834f021a 0x29542f28856806b)) (q (w 0x22f401a8b2f108e 0xb8401187a50da6 0x144c02b88d903de 0xd8c10182090496) (w 0x8e43980570062 0xec29f819709dd 0x2aec1158737085a 0x35406e838306f6))) (q (q (w 0xcac48489790546 0x1da4381879f16ce 0x8c58388030fee 0x92c005887305da) (w 0x2364341869303de 0x4341e5851300ae 0x221c1a780111162 0x15f2005c0a9000a)) (q (w 0x194c06a80dd06f6 0x1c0c195890912f2 0xbb41a786830ed2 0x2ed400e87ac8047) (w 0x164c45e83f70f82 0x2c1c36988a506c6 0x2334011880313c6 0x1a4c0f78873162e))))))))) (q (q (q (q (q (q (q (q (w 0x434289805711b2 0x25a4384402390ce 0x183c20c842108ba 0x15b41fb85851742) (w 0x17542c988bd114a 0x1b4c1b185ad10b2 0x236434186930d56 0x1172018c86700ae)) (q (w 0x10640d688570abe 0x1d1c5d081550986 0x22f459784c1108e 0x144c02b88d90da6) (w 0x10840378446806b 0xd63078034809b 0x22942b683f70b0a 0x21642ea85931832))) (q (q (w 0x1c8c433810d0b5a 0xd3c01180311006 0xfdc015409b8a26 0x1745a5862a815f) (w 0x94c12a842b15d2 0x454112840f05ea 0xd3c08685130d26 0x136262804c80bb)) (q (w 0x17446680351769 0xfdc0578009005e 0x4340f782110bd6 0xd631b834f1162) (w 0x20740e18ba11179 0x13621085df009a 0x13c427984830825 0x1994303851b015f)))) (q (q (q (w 0xfc42bc857b0c8e 0xbc10b804d07ca 0x10c443381ef0006 0xbe2ef858f118e) (w 0x181c28d8ab3015d 0x15ec32386670cca 0xf9437883f10af2 0x177c2c7843103de)) (q (w 0x82c0158008809b 0x70c56488bc815f 0x2bc10b801d0db6 0x1a4c2ef802f009a) (w 0x43402b88d90d06 0x26c01a88c70f92 0x1d043fc87f70f3e 0xc440187690e46))) (q (q (w 0x22c40118513069e 0x89c02e402f90ce 0xd4463802f119a 0x1c8c3b4886703de) (w 0x1fdc3fe88030e82 0x144c1a780230062 0xbe31b88b10136 0x4bc4238399077d)) (q (w 0x1c2422e4035914a 0x2dc05f8491097e 0x12fc63d845c809b 0x23401f80bb096a) (w 0x12fc40b403f94ce 0x207401f80bf009a 0xd60a18a67006a 0xf942c18b370879))))) (q (q (q (q (w 0x15c512403f8bae 0x131c1f5404d9162 0x175c40e804d0e12 0x64a02ecbb50c1e) (w 0x4bc04a88470732 0x2ed4307805d0162 0xd41068211007e 0x14fc15e80d1035a)) (q (w 0x1a45c282c9119a 0x7bc01788a502e6 0x15c46c86830d26 0x1d043918867021a) (w 0xc440087911006 0x26c289834f0046 0x221c00583631162 0x444588057000a))) (q (q (w 0xfdc5da40058152 0x21642ea8c19114a 0x17545c2400b8496 0x219c00585928047) (w 0x15c00280c48017 0x1605480111162 0x7bc068830708fd 0x14943e0402f800a)) (q (w 0x1b52018cacb0f8a 0x2a400888b100ae 0xfe0138b40806b 0x50202ec9670199) (w 0xc44377808d8cae 0x79401f805d063e 0x26e5e98362812b 0x80c04d82e106c5)))) (q (q (q (w 0x12b204dc1e5007e 0x2540b040af850e 0x26c10d409583ca 0x2403889fd01de) (w 0xc7c057809501c6 0x794188803f00ba 0x2a400888b100ae 0x144188035112e)) (q (w 0x22c402b88d901fa 0x13201fc0a90022 0x29da026c0a90022 0x11fc3c186ef003a) (w 0x225c02681e510e6 0x1760028831006a 0x23bc4b3831f0791 0x229204ac16107b2))) (q (q (w 0x1aac469850f0062 0x236434186930da2 0xa3404a403180ae 0x84c13a8277050e) (w 0x1e0a04ac30103ca 0xc204ac095003a 0xe14005802f1266 0x86410988470522)) (q (w 0xc0404a802701d2 0xfc0268b7b00ba 0x144188035112e 0x44458805711b2) (w 0x7d407f40058152 0x462a08ab88017 0x9b2013c2e104c5 0x1cf2017c4870a12)))))) (q (q (q (q (q (w 0xbfc004803187f2 0x134c0be85570f2a 0x1ed40908806806b 0x5f40968035010a) (w 0x12bc2a5403589a6 0x3a4628894103da 0x2b643da841f1496 0x4842fc84d10012)) (q (w 0x1f0c5f8403f810a 0xb8c01f800307f2 0x214133826b05c2 0x231a01fc0350bf2) (w 0x13741f283f70016 0x58c068847f05da 0x1ee44668035110e 0x2e41884d309a2))) (q (q (w 0x231c0fa88050341 0x5bc565887310de 0x14c039800901c6 0x1ee446688590016) (w 0x219c1a6803109a2 0x134c01a8887007e 0x142c41888a51162 0xbc46b85170a2a)) (q (w 0x2542005c551000a 0x16d42b48af5044a 0xbc1f486e2805f 0xbe34c82ed171a) (w 0x139201ac5e914d1 0xcfc476403f81d2 0x1444203404d875e 0x243c1fb86fe80bb)))) (q (q (q (w 0x9ea039c6710cde 0xc9c2814095856e 0x2a625f8c288137 0x252057c00301f1) (w 0xda4326864b052a 0x190c1688634812b 0x2de1c683de8163 0x193205dc4bd07b5)) (q (w 0xb441c640b18162 0x2fe4c481c71416 0xdc4340852b0d7d 0xb4452e8c22819b) (w 0x17c02c86ec81a7 0x744052801880b3 0x1fc2924019859e 0x35622b8ad4814b))) (q (q (w 0x1df206cc293012d 0x4cc19c40fd8852 0x2e5a07fc6a705fe 0x3b450a411585ca) (w 0x4d6074815e8263 0x240c41c80c90011 0x2be00380ae826f 0xa626e80290a59)) (q (w 0x11a2093c12711f1 0xa24155414988f6 0x2e7423b415986d2 0x5c643488b082bf) (w 0x5d641380db1079 0x220bdc0e70635 0x844004418b9362 0x146444c418b8316))))) (q (q (q (q (w 0x63652988af0586 0x2b9c36f8a091121 0x22dc36888ba832f 0x18f446741a18f0a) (w 0x21942e988a08347 0x36c59541c38e1a 0x71e30e85a6838b 0x1a440488acd11f5)) (q (w 0x3401d874e83a3 0x43437984a1064a 0x3640187230ed2 0x63201dc6a902e1) (w 0xd0405941718286 0x6361cb86508167 0x2de2053c1d3014d 0xd2c0b941d38d36))) (q (q (w 0x76e26c871682e7 0x194a0f6c6910b7d 0x19b433e41f78d16 0x1762e0805c8403) (w 0x8a04ac1590129 0x4a432f402386c2 0x82e1a5869c840f 0x2f5200ac2ed0029)) (q (w 0xd2c164420d84ea 0x85633a885e8423 0x155206fc24b01bd 0xd0c0c242198682) (w 0x52634b8148830b 0x55a017c341005d 0x1a3449d41578b82 0x3ae34b80ea844f)))) (q (q (q (w 0xc8a115c6870949 0x1704160422f8d32 0x7f61a081fc848b 0x91a007c68d001d) (w 0x16c401942478d0a 0x2e9448a8b248067 0x93e11d85490772 0x2612128c1e50ed5)) (q (w 0xb843d5425992b6 0x2bd446342679182 0x22d213ec8cd10ce 0xc2a142c8b315ea) (w 0xa1e17683430d16 0x94a144cba50669 0xe14479425395d6 0x151c2b0428d8d16))) (q (q (w 0x191424787d08527 0x226c2d6860d1456 0x31e06386e705c2 0x25145a880dd0029) (w 0x1d943ea86e90ec6 0x13544f240158656 0xa860408b308537 0x262a104c20904d5)) (q (w 0x12c15d42a394be 0x90e2eb82430296 0x1a1c4bc8c6f1211 0x7458a42ab868a) (w 0x188a00ec0ef0262 0x1652077c29708ea 0x1392098c6290442 0x1c54393422187fe))))))) (q (q (q (q (q (q (w 0xb06254843a856f 0xd92161c2dd05a5 0x1a2421b42c58102 0x24e2ea80928593) (w 0x822169c1d51231 0x10c12442098102 0x1940da853e8493 0x2f42378096836b)) (q (w 0x25e13a82cf1502 0x94a05ec91b1509 0x87e10f87690e82 0x2cd2129c99b10e5) (w 0x2ce43dd426f84de 0xb76260884a859f 0x22172c39b10e5 0x1c1422e42f58ee6))) (q (q (w 0x175c385430983b6 0x4ac07e430d8ada 0x56e0ad855881fb 0x71200ac2250029) (w 0x52187c28d0eb2 0x5617683430d32 0x188a188c41b0885 0x1d3410482c50542)) (q (w 0x2dec104c2e10bf2 0x49410442a18982 0xa8c0f542098982 0x2e9435380c30666) (w 0xeac1b587268187 0x2ec60441eb94be 0xfd400d82208177 0x15142a084f908ba)))) (q (q (q (w 0x30e0928c370186 0x177c15b82f703d5 0x4941eb874d0c92 0x10741b341eb8982) (w 0x256437b42218bbe 0x151424d42a38c6a 0x15042ae42b7882e 0x192430b82b708ba)) (q (w 0x2e941de80ad0546 0x287c05d81e707aa 0x88437286a70006 0x1922056c2090982) (w 0xef41e882950546 0xade35384c1174a 0xb1616883d70c49 0x19240f582750545))) (q (q (w 0x7ae1f086a70982 0x30e14a80c30fbd 0x1a9c15b82c503d5 0x1a9c05d80c3186e) (w 0x2ee10484c10442 0x88405d82b70159 0x1f4c04840ad8982 0x233443388c711ca)) (q (w 0x36c47240918b52 0x20c44238867118e 0x32c169854e8177 0x2b422b84590187) (w 0x6c2ef8ac88197 0x13045b284e5085e 0x2e820f5c3f90006 0xf543a542218832))))) (q (q (q (q (w 0x1aac05d87f88547 0x22c441888c50a26 0xa4401680f710e6 0x110430180ef0c46) (w 0x192c3248a330b5a 0x15940ea813f0546 0x130428f849504a2 0xa843c5803b0006)) (q (w 0x7ac1108209024a 0x2d5440840bb87f2 0x215c08384c302aa 0x144c35588030e46) (w 0xf2c09f8a2700a6 0x22c400d803b0aa2 0x1fc1638125118a 0x2b9422285ad0bd6))) (q (q (w 0xa840f580bb06ce 0x1304092878b07f2 0x6e46980ad0196 0x2b628984c310ad) (w 0x211a05dca3b10e5 0x1aac4018723015a 0x14c46286930a26 0x110c22285ad0bd6)) (q (w 0x2b659784c1024a 0x1fe43e4827d0175 0x16b42fc85df0d56 0xf941fb8259118a) (w 0x12ac24b8493015a 0x1a4c26081250aca 0x204c04e40ad8a26 0x1aac401872302a2)))) (q (q (q (w 0x1bea065c6930a26 0x128c41a413f85ee 0x36c4198811020e 0x32c068813f10e6) (w 0x17ac35588030e46 0x144c34985ad0bf2 0x1041994107835a 0x2e943e081eb8086)) (q (w 0x5bc4d0813f0012 0x18b42d4413f85ee 0x32c2ec8209930a 0x49409f887301b6) (w 0x106c043413f8982 0x8241fb87c10886 0x211c09f80d10196 0x6b40a184c1024a))) (q (q (w 0x7540f38683020e 0x1f7a065c551165e 0x32c17083c5092e 0x49405688d908ba) (w 0xe5441840ad88ba 0x8ec01340ad815a 0x188c13a82910c6a 0xb842fc83c51792)) (q (w 0x264c6344027824a 0x21e2258087000e 0x10842cf89bf0011 0x188c1488295010e) (w 0x1f7c29384d5165e 0x9c09289850d4a 0xe5439d845b0536 0x13ac16d40278982)))))) (q (q (q (q (q (w 0x159c013874d07ae 0x1f7c29485270982 0x2c413a8622804f 0x4944c280270c6a) (w 0x9e14d845b0982 0x231401381071061 0xa6c2b382d30e76 0x4942a880ad072a)) (q (w 0x234c4588b2f0982 0xfdc16e40278036 0xbdc0c6824f0c46 0xb845e485f9024a) (w 0x21cc1ad8830810f 0x9c5bd8395010e 0x44193402791a6 0x21e353813313da))) (q (q (w 0x4ec0ed850508b9 0x21c00440ad8d4e 0x6e00d8027015a 0x115c22c82830185) (w 0x6e45288d30036 0x2f2013c2bf10e5 0x382056c1fb0736 0x14ac1b984e30212)) (q (w 0x2892058c1910cee 0x234c43980ad0036 0x297412688d2815b 0x2ac46940bd877a) (w 0x30c16883da8187 0x2b72061c0bd11a6 0x15dc42084670182 0xc1c33382f101b6)))) (q (q (q (w 0x1d040fa8b8d0f52 0x1fe43e488030e06 0xcc00781f88183 0x20d42b481bf01b6) (w 0x1f243fe80c110c2 0x1fe43fb87230e06 0x1a1c28b86ab1006 0x12bc2f1400f982e)) (q (w 0xf94301829d08ba 0xa0c3e58285178a 0x7d406d83070eb6 0x217445a88a7107e) (w 0x16a4463800f00ae 0xe841bb868716ae 0x3e60b8a5d0532 0x9040a5841d02d9))) (q (q (w 0x3c019c5df0c5e 0x344048400f94ba 0xbfc004807f02c6 0x15bc60b86c50d02) (w 0x1a9c0968503080a 0x246398833680ff 0xccc11f821d00fe 0x5b435389f3025a)) (q (w 0x297401988310a66 0x1a9c09680908067 0x24602b88a880ff 0x180c418807f02d9) (w 0x229400d800f0066 0x2b446980c3017a 0x3c2f583a8801f 0x2b12007c8d3114a))))) (q (q (q (q (w 0x83463f8b530132 0x17e453e80a10466 0xe8452e82d1001e 0x2b418088a50186) (w 0x2514618400f91a6 0xef4524403383ea 0x2864ce8b5080ff 0x22056c2fb02f5)) (q (w 0x842037c07b00de 0x4740b0407b8a22 0x46420584ee817b 0x30e36c88d88183) (w 0x2f2065c1bd0acd 0x1de0e5812300ee 0x21ca05ec10d08a5 0xd0c46f40e181ea))) (q (q (w 0x1260f3804881eb 0xa1a083c1d50525 0x4261a181510eb2 0x46606d894f0519) (w 0x227a084c1af0211 0x29ac443411d8db2 0x4ce1cc88728247 0x4ee3b98c7109b9)) (q (w 0x6d209fc5af0e59 0xf720bdc695020a 0x10420c6c3e10726 0x1a2c511419187ee) (w 0x6f62a28a74836b 0x9120e5c2fb10e5 0x154c43941db822e 0x7fc43941f9870a)))) (q (q (q (w 0x7fe18a887283f7 0x21ca104c31910e5 0xc6c439420d872e 0x88618e88728423) (w 0x21ca07cc30101f1 0x39c43940f181e2 0x3de07b887281cf 0x21ca102c20510e5)) (q (w 0xbe4439423f85ee 0x9361c888728483 0x86a109c3010425 0x264c439421b8602) (w 0x9464bd8872849f 0x21ca12cca5b10e5 0x514439427d93ae 0xa162d28872828b))) (q (q (w 0x21ca0b7c16f10e5 0xac4439429391e2 0xa6e52888728533 0x21ca150c93110e5) (w 0xc0456342a3947e 0xade59488728563 0x21ca15fc96910e5 0x2e0c43942c58a5e)) (q (w 0xb4e1808b60858f 0x21ca16ec3c710e5 0x286c43942f787f6 0xbee1ae887285f3) (w 0x26217fc4ed10e5 0x1be443940998602 0xae01588728627 0x21ca18ac92910e5)))))))) (q (q (q (q (q (q (w 0xc040af418b8316 0x2be18080ae82bf 0x21ca00ec01d10e5 0x56c43940ad815a) (w 0xc36186887282b7 0x21ca03bc07710e5 0xc040c84317954a 0xec41d987488323)) (q (w 0x437a87190236 0x46e03281c48003 0x22a206ec0dd0e0d 0x288427e41c596da) (w 0x4e63fd81388603 0x936120824d0421 0xafc0c5867b0f7d 0xac221844d008a))) (q (q (w 0x6600c82528317 0x16e2be805b0de9 0x26e215fc1e50589 0x134c17a40ed81da) (w 0x5f6269817d058b 0x21e0be8283010d 0x11720bec36311ad 0x1dcc04c85050052)) (q (w 0xa614184d30cda 0xc2409e80110135 0x228c366817c8023 0x26e0bb827706da) (w 0x1f7c04d852d0b85 0x1374004832109f6 0x44336869f0ee6 0xa0c0438a3109a6)))) (q (q (q (w 0x15040148ab88023 0xa14064850508ba 0xb12003c283000e 0x1e00380111222) (w 0x38c004812b0641 0x772008c283159e 0xc8427d88d70aea 0x44003869f0506)) (q (w 0xa0c19084fb0fbe 0x1c072878b0012 0xc2400440298022 0x1e2c0728029010f) (w 0xa0c2698011000e 0xcaa003c4d309be 0x1cfa008c2ed068a 0x1c3678a9b1296))) (q (q (w 0x26e33982088053 0x542064c0d10411 0x44c19540e58ec2 0x214c13141138446) (w 0x17ac2c2413d84d6 0x1ac20bbc3f30c1e 0x1144359417d8136 0x9b445742238be2)) (q (w 0xb160ea82fe84ef 0x83c2c582970059 0x1884002858a805b 0x134c0b6867b005a) (w 0x111420d880b0012 0x29422685eb08ae 0x58a016c3f71596 0xb4217804f1242))))) (q (q (q (q (w 0x111422685db09a6 0x13e56580a507ee 0x22ea107c3cb032d 0x1e140cb86d116b6) (w 0x794503419791a6 0x224c46a86d71172 0x186410788d3032e 0xb422e804f02be)) (q (w 0xf0c22685ef0bd6 0x29426a867b07ee 0x17ac0d1402d9596 0xb458181910bde) (w 0x11b4310404f89aa 0xa9c483820304e6 0xb426a867b07ee 0x4c43d7404f809e))) (q (q (w 0xc2c0f881f30cce 0x17ac0d04131860e 0x13540168b030322 0x122c22e404f809e) (w 0x17cc483844908da 0x29426a867b07ee 0x9da016c02d1596 0x134c0b640a580ae)) (q (w 0x22e2016c02d009e 0xb414d404f8a1a 0x100407c402d93ca 0x1374272867b09ae) (w 0x3e62f5802d07ee 0x5dc03a89d508b9 0x19ec26a82b10012 0xfdc26e80f318be)))) (q (q (q (w 0xc4203ac0f90bd6 0x22079c45d095e 0xae1fb80750056 0x3ce07984b9084d) (w 0x3e617b867b0525 0x3e41fb80f30055 0x21e2015c5eb00ea 0xaa03ac32d017a)) (q (w 0x1172015c3f7053a 0x8945f640bd89aa 0x8741ba40f3843a 0x2d40a640f982a2) (w 0x7e205ac10d044a 0x23dc0d2414d86ee 0x206c2a6804b039a 0x12e09588850a06))) (q (q (w 0x22ba0afc00702d9 0x30e40b883530352 0x6b41a1815f06ee 0x5de0ea831f00ea) (w 0x219c0e18b0701e5 0xcac10e82bb0596 0x1c841d687011002 0x9ec0a880f50e36)) (q (w 0x186c35d897502e2 0x7240f1891b01e7 0x1d40bb86cf0d96 0x151424c84970926) (w 0xbb40af831f0a6a 0x12340ea81ad0686 0x7240f180f281eb 0x57c18f86cf0d96)))))) (q (q (q (w 0x3e2079c34305da 0x30e415d897502e2 0x3cc1e983d714ba 0xbb40af831f00ea) (w 0x3ce0ea81ad0686 0x2a6c07cc09909fd 0x1244247848b01e6 0x2cf407a855d0962)) (q (w 0x3ce068848d03be 0x1fcc0bb84b11255 0x6dc33b84d30d96 0x115c0af80d101e6) (w 0xd4c46b40f3891a 0x15c0ba40f5835a 0xddc61c817101ea 0x19dc26986cb00ea))) (q (w 0x77c0ea80f309be 0x2cf40af831f091a 0x137c24580f881e7 0x2a6c26985750aba) (w 0x3cc02b88270a8a 0xf3967a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1744443222983347055652775141621764),(2,165),(3,15101255881),(5,16174030937),(6,62642323690829945701165248857747193881),(7,9334921796638550655048),(8,93696215663654594907783190),(10,31133566345106709893292054),(11,126033025614159698469126149),(12,515044718680813020649050218548),(13,8301904128510815764552),(14,84121834528820),(16,61662153550824910076723344),(17,89464975092337560468619289),(19,9335178533707510562868),(20,1139543211977138364),(21,16175112393),(22,15369576601),(23,255046176163273525740431646761),(24,115462211051653),(25,126034354072488974521638953),(26,136905372770519),(28,93091014604860055328366597),(29,14362288247),(30,4888650044064973364516164249895046),(31,13154623641),(35,113643491687322915667615769),(36,1013429777355776145),(37,40878304669944225705698917716497473671),(38,11437373174605322559519),(39,136355549806712),(40,1035941177416278183),(43,2072663),(44,1787969185918369801),(45,4516303814306330282024668053373694130427936772),(46,99135717629532080812924953),(53,435807790236709231395010084996),(55,110510717673609),(57,9298280545262623301833),(58,963870386418819095),(59,716156463324733492),(61,84628017435285879810891796),(63,1040437629077045423),(67,74357239909522245839634564),(70,7896026205551422767238),(72,139103523487844),(73,812125239024240087946303447065),(74,1085495067505320125),(75,3914977999496187675971710406951044),(76,5756068781163868618805),(77,135800693096500),(78,20106967047813607907177487843408904200),(79,106114751266832),(80,16783288437494988754339428668960571400),(81,767558489734897463723427094553),(82,16980295800),(83,8301967182756440096913),(84,9335137996364336988305),(85,139104395731118),(86,103365100068916),(87,702645114753835061),(88,41709335863388912284651536530642469004),(89,3984960646211910934569),(90,141574580214264433019223854479122104483848),(91,7121298993149788815517),(93,1085473625350602804),(94,14161658060),(95,132504104460445),(96,103366625961301252696891399),(97,16912359489),(98,16913006713),(99,9335088439175444111465),(100,97867541151765),(101,9335133490567028736160),(102,9298267022916855414939),(103,139104396026025),(105,1139543212245393585),(106,123160269267102),(108,918838238302544004),(110,762606125114837128110189780997),(111,35667481106718509660282921),(112,10537312308),(114,19275590939496133135402816916963901460),(115,10000425012),(117,2109625641027444592700574591664153),(118,15369183365),(119,138554371768461),(120,86321663090740),(121,9335065925025597415477),(123,10000310324),(126,1040449725516685447),(127,118209782268051),(128,12618036865012607426579),(129,7932969247040450429078),(131,123709488111775),(132,20770972434753861260879126160298131476),(133,85765463941141),(137,767558489734897463723628421127),(138,8892402629996791210129),(140,2535519094830290084594336280002568),(141,693273021061321341265084882961),(142,1080973870120894529),(144,118207768846472),(145,16712007734),(146,139103321989303),(147,968380033428299912),(151,693273021061321328070676889617),(152,32704533610672079795562888540374573922125822984198),(153,106115556941876),(154,1013396238090027144),(155,1121518367435563140),(156,107901241338854799837470745),(157,125358420140232),(158,574473698178451860764287598745),(159,13134644792563942072388),(162,51511398335750975073989579105678598165),(163,1139543209829195933),(164,886468435123296014099766976591),(165,1071984270166769830),(166,720660061407911965),(167,153824911597242194916258282357250884509704),(171,732891635790277066021579030553),(172,12819341489),(173,689133765310586932),(175,16980385993),(180,8892393607403165769904),(181,108202661339699891323461673),(182,2072790),(183,110512194084916),(185,3800421132487614603289),(189,20106926453279003404306745268128391185),(190,136900204724276),(191,125909182701783),(192,139101979844796),(193,1787946096174227460),(194,287228385538451353318900047892),(195,837758051981418645),(197,8560320688878599569460),(198,1139543209829449888),(199,20106967047813607353775170580394483732),(204,2089338279360887794499808446029865),(205,131956429291616),(206,16980148412),(207,767558491468895913001538101270),(213,93091900341310668878880793),(216,138004011778248),(217,92362802389045),(218,93091900066591641499508756),(219,125358420099272),(222,132506252402895),(226,1121513968449126486),(227,139101979812013),(229,12013690932),(232,7424248316578778289887558092046406),(233,12617996333166656675859),(235,869256304357769240),(236,139103590629582),(237,2089306092919866334079714331009055),(238,16107700345),(245,104465886683271),(246,113643491678315167663718441),(251,93091900048575593386975273),(253,95119098552372),(254,51509349549918677013035279974718914564),(255,103366039732276),(256,9335183037310157815977),(258,92919806599220),(259,968374535937269895),(260,97867541938228),(261,9187590977951182954521),(262,106115557072948),(264,846774597487591476),(265,774711505958502453),(266,9335183037310158078153),(268,8486529153998753538089),(269,1026915284114505781),(271,8782575543664582236356120462827556),(272,103365100077108),(273,1121522214451355812),(275,7221300421399992346251369870688261),(276,886458763716739079472035536943),(277,2454463747326441646688199405412374),(278,8855473093258928529472),(279,8376907544552654404374835960995895),(280,402911604467280789825864990475426308603908),(287,12282388532),(288,12550823988),(289,596759038545247553771170816135),(290,2089306092919866334079714331009046),(291,164714612277298001946701187869753324281876),(292,1035927981531652233),(294,842263300809064500),(295,103366375276596),(296,100616321007668),(297,106115557081140),(300,1085473624679514164),(302,125905154768936),(307,8412616123651780976745),(310,2039894),(311,2454463747326441687233791936340006),(312,1040455223410835663),(315,14362280022),(318,869299192425750580),(320,1022566885453503851782761398294),(321,14430085321),(322,1204276),(323,93091900066591091609247764),(324,9076667379610442629286),(325,103366958002694579468787734),(326,93091900048575593386844185),(329,115462210887732),(332,1121500773101920308),(335,20106926453280817346578104861594148886),(336,139104999710772),(337,14429659188),(338,170159794741748499914795710968943677194248),(340,1085497268139057319),(341,762607636235218156049880293382),(343,1139516820409344160),(347,1121523861571182644),(351,8301940162807540523060),(352,153824911597242194917143757599635736240136),(353,132503634845841),(354,1085491218207727668),(355,135802303840308),(356,20771479603946580317182993916293070916),(359,1139518470817554580),(361,864795044049289269),(364,106115355779217),(365,132504104681649),(366,1107986123714625588),(370,139101174472756),(371,519969878558654775493979971615),(372,1139534415212847257),(380,103366039642164),(381,139104395575348),(384,1139534415414132896),(387,11363464596172608667668),(390,1085494519158644788),(391,2535519094830290084594336279961608),(393,68913236266996147014672409),(394,12617670708),(395,14094147636),(409,104465886920854),(413,108202698242201285109932073),(419,15099961385),(433,16913399929),(454,106115557081245),(465,59487841446556514229839341388693282854),(466,132506252460237),(474,72845455265533977341075596),(477,711652309847171095),(502,126457259958377),(518,886400735277397600362601693191),(522,16712007766),(530,999917328669024391),(560,16107962560),(562,1067478469435760772),(575,9999646744),(578,11437274089914821238809),(579,16712081480),(591,1076488417469587590),(601,123709689569425),(609,693273021577830163234324422664),(621,122060220588179),(631,12617996333166656798742),(634,16107700321),(646,16644964449),(654,87971199107219),(656,1139543212379906212),(664,139103322202327),(665,1139543209829392544),(671,20106967047813607907177487843408920584),(693,218259904036963),(698,123709957873821),(702,17531453724441157293981700),(704,819738703185780789),(712,123158255575092),(716,164716274055689075975597966902406861168648),(717,16913399905),(718,136899936329861),(721,74357830281905344559308966),(725,139104395731117),(750,8892393615649570152624),(754,299608087904474107049022824473),(762,36573843357952170841579545),(768,9150634525732254580777),(793,138003139313814),(796,1139540462526840982),(797,6510272577),(807,125908712833230),(813,1720389),(855,136905708413097),(859,2089338279360887753965761592606728),(865,8486470657789723353222),(868,1139548157296091301),(884,3481897),(887,87971199090823),(896,3383607),(897,3547445),(903,36573991003988746660413476),(904,1085497268072390820),(905,136905708413157),(911,136347764326487),(912,3514649),(913,3547417),(914,103366958029716727928528918),(916,76171182117838041390915780),(917,56826890376898315890425389822840610820),(919,20106967047813607907177487843408920596),(921,1121528810580803638),(924,103366958002694580072947734),(925,132506252222609),(927,1761476),(928,3547433),(929,2089338279360887753966861708214294),(930,217707194990636),(932,222105241501740),(938,7121289985950398791696),(947,1785000614852978234564148115701768),(948,3547447),(951,3088695),(952,16711360564),(954,123709957873817),(957,2039932),(960,136905708314825),(961,1013416029299310728),(965,13490167941),(966,106113409425558),(968,3514697),(969,139104395944136),(971,20106967047813607907177496640575815688),(973,125908712800453),(975,3383639),(984,139104060186781),(989,139104999710877),(996,3416421),(997,3481957),(1002,3481959),(1013,58337386136381010359820311),(1015,87971199107205),(1016,124826092412252981700476978),(1018,2454463747326441678224943078383636),(1022,3383655),(1051,9334903781686459678748),(1058,609134207402535274288973594774),(1064,93696104730988573517668377),(1066,106114684551231),(1120,1080989268317249641),(1122,138553766912117),(1128,12214804599),(1139,12617996333166656643094),(1142,93694961032856553415680031),(1143,87421443301508),(1146,16980566252),(1147,106115691282591),(1148,869282149525799048),(1152,16711024712),(1154,2548021),(1158,9335137996365948010660),(1161,16712081609),(1163,79167588868105),(1164,132506252288160),(1165,139104396026044),(1166,139104060145843),(1167,1108003719927357575),(1168,10268876852),(1169,2040023),(1171,2039991),(1175,968384434159108228),(1178,1761428),(1179,299612924825390811113144623135),(1186,3416373),(1187,1139543210634780829),(1195,860291444891771038),(1205,122060220588185),(1212,93091568025198314727579684),(1215,732891939054749636707565772838),(1217,1085473625350602909),(1222,76171219038349435975631020),(1234,107598678076773038438522948),(1246,732891031327367257607480066073),(1249,87971199107093),(1250,905316444572688532),(1253,14429692057),(1254,14430011540),(1256,1085498367650930864),(1260,16712081637),(1261,2023620),(1264,2039862),(1265,113643491687314119574593577),(1267,2040039),(1270,118210789040275),(1271,135254360244374),(1274,31131979875570177766735876),(1275,1499256),(1276,125357748330601),(1279,138003609215111),(1280,1466516),(1288,1085491219684516000),(1289,123709756727456),(1291,135800424702085),(1295,1085473625686335648),(1298,16913268857),(1303,99139185693987379016704008),(1306,123709756276895),(1310,131951059410985),(1313,139105000104165),(1318,16980582588),(1319,6936718953624775065733),(1322,1013416030843011231),(1326,139101174472878),(1328,103366958029716727928602697),(1330,16912425073),(1332,16712007895),(1335,8412616117600708796470),(1343,13872496534515737878569),(1347,8560158541147924627616),(1353,87971199082632),(1354,1117018059497611305),(1355,106115690315806),(1357,1761413),(1361,16980254925),(1370,89466672332408328712167432),(1371,767558489956262898957153460249),(1373,2361467001749538963486),(1377,84122706968709),(1385,33852284393686771224117264),(1403,1040435979809603750),(1405,589329584920792349826102902918),(1408,487303957653347351237809644871129435021316),(1411,113643491687322916674248729),(1414,107599010140683813456879657),(1421,16711983273),(1424,6494042136800291659911),(1427,1013416031782568089),(1434,13872496536165005320245),(1442,9335137996365679403184),(1443,93393873249063318258499606),(1448,93091014604860055328464916),(1450,711654505246302225),(1451,15436030071),(1459,11437373172956055117849),(1460,11437445230550093045801),(1464,1013416029299212421),(1471,31131795439656287464644612),(1472,968378385771577497),(1477,720660063086321799),(1490,106115691372716),(1493,93089354384378223936118804),(1494,108202919607636518030991401),(1495,824242854582960260),(1517,1013432526336262303),(1522,16712081577),(1525,1013416030842953887),(1530,136905708314793),(1532,132506252320928),(1533,16107151425),(1534,126456051982423),(1538,9187527987482803634230),(1539,16711491656),(1555,11363739317949035880468),(1558,1085498917339742412),(1559,1139543212782207150),(1563,1085491218207924381),(1564,2072825),(1569,8892375592454497632431),(1574,1121528808567537688),(1575,123708548317343),(1577,132506251952287),(1578,132506251944089),(1579,126459139006569),(1592,1026935627428962436),(1593,1040437629076996246),(1594,93091014622876103441031209),(1596,11363865452274042462261),(1598,16711753768),(1600,9335137974922383712409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x117446082671689 0x3d626985310c9e 0x3e62d680571132 0x57c07c8c391141) (w 0x33c45640f981e6 0x219c07a80570122 0x57c2ea85c90b9e 0x24607c85ad01e6)) (q (w 0x233c465820110cd 0x17142d985cd0d8e 0x11744618465038e 0x2a6c534853103b2) (w 0x3e404885ad0e7e 0x244052815f01e6 0x192424f86388123 0x2645518613168a))) (q (q (w 0xe84168845d015e 0xa4055853109be 0x3cc0af8a9b09a6 0x117204cc16d05d2) (w 0x33e50980af97f2 0x20c43fa85191149 0x34422e818106ee 0x1cfc26984df0a62)) (q (w 0x24407982ed02be 0x235a048c16d0d2a 0x24604880f59872 0x79436586b90601) (w 0x38c03540f98122 0x36405e82d909be 0x159c0768aa30992 0xe3c1d08a5d0196)))) (q (q (q (w 0x26404881e501f2 0x21a035c15f01e6 0x1cfc54d8181050a 0xa84336867702da) (w 0x1d22035c06b05ca 0x6040d8405b80b6 0x23b2043c19d0d96 0x27d420640918762)) (q (w 0xbbc17881f30262 0xc2c183865d0cce 0x1aa405240998b82 0x32e15188b0814b) (w 0x88206cc26b10cd 0x7845c540ed8266 0x3e61658b2081e7 0x22098ca0105f1))) (q (q (w 0x271437782bf02de 0x139c046415f83ca 0x7940b086ef0196 0x1bbc045407780ee) (w 0x1dc0f28783003a 0xa140a0401d82be 0x139c12d8a5500ef 0x2a1c129408b841a)) (q (w 0x32c2738076811b 0x23412f83e111ee 0x1bbc0b381610116 0x740f2820d0196) (w 0x1e0a00ec5910262 0x47c094800902b6 0x7940b08591003a 0x1c4433401d8b22))))) (q (q (q (q (w 0x76490801c80e3 0xbb443381b30489 0x22e30280b280ef 0x1d0410f8ad300b5) (w 0x444030806706f6 0x1d0c35b802f0fae 0x1a64176840902d6 0x18240fa82250b66)) (q (w 0x3440da402f8166 0x18610386c280b7 0x231a033c6650675 0x219c0d985e9005e) (w 0x249c5f286b5110e 0x741e5890111a6 0xbe4f388cd0ef6 0x7341c2805b02c1))) (q (q (w 0x45c3c68857108e 0x6cc112832b01f6 0x1a5c3bd801d05da 0x1d6c3b289e7119a) (w 0xb5409e405b90ce 0xff42c3862104ea 0x17c45fa82230cde 0x279c4f0831f00b6)) (q (w 0x18dc002877b0d82 0x31c42b3408d805e 0xb22059c1e5142e 0xf9405988bd0a12) (w 0x16bc2b4877b13b6 0x10c4017808d118e 0x1ac44f388cd0812 0x16c4f0408d980e)))) (q (q (q (w 0x270c04c405b811a 0x45c42b8abb039a 0x2da419581f701f6 0x1a2c1e587690e06) (w 0x8940d982ed0d2e 0x1f544f08bad0c52 0xb445284090b76 0x743bd8b0d118e)) (q (w 0xbc433805b0f96 0x28f2046c9e7119a 0x38c12b800901e6 0x23e43f7816100a6) (w 0x16ec02d86e90c6e 0x89400e81b3005e 0x219c4f388cd13c2 0x16744774099839a))) (q (q (w 0x22f204cc1cd0132 0x13dc28485350eea 0x26442b811700ee 0xcec332808d0f4a) (w 0xb4452840913c2 0x219c2dd8b0d118e 0x233434b801d0ef6 0x1f543e5802f13ce)) (q (w 0x196c09f407780b6 0x1ac458d8671118e 0x1dc02d87cb0ef6 0xbe4f388cd005e) (w 0x1aa4017892304ed 0x234c2d588d8805f 0xccc36e86d3174a 0x221c45e86a7123e)))))) (q (q (q (q (q (w 0x16e095802f11ae 0x7413a821b01f1 0x5940f2805a80ef 0x16e09080090256) (w 0x1432046c02f11ad 0x9e451280998156 0x11c422e852d030e 0x289436381e5005e)) (q (w 0x10940f288bd03ca 0x5940b1812713fe 0x2ce26e808d0256 0x290c0bc866d0095) (w 0x100c28685ab0f26 0x48401780d5144a 0x5940f2878d024e 0x2cc26e808d0256))) (q (q (w 0x2360f288bc8097 0x12e025812b02ca 0xb401780770131 0x86430186c680ef) (w 0x74016807710ce 0x4844978633011a 0x794512812b02ca 0x12c46b812b02ca)) (q (w 0x12e02d802f01fa 0xa0202dc1210012 0x1c4524077822e 0x23628b8519117a) (w 0x2294428876f008d 0x219a023c8d1110e 0x1abc43340998bf2 0x32e1a08c748167)))) (q (q (q (w 0x37a008c6950021 0xac03940d58d32 0x37e1a5815680e7 0x24a079c23f0511) (w 0x18bc12140938a32 0x4461ab89bc81f3 0x9ba06ec35701b9 0xad404b41278d2a)) (q (w 0x1262988048812f 0x74200cc1330031 0xd5c05041298b62 0x4ae28c817a8143) (w 0x7f2098c361031d 0xd6c123413d83e6 0x36289800c827f 0x64a05ac34b0169))) (q (q (w 0x17dc43340b18162 0x55e16b88668283 0x219a0adc1fb10cd 0xb7c433415f8596) (w 0x59e170886682c7 0x219a0b5c5f110cd 0x1784433416f8bda 0x5d6171886682e3)) (q (w 0x219a0bbc2cd10cd 0x21443340838106 0x1f603e8866810b 0x219a03cc07910cd) (w 0x814433406d80da 0x5ee119886682f3 0x219a0c0c23510cd 0x8f44334187846e))))) (q (q (q (q (w 0x64611d8866831f 0x219a040c08110cd 0x98c43341978472 0x6861308866833b) (w 0x219a0d1c26910cd 0x92c10b41a584ca 0x6c612582128353 0x2b4a0d9c24b0bfd)) (q (w 0x4ac24280a305e6 0x146435588030ed2 0x70e12e85888147 0x16142c482910361) (w 0x7260b381a28363 0xb6446802d1111 0x25e20aec15d01b1 0x70a0e8c8030e06))) (q (q (w 0x50435a41c382de 0x1f407f800883b3 0x69e2a181a681ff 0x279c415802f111d) (w 0x55c0bb827a83c3 0x183c1fe858c82af 0x59c0b7864c82ef 0x3b20f1c4bb0c1e)) (q (w 0x15c42b540ed81c2 0x9426584030fe2 0x64c26f874508e6 0x4d20fcc37706f6) (w 0x23c07d801700a6 0x64c47383050606 0x3a43cf837703f2 0x2dc200bc03f07ca)))) (q (q (q (w 0x2ebc0b2403f80fa 0x47c28e408f9526 0x23c0f5800881d3 0x23c0388008823f) (w 0x4d603e8ac2811f 0x22025c0710095 0xdc118416581c6 0x89c0a982f116fe)) (q (w 0x1c0c39181f516a2 0x44403487f90f92 0x236201bc8030e82 0x13a419d4111814a) (w 0x1a5c38087fd0656 0xbb40658757044a 0x520fcc5b50ad2 0x19bc3944015821a))) (q (q (w 0xfdc2f787810316 0xc269804a8317 0x12e24980508007 0x27ba028c67b0361) (w 0x6620d8c041008a 0x40402c419986a2 0xfdc02884dc80b3 0x122c0b440518bde)) (q (w 0x5a62ee85068203 0xce40cb81910d85 0xf6c5d28615123a 0x7ee09686a702ce) (w 0x25fc12a805515a5 0xde415580d70afa 0x7d45a8821f0702 0x1c0c01c87410196))))))) (q (q (q (q (q (q (w 0x5ec079403985da 0x4aa02ac20d04a6 0x56c0ce40d7869e 0x7f61ad809c82b7) (w 0x1a1c1a281d11669 0xabc0ae84de83a3 0x59c002819d09a6 0x12c26d415d82e2)) (q (w 0x1f407f800913da 0x29740fd404b80e2 0xf4c364407182f6 0x2e040d08679174a) (w 0x10c402580710672 0x3c299812d0d4e 0xc402d404b82ce 0x42018c4d3010a))) (q (q (w 0x2410e813501f6 0x273202dc1210342 0x207407184a7145e 0x14c03e80830012) (w 0x20043b4879100b6 0xfb44528b351006 0x221c00280030062 0x2c0b3815d0096)) (q (w 0xe44014003803a 0xc61ac85cb14fe 0x44c00981f10001 0x215c61381d1021e) (w 0x6341ed81cd06ee 0xbb446883590286 0x67c1d6801d110e 0x200c09387690e06)))) (q (q (q (w 0x23341f681ed044a 0x231c06985210056 0x144e588470062 0x221c46883590d0e) (w 0x15c0058897003a 0x225c512816d0006 0x645e86dd0dc2 0x134c4b587931089)) (q (w 0x320409686a70862 0x5b436e8001001e 0x289445e86e1112e 0x28429088c68003) (w 0x1a1c098865d16ae 0x2c2001c0690baa 0xb3c3068465004a 0x211c3dd83a10f62))) (q (q (w 0x215a009c0d101b6 0x6fc0dc8847028e 0x233410a8012804b 0x172c0fa870f027e) (w 0x1ec4301860d118e 0x225c00587bb128e 0x20c41b08a250dc2 0x231a01cc8bd0002)) (q (w 0xac44388d10062 0x36c00188a5001e 0x2c36e8039108e 0x44188025000a) (w 0x22f43708897144a 0xb9448d8312801f 0x15c3708897001e 0x22f40008831144a))))) (q (q (q (q (w 0x6040d881a0801f 0x19e41208009004e 0xb1c11081ff01ee 0x9e0b382e5015a) (w 0xc64688c7316ad 0x221a01cc6cb1449 0xbac17680fb0206 0x12e06d87f50456)) (q (w 0x197401880fb01c9 0x315a018c35b0d0e 0x16b415481870c1a 0xc402585ad033a) (w 0xe41bb8a5d073e 0x2c3dd884701b6 0x3c0138167004a 0x225c512816d000a))) (q (q (w 0x22f400088310dc2 0x315c14182148063 0x19d42d6890d13f2 0x30b421185a08073) (w 0x18bc055405b88ba 0x207202dc05b13a2 0x2a445288470236 0xe8a038c283128e)) (q (w 0x69440e821d096a 0x4c04e805300ca 0x1fdc3fe8167114a 0x1f6343835b0d56) (w 0x12bc6218c2f0c99 0x1c8c038845d00fa 0x23345ab86ab1006 0x2c48688c700b6)))) (q (q (q (w 0xd6c3438167004a 0x4418800f004e 0x1aec35c86750cda 0x5b400280310072) (w 0x22f451286e1112e 0x1c6080816880b7 0x10cc0c187e90251 0x185436289a50eaa)) (q (w 0x11e425a80710c06 0x207407d805f0cda 0xddc025405f80ca 0x251c0e386cf108e) (w 0x1ff402f845d0c26 0x1cbc3fc87f70f92 0x229400986ab013a 0x26446388cd16ae))) (q (q (w 0xe402d816f02e2 0x1a1c1ad80310d72 0x940078167004e 0x2c36e800509a6) (w 0x2894370889702da 0x645e80011062 0x2e0b881870b45 0x22f436e800111a5)) (q (w 0x223c092887e8003 0x221a007c6910d2a 0x40ee806b024a 0x192430081568027) (w 0x6c405c40258c86 0xa8c14281e90012 0x18d415c82d3055a 0x151c0c486bb004a)))))) (q (q (q (q (q (w 0x2fe423988f50d8e 0x6dc2328c71074a 0x77401481bd0f36 0x1c49a84d30d52) (w 0x22c4298873f1536 0x592012c00100ae 0xbea013c4d301fa 0x19240b8862f0006)) (q (w 0x20c416180a9011a 0x2294002802703d2 0x1aec00981b701a2 0x6240d684650d8e) (w 0x151c49a80870ace 0x9c43cd8c710aba 0x1c29884d3004a 0x15c458873f1536))) (q (q (w 0xd6c2cc40038002 0xa417288370d0e 0x344063800f0026 0x19428c83cb126a) (w 0x1c43b8049102a 0xba403581251042 0x402b88b10006 0x1a145aa81fc801f)) (q (w 0x21f4083894705ca 0x4c468808714de 0x3c138879b08ba 0x21dc40a851900ca) (w 0xba409280491042 0x344298800300d6 0x134c49a80070e7e 0xe00080571162)))) (q (q (q (w 0x7941f1400f818a 0x9600183628027 0x2362013c1df016d 0x6ac42340298006) (w 0x1c0c01488871062 0xfb434386ab1006 0x15d4018c58116ae 0x2ba01cc00f0002)) (q (w 0x1c92024c5450a82 0x22c444388cd021a 0x77c29a879f0092 0x2c1c01880390fee) (w 0x459388310a32 0x59c1f68b57114a 0x215a025c00f004a 0x15e41883ed008e))) (q (q (w 0x41c4588b67152d 0x200c3b48057032a 0x44188519160e 0xfb45ab88a5001e) (w 0x31e40b04057875a 0xa7c40180fb0e06 0x16e3438345166a 0x1dd441885190071)) (q (w 0xe6452800f0002 0x2334204806714c1 0x2cd43fb879f0ffa 0x17e1f688a50a1e) (w 0x79401885191061 0x17c458804903be 0x9400780010096 0xe429a8887114a))))) (q (q (q (q (w 0x4c1bb805a8063 0x22c4287805f02ce 0xeb402b81e50092 0x401c85350062) (w 0xfb44528025001e 0x4ac40e4031910e 0x79c014868310ae 0x40b383e103aa)) (q (w 0x20c41a788a5004a 0x215a01cc00f003a 0x41c114827f0146 0x1ff4458879701be) (w 0x5cc11287690e82 0x1aac46688030fee 0x403480290d06 0xfb45ab80250c6e))) (q (q (w 0x20c41a788a50a32 0x221c0078031003a 0xbac06481508093 0x211c55b8105035e) (w 0x3b43b4872310ae 0x1aac0028803058a 0xe41d680290d06 0x20c428c834f0092)) (q (w 0x44438031003a 0x2d5c4528025001e 0xfc047403187da 0x33a01cc1e501d2) (w 0x270c185403f9422 0x2984277866901f6 0x200c3fb87030f3e 0x22c4287840913c6)))) (q (q (q (w 0xe40308535068e 0x75c0f28775029a 0x18dc00780011062 0xc7c5ab88a5004a) (w 0xa446686870062 0x22c42fa8a968093 0x20740f3803f07c2 0x59c61b88470236)) (q (w 0xc7c012800f0002 0x200c391835b0062 0x12428c83ed160e 0x1caa025cb57114a) (w 0x298433484cd01ba 0x15c29a856280af 0x24c22f849d0292 0xfc458840900ba))) (q (q (w 0x233434380250002 0x1ff43cf88030e06 0x2c1c40087910fee 0x2294024851907da) (w 0x4c202bc04b16ae 0x15c0d681df0216 0x434380490096 0xfb45ab88a5001e)) (q (w 0x5ec0f581a08093 0x3dc07381310012 0xf4c1eb825301a2 0x6b400281ff0412) (w 0x20c401486830176 0xc4024801d047e 0x940078b5707da 0x28d45ed4031914a)))))))) (q (q (q (q (q (q (q (w 0x14c55a8af68093 0xaf416d8b7105fa 0x3a41a383e1023e 0x255c593404b83ca) (w 0x59c0098039033a 0x1dd45fc804902e2 0x5c423401383ca 0x15f433081d10556)) (q (w 0x7dc27883b3027a 0x1dc04880c103a6 0x1a1c1768117126e 0x1da43fc85d5068e) (w 0x1fdc3cf88030e06 0x231a00bc50f13c6 0x2e9414a87110066 0x75c0258385143e))) (q (q (w 0x1fe43a08017110e 0xd1c2ea89e31006 0x12428788570026 0x1429a88b10076) (w 0xa43ba803f17f2 0x3c000883103ca 0x163c45280250c6e 0x3e401e40138062)) (q (w 0x15b40b8862f030e 0x1da442a8b66802f 0x874008403382ce 0x1d5c0298701034a) (w 0xbb41ad81ab0232 0x59c00b80268023 0x52c02281a0802f 0x18bc0c3864b15f6)))) (q (q (q (w 0x940b3803102e2 0x1cec0104027801e 0x9c13d838d06de 0x18440088847002e) (w 0x27e40f1856d0e22 0x4340198803160e 0x401f80051162 0xa400988a50a32)) (q (w 0x940b3803102e2 0x5e44388d1001e 0x211c40e8065061d 0xbb400b81df03ce) (w 0x14640078001110e 0xa4009835b114a 0x215c0d78766802f 0x7bc5f5838501b6))) (q (q (w 0x30dc0ce8053108e 0x59c00b81910392 0x94007800102e2 0xd6c45285190062) (w 0x215200bc0290026 0x215c0958047013e 0xa3442381df017e 0x278c17688030e06)) (q (w 0x3c00088d1110e 0x146434380250c6e 0x1754014801306b6 0x3a010c8a5002e) (w 0x9e01280211306 0x2f422e80cd034d 0x29c2eb856d02ee 0x207417588c701f6))))) (q (q (q (q (w 0xdc0a98a9710ae 0x17d408d828d1756 0x1c0c013884701b6 0xec4f188030e46) (w 0x401f80051162 0x1464012800f0006 0x1a42ea802906b6 0xc7c00988a5002e)) (q (w 0x8601880210d4a 0x36c187865d0139 0x77c0f38847103a 0x17540348021035a) (w 0x14641ad8029002e 0x3c00086870026 0x15b44c64013914a 0xf8c129862f0016))) (q (q (w 0x2e0b3817104b2 0x2bec0a580450345 0x254337862f030e 0xf841f1800b04a6) (w 0x222005c16702e2 0x3640ce801f031e 0x5c42b6825d0386 0x6440ad80f2802f)) (q (w 0x27e406b88870d4a 0x2c0f3881d002e 0xa434182c510ae 0xc000817102ce) (w 0x20c401888a5004a 0x2e0078013003a 0x5e000803f0049 0x1ec00281450019)))) (q (q (q (w 0xf7c1d680171162 0x1da444388470266 0x234435588030e46 0xa434180250176) (w 0x400583470baa 0x4c00e88310a32 0x1d52006c8a5001e 0x175c18681770032)) (q (w 0x51200bc81d10ae 0x45200cc3df075a 0x94c31783b501de 0x207426380170032) (w 0x1ec097815510ae 0xfc458810d0986 0xc4001800d000a 0x1c8c3b4888700d2))) (q (q (w 0x2ec46886ab1006 0x17540148683004a 0x1464000800b068e 0x3c009801d1062) (w 0x384126400d914a 0xaf401181ef05b6 0x234435588030e82 0x175400e88310a32)) (q (w 0x1a0c000800b068e 0x3400980bb114a 0x5e014800f004a 0x6ec09880d10421) (w 0x9040f78017108e 0xb6c04f802304a6 0x1d0400682bd05a2 0x2ec46886ab1006)))))) (q (q (q (q (q (w 0xd1c28c80250c6e 0x229400585d50002 0x3c009801d1062 0x93a006c0290d06) (w 0x8fc03f8253000a 0x215c40e812b110e 0x1a0c00681d503ce 0x2c1a385d50052)) (q (w 0xc4009801d1062 0x2e0078001114a 0x4001891906c5 0x59c008400d8016) (w 0x211c03a83630132 0x22c428988d9000a 0x299400d8887000e 0x794418800b0862))) (q (q (w 0x400681df03aa 0x17940fa8003001e 0x144c42b8847118e 0x221c003802b1162) (w 0xd8c53288310036 0x340ef81d503ca 0x10c400780030002 0x94c18a400d8016)) (q (w 0x10c15980810012 0x192c002819d01b2 0x234c260809902ce 0x3c00188d90da2) (w 0x46000800b001a 0x6b40f389170a7d 0x231c08685cb0ace 0x6c28988c5110e)))) (q (q (q (w 0x299441884c10056 0x1a4c008834706c6 0x3400e80071162 0xc007800b0862) (w 0x5640d040018002 0x293c1084003865e 0x1b4004400b81e2 0x3e49188d6801b)) (q (w 0x4603581251105 0x22fa009c4b30acd 0x4da00bc5b90b8a 0x231a00cca9b02fe) (w 0x36200dc8cd01aa 0x22ba00ec19d0492 0x36c084401f8e3e 0x7c43fe8b008043))) (q (q (w 0x1d9c38d866703e6 0x1a40dd811b061e 0x8e1c280db0b82 0xc2a010c3850041) (w 0x1c6c4a2879f0516 0x7e2012c1530e3a 0x166c45e40278682 0xbc418402981ea)) (q (w 0xbc4464031912e 0x3c08840339052 0x9b446b403791ae 0xf840b1881c8073) (w 0x144408d80e5035a 0x4341a182ed114a 0x1c843458185075a 0xe1406d82870eba))))) (q (q (q (q (w 0x1334313853c8077 0x8bc01084ef0f66 0x102401280590e72 0x2224116888f0a22) (w 0x1a2c0c2810d0686 0x36c14387570f3e 0x15444f3803b070a 0x1ec44e4021910e)) (q (w 0x1d743808721033e 0xee08682870eae 0x1d440a8a350025 0x102401280230fd6) (w 0x21fc43a851100d2 0x3c1a3803b10ee 0xe45fe80db0aa2 0xe1434588d713ce))) (q (q (w 0x4c01088d28027 0xa401c88d7006e 0x235a009c8d7124e 0x4e00980218062) (w 0x4c011cbfb006d 0x9663e88d68027 0x22ac43c808b0389 0xee46b89e7001e)) (q (w 0x6c01ec0730f01 0x6e36089e710fe 0x8940da810d168d 0x1cc356403f85da) (w 0x10e2188c0510fa 0x10c0fa81391619 0x1b0406d801b007e 0x279c5fe8347070a)))) (q (q (q (w 0x22c01e80328037 0xce0f086c11042 0xbc01680d510e9 0x10c400d81e10066) (w 0x234c46b80250076 0xdc014801313ee 0x142009c8470046 0xd040ed401b8f16)) (q (w 0x5ac35a402385da 0x1ac4338813a805b 0xce01681df0ace 0x235c0098029112e) (w 0x2332014c0370db2 0x229201dc8d713ce 0xe401d803d82e6 0xf446640298052))) (q (q (w 0xa44f088d6807b 0xeec017884c8053 0xbe17682450046 0xdc01486d90061) (w 0x96012802991ae 0x279c45f86050431 0x22c463403f8036 0x9400d8037007e)) (q (w 0x278446b80130052 0x764009c8d311ae 0x1e4006401b91ae 0xec0b98886801b) (w 0x231a012c01b0072 0x221a014c8a50056 0x9401c8029002a 0x249c01d801b0026))))))) (q (q (q (q (q (q (w 0x1c4c463401591ae 0x8600a8020804b 0xe600782770c76 0x314c0e781d51045) (w 0x5413b81e1005e 0xd1c00988d7001e 0x235c4ec8828805f 0x215a01fc0150026)) (q (w 0x664011803f18aa 0x3c13b802f0076 0x6c46b89e10026 0x132011c039117a) (w 0x54626402f920a 0x4a01fc8d70026 0xbc42b40298052 0x841bf80290196))) (q (q (w 0x6c01b803f18aa 0xe445e82770026 0x1cca014c023001e 0x235c0118029124e) (w 0x5441840238026 0x215c33882e6802b 0x8c01d8027004a 0xdfc34582770036)) (q (w 0x5401b8c550042 0x4c0078039117a 0x235c493888711ae 0x20740ba819c801f) (w 0x7546274013843a 0x3e000800e802b 0x6e000892311a9 0x235a00cc0191269)))) (q (q (q (w 0xd427a40218002 0x8c00c819a8047 0x246a00cc021006a 0x13a011c00f05ca) (w 0x6c00c80230022 0x7a008c9230002 0x4408880110002 0x72c07382088023)) (q (w 0x1b644164019801e 0x7e36c88c88037 0x82011c02d0041 0x248c010402593b2) (w 0x3c18b40279162 0x20c400282b68053 0xb600780210bd2 0x6c00787710041))) (q (q (w 0xf200dc02d0022 0x9c011801b0056 0x62a015c02113ce 0x3c01080110d82) (w 0xac008811d005b 0x8c013801b02e6 0x279c008802b003e 0x82008c8870042)) (q (w 0xb4452401b8062 0x9c00d802502e6 0x279c46680110046 0x82008c8870042) (w 0x46008801f924e 0x822011c00f03fd 0x3c1064025801e 0xb600782108057))))) (q (q (q (q (w 0x39a017c00f01c1 0x3c07b4031801e 0xde007823e806b 0x93a01cc00f05c9) (w 0x3c128403b801e 0x10e0078252807f 0xa4a022c00f04f9 0x3c14c4047801e)) (q (w 0x12e00782b68093 0xb72026c00f058d 0x3c23f404f801e 0x15e007813280a3) (w 0x26a02cc00f02f9 0x3c0bc405b801e 0x17e00780ec80bb 0x2a02ac00f00a9))) (q (q (w 0x294061400b801e 0xc401a8008801f 0xd402e80248063 0xce40cb8030804b) (w 0x1260248030806b 0xd601b8035009d 0x2c016828f0351 0x2e008802f0326)) (q (w 0x77c005867f0051 0xb04152400b80ae 0x10242d981c100ca 0x2402080028053) (w 0xe01b80190046 0x162004c0050095 0x8e010800500a2 0x82016c77b0041)))) (q (q (q (w 0xa4009402f890e 0x16cc204851101d6 0x29a4458810d005e 0x844f388cd0282) (w 0x8c4438349118e 0x2fec0088005005a 0x244c4694013805a 0xfc00180488053)) (q (w 0xdc0028035004a 0x225c01080130d42 0x6740c080308007 0x2cc0b3805b003a) (w 0xc01089e70282 0x236401c8a4c8027 0x1b5c001801d8042 0x96002801311a6))) (q (q (w 0x9435080550075 0x22f40018021000a 0x8463e88a4804b 0x1400988d2805b) (w 0x2072009c021124e 0x14c00681af029e 0x60452a81a110ae 0xc4021802b02be)) (q (w 0x16c026810d01a2 0x1ac400c8887108e 0x102428889270066 0x248c46688b1000a) (w 0x8c001802518fa 0x279c0168013002e 0x235a001c0110042 0x3645280010052)))))) (q (q (q (q (w 0x1ac2009c0630169 0x221c00088d70416 0x7c0018023001a 0xf2c31b84608003) (w 0x279c45f400d8002 0xc54a85c70b76 0x3c01040178022 0x400688a5000e)) (q (w 0x6cc0048830800f 0x18dc008800313ce 0x8400384310002 0x279c0d984148013) (w 0x400880030c6e 0x3601080070862 0x279c0d9803d0245 0x34007c0110006))) (q (q (w 0x1c21880210012 0x211a003c0010c6e 0x2600188970016 0x72005c007112d) (w 0x2c45e80010dae 0x28f4009881c801b 0x221c4f388cd002e 0x1ac402d80d1124e)) (q (w 0x5442b81af000a 0x9c010800f0016 0x2400d80010c6e 0xe0018007001a) (w 0x79c03780970089 0x13402380430006 0x6400786b10ce2 0x1400d800d00be)))) (w 0x1c00086370016 0x270042 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h64 h81 h92 h106 h108 h110 h122 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3863,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z921,(R u106 Z1758 106),Z2697⟩,⟨⟨Z183,Z4061,Z183,Z183⟩,(R u21 Z1078 21),(R u37 Z1962 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z516,Z1288,(R Z2219 u108 108),Z3337⟩,⟨Z689,Z1517,Z2583,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,Z1801,(R Z2803 u117 117)⟩,⟨⟨Z332,Z4111,Z332,Z332⟩,(R u21 Z1133 21),Z2020,(R u121 Z3029 121)⟩,⟨Z542,Z1355,(R u37 Z2287 37),Z3437⟩,⟨Z749,Z1542,Z2641,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1854,Z2895⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,Z2054,Z3158⟩,⟨Z564,Z1396,Z2409,Z3515⟩,⟨Z794,Z1587,Z2657,Z3763⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨(R Z484 u42 42),Z1226,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u64 Z3283 64)⟩,⟨(R (R Z614 u92 92) u108 108),Z1414,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3572⟩,⟨Z820,(R (R Z1657 u92 92) u128 128),Z2680,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3874,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z925,Z1773,Z2771⟩,⟨⟨Z189,Z4067,Z189,Z189⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u57 Z2951 57)⟩,⟨Z520,Z1310,Z2228,Z3375⟩,⟨Z709,Z1526,(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,Z1811,Z2813⟩,⟨⟨Z343,Z4125,Z343,Z343⟩,(R u85 Z1156 85),Z2030,Z3052⟩,⟨Z546,Z1364,(R u101 Z2317 101),Z3458⟩,⟨Z775,Z1547,Z2645,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z988 u81 81),(R Z1868 u108 108),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,Z2060,(R (R Z3206 u122 122) u128 128)⟩,⟨Z576,Z1400,Z2417,Z3524⟩,⟨Z807,(R Z1605 u127 127),Z2661,Z3776⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨(R u106 Z498 106),Z1231,Z2179,Z3318⟩,⟨Z630,(R u85 Z1475 85),(R u57 Z2490 57),Z3579⟩,⟨Z824,Z1728,Z2684,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3896,(R u1 Z40 1),(R u1 Z40 1)⟩,Z929,Z1785,Z2792⟩,⟨⟨(R Z270 u5 5),Z4075,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u57 Z3001 57)⟩,⟨Z528,Z1314,Z2232,Z3390⟩,⟨(R Z722 u110 110),Z1532,Z2604,Z3658⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3939 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),Z1818,Z2842⟩,⟨⟨Z353,(R (R Z4132 u63 63) u127 127),Z353,Z353⟩,(R u85 Z1167 85),Z2045,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨Z551,Z1387,Z2344,Z3498⟩,⟨Z780,Z1565,Z2649,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1001,(R u37 Z1875 37),(R u57 Z2916 57)⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1217,(R u57 Z2083 57),(R u64 Z3275 64)⟩,⟨Z588,Z1405,Z2435,Z3547⟩,⟨Z811,Z1634,Z2665,Z3784⟩⟩,⟨⟨⟨Z175,Z4047,Z175,Z175⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨Z502,(R u57 Z1245 57),Z2193,Z3323⟩,⟨Z647,(R u85 Z1490 85),Z2541,Z3606⟩,⟨Z894,(R u106 Z1749 106),Z2688,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3908,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z933 u81 81),Z1797,Z2796⟩,⟨⟨Z305,Z4104,Z305,Z305⟩,Z1129,(R u101 Z1999 101),(R u57 Z3014 57)⟩,⟨Z532,(R (R Z1338 u92 92) u122 122),Z2243,Z3427⟩,⟨Z736,Z1538,Z2619,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1842,(R u64 Z2861 64)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,(R u85 Z1171 85),Z2049,(R u121 Z3137 121)⟩,⟨Z557,(R Z1391 u92 92),Z2395,Z3508⟩,⟨Z784,Z1580,Z2653,Z3757⟩⟩,⟨⟨⟨Z150,Z4022,Z150,Z150⟩,Z1015,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨⟨Z470,(R (R Z4167 u63 63) u127 127),Z470,Z470⟩,Z1222,(R u121 Z2102 121),(R u64 Z3279 64)⟩,⟨Z592,Z1409,(R u64 Z2449 64),Z3564⟩,⟨Z816,(R Z1653 u92 92),Z2675,Z3810⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,(R u85 Z1066 85),Z1958,(R u121 Z2941 121)⟩,⟨Z506,(R u121 Z1268 121),Z2214,Z3328⟩,⟨(R Z666 u69 69),Z1506,Z2565,Z3614⟩,⟨Z901,(R u106 Z1753 106),Z2692,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R Z1761 u97 97),Z2753⟩,⟨⟨Z184,Z4062,Z184,Z184⟩,(R u21 Z1079 21),(R u37 Z1969 37),(R u57 Z2947 57)⟩,⟨Z517,Z1293,(R Z2220 u108 108),Z3339⟩,⟨Z695,Z1518,Z2586,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3925,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1808,(R Z2804 u117 117)⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,(R u21 Z1140 21),Z2026,(R u121 Z3039 121)⟩,⟨Z543,Z1358,(R u37 Z2291 37),Z3439⟩,⟨Z761,Z1544,Z2642,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R Z1865 u108 108),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4145,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,Z2055,Z3183⟩,⟨Z565,Z1397,Z2412,Z3517⟩,⟨Z795,Z1591,Z2658,Z3764⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,(R Z1037 u92 92),(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨(R u106 Z489 106),Z1227,(R (R (R u106 Z2168 106) u110 110) u122 122),(R u64 Z3284 64)⟩,⟨(R (R Z615 u92 92) u108 108),(R u21 Z1449 21),(R (R Z2485 u110 110) u128 128),Z3574⟩,⟨Z821,(R (R Z1658 u92 92) u128 128),Z2681,Z3817⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z926,Z1774,(R Z2777 u53 53)⟩,⟨⟨Z190,Z4070,Z190,Z190⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u57 Z2953 57)⟩,⟨Z521,Z1311,Z2229,Z3382⟩,⟨Z718,Z1527,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R Z1813 u97 97),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z346,Z4126,Z346,Z346⟩,(R u85 Z1157 85),Z2034,Z3076⟩,⟨Z547,Z1365,(R u101 Z2322 101),Z3460⟩,⟨Z776,Z1551,Z2646,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R Z1869 u108 108),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2064,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z577,Z1402,Z2421,Z3525⟩,⟨Z808,Z1606,Z2662,Z3780⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u57 Z2929 57)⟩,⟨Z499,Z1235,Z2188,Z3319⟩,⟨Z634,(R u85 Z1478 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3593⟩,⟨Z825,Z1731,Z2685,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),(R Z1788 u33 33),Z2793⟩,⟨⟨(R Z272 u5 5),Z4076,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u57 Z3002 57)⟩,⟨Z529,Z1331,Z2233,Z3399⟩,⟨(R Z723 u110 110),Z1533,Z2615,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1822,Z2851⟩,⟨⟨Z363,Z4133,Z363,Z363⟩,(R u85 Z1168 85),Z2046,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z554,(R Z1388 u92 92),(R Z2354 u42 42),Z3500⟩,⟨Z781,Z1570,Z2650,Z3753⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1011,(R u37 Z1879 37),(R u57 Z2917 57)⟩,⟨⟨Z460,(R (R Z4164 u63 63) u127 127),Z460,Z460⟩,Z1218,(R u121 (R u106 Z2093 106) 121),(R u64 Z3276 64)⟩,⟨Z589,Z1406,(R u64 Z2438 64),Z3548⟩,⟨Z812,Z1635,Z2666,Z3786⟩⟩,⟨⟨⟨Z176,(R (R Z4049 u63 63) u127 127),Z176,Z176⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨(R u106 Z503 106),(R u57 Z1248 57),Z2194,Z3324⟩,⟨Z648,(R u85 Z1493 85),Z2560,Z3609⟩,⟨Z897,Z1750,Z2689,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),Z1798,Z2797⟩,⟨⟨(R Z323 u5 5),Z4106,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1130 21),Z2009,(R u57 Z3015 57)⟩,⟨Z534,(R Z1339 u122 122),Z2276,Z3432⟩,⟨Z746,Z1539,Z2626,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,Z1843,(R u64 Z2867 64)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1180,Z2051,(R u121 Z3138 121)⟩,⟨Z558,(R Z1392 u92 92),Z2400,Z3509⟩,⟨Z788,Z1582,Z2654,Z3759⟩⟩,⟨⟨⟨Z151,Z4024,Z151,Z151⟩,Z1027,(R u101 Z1895 101),(R u57 Z2921 57)⟩,⟨Z471,Z1223,(R u121 Z2106 121),(R u64 Z3280 64)⟩,⟨Z596,Z1410,Z2457,Z3568⟩,⟨Z817,(R (R Z1654 u92 92) u128 128),Z2676,Z3811⟩⟩,⟨⟨⟨Z180,Z4056,Z180,Z180⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨Z512,(R u121 Z1271 121),Z2215,Z3330⟩,⟨(R Z669 u69 69),Z1507,Z2567,Z3619⟩,⟨Z903,Z1754,Z2693,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1765,Z2764⟩,⟨⟨Z187,Z4063,Z187,Z187⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u57 Z2948 57)⟩,⟨Z518,Z1294,(R Z2221 u108 108),Z3340⟩,⟨Z697,Z1519,(R Z2588 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z1809,Z2806⟩,⟨⟨Z334,(R (R Z4113 u63 63) u127 127),Z334,Z334⟩,(R u21 Z1142 21),Z2028,(R u121 Z3040 121)⟩,⟨Z544,Z1362,Z2299,Z3445⟩,⟨Z771,Z1545,Z2643,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R Z1866 u108 108),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,Z2056,Z3193⟩,⟨Z566,Z1398,Z2413,Z3521⟩,⟨Z805,Z1596,Z2659,Z3769⟩⟩,⟨⟨⟨Z159,Z4031,Z159,Z159⟩,Z1038,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨(R u106 Z492 106),Z1228,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u64 (R Z3288 u63 63) 64)⟩,⟨(R (R Z616 u92 92) u108 108),(R u21 Z1461 21),(R (R Z2486 u108 108) u128 128),Z3577⟩,⟨Z822,Z1712,Z2682,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,Z1775,Z2790⟩,⟨⟨Z191,Z4071,Z191,Z191⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R u57 Z2955 57)⟩,⟨Z522,Z1312,Z2230,Z3385⟩,⟨(R Z720 u110 110),Z1529,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,(R Z957 u17 17),(R Z1814 u97 97),Z2838⟩,⟨⟨(R Z347 u69 69),Z4129,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1159 85),Z2042,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z548,Z1366,(R Z2325 u110 110),Z3467⟩,⟨Z777,Z1553,Z2647,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3966,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R Z1870 u108 108),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4153 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,(R u57 Z2076 57),(R (R Z3209 u110 110) u122 122)⟩,⟨Z586,Z1403,(R Z2432 u127 127),Z3545⟩,⟨Z809,(R u64 Z1610 64),Z2663,Z3782⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u21 Z1044 21),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨(R u106 Z500 106),(R u57 Z1239 57),Z2191,Z3321⟩,⟨(R Z643 u5 5),(R u85 Z1481 85),(R u121 Z2516 121),Z3601⟩,⟨Z827,(R (R Z1734 u33 33) u42 42),Z2686,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3902,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z931 u81 81),(R Z1791 u33 33),Z2794⟩,⟨⟨(R Z296 u69 69),Z4077,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u57 Z3003 57)⟩,⟨Z530,(R (R Z1336 u92 92) u122 122),Z2240,Z3403⟩,⟨Z724,Z1536,Z2616,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1828,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z375,Z4134,Z375,Z375⟩,(R u85 Z1169 85),Z2047,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨Z555,(R Z1389 u92 92),Z2382,Z3501⟩,⟨Z782,(R Z1575 u63 63),Z2651,Z3754⟩⟩,⟨⟨⟨Z147,Z3979,Z147,Z147⟩,Z1013,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2918 57)⟩,⟨⟨Z462,Z4165,Z462,Z462⟩,Z1219,(R u121 (R u106 Z2096 106) 121),(R u64 Z3277 64)⟩,⟨Z590,Z1407,(R u64 Z2443 64),Z3551⟩,⟨Z813,Z1640,Z2667,Z3789⟩⟩,⟨⟨⟨Z177,Z4050,Z177,Z177⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨(R u106 Z504 106),(R u57 Z1251 57),Z2195,Z3325⟩,⟨Z660,Z1496,Z2562,Z3610⟩,⟨Z898,Z1751,Z2690,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3917 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,Z1799,Z2799⟩,⟨⟨(R Z326 u5 5),Z4107,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1131 21),Z2011,(R u121 Z3027 121)⟩,⟨Z539,(R (R Z1340 u92 92) u122 122),(R u37 Z2284 37),Z3433⟩,⟨Z747,Z1540,Z2630,Z3691⟩⟩,⟨⟨⟨Z113,Z3951,Z113,Z113⟩,Z972,Z1844,(R u64 Z2868 64)⟩,⟨⟨Z404,(R (R Z4140 u63 63) u127 127),Z404,Z404⟩,Z1182,Z2052,(R u121 Z3150 121)⟩,⟨Z559,Z1393,(R Z2406 u63 63),Z3512⟩,⟨Z789,Z1584,Z2655,Z3760⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2922 57)⟩,⟨Z473,Z1224,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u64 Z3281 64)⟩,⟨Z602,Z1412,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3569⟩,⟨Z818,(R (R Z1655 u92 92) u128 128),Z2678,Z3813⟩⟩,⟨⟨⟨Z181,Z4057,Z181,Z181⟩,Z1076,(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨Z513,(R u121 Z1274 121),(R Z2217 u108 108),Z3331⟩,⟨(R Z670 u69 69),Z1512,Z2579,Z3620⟩,⟨(R Z906 u17 17),(R u106 Z1755 106),Z2694,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1771,Z2770⟩,⟨⟨Z188,(R (R Z4064 u63 63) u127 127),Z188,Z188⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u57 Z2950 57)⟩,⟨Z519,Z1309,Z2222,Z3341⟩,⟨Z698,Z1522,(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z1810,Z2812⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R u21 Z1144 21),Z2029,(R u121 Z3041 121)⟩,⟨Z545,Z1363,(R u101 Z2316 101),Z3452⟩,⟨Z773,Z1546,Z2644,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3960 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z985 u81 81),Z1867,Z2908⟩,⟨⟨Z429,(R (R Z4147 u63 63) u127 127),Z429,Z429⟩,Z1201,Z2057,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z567,Z1399,Z2415,Z3522⟩,⟨Z806,(R Z1603 u127 127),Z2660,Z3775⟩⟩,⟨⟨⟨Z160,(R (R Z4033 u63 63) u127 127),Z160,Z160⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨(R u106 Z495 106),Z1229,Z2170,Z3317⟩,⟨(R (R Z617 u92 92) u108 108),Z1470,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3578⟩,⟨Z823,Z1724,Z2683,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3887,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,Z1782,Z2791⟩,⟨⟨Z247,Z4072,Z247,Z247⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2999⟩,⟨Z524,Z1313,Z2231,Z3386⟩,⟨(R Z721 u110 110),Z1530,Z2594,Z3656⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R Z959 u17 17),(R Z1817 u97 97),Z2839⟩,⟨⟨(R Z352 u69 69),Z4130,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),Z2043,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z550,Z1384,Z2333,Z3491⟩,⟨Z778,Z1559,Z2648,Z3750⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R u37 Z1873 37),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,(R u57 Z2080 57),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z587,Z1404,(R Z2434 u127 127),Z3546⟩,⟨Z810,Z1627,Z2664,Z3783⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨(R u106 Z501 106),(R u57 Z1242 57),Z2192,Z3322⟩,⟨(R Z644 u5 5),(R u85 Z1487 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3604⟩,⟨Z883,(R (R Z1737 u33 33) u42 42),Z2687,Z3830⟩⟩⟩,⟨⟨⟨⟨Z61,Z3903,Z61,Z61⟩,(R Z932 u81 81),Z1796,Z2795⟩,⟨⟨(R Z298 u69 69),(R (R Z4078 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u57 Z3013 57)⟩,⟨Z531,(R (R Z1337 u92 92) u122 122),Z2242,Z3417⟩,⟨Z734,Z1537,Z2618,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1839,Z2859⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,(R u85 Z1170 85),Z2048,(R u57 Z3124 57)⟩,⟨Z556,(R Z1390 u92 92),Z2389,Z3505⟩,⟨Z783,(R Z1577 u63 63),Z2652,Z3756⟩⟩,⟨⟨⟨Z149,(R (R Z3980 u63 63) u127 127),Z149,Z149⟩,Z1014,(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨⟨Z465,(R (R Z4166 u63 63) u127 127),Z465,Z465⟩,Z1221,(R u121 (R u106 Z2100 106) 121),(R u64 Z3278 64)⟩,⟨Z591,Z1408,(R u64 Z2445 64),Z3563⟩,⟨Z815,Z1646,Z2674,Z3792⟩⟩,⟨⟨⟨Z178,Z4053,Z178,Z178⟩,(R u85 Z1062 85),(R Z1957 u110 110),(R u121 Z2940 121)⟩,⟨(R u106 Z505 106),(R u121 Z1265 121),Z2196,Z3327⟩,⟨(R Z665 u69 69),Z1500,Z2563,Z3613⟩,⟨Z899,(R u106 Z1752 106),Z2691,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,Z1800,(R Z2802 u117 117)⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,(R u21 Z1132 21),Z2016,(R u121 Z3028 121)⟩,⟨Z541,Z1341,(R u37 Z2285 37),Z3436⟩,⟨Z748,Z1541,Z2632,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,Z979,Z1848,(R u64 Z2874 64)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1188,Z2053,(R (R Z3155 u117 117) u127 127)⟩,⟨Z560,Z1395,(R Z2408 u63 63),Z3514⟩,⟨Z790,Z1585,Z2656,Z3762⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,Z1034,(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨Z476,Z1225,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u64 Z3282 64)⟩,⟨(R Z613 u108 108),Z1413,(R (R Z2483 u108 108) u110 110),Z3570⟩,⟨Z819,(R Z1656 u128 128),Z2679,Z3814⟩⟩,⟨⟨⟨Z182,Z4058,Z182,Z182⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨Z515,(R u121 Z1277 121),(R Z2218 u108 108),Z3335⟩,⟨Z671,Z1513,Z2580,Z3632⟩,⟨Z920,(R u106 Z1756 106),Z2696,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
