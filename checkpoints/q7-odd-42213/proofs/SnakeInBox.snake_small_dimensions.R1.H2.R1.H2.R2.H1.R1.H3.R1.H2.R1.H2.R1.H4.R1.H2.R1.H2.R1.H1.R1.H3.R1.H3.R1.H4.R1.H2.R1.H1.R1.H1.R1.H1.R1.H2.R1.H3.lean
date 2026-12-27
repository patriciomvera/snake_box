import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2677564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506473) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 126458199326806) (lf 35736342700049) (lf 35736342700049)) (lf 68723570745373) (lf 123710025097375)) (node (node (lf 84122371432583) (lf 3506533) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 112713432342661) (lf 128108608430249)) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 12249124497688531337228) (lf 679987)) (node (node (lf 1253401) (lf 15771959336) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 1761367) (lf 909375))) (node (node (node (lf 78582687194285503361908741) (lf 3522869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454617) (lf 15435915366) (lf 123708011454617) (lf 123708011454617)) (lf 4362592287) (lf 6913040483)) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339370061833) (lf 118211393167559) (lf 1958123)) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (lf 8781505959783715618958) (lf 5302181903) (lf 8389566565)) (node (node (lf 87971199107220) (lf 105565330604086) (lf 87971199107220) (lf 87971199107220)) (lf 855784546461073558) (lf 9076798001593970114710) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (lf 55528894275589) (lf 860289795624386718) (lf 57731273252903)) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044931881915941000) (lf 40136939708425) (lf 130307497500845)) (node (node (lf 47830836387863) (lf 13087522846) (lf 47830836387863) (lf 47830836387863)) (lf 12953460909) (lf 44535388905489) (lf 16712130743)) (node (node (lf 85835946946058649289785356) (lf 123158187999296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953542185) (lf 1794203) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631049348) (lf 565315) (lf 57731273498665)) (node (node (lf 82208726765350394861289480) (lf 13087408144) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315365933) (lf 1044945627757707400) (lf 130857723297968)) (node (node (lf 118208171548823) (lf 15301640227) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 123709085524113) (lf 1007707)) (node (node (lf 8191075032088930599054) (lf 1925187) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12685107379) (lf 6510338139) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 1008928926708908190)) (node (node (lf 110511187370119) (lf 3424615) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 15369609413) (lf 136904835899593)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 14027432077) (lf 2023635)) (node (node (lf 48932092846089) (lf 105565196386356) (lf 48932092846089) (lf 48932092846089)) (lf 31339772698647) (lf 103366625961301253300994070) (lf 1024121))) (node (node (node (lf 13221568645) (lf 3473719) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 16643981419) (lf 303139) (lf 303139)) (lf 34638307647519) (lf 107598678076773038304280644)) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (lf 89464347790445215167578120) (lf 118210990497927) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 16040730831) (lf 991351)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 1107989974220062870) (lf 66526426882121) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (lf 95119098552453) (lf 4362592305) (lf 108203214782563847118569510)) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 99135754527527676485877828) (lf 7449927727)) (node (node (lf 30238650327059) (lf 125354929586206) (lf 30238650327059) (lf 30238650327059)) (lf 11879653521) (lf 123709085573321) (lf 1117028512710705334)) (node (node (lf 10537361549) (lf 15772155968) (lf 10537361549) (lf 10537361549)) (lf 66524279119897) (lf 15101288605) (lf 3457297))) (node (node (node (lf 40133852209159) (lf 3440987) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 1614019) (lf 66527500738633)) (node (node (lf 114909770817673) (lf 125353990062096) (lf 114909770817673) (lf 114909770817673)) (lf 15906250925) (lf 1695949) (lf 129757943038128)) (node (node (lf 100615985488019) (lf 16912449571) (lf 100615985488019) (lf 100615985488019)) (lf 33538930286629) (lf 1728595) (lf 16980598971)) (node (node (lf 8191210140077751713934) (lf 16912449603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819325083) (lf 6510338127) (lf 3359007)))) (node (node (node (node (lf 106662426886276) (lf 3457327) (lf 106662426886276) (lf 106662426886276)) (node (lf 123705863954577) (lf 15772418144) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472885) (lf 6510338137)) (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (lf 1035923583082487942) (lf 47834058006599) (lf 16712016041)) (node (node (lf 15944596496389) (lf 15771828248) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 1941709) (lf 2056371)) (node (node (lf 84628054252196339615170568) (lf 117659824472116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407855638) (lf 103367511432038389123694614) (lf 991297))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 128108474179749)) (node (node (lf 95117487743109) (lf 3473785) (lf 95117487743109) (lf 95117487743109)) (lf 128104447402149) (lf 127008023044231) (lf 16980484325)) (node (node (lf 12147925125) (lf 136349911810076) (lf 12147925125) (lf 12147925125)) (lf 106114751783081) (lf 13893165199) (lf 974951)) (node (node (lf 10404369013426366930962) (lf 12214689846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 31339772813337) (lf 53332287234073) (lf 3391749))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (lf 125905424130181) (lf 106115557105825) (lf 9076870068535266394278)) (node (node (lf 113810124955783) (lf 3211649) (lf 113810124955783) (lf 113810124955783)) (lf 1925307) (lf 99135754527527676485861384) (lf 16040714415)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 123709085573265) (lf 16712122600)) (node (node (lf 17044242358287) (lf 13423370312) (lf 17044242358287) (lf 17044242358287)) (lf 66524279021593) (lf 2072801) (lf 3375385))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137479) (lf 1613893) (lf 15638257893)) (node (node (lf 7674638256168252850312) (lf 138548129792016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 1794255) (lf 958515)) (node (node (lf 118208171532423) (lf 11274838056) (lf 118208171532423) (lf 118208171532423)) (lf 93091568007182266614972436) (lf 1761491) (lf 8389500989)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504349) (lf 6376087583) (lf 3178789)))) (node (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893777) (lf 15301697636) (lf 106113677893777) (lf 106113677893777)) (lf 139100905971885) (lf 15101321425)) (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (lf 31338833174565) (lf 56630687948871) (lf 893035)) (node (node (lf 10182836931262867980292) (lf 10469269532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040452263) (lf 5436465223) (lf 1126035161941164210)) (node (node (lf 84122774184073) (lf 12080472116) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 999917328870719638) (lf 8389402689))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (lf 55528894308389) (lf 106115691307167) (lf 1044961022799544484)) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (lf 792726454291169416) (lf 8486466154191170060422) (lf 16980484269)) (node (node (lf 30238247673875) (lf 98966650126366) (lf 30238247673875) (lf 30238247673875)) (lf 11879702673) (lf 8781650092566125265038) (lf 7986798647)) (node (node (lf 981886983818403986) (lf 12885450816) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023607) (lf 12765696389844703002650) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 869299194305052832) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 86871082516496) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 128106595131529) (lf 16040960177)) (node (node (lf 100615582834835) (lf 12885426211) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 15101206733) (lf 2040040)) (node (node (lf 86441664369572614550765582) (lf 15033983072) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4094124083) (lf 1679517) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 11953832472922519257092) (lf 15638257865)) (node (node (lf 5570224147) (lf 92369177608216) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996881045) (lf 14430134419) (lf 16980484285)) (node (node (lf 18143888220177) (lf 136352864600136) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311925) (lf 123710025195735) (lf 3375401))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528744465) (lf 14362173526) (lf 53328528744465) (lf 53328528744465)) (lf 106115557187765) (lf 122610245099679)) (node (node (lf 92918464454791) (lf 3539301) (lf 92918464454791) (lf 92918464454791)) (lf 127004935774343) (lf 15369576645) (lf 16712016101)) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 14027432133) (lf 111830139851395718072385586)) (node (node (lf 18143619768341) (lf 136350717116456) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 48934106488855) (lf 778303))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 15772467302) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148511) (lf 15504023779)) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 57728186064937) (lf 127007486189767) (lf 1925347)) (node (node (lf 12147925139) (lf 13087506460) (lf 12147925139) (lf 12147925139)) (lf 1450033) (lf 7449731087) (lf 8389566517)) (node (node (lf 84122707067016) (lf 12214362166) (lf 84122707067016) (lf 84122707067016)) (lf 1107989974220161190) (lf 53332287348809) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (lf 88255274378863047984037892) (lf 1581121) (lf 108203214782563847118798918)) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483375) (lf 48933703852103) (lf 9298226494919463764140)) (node (node (lf 30238247673863) (lf 109961766567966) (lf 30238247673863) (lf 30238247673863)) (lf 11879686289) (lf 53331750395921) (lf 16577781975)) (node (node (lf 10478020867438799962132) (lf 125357211287616) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35737953542169) (lf 14967070931) (lf 3211535))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 581699) (lf 66527500755017)) (node (node (lf 82209907356971112272592904) (lf 109960827043856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 90673421238059478307602444) (lf 1044949476249747592) (lf 1071986469257216176)) (node (node (lf 100615582834823) (lf 15435874339) (lf 100615582834823) (lf 100615582834823)) (lf 12550856883) (lf 14027399313) (lf 1007675)) (node (node (lf 8191210140627843104918) (lf 1925315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107355) (lf 53332690001999) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 125359358771296) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 1008928926440472734)) (node (node (lf 110512261111943) (lf 3457383) (lf 110512261111943) (lf 110512261111943)) (lf 127005875298439) (lf 15369543813) (lf 136904835899561)) (node (node (lf 15944596496403) (lf 125354526933016) (lf 15944596496403) (lf 15944596496403)) (lf 7449468943) (lf 1679557) (lf 2023603)) (node (node (lf 84626873552489231146975240) (lf 12080144436) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307581975) (lf 103367511432038939215151126) (lf 1024097))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 16644923512) (lf 319523) (lf 319523)) (lf 4228309039) (lf 107598678076773038304280612)) (node (node (lf 24740957888517) (lf 3375481) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826474012186542088) (lf 127007083520135) (lf 68726792429613)) (node (node (lf 10268876933) (lf 125354795368476) (lf 10268876933) (lf 10268876933)) (lf 35737416572945) (lf 14027448463) (lf 8121147495)) (node (node (lf 17044376608787) (lf 123157516910646) (lf 17044376608787) (lf 17044376608787)) (lf 9076653868811560468630) (lf 48934106505241) (lf 3293443))) (node (node (node (lf 79187223900077411688054791) (lf 3195211) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 125905692598437) (lf 106115691421873) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (lf 1925293) (lf 99135754491495030974873608) (lf 13503516619794991923246)) (node (node (lf 47830836371475) (lf 126454441230366) (lf 47830836371475) (lf 47830836371475)) (lf 12953460881) (lf 14027448521) (lf 2039929)) (node (node (lf 10805813397) (lf 136352327729216) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 2072795) (lf 3522833))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 1630403) (lf 66527500738601)) (node (node (lf 6493974569610265067656) (lf 126453501706256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 1679555) (lf 974965)) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (lf 93089501971846011145191444) (lf 6107619411) (lf 16846119099)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 16845889723) (lf 6510338079) (lf 3440927)))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 106115557073053) (lf 6510338129)) (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531652230) (lf 56630687899719) (lf 15638012073)) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 1679501) (lf 1859795)) (node (node (lf 84628054252200188107210760) (lf 123157382692916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104703966975552176150) (lf 118211661586583) (lf 794689))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 106115691405471) (lf 130307497435301)) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (lf 97318121808009) (lf 8486466157489772093634) (lf 15906676941)) (node (node (lf 6641530511650192507012) (lf 138548935098396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 16040845519) (lf 974935)) (node (node (lf 87421711769747) (lf 15772074038) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 66526963769369) (lf 3449251))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 869299194305052832) (lf 8781695141208057757862)) (node (node (lf 113811198828687) (lf 3342721) (lf 113811198828687) (lf 113811198828687)) (lf 128655344124076) (lf 110514274869385) (lf 131407143362735)) (node (node (lf 47832446984199) (lf 11274616867) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 14027448465) (lf 16712122600)) (node (node (lf 34636696870927) (lf 14362001475) (lf 34636696870927) (lf 34636696870927)) (lf 94300641436780481776877608) (lf 1843357) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (lf 88858040197222780681601030) (lf 55530505183301) (lf 128108608659657)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 1925327) (lf 974931)) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025196665124454420) (lf 1794259) (lf 14020088513050675347516)) (node (node (lf 18144022437905) (lf 126457259802696) (lf 18144022437905) (lf 18144022437905)) (lf 68723570860085) (lf 6376054863) (lf 3211559)))) (node (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 15772450916) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 15101206689)) (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 56630687883271) (lf 909419)) (node (node (lf 99516071190675) (lf 92369446043676) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 6376005711) (lf 8389599349)) (node (node (lf 88520954929289) (lf 15772057652) (lf 88520954929289) (lf 88520954929289)) (lf 135802505322663) (lf 1108007568553951382) (lf 8120967233))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (lf 55528088969221) (lf 105015911309471) (lf 1062975421309026468)) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (lf 1044931881915957412) (lf 8486466157489704943750) (lf 15906480301)) (node (node (lf 47830433718291) (lf 100066161770526) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 1712209) (lf 7986667575)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 1827035) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 106115624206496) (lf 1908841)) (node (node (lf 927837191354310790) (lf 92368640737296) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 1044949476249747652) (lf 15906709681)) (node (node (lf 118207768879251) (lf 13422362659) (lf 118207768879251) (lf 118207768879251)) (lf 92484965266054652776169490) (lf 123709085556881) (lf 2056315)) (node (node (lf 86441664369572064459407374) (lf 15302418532) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8254906427) (lf 2072733) (lf 3522841))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 40134926016521) (lf 40134926016521)) (lf 96218610196615) (lf 11953940561512599404548) (lf 15638257833)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 1679437) (lf 1007667)) (node (node (lf 7896026205551489900690) (lf 125355600674856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 103366241173668) (lf 14161584277) (lf 139105000063164)) (node (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 33538661785629) (lf 123710025195679) (lf 3408169))))) (node (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 15772336214) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 122609976598687)) (node (node (lf 110510650499207) (lf 3359079) (lf 110510650499207) (lf 110510650499207)) (lf 100617059360903) (lf 13490495621) (lf 15638241481)) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (lf 3154436111) (lf 1712333) (lf 2056439)) (node (node (lf 13745439023113) (lf 138549740404776) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 52232641470535) (lf 7449862207))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 136354877866086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341815) (lf 1053968771944571074)) (node (node (lf 15944059559941) (lf 3391859) (lf 15944059559941) (lf 15944059559941)) (lf 89462576903014139050622984) (lf 113812943986823) (lf 2056427)) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (lf 26941189333009) (lf 14027448519) (lf 7852564533)) (node (node (lf 87971199107208) (lf 13087719478) (lf 87971199107208) (lf 87971199107208)) (lf 1107989974220161174) (lf 66526963769431) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3490121) (lf 2617434119) (lf 2617434119)) (lf 88255274414894044026257412) (lf 35738356260913) (lf 108203214782563847118798886)) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318609442) (lf 48933166964745) (lf 1957999)) (node (node (lf 47830433718279) (lf 117658348077086) (lf 47830433718279) (lf 47830433718279)) (lf 106114751733905) (lf 53331750363153) (lf 16577781943)) (node (node (lf 10478020867438799962124) (lf 126456722931776) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 31339638497305) (lf 14967070875) (lf 3293455))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (lf 30239724216359) (lf 680003) (lf 66527500754985)) (node (node (lf 82209907429036952849072136) (lf 117657408552976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686309) (lf 1044949476249731208) (lf 130857723101360)) (node (node (lf 118207768879239) (lf 1925155) (lf 118207768879239) (lf 118207768879239)) (lf 12282388627) (lf 15101206673) (lf 8255135803)) (node (node (lf 8191210140627843104910) (lf 16643981379) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16845873339) (lf 6510338135) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 1004422578034032798)) (node (node (lf 84122371432581) (lf 3506535) (lf 84122371432581) (lf 84122371432581)) (lf 819750800968704134) (lf 8412634141899923931268) (lf 128108474212521)) (node (node (lf 29138736029715) (lf 126454038577176) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122137102) (lf 15906480325) (lf 2056419)) (node (node (lf 84628054144109948558278664) (lf 13087703092) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93694038668630720082395158) (lf 103367511405016791359471638) (lf 1024065))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 4228309023) (lf 107598678058756990325784612)) (node (node (lf 9887797121270329483268) (lf 3408249) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347826477860678582280) (lf 127008023109831) (lf 13429720636300764741676)) (node (node (lf 12147957909) (lf 126454307012636) (lf 12147957909) (lf 12147957909)) (lf 11215908654132681343016) (lf 14966972615) (lf 8121147479)) (node (node (lf 32437673631771) (lf 125356540198966) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 66526426882073) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (lf 99517145063557) (lf 106115691421857) (lf 131407143297191)) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (lf 1532079) (lf 99135754527523827993837576) (lf 16040911055)) (node (node (lf 47832446984211) (lf 15771877406) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 114912858284177) (lf 8121032761)) (node (node (lf 12684861589) (lf 138551351017536) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 1794205) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 1728707) (lf 57731139051561)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 1925325) (lf 958563)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025198314593337380) (lf 5839151123) (lf 1135045110511911098)) (node (node (lf 18144022470681) (lf 117661166649416) (lf 18144022470681) (lf 18144022470681)) (lf 9224227824150620029082) (lf 6376087639) (lf 3490079)))) (node (node (node (node (lf 1409359877) (lf 3227955) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 6510288929)) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 47833655336967) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 15906480269) (lf 1859763)) (node (node (lf 84628054252200188107194376) (lf 125356405981236) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407757334) (lf 122609976533143) (lf 8389599329))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 106115691372719) (lf 1062977070778040516)) (node (node (lf 918820095555379332) (lf 3539321) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447385737) (lf 7896134315035445444742) (lf 15906676909)) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 14966972559) (lf 974903)) (node (node (lf 981871590655615122) (lf 136351656640566) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 66526426767385) (lf 3482023))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (lf 125906229502117) (lf 106115624304816) (lf 9076843046387410583718)) (node (node (lf 783713206245908614) (lf 83572547584016) (lf 783713206245908614) (lf 783713206245908614)) (lf 1417261) (lf 114912455614601) (lf 1076488969238724782)) (node (node (lf 84022336846697872777953286) (lf 12080021539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 123709085556937) (lf 2040054)) (node (node (lf 86441664369572614550798358) (lf 14362894422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 15101173917) (lf 3424537))) (node (node (node (lf 40134925950981) (lf 3514795) (lf 40134925950981) (lf 40134925950981)) (lf 88859811084653856798556166) (lf 55530236715013) (lf 128108608659625)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 1794243) (lf 974899)) (node (node (lf 118209782145159) (lf 109962437656616) (lf 118209782145159) (lf 118209782145159)) (lf 93091568025198314593222676) (lf 1728659) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 13422649416) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 6376054815) (lf 3227943)))) (node (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 136354743648356) (lf 106113677861009) (lf 106113677861009)) (lf 1564735) (lf 123709957996704)) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339370061863) (lf 98530627489893313900199942) (lf 876643)) (node (node (lf 10268876947) (lf 98966515908636) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 7449747535) (lf 8121131109)) (node (node (lf 720660063086346376) (lf 136351522422836) (lf 720660063086346376) (lf 720660063086346376)) (lf 135802505322647) (lf 1108003719927611542) (lf 1729450434685042752))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (lf 55528894341157) (lf 105015642808479) (lf 1062977070777794724)) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (lf 8560081976655523119240) (lf 1646665) (lf 139104127590605)) (node (node (lf 17044108140551) (lf 105563719991326) (lf 17044108140551) (lf 17044108140551)) (lf 11879686313) (lf 53331750412361) (lf 16712130791)) (node (node (lf 33537051025429) (lf 109964048269376) (lf 33537051025429) (lf 33537051025429)) (lf 66524279136297) (lf 1794259) (lf 3490055))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 106115489988768) (lf 66527500755045)) (node (node (lf 44533509398541) (lf 98965710602256) (lf 44533509398541) (lf 44533509398541)) (lf 4094009381) (lf 936859236700815496) (lf 15906513073)) (node (node (lf 87421443301511) (lf 14362001443) (lf 87421443301511) (lf 87421443301511)) (lf 12282405043) (lf 14027432081) (lf 1024123)) (node (node (lf 122608365592727) (lf 15435874371) (lf 122608365592727) (lf 122608365592727)) (lf 94905178124558541550665754) (lf 1135030266031079580) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 13758963909) (lf 136904835915977)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 5436448837) (lf 811091)) (node (node (lf 7896026202252887867526) (lf 126455112319016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366241173652) (lf 1613973) (lf 1007727)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 123710025162959) (lf 3424553))))) (node (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 136353804124246) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 1008928926708973726)) (node (node (lf 92919001325703) (lf 3408231) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 125907571875973) (lf 15638241449)) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243471) (lf 15906513101) (lf 2023651)) (node (node (lf 48929945346057) (lf 100067638165556) (lf 48929945346057) (lf 48929945346057)) (lf 31339772796967) (lf 103367511432038939215151174) (lf 14093861976347205419070))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 138553901154406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228341791) (lf 1876069)) (node (node (lf 24740957921293) (lf 3539315) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582308) (lf 127008023060679) (lf 1941613)) (node (node (lf 10537345173) (lf 117658213859356) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 14966989007) (lf 2023543)) (node (node (lf 87971199090824) (lf 109963377180726) (lf 87971199090824) (lf 87971199090824)) (lf 1107986125593821334) (lf 53332287348761) (lf 3252619))) (node (node (node (lf 4764917767) (lf 3539273) (lf 4764917767) (lf 4764917767)) (lf 99517413531813) (lf 4362592317) (lf 108203214755541699262988326)) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 57729259986953) (lf 7449927759)) (node (node (lf 47832447000599) (lf 123155906297886) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 12396644407632502292496) (lf 16577650871)) (node (node (lf 10478020867438799912972) (lf 12885778496) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 66524279119913) (lf 1843419) (lf 3408145))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 22541666164743) (lf 22541666164743)) (lf 56628003282983) (lf 811075) (lf 57731273269289)) (node (node (lf 82209907429036952849055752) (lf 123154966773776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685025453) (lf 12175328519692063703106) (lf 130857454665904)) (node (node (lf 118209782161559) (lf 16643981347) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 8265082710607389065360) (lf 16980599003)) (node (node (lf 8191210140627843072142) (lf 16644595832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819325107) (lf 53332690001951) (lf 3522845)))) (node (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 106113677910161) (lf 15033262176) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138589) (lf 1843297)) (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (lf 1035927981531660455) (lf 1630279) (lf 16712016073)) (node (node (lf 29139004465171) (lf 10201423896) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 13758931085) (lf 2056403)) (node (node (lf 84628054252200188107210772) (lf 109963242962996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855654) (lf 103367511432038939215052822) (lf 991329))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 4228243487) (lf 130307766132901)) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678565896) (lf 118211393151111) (lf 13429788191944845393964)) (node (node (lf 12147990677) (lf 10469859356) (lf 12147990677) (lf 12147990677)) (lf 11215908654132681342992) (lf 16040714439) (lf 8121147447)) (node (node (lf 50029859676187) (lf 126456051843126) (lf 50029859676187) (lf 50029859676187)) (lf 31339772813353) (lf 66526963769417) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 106115691323553) (lf 9076870068535266394310)) (node (node (lf 96217938911367) (lf 3539327) (lf 96217938911367) (lf 96217938911367)) (lf 1925295) (lf 99135754527527676485877768) (lf 16040911023)) (node (node (lf 47830836371463) (lf 136350046027806) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 15101206735) (lf 113643491687329514818043960)) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 1843405) (lf 3211543))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 22541129293829) (lf 22541129293829)) (lf 56628540203047) (lf 1859779) (lf 66527500509225)) (node (node (lf 7674638256168252850316) (lf 136349106503696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 1695939) (lf 958547)) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (lf 93091568025198314593337364) (lf 6107586579) (lf 2072701)) (node (node (lf 18144022470673) (lf 123158724870216) (lf 18144022470673) (lf 18144022470673)) (lf 1548349) (lf 52232909938719) (lf 3522847)))) (node (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 12986944728738332016672)) (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 56629748359175) (lf 9150634525732254580904)) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (lf 11745419407) (lf 1695823) (lf 1728691)) (node (node (lf 88520954929301) (lf 126455917625396) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730988573316399126) (lf 1108007568553951430) (lf 8389599297))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 106115691372703) (lf 1062977070778040484)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104984289417) (lf 8486430125394151096454) (lf 16980484301)) (node (node (lf 17044108140563) (lf 92369580261406) (lf 17044108140563) (lf 17044108140563)) (lf 12953460911) (lf 16040714383) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558553) (lf 1794139) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (lf 125905692565637) (lf 106115624304800) (lf 9076870068535266164902)) (node (node (lf 927828394321764486) (lf 85771570872336) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288703013) (lf 128106595147913) (lf 16040960209)) (node (node (lf 87421443301523) (lf 12214255651) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 14027432137) (lf 16712122600)) (node (node (lf 86441664369572614550798350) (lf 15033172035) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228358203) (lf 2072781) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 55530505150469) (lf 16712016103)) (node (node (lf 1812111379) (lf 10200834072) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 1925339) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517816152213) (lf 14698602707) (lf 16980598973)) (node (node (lf 53328528793617) (lf 15772221512) (lf 53328528793617) (lf 53328528793617)) (lf 35738221977629) (lf 6375989279) (lf 3309863)))) (node (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 138553766936676) (lf 123705863905425) (lf 123705863905425)) (lf 4362592311) (lf 1859683)) (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339370061861) (lf 98531217785703672605851654) (lf 1941739)) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (lf 16040452239) (lf 7449731143) (lf 8121131061)) (node (node (lf 720660063086346376) (lf 138550545711156) (lf 720660063086346376) (lf 720660063086346376)) (lf 135801968320663) (lf 1108007568553853078) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (lf 55528357404677) (lf 864796144299262110) (lf 1892455)) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 1044931881915957384) (lf 48933166964805) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 10603749406) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 53331750395977) (lf 16712130775)) (node (node (lf 33537319477269) (lf 117660629778496) (lf 33537319477269) (lf 33537319477269)) (lf 66524279136281) (lf 2056411) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (lf 1026919682362613892) (lf 1597507) (lf 57731273498697)) (node (node (lf 44533509529617) (lf 100065222246416) (lf 44533509529617) (lf 44533509529617)) (lf 3020201997) (lf 8560226109437932765320) (lf 130857723298000)) (node (node (lf 100615985504407) (lf 15033172003) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 15101206729) (lf 8389615707)) (node (node (lf 7010483411371519295630) (lf 15436636262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12819341499) (lf 1826911) (lf 3375389))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707719) (lf 125907840344261) (lf 136904835915945)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 3288719375) (lf 7315497029) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 11275165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99517749035156) (lf 14094467220) (lf 909407)) (node (node (lf 53328528777233) (lf 125358687682646) (lf 53328528777233) (lf 53328528777233)) (lf 68723570810909) (lf 123710025162911) (lf 3457321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ce24985a30b0d 0xe861d0870b0751 0xe921d4c8af10e1 0x22fc43d4a3586ba) (w 0x163c3798588946f 0x163e3dd88590b13 0x169c379c1930fa2 0x103c1be4a398bce)) (q (w 0x28f646388589477 0x13342c48a3f907e 0xe4a520c4930cce 0x222c41586470dfe) (w 0x217c43087b50f6e 0x124c333826b0b12 0x231c41147b58e76 0xe44522c7d11487))) (q (q (w 0x22f2523c351031e 0x9941c748bd917e 0x202412182c50856 0x1e943d087a70fe2) (w 0x90e39a80030f3e 0x292638587150ca1 0x13e405b80c701d9 0x293651e87d09497)) (q (w 0x16ac0c98a4f8b16 0x17ec27c4a5180f2 0x1c042c54a538c02 0xd441c84a558dea) (w 0x4252cc15114af 0x231252dc11b0252 0x5740084a5d918e 0x5442c64a5f82ae)))) (q (q (q (w 0x1664384859e94c3 0x298e2fe84a10b33 0x4c4532c4850afd 0x29a6089836e94cf) (w 0x28544e6821312a1 0x10cc21c82d294d7 0x29b610581a48867 0x1f82537c6210c85)) (q (w 0x84c4e547e1917e 0x251a538ca13129e 0x694539c2210416 0x29de463886c94eb) (w 0x228e3dd88a30e05 0x19f639e867d0ea1 0x201a40dc8af1035 0x29d44e04a799172))) (q (q (w 0x884106893c94eb 0x217a53ac1a514ea 0x205a53dc88b1142 0x29fe1c78a7d9486) (w 0x185a540c6950eb1 0x1ac431a4a8390da 0x29de53b8858950b 0xecc1b84a878c2e)) (q (w 0x21ce43a88729513 0x1662545c4a70b39 0x19745054a8d8952 0x5563e78154951f) (w 0xdf23e7c68f0eb1 0xcec1694a918e16 0xc1c182838e9527 0x2a5e1a3845c952b))))) (q (q (q (q (w 0x2a2254cc823071d 0x1bc41b54a8986a2 0x4b44b5436b86ea 0x2a6e096898e86eb) (w 0x267254ec12d130d 0x1c443bd4a9f825a 0x1ede3db87e49543 0x213a3f2c12d133d)) (q (w 0x139c551c80b10d6 0x1cfc3aa4aa5858a 0x27e4554c9ed154f 0x2ab613f83a69557) (w 0xdf2557c7410ea9 0x42558c12306c2 0x1a543ab4ab38246 0x2ade1a38454956b))) (q (q (w 0x203255cc4a90021 0x2a22406c2c50f5e 0x22b253fc3b314fe 0x29fa55dc819117e) (w 0xe8253fc3510e5e 0x18b255ec43704fe 0x140c2714abf8dfe 0xb941694ac189c2)) (q (w 0x2b1645f88189587 0x207a563c9e70021 0x12a42ce4ac990ea 0x2b3613c83a09597) (w 0x2b3e4c982211311 0x26fa55cc46b1571 0x13e2568c9fd0442 0x171c27c4ad38a92)))) (q (q (q (w 0x231c4424ad58b9e 0xe9a56cc87915af 0x191a56dc7090e2e 0x202c1624add95b2) (w 0x1a0414182be95bf 0x2b8e29786d495c3 0x13e2572c50d0dbd 0x14b4573c5bb0a16)) (q (w 0x91c1604ae98c3a 0xd1c22d4aeb8676 0x1ae419e86e895db 0x16c19882be95df) (w 0x4041af817f05a6 0x4940d3410195d6 0x25040084aeb842a 0x2bc63a383a69283))) (q (q (w 0x2bce0b181590021 0x2bd63498347057d 0x2bde10a841708b9 0x2aca57cc8af1181) (w 0x122c2bf4ab38262 0x2bf62b8859a95f7 0xe3a573cae70afd 0xc3c2294aff883e)) (q (w 0x1cf43a84b01862a 0x22fc3fd464b8c96 0x120c31c4b039032 0xa9619182a4960b) (w 0x21c4583c8af1081 0x232c45788269613 0x1ecc42084ce904f 0xb123d9c87100f6)))))) (q (q (q (q (q (w 0x2352213c427085e 0x22a43d2484180f6 0x2c3600188091617 0xb4a587c76d0e31) (w 0x2132588c40b0832 0x2c2e27380031616 0xdfa589c35106d9 0x17942c34b1586ba)) (q (w 0x1af431a4b178e66 0x2c661a8838e8d7b 0x21223d6c7af0f59 0x1ebe27387c1116e) (w 0xdf421d82eb05a5 0x1f061ae8a3506fe 0x20ac58dc87510c1 0x2c7e11c82a6963b))) (q (q (w 0x18b2590c36305a5 0x115a591c2390cda 0xba436f4b258862 0x2c742c44b278dce) (w 0x296639d8a589653 0x2cae36f8b270d85 0x28e2596cb1d0725 0x21d44224a398282)) (q (w 0x1f6e3dc87da908b 0x117422d84130865 0x1e940014b2f840e 0x1eec54c47a58f4e) (w 0xc5418784548f4f 0x2cc62b386de9533 0x1b8437385070d85 0x2cd633684cc9667)))) (q (q (q (w 0x2cd259bc0770325 0x2c841d24b3580fa 0xd741bd4b21850e 0xea61d487fc9673) (w 0x20b2401c7b91005 0xd84008482d8f72 0x2cf613e82d29677 0xb123dcc7b91041)) (q (w 0x20241624821961a 0x2cfe37f838e961b 0x139a5a0c07d0999 0x100c169484d909a) (w 0x206445f87d29687 0x1fea5a2c1951033 0xc41be4b47946e 0x2d2e175837c9693))) (q (q (w 0x1f5c421c8a11085 0x1f403c88da969b 0x2d4635f8636969f 0x2d4e39a813f0729) (w 0x2d5610281fd1241 0x1e7e3d0879f0005 0x1ffa3d0c42d16a5 0x2d5e3eb87ff9142)) (q (w 0x114a5accb2d0b19 0xf2c4b64b5b841e 0xeec4b74b5d9342 0x28e25aecb5d076e) (w 0x22bc3ea4a3983ea 0x2d861b183ec96bf 0xe361ca86f50719 0xdc21cac1411275))))) (q (q (q (q (w 0xa40084b639032 0x2d9e245863896cb 0xaaa5b4c1150329 0xe4a5b5c2390cda) (w 0xdba3ddc7bb1046 0x2b2637587d91592 0x1f4a5b6c33f01dd 0x64a5b7c1c30fc2)) (q (w 0x1f45b54b4d969a 0x2dce2f2897696e3 0x2dd62ba83650e31 0x2dde09081b3020d) (w 0x208c5bcc8c70ff1 0x2d6639d8b5896f7 0x3625bec1090341 0x26c0d340d9862e))) (q (q (w 0x2d0e2068b4296ff 0xdba5c0c07711cd 0x15c42bf4b8394fa 0x208c4638878970b) (w 0xdc437f862a9047 0x1b9c28386e0970f 0x2e2e18b80da9713 0x9725c6cb570329)) (q (w 0x84c2204b8f85ca 0xb1c164845d08aa 0xdf4018825d05ca 0x190c37b87869723) (w 0x124c2fa85888def 0x1bf43214b938b56 0x153c27c4b958b1a 0x84c30e85cf0b8e)))) (q (q (q (w 0x2e4c2c4893b0bbe 0x124c2d589b3134a 0x115c19a8b42972f 0x1a0c3ac4b9988b6) (w 0x2e7631089ad1737 0x15427c8a530a71 0x2acc2e785c702f6 0x1d54384857f01f6)) (q (w 0x6045ce86430d8a 0x1cdc2c089b3134a 0x14ec23889a70926 0x1dec317837a82f7) (w 0x1d643aa87050e16 0x2e762e889b68c5f 0x2234266817b099d 0x21844638875107e))) (q (q (w 0x16ac09a8b9710b2 0xdea0bdc9a70926 0xba43bd871105ca 0x2936526818c90c3) (w 0x9542194b979726 0x2e7e1bd84571722 0x17ec0dc812315cd 0xc4c0f381df0c02)) (q (w 0x632189c43908b6 0x231c2bf87d10212 0x2e4c520885908e2 0x1f40a081ed0bea) (w 0x84c1894ae78b56 0x100c48f8ae71276 0x26cc4d2840f1686 0x24ec1098b9e8627))))))) (q (q (q (q (q (q (w 0xdf4097891f15ce 0x1d54384870b0626 0x1f455389a902f6 0x26cc4d789a70cce) (w 0x1f3c557898716ba 0x5ee1dd83c5052a 0xc4e1bf80350afd 0x2e8e0088ba19566)) (q (w 0x2e8a5d2c0c901e1 0xe8c0b4816f0e12 0xd744f384370742 0x23bc2b080ec9747) (w 0x1f403b80b913f2 0x1fac0c681d900c6 0x217446388af0fa2 0x157c372485d90b2))) (q (q (w 0x1be43c38ba78d8a 0x23bc2b084dc9753 0x18b4031807708e2 0x231c3e88879031a) (w 0x27e43778ba9118a 0x1cdc42e8b930b16 0x198431085f50282 0x6b40d78aa49753)) (q (w 0x75413384ff1757 0x1fbc154862d0c56 0x231c41987f910f2 0x1c843c388c5119e) (w 0x145c2e88a310eba 0x27945158a290daa 0x2894330862112ce 0x117430d8a1d0dca)))) (q (q (q (w 0x16ac0c489f9174e 0xbb42fa8a1d1752 0xb5417782e504aa 0x1074218843505a6) (w 0x50451287371456 0x7b40848b390462 0xd741be812f1262 0xf144ce83bb136a)) (q (w 0x171c5694bad87a2 0x120c26e8ad38b9e 0x1f42d58b96975f 0xb9412e8baf13f2) (w 0x2eb41d0804f08aa 0x2acc098893103da 0x2ce41be8109025e 0x28944f38a2b052a))) (q (q (w 0x2e8c4a7814106ba 0xf144ce83bb136a 0x2acc2bf4b9787a2 0x2ec65d78483009e) (w 0x109a5d9c55f09b9 0x2a405384e71546 0x7040e980e09547 0x22bc3e387e31546)) (q (w 0x18b443d887d117e 0x19143c384990532 0x1cdc44288c50c86 0x38633086210bea) (w 0x70c40481ab0f49 0x22bc4658787084e 0x8d411d86451112 0x1f7c43c862d0532))))) (q (q (q (q (w 0x1dc2db80e1118e 0x3b436888ef09f2 0x2dc19b86e5174e 0x2ecc238847d0d86) (w 0x4c401c804f00aa 0x28ac51481091566 0x26744b389e513ce 0x1d7449881ed078a)) (q (w 0x19842af87210c42 0x1cdc51885f5143a 0x972070c3d1144a 0x3841bf857f090a) (w 0x1c2457389f91762 0x24c421a83a10746 0x10442078b43081a 0x2e8c4a78b9707de))) (q (q (w 0x272c4f38a2b052a 0xf144ce835d144a 0xeec1e8817b136a 0x7061298b3881c3) (w 0x10d45638b4305a6 0xe8c0ba816d0862 0x3845038747074e 0x272c4ce89b506ba)) (q (w 0xf441e2817b1456 0x70456340e18776 0x2d0c1d3817502da 0x10c4515843505a6) (w 0x5ee1ae87450746 0x13720e0c8af1195 0x13c56981d38afa 0x279c0c080fb02f2)))) (q (q (q (w 0x28ac1d3817b086e 0x272c1ae87450746 0xb1453c87f28533 0xaa40d6830b04ee) (w 0x20040ec81d50f0e 0x21d437c87eb1196 0x1f543ec858b115e 0x28a40f6818d10ba)) (q (w 0x16de2fa873312ce 0x19b42db812f1261 0x27e401c807d0b56 0x3ec14c8a1d02f2) (w 0xbb41be82550212 0x281c59c823105ca 0x2d0c16982d502f6 0x10dc2188435129e))) (q (q (w 0xe9c1d18135083a 0x26744da835d0e8a 0x18fc0c08a2b1396 0x1cf433b875282f7) (w 0x1c00281788533 0x1f1e55389a88b6f 0x165a404caf910f9 0xa640bd48c58bfa)) (q (w 0xeec1e883c501c2 0x5ee553899081c3 0x29e61ae8b491671 0x5b456380351709) (w 0x2d0c1428315074a 0xd74515837f06fa 0x17e42cb4ad38e8e 0x4c45694af98aee)))))) (q (q (q (q (q (w 0x15e42ce4ad3933a 0x16725a4c74702da 0x2ed63a38b978ae2 0x16c5dbc16d158d) (w 0x2b4e5698bb51773 0x2ed622e82e50705 0x2abc4e58ad3140d 0x2b4e07083d1078a)) (q (w 0x279c5d6828b1565 0xd7421b894f06fa 0xf144ce83151686 0x27e25d6c3d11456) (w 0x9742ba8baf15ce 0x88c2db8179013a 0xa54307821314e2 0x279c51585810302))) (q (q (w 0x2b1a5ddc2eb1396 0x15cc0dc4bbd8aea 0x28945dd845a977f 0x2d0c498830f050e) (w 0x2acc1bf837d081e 0x279c51583a500b6 0x2e825ddc35d1396 0x171c0db4ba193ce)) (q (w 0x84c22d4bc1859a 0x2e8456381071782 0x2acc187837d081e 0x2e864f382950522) (w 0x21625e0c21308ad 0x199c5c982a916f2 0x9745d789f900fa 0x253c0a0845505ca)))) (q (q (q (w 0x2d0c59c82311782 0x2e840028051050a 0x279c5158263052a 0xe7c3a28a2506ba) (w 0x26745d68bbb0e12 0x3841e883c51396 0x1dc471485995a6 0x28bc5a14ad380fa)) (q (w 0x104c1694bad8822 0x11c431d4413880a 0x21665578858975f 0x2b9a5e0c6890ead) (w 0x1d5449d8bc38e12 0x116c2078213123e 0xc3c18a8a99134e 0x1f1c14789af0f9e))) (q (q (w 0xa545ae83c5130e 0x2f161dd83d1136a 0xd7c5e3c25d06f5 0xa645e24bc98592) (w 0x2f161dd83d1136a 0x2f125e5c21b08b9 0xdea070c0e110b2 0x2f0c4d748599722)) (q (w 0x2b9c49d4b918e7a 0x187410d8213123e 0x12f4259852d0a4a 0x26bc384858108d6) (w 0x1a3c4d344b38e7a 0x1d543ac84b31787 0xeec1e889b50f8e 0x2d0c559837c8967))))) (q (q (q (q (w 0xe9c21a805d178b 0x2f361ae846b0746 0x17c5e2c2871789 0x28ac1ae846b179a) (w 0x17c1d34bcf955e 0x2ee451a4bd180ba 0xdfc1488259086a 0xd745e88a2b179a)) (q (w 0x10442c98b0e9773 0xb3421a8a99146a 0x2f341ae8bd10522 0x28ac2358bb90c4a) (w 0x12dc25c84f11566 0x2abc2358295179e 0x164e25e835d17a2 0x2ce407d8031158d))) (q (q (w 0x164a5dcc35d06fa 0x2a922c9c4b307a2 0x2ee25e6c6c70d92 0xe8c1d384351686) (w 0x2abc1ae8bd11456 0x281a5e7c3d10966 0x6242b485710b1a 0x97401a82a90afe)) (q (w 0xa54559837f0462 0x22843fc885f07a2 0x22144458135118e 0xb1c21a8647146a) (w 0xa4439886210cc2 0x2abc1ae8295144a 0x626313826307a2 0x2f44515846b1789)))) (q (q (q (w 0x9645de4bc586ba 0x2acc241837f0afe 0x2f4e37e8646977b 0x2f140c48bbd1439) (w 0xd745e8846b091e 0x12cc557859313f2 0x6260708bcf07a2 0x22bc3ae88cb0f0d)) (q (w 0x190c3bd88891462 0x28745d386210cc2 0x2ce412a82ef05ca 0x10d42fa82d31686) (w 0xe844a7841d0862 0x164e5578a2b1746 0x9725e2c46b1565 0x2ef42bf8bcf806a))) (q (q (w 0xb1c5e28bbd86fe 0xa542c9805f0522 0x28941ae846b091e 0x7b442e4593955e) (w 0x4bc17682e51262 0x2d0c1be8b390212 0x5042fa8b9305a6 0x253c20e8431086a)) (q (w 0x16ac02f8ba30742 0x11ac2c989f90972 0x281c5128a2b06ba 0x10345de4593955e) (w 0x1745dc84b9178a 0x1c9c3a287470b26 0x2abc0c487050e12 0x11ac1e8829506ba)))))))) (q (q (q (q (q (q (q (w 0x12ca0c4c0e10966 0x6244ce80e1155e 0x1942070c3d1078a 0x2abc5ae41898c46) (w 0xa541e880e11396 0x12ce37e859081c3 0xdfa2c9c0510349 0x2f5609481a7004e)) (q (w 0x164252fc20d14be 0x20a442f83970e02 0x191c44588a117af 0x26f44e184930c42) (w 0x2f6632d868f0d06 0x20a43c386fb072d 0x222c45788a11196 0x17d45ec4bdb9112))) (q (q (w 0x297c49e842d17b3 0x2f625eec9bb026a 0x6825ecc42d02a2 0x24f41068bdf825a) (w 0xebc4c48bdd17b2 0x1d044df89a104d6 0x1d5438587270e7e 0x1d6407088ff138a)) (q (w 0x10cc19b845a97c3 0x2e7c2068b4317c7 0x10d42094b9f8426 0x2c925f2c45b08ba) (w 0xd0419b82d30826 0x1a0c4854b2597ca 0x2f9e32d86470c42 0x10b40a885f517ad)))) (q (q (q (w 0x2f5c5cf88f497af 0xa545f3888b1142 0x2e7e47e826b1222 0x2e7c249868f1209) (w 0x241c47e83af11f6 0x1c2c393873f0e82 0xdfa5cfc7590eaa 0x2fa612e8be7825a)) (q (w 0x16e25edcbdb0c89 0x22bc43e4beb835e 0x1dcc404862a97db 0xdfa404c6ab046a) (w 0x2164206825d1536 0x2f543a082950d06 0x202254dc70b0442 0x1a3c54d48098e42))) (q (q (w 0x2fbe34789f69537 0x124c54d868f131d 0x21642068be89537 0x2f543a082950d06) (w 0xdfa5f4c70b0442 0x2fa44c84bf18c62 0x220254dc73f1536 0xebc54d4bf390ea)) (q (w 0x2a6e0708b9f0eb2 0x1dea5fac41110b1 0x124c5e14bf78d4e 0x1cfc3ac8a9b1352) (w 0x2fd44c34a9b8e82 0x189c3908725136e 0x97454e837e97eb 0x261c5ea8859081a))))) (q (q (q (q (w 0x2fe63138221052a 0x1c041a98beb1799 0x190c3b983730d52 0x221c4608869103a) (w 0x21fc45f88af1142 0x1d74310887b10fa 0x219446387de90d3 0x15ac0d78beb0386)) (q (w 0x232c213878690f7 0x222443588af1016 0x2f342738643109e 0x237c1ea81ef10f6) (w 0x1b941a0834b0836 0x145c2a7861d0a66 0x1aa42e785c709f2 0x2024434862b0d4e))) (q (q (w 0x268c4ab89b3134a 0x8e41b386211362 0x6ec1f7875d0ede 0xa424641bb8bea) (w 0x109e38481a70afe 0x24ec0e681bb123d 0x13e42a7861d14a6 0x173c4d989a50b8e)) (q (w 0x70444441bb8212 0x202e32181c18f0e 0x21ec31586a9179a 0x20241ea81ef10d2) (w 0xd2c1ff844111be 0x117448f841d0622 0x4240dd85d308ae 0x177c529893b084e)))) (q (q (q (w 0x171c27c854f0c3a 0x196c3ae868f0b9e 0x255c4d989a50442 0x188431389b11346) (w 0x2fe411c829517ea 0x1c9c3a0873f1352 0x2e7c3ac8b9d0e16 0x1d045f08a9b01c2)) (q (w 0x21a634189ac884f 0x109e3a08759084e 0x115c22e83410865 0x2e76450888a90fb) (w 0x294c5fac54f0c39 0x294e2e785c709f2 0x222c4508bd71272 0x265431086471117))) (q (q (w 0x26344cd817b0d06 0x109c13583af17d2 0x1d6432d87271536 0x2f840708b9f0442) (w 0x2a6e2ff861c884f 0x1872404c4011011 0xe8a5cfc54f0bfa 0xd0414882d30862)) (q (w 0x2de44424be9866e 0x26b41d7899496f3 0x2fee05e8baa97f3 0x6ac05d80bd1041) (w 0x7bc0ea81d9035a 0x109e213875497fb 0x173c31884d90919 0x4b40d3837f0afe)))))) (q (q (q (q (q (w 0x26bc1d7899717aa 0x1d54384870b0e82 0x2434110875913be 0x109e0708be1084e) (w 0x2f8650485f512a1 0x2ffe1318135074d 0x68243fc8a110fd 0x15fa600c1a5004a)) (q (w 0x4ac0d38c038052 0x109e14c8426980b 0x116a603c12d06f9 0x2d0c2198c09861e) (w 0xcfc2194c0b881a 0xc82606c45708ba 0x10cc19a8c0f8192 0x30342068b431816))) (q (q (w 0x10d41a082d29817 0x304622b845d0862 0x2452609c2870745 0x174448a4c158f12) (w 0xb4a60cc789182f 0xcfc0784c1b8862 0x2f440084c1d8446 0x3f62cd859f01fa)) (q (w 0x167e60b87891225 0x305e01280270705 0x38621380e10b3d 0x164a2cfc35d180d) (w 0x2c042cf828d00b6 0x2c3a2c9c221052a 0x2c06236846f09ea 0x2c04587cbd515e5)))) (q (q (q (w 0xe7c1ae8221059e 0x2d0c4f18b0e983f 0x100c2088221183e 0x8840d04b0f86ba) (w 0x15fa587cb0f183f 0x2d9638b836116ca 0x26cc610cc091685 0x2c3e11083bd161e)) (q (w 0x2c3c1108a2b1841 0xa322c9c593025a 0xdf40ce835d00a2 0xe6402d828c833b) (w 0x1ac43bd4b0f862a 0x1a7c3bd8a2e9843 0x117417282d30d4a 0x672611cbad1672))) (q (q (w 0x296a0cec221025a 0x278c0d081a500a2 0x2c3c110819d1686 0x67614a8593062a) (w 0x26ca2c9c6711439 0x2b0a52dca2b077a 0x14c32a4ac38622 0x2ed62068bb4961f)) (q (w 0xdf41c1835f1585 0x10444db4c2588ba 0x10c43b78c22984f 0x8845ef4c23886a) (w 0xe744f18b009853 0x10c46118c2915e6 0x2c06110835d17aa 0x11a4611c12d0afd))))) (q (q (q (q (w 0xe841d18af30e12 0x8841ae8bd51602 0xfac6108bc89603 0x4a4188886105a6) (w 0x104422b8c2508ba 0x30ae11089b71853 0x30ac1de8c291461 0x109c52d8221052a)) (q (w 0x305c59d4c298886 0x18c46114b3b86fa 0x2bac0278b3a9857 0x69a575c40f024a) (w 0xe0a616c221025a 0x1c541bf4c2f971e 0x30ce2b88c229863 0xa46198be302fd))) (q (q (w 0x10340278221000e 0x14443614be39686 0x157c0504c358dca 0x116c18e8c350aca) (w 0xd841bf4c35866e 0x2f8c008825d186f 0x6644f38295081a 0x305c6174be3809e)) (q (w 0x88414a8be308ba 0x2d945ea4be38332 0x1a142af86e696cb 0x1b9428a80b6985f) (w 0x30bc050856501de 0xcdc22d831b063a 0x1eb63d680029873 0x70c0e380a71755)))) (q (q (q (w 0x2d9461c4c3b83de 0x2bac59d8bb51686 0xa540cc804f17c6 0x109c4f38a5b0442) (w 0x16620cccc2d0886 0xc743724aeb8bf2 0x30ea59dc33708b6 0x2fc05e8bab0802)) (q (w 0x1f8c3f581d903aa 0x6645ef4b6583de 0x1ec26841998442 0x2f8e19b8b42976b) (w 0x66661487890331 0x110c213819d1601 0xa2c1d341998332 0x2c065578a2a833b))) (q (q (w 0x117422d84351685 0x11b4234857e9853 0x2f545ef8af3025a 0x30ca616c35d0442) (w 0x56c5538ac70052 0x30d261ec1a7009e 0x10cc0bf80071872 0x103420784111686)) (q (w 0x1c2c52f4c35809e 0x278c51584410eaa 0x116c61e8c35059e 0x8840d3845d0806) (w 0x30e6318825c986b 0xc8c61682951869 0x8845ef812d0332 0x11743c48c2697bf))))))) (q (q (q (q (q (q (w 0x2f7c1de83230442 0x10fa0ccc199185a 0x1e344e5443f87be 0xdfa613c19917bf) (w 0xc641d14c2d84b2 0x28d418a83a6986b 0x17445184c3d86ba 0x2732613cc27187f)) (q (w 0x1912620c7890ba2 0x1d146094c438c42 0xf340cc8c409827 0x30f421f4c27984e) (w 0x2d2c1bf4c41946a 0x268414e8bdc9697 0x2f7621389bf138a 0x3116003800502fd))) (q (q (w 0xdfc5a58c2b04b9 0x269452f8c45153a 0xd9c14a8bdd076a 0x1c2455387590332) (w 0x1d0439e87270e16 0x294a52fcc270eaa 0xa745ec893d041a 0x109c4df89c51342)) (q (w 0x2a9c0cc89bb1392 0x1d0439e87270eb2 0x9720cccc270eaa 0x2d2c0138a538d06) (w 0xed454e81a306fe 0x1c2c3a08a5f0332 0xa5461387590eaa 0xc3c1d0419986ce)))) (q (q (q (w 0x2f66310864694bf 0x1f046204bdd8926 0x1f061ae837d187a 0x11525eec73717b9) (w 0xf4460c4c278646 0x2abc4e54c198332 0x2abc4894c2b9832 0x5e410981e49883)) (q (w 0x13c429681030372 0x12e425d8ab3177a 0xe7c14383171776 0x16041ae829500b6) (w 0x9720bcc43513ce 0xdfc2bf839f8906 0x188456c862c9777 0x28742388c430e42))) (q (q (w 0xc845d88bb30d8a 0x2acc02a805d009e 0x289457389f91776 0x1c243a2894f0b6e) (w 0x10d40bc83a31746 0x279c51889311686 0x103c208835d1456 0xa54620840d0806)) (q (w 0xc4a0bcc7330b02 0xd7409883138ae2 0x281c0ba816d0022 0xa7c55789e702f2) (w 0xa7460c8c2b0546 0x5e60cc80e10646 0x2b9e5d381c11885 0x28942af867909c5))))) (q (q (q (q (w 0x2eaa5d1c32315ce 0x75431582ff0d52 0x1bf43f5888103b2 0x162c45788750922) (w 0x21743ea87d90b12 0x2e8c4fc85ab031a 0xbbc12a8a1d0e42 0x17d416982d505da)) (q (w 0x7b420e8431086a 0x13c49883a3129e 0x4bc02d816f00ba 0xdf41bd8bb90212) (w 0x244c09a835d0e66 0x1d744b389e51452 0xc8c51585d11462 0x1f565f987d885ff))) (q (q (w 0x281c3f5c1751771 0x2abc613839d05fe 0xa8c14f82a102f2 0x30640cc80e1053a) (w 0xa145d041799856 0x30f41d087090e8a 0x28ac1ae8b43086a 0x15ec3ad87188543)) (q (w 0xbfe50e8bb31746 0x2ea42bdc5ab13f1 0x289431281ed05fe 0x1445e8828b1262) (w 0x95450e8ab3025e 0xdec08482ed05de 0xc8c39985f506fa 0x253c20e89e706ba)))) (q (q (q (w 0x10d421882d3086e 0x2aca17fca2b184e 0x15c41be859d17a2 0xd741d382ff140e) (w 0x2e4a17fc9e71226 0x2b9c4fc85ab10ba 0x24c451881ed0eba 0x17d450e812f0ba2)) (q (w 0xbb417782550282 0xdec5128a070212 0x1c9c3a2874706fa 0x10d44a782d305fe) (w 0x309c20e84370862 0x244c1ae83230542 0x5e46158aaf1456 0x38414e82a3053e))) (q (q (w 0x23fa0bccc190332 0xeec4da429f96ba 0x10cc22d42a19226 0x2e745eb42ff8426) (w 0x2414485849317ba 0x1d6439d868f0d06 0x23d43aa873d121a 0xc8c20682ff10bb)) (q (w 0x2ace55389071222 0x2acc22e821310b9 0x2a9c191890711fa 0x24ec5c88bc290bb) (w 0x103c206891f05fe 0x2162559c7591366 0x1c2c3ac8ab30d06 0x21741dd87c70eaa)))))) (q (q (q (q (q (w 0x30640bc829f0542 0x38419182a3053a 0x3102070c199052a 0x6641da88fd079a) (w 0xe8a070c0e10796 0x22bc444417980b6 0xf3602880108333 0x3842e88789133d)) (q (w 0x101c1694859878e 0x14c008485d882a 0x1d1c38b83650b3a 0x69460083cc9113) (w 0x2cc2ad8b6c879b 0x13e45c584a70142 0x17f41698b490522 0x10d41e680510bf2))) (q (q (w 0xe9c07e84370862 0x6946008889074a 0x2ce3a381670342 0x3f616382cd0835) (w 0x1b9421882f305a5 0x164c36f455b88b6 0x1dcc15486a70472 0x164e39188bb0ff2)) (q (w 0x2cac444c6230c9d 0x2a8c2b58bea9567 0x2ff42178bab038a 0x1f8c3b986ab0d52) (w 0xaa43fe88af1182 0x231c11c87e910ca 0x196c3388593143a 0x2fa41d182631566)))) (q (q (q (w 0xb9c225841b06c6 0x14b4299855b0646 0x28a414a854f0c3a 0x272c4b389e51456) (w 0x26741ff87230782 0x17d428b893103de 0x38407e8a310eba 0xf044e58a2b1822)) (q (w 0x171c27c80e1133a 0x23bc2e885d30b9e 0x4ac0d38063011a 0x58c579894f0026) (w 0x279c515813502be 0x26741e089cb0442 0x116a0e2c85901c2 0x156a2c9c43514be))) (q (q (w 0x2b542a7861d0a66 0xf044e58a2b13ce 0xe8422580e1133a 0x6841e6c11d079a) (w 0x8840e2859313ce 0x3844ce83c11396 0x28ac60841c590b2 0x272c11081c50ab7)) (q (w 0x2164070899d0782 0x1ff651f84ce838b 0x2bcc432c7091809 0xf044e5822113ce) (w 0x21640e280e1133a 0x164c1e6855a838b 0x8840e281a113ce 0x3844ce83c11396))))) (q (q (q (q (w 0x124c2c341c590b2 0x156e21b83a0879b 0x8840e280b3140d 0x279c4ce83c11396) (w 0x216407082951456 0x20cc3f740b3955e 0x26741de8986838b 0xf1c1d789b48fdf)) (q (w 0x2f723f7c7ef10b3 0x263c5fc84931116 0xa643478683132e 0x1fbc3ac899b131a) (w 0x2b3c07089870e76 0x109c14e82a30c1e 0x2cc3f78987076a 0x2cc3f7817b01c2))) (q (q (w 0x6ec2bf488b81c2 0x1c242e88471136e 0x231c43c87551646 0x1cdc2498bdd110a) (w 0x26bc310868f134e 0x1a0c5fc87250532 0xf041d789a10eb2 0xa8c3e380e10fde)) (q (w 0x109c191845d053a 0xf041d789a10442 0x222c05980e10fde 0x23ec1e8899c8167) (w 0xf1c1e289128377 0x261a0ddc1bb053b 0x23ec1dd82a3955e 0x109e07080b30376)))) (q (q (q (w 0xebc3e3caaf11f9 0x2cc0dd8427078a 0x5444db40b381c2 0x2f8c60840e192a2) (w 0xd0422e44279852 0x1a7c3bd4885881a 0x115c1be8c250e22 0xd840bf488b8822)) (q (w 0x15c06c48af86ba 0x1db6352876c81b3 0x12ea36ac6a10da9 0x11ac25b44bb88d6) (w 0x18962378624896f 0x123225ac46b0969 0x11ac25c448d88d2 0x1b0e34f86c28973))) (q (q (w 0x28d24f3c6a115c5 0x1cfc3a84a3f8e82 0x2a8e3a0875294bf 0x1aba092c1251475) (w 0x1a6435646af8d32 0x9ce11582728d5b 0x9d213bc22b04ed 0x8b41ad42758456)) (q (w 0x11ee230847a86b7 0x127a24ec4630939 0x118423c449f88c6 0x1b2e34d86ca88f3) (w 0x2a22122c2290489 0x5bc55e4a3b8e3e 0x2ace0458ae09513 0x28ca55ec65f17b9))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c53f4a338e6e 0x2b3e39a8afe94ff 0x218256ac1411725 0x1cd45eb44198832) (w 0x2b862348ae890c3 0x3032571c7451641 0x1cc437b4ae7841e 0x21ee2f7887a8def)) (q (w 0x302a574c69b1799 0x1ce45ed4af3841e 0x292e0068a4a95ff 0xa121c2290485) (w 0x1e8c00147ab8f56 0xe3d480028f47 0x12a010c7b10041 0x2014162404b8f7a))) (q (q (w 0xb1640382c48f53 0xc32171c80f05c5 0x20541ad430d9022 0xf7641883dc86b7) (w 0x139a3d8c84909cd 0x213c27347bd9096 0x139e42884e6900b 0x1402403c8530a01)) (q (w 0x219c2dc450190aa 0x203e45287028b73 0x1fa2381c8a70e05 0x22fc01047e9918e) (w 0xb8e45f82e28043 0x201a1eec8bf07b9 0x22fc2dc4807917e 0x203e45f880e8b73)))) (q (q (q (w 0xc323e4c8a10f91 0x21d43ec430d9142 0x1fb643a87ec8fb3 0x1402025c8750095) (w 0x20cc3f3450190ea 0x1f2e41987ca8fcf 0x1ec23d4c8b70f51 0x22e43d147b1916e)) (q (w 0xb1645c82c48f47 0x1fd23dec8b90f79 0x22a441a47f59152 0xd6e454835a9023) (w 0x1f12001c89d0005 0x21ac41b47c590d6 0x1eae43587aa902b 0x42402c86b1009))) (q (q (w 0x13bc008483193c6 0x11b6236801089df 0x42234c4690021 0x11ac008445f88be) (w 0x11be237801088d7 0x42275c4eb0021 0x25cc00844f589ea 0x20d64ed80109067)) (q (w 0x4241bc9d10021 0x27ac00848499376 0x213e4ea80109097 0x42428c9a50021) (w 0x240c008485393be 0x219e4ec801090ab 0x42435c98d0021 0x248c008487591c2))))) (q (q (q (q (w 0x3e00784f88023 0x13e2004c00909f1 0x2b8c1d0400d801a 0x22760028a4a89f3) (w 0x2e1a080c35d0201 0x2afc1b648a18472 0xd4c41048a58472 0xdbc11b88a786aa)) (q (w 0x120c27248a986d6 0x22e62af88b78d0a 0xdfc5a5802704b9 0x2b1451b88a4917f) (w 0x3c56348a58e4a 0x231e5158009001a 0x1a142af848709c9 0x240e3a2865491c3))) (q (q (w 0xecc52c49238502 0x2aec1b74973885a 0x26961278c36931b 0x20ca4ddc4710afd) (w 0x138a4e8c11d0256 0x2a924eac55f0d26 0x18b434c82db09fe 0x124c4cb49d98c56)) (q (w 0x12543d249db931e 0x277e2c585890ada 0x11cc0548541100d 0x9341bf45418d52) (w 0x1c6c38e8a1e900f 0x1c7438f899493c7 0x287c33489fa93d7 0x7545fd81d89497)))) (q (q (q (w 0x2962571c1d9017e 0x20ca590c3511706 0x306a591c16302b2 0x117422b8335067e) (w 0x2e1e21a845a96db 0x2e2e188831b01d5 0xd7c5c8c03106f5 0xc441698b939792)) (q (w 0x222c22e84570832 0x99c13688209743 0x2e862088ba09747 0x2e9e1af8b9306f9) (w 0xcfe19f833505a5 0x27625d4c1390f49 0x16725d5c6ff06ae 0x9ac6214bb18e1e))) (q (q (w 0x8ac11482a69767 0x15e40b581069773 0x47c0d98361177b 0x6ce0a187ac823f) (w 0x2f0e03880670f59 0x1eb41ab81390721 0x8d41348265101a 0x2f2615782ad0476)) (q (w 0x4e45e6c3590721 0x2f5c5e18bc897af 0x2f2621b83a49787 0x253c3a3835d02e6) (w 0x1c041c84bd7936a 0xe00187cc97b7 0x63a287c50f016d 0x191a3e6c1390216)))))) (q (q (q (q (q (w 0x2f8e3108bdd84d6 0x231a5f4c4a509b9 0x180c4634beb8a16 0x5cc2cd8bf38c0a) (w 0x2fe62b885d70e8e 0x231a5fdc10b0f55 0x165c2508c058b96 0x302e2b885d717e6)) (q (w 0x114a606c2690725 0x50c5d44c19886e 0x306e03e81929753 0x2a32612c13f0721) (w 0x4440d94a8d82e2 0x6ce0ca87cd0326 0x4d42d085d717e5 0x302c4fc807d0326))) (q (q (w 0x29743e847cd8ae2 0x309e20e84589817 0x1662565c1711595 0x17344634c298c0a) (w 0x30de031818a9857 0x31060b58171158d 0x204a5dbc175176d 0x215a197c32f0f52)) (q (w 0x129c2cb47b18f62 0xb6c35748578e86 0x11e43d68838988f 0x1186230801d1893) (w 0x303a625c35d06f9 0x5cc57e4c0f887a 0x1eb441e4c4d8e8e 0x1a7634e862a989f)))) (q (q (q (w 0x212a628c6ff0c8d 0xe32629c17502da 0xe3a62ac2fd05f6 0x8a41554c5785fa) (w 0xc08c4c598456 0x11e02386468007 0x46618082fb1885 0x1d3c315887f1161)) (q (w 0x316e38e872b0c42 0x3176208840f1265 0x97262fc4111895 0x318662f837b0062) (w 0x22d2023c045008d 0x1d3c0c98c638fb6 0x319e310862898cb 0x2ce2634c07d0555))) (q (q (w 0x176c4904c6b8822 0x31b635c84329243 0x1a64623880d112d 0x1cac3108046912f) (w 0x2f663958bd8988f 0x1a72637c07d099d 0xd4234469d8d32 0x31ce35c825c98e3)) (q (w 0xaba63ac01b0555 0x310a63bc23b00e2 0x4c44254c798e56 0x31f63ff82ac98f7) (w 0x2d5c1574c7f8fae 0x21144594b57832a 0x1e6c3ca89cc9903 0x321609f83929907))))) (q (q (q (q (w 0x321e2bf850b0bb9 0x154c0f081c901dd 0x5c4062800d0c0a 0x32c2a980ee8393) (w 0x322e007846a9913 0x225640288950d59 0x31b622c8c6d0dd1 0x323636782870ca1)) (q (w 0x3c004800d109d 0x10d422a4c8f940a 0x324e21b84549923 0x32563a38bb70b35) (w 0xd840918b4b1775 0x5d42ce4bbb94ce 0x2faa64bc7470952 0x2d242bf85c50942))) (q (q (w 0x2b1c0b68123020e 0x299c1ae8c95192e 0x1f0c06045c58ae2 0x17162e289b4992f) (w 0x32666208bf30b31 0x1e3c64dc7931395 0x327e39c8bb2993b 0x1332650cb790559)) (q (w 0x2d1c1554ca388ea 0x2d1e310826b0c5a 0x3296207812f1895 0x2ecc51284ad1809) (w 0x139c41f84fb15ae 0x24c424781b3099e 0x259c2b885db0b42 0x287433689e51452)))) (q (q (q (w 0xaaa0d9c9f900fa 0x8c41358bb316f2 0x1c2c3a18381144a 0x19b40ca81090366) (w 0x6ce4fc807d143a 0x134423a84731615 0x50c0d987d71086 0x28a44b381350272)) (q (w 0x1f450e866d13ca 0x1bc45d541b393f2 0xe341c88c55052e 0x1f4c3e88a371486) (w 0x1e0c3bf81b30326 0x19b42d889e512ce 0x17ac5eb873500fa 0x10442ef85e90bc2))) (q (q (w 0x32744fc878b1462 0xa5e3c78a1d140e 0x1b3427dc5d7118d 0x1ba437287670d2e) (w 0x116421986b90ef6 0x15144778b0b841e 0xa5419182970a76 0x28c420889f91456)) (q (w 0x17ac4a78c9d0f16 0x11cc27342978f1e 0x1ffc4218bc309a2 0x64c3e887d71486) (w 0x259c3c1877f0366 0x19b42d889e51452 0x177c4fc807d143a 0x184c39a85e10bd2))))))) (q (q (q (q (q (q (w 0x281c2f58bd7052e 0x32743c58a310822 0x1fac1d341b38f1e 0x1f5c3ff82ab04c6) (w 0x31ac0848231032a 0x10443a3835d18be 0x178613582aa852f 0x1d0c1c08a250462)) (q (w 0x123c4a787cd0e16 0x64c2678109027e 0x1f6c4018b07032a 0x16c430b887710e2) (w 0x1b2a2f4c07d0cda 0x3043c387c5113e 0x10413582650df6 0x29740ec87a10722))) (q (q (w 0x64c3e887e91486 0x10639a842d027e 0xd2c0208b0b129d 0x14ec2a2853d11de) (w 0x6cc14b89b50bd2 0x1f43c58a310822 0xa544fc85b10cda 0x1e3c5038a1d1456)) (q (w 0xd2c5ad4041993a 0x15fc2e08bea8367 0x12a45638123020e 0x2bf42cc870b0942) (w 0xa5e2b88a671882 0xd2c2b1820f18d9 0x17ac14b894e8bd3 0x1043c78a070bbe)))) (q (q (q (w 0x2ecc28f86468c27 0x9ac39c86210cc2 0xd6421488208a3f 0x4fc642838d06ae) (w 0xa9c16d862a8f9b 0x32143e686f1046a 0x221c4168803146e 0x15c442b47cd911e)) (q (w 0x1dec63983808fd7 0x1374382870b0afa 0x172c46384a10b2e 0x1e2c51884110bae) (w 0x18c14a857114ce 0x281c03b88ef0ac6 0x227e020878f193a 0x2c2e33087eb1449))) (q (q (w 0x2eae0c98a450f41 0x2eaa5d9c6cd118d 0x313c24e4bab827e 0x75411d804301ee) (w 0xaac323818b03b2 0x1ffc5ce87d90fda 0x2bfc414882b0d8e 0x2894310826b0f42)) (q (w 0x253c3f5842d027e 0x281c4f28967052e 0x227c5858735097a 0x1e3c5038a1d0b8a) (w 0x138a14bc6130082 0x2da44fc679094e 0x14d437280ed0d72 0x2fcc2e586090a66))))) (q (q (q (q (w 0x1e2c51885d70bb6 0x281c307857114ce 0x18c14b85630696 0x1e3c03b88ef193a) (w 0x1b143c34b0b8082 0xe4432b86fb1787 0x2eac5218a5d04c6 0x64c4a787d1085a)) (q (w 0x299c2ce81351882 0x129c3a187350ae2 0x152c2ab88c68df7 0x1bee33c86fa97af) (w 0x175c5f5c78b1461 0x9ac5d5894f17e6 0x171458586fb144a 0x281c0208613052e))) (q (q (w 0x144c07946fb8f1e 0x1e8a289cbf3041e 0x75441d89310356 0x28c43f6849d0bb6) (w 0x1e2c415851f0c8e 0x253c21687a10f9a 0x1984310826b0a26 0xd2c2b1889f144a)) (q (w 0x19c03b818711de 0x28a44b3806300e2 0x281c39a84bd13ca 0x1b9c1a5809c830f) (w 0x182444f8533009e 0x1e2c51885cb17ae 0x19e4253859d1882 0x299c30781810e86)))) (q (q (q (w 0x10c410449d8ae2 0x8ec11a810b035a 0x191c0c581d503b2 0x2e743ec87ed0556) (w 0x20a441586c90ffe 0x10b409f87a115fe 0x176c5f98931129e 0x9ac3c58a310bae)) (q (w 0x127451286610c42 0x171439a86fb030e 0x32740208613052e 0x27945148967052a) (w 0x1063c78a07143a 0x3ba0c3c5d91855 0x32c2a984ef015e 0x61c2ec85cd0392))) (q (q (w 0x23bc1a5811f1456 0x80c49889cb129e 0x7ac0fe820503ea 0x1063c78a070082) (w 0x2be2bf850b0919 0x1dea08fc0070246 0x1e4c4de41878ed2 0x2ce453c825c8393)) (q (w 0xa5e35c877a840b 0x5da24ec2d31622 0x144e2cd859700ba 0x12322e2c00d18e1) (w 0x1e4c4d046138012 0x15fc28586128df7 0x1f3655380408c27 0xe3241dc82d111d)))))) (q (q (q (q (q (w 0x1fe2522c193148a 0x328432347a78f4e 0x1984310873904d6 0x2c2e3ec818a94f3) (w 0x2bcc5cc831d1685 0xb4a573c20f15ce 0x238a579c341066e 0x2c464fb894315ce)) (q (w 0x301625084a91915 0x299a615c73917b9 0x12042724c4f8ae2 0x193c18c828c8903) (w 0x1a8c3124c558caa 0x138c01484da8c4b 0x322e091857e98db 0xe325c8cb9106f9))) (q (q (w 0xfbc5fb4ca1826a 0x329e2df876c97ef 0x32a625481750b31 0x3ba655c57908d9) (w 0x26fa656c3390192 0x32c63e68caf8f26 0x2512659c57d0701 0x31cc1bd4cb5827e)) (q (w 0x1c14385877b1722 0x104465cc755196f 0x1f3414a878b1412 0x18a2020c0411962) (w 0x1f3639084730d52 0x32c62d985b113f1 0xe4a65dc48f0b2d 0x2c343d58ba904e2)))) (q (q (q (w 0x14643214cbd95be 0x1ce465e451d8a3a 0x193c3258650997b 0x14b42ca84b48c97) (w 0x14ec59d459580ba 0x3c401180b6997f 0x308465b402381de 0x98c09a83a09983)) (q (w 0x69404489d09987 0x4ac0d34cc58342 0x1872664c095198f 0x33363008ccb8a92) (w 0x2c8a667caaf12d9 0x33460d381a50256 0x12ea669c11d0341 0x2244194cd58a5a))) (q (q (w 0x335e0d081a50236 0x25b46628cc91645 0x4a40d34cc58766 0x335e66b8cc9812a) (w 0x22441981031775 0x332466b8375034e 0x1f3c4c18cc512d6 0x17443cb8984998b)) (q (w 0x8844b787cf1306 0x8843c6896e99af 0x331666b8cc499b3 0x6942ce805313a1) (w 0x1d1c0b385710342 0x21745798b8699af 0x261266dcc11080e 0x69a66cc5d119b2))))) (q (q (q (q (w 0x33764b58375117e 0x308a0cec7450339 0x2f540148cdf8e2e 0x338e3c6898499c3) (w 0x33640d34ce58ba2 0xcc36b863c99cf 0x1654235861d0062 0x188c32a865100ba)) (q (w 0xecc1ba459581f6 0x198c4be874512da 0x33144ba87591306 0x16c4e84ce98cb6) (w 0x25f466c8ce90b2a 0x260c334897b0cc6 0x33144ba865b0eb2 0x165666c8ce7034a))) (q (q (w 0x25b41d98375034d 0x1102668ccd919a2 0x2744093815d01fa 0x6943a083df025a) (w 0x33444c18755034e 0x33642e8845b08ba 0x2ba2668cce512de 0x190c1b987cd047a)) (q (w 0x1c8c0cc881b17da 0x1aa43b9481b8c42 0x21ec40d88c116ca 0x1a0c4be897b0926) (w 0x17d44c187590532 0xecc39a8351085a 0x24dc4bb83ff03de 0x5740b2891b12da)))) (q (q (q (w 0x274409387231646 0x42409a83750256 0x25c44a981a7034a 0x3364662897512fe) (w 0x17444c2875d0b2a 0x2bcc1ea834b11b6 0x33944b7898119a2 0x2c3e0288b0e8b2b)) (q (w 0x260a668c6b30dd1 0x339e2e889850f12 0x308a674c7891309 0x25ac1ba8cdd17e2) (w 0x2fc6341848c86eb 0x33763aa88650b9e 0x71440d81ad03a9 0x23061ff88c31182))) (q (q (w 0x2d9457983d51035 0x1dcc35386a90dca 0x5440f7887b1182 0x14cc3008937085a) (w 0x153c4bd861d0bbe 0x2041ff88db0d06 0x4244e8800d1236 0x15fc2e385cf0ba6)) (q (w 0xdd4391835119ba 0x25b44be875d0926 0x1c9c3a0873d12ee 0x2a9c32d87090e16) (w 0x165467387590eaa 0x261466c8ce512de 0x260466289750ba2 0xdd64bf897112a6)))))))) (q (q (q (q (q (q (q (w 0x162437e83890c8d 0xe2651e8ad70b0e 0x204267854511b5 0x14fc574459580c6) (w 0x185c0d681af05be 0x1bdc0f881c3038e 0x2c6c2168b9d119a 0x5742c4893710be)) (q (w 0xdcc2ca81a5026a 0x1f7c40b883f10da 0x254c2d184930712 0xd441ba897912e2) (w 0x1a0c4bd42df8e6a 0x1b6c3bd45958e4a 0xb7c1f786f788ba 0x25f434789750b2a))) (q (q (w 0x25dc5b987050e7a 0x1e2c4c28aa70eaa 0xeb41d9896f1306 0x2744084837512f2) (w 0xb7e32d81271236 0x1d042cac78f1305 0x2c8c0d28051074e 0x1d5240dc9d10256)) (q (w 0x1d544c1487b8e12 0x206c38588c18f1e 0x25e416f881b92da 0x1d644c142df86ea) (w 0x25e440d82df0766 0x15a42bf42df86ea 0x185c4368a3d0b16 0x236c2f3854503ee)))) (q (q (q (w 0x24dc39685a512ea 0x25dc04a808d0052 0x25b466b8b2302be 0x69c1ba89790766) (w 0x7de16f81a1026a 0x2fc240dc8650ea9 0x15d42bf84d90a16 0x260c3ac881b1066)) (q (w 0x69c0d0804f03ee 0x1440d141f785be 0x17ac49b42df874e 0x15c439f859b02c2) (w 0x2dcc2ef837512f2 0x2a0a40dc37512f2 0x168c24985450712 0x87434788db12ea))) (q (q (w 0x25b44be83ad12de 0x1c9c3a0873d0cb6 0x2a9c3aa875912ee 0x7ac1ba89791036) (w 0x59c2cd41f783ee 0xeb614283a08713 0xdd44bc81f70b29 0x23604681a683ef)) (q (w 0x206e0b38adb0b39 0x11b2056c7af0159 0x14b425b47af8112 0x27462ce859b119b) (w 0x18c43ac879b1305 0x104401a896f04ba 0x308c1be837f1696 0xdd44bc87090e16))))) (q (q (q (q (w 0x2b6e0fb896b025a 0x25e4208879b12dd 0x2b6c3aa898306ea 0x2f3a3cdc1f712d6) (w 0x1dec61182ef0c66 0xdf41c187110e2e 0x7dc4b5812d0f36 0x1e6e01a8c388c67)) (q (w 0x2b6e0d0804f034d 0x1d64574c7951305 0x308c1bf8b4b0f36 0xdd44bc87090e16) (w 0x26140fb896b025a 0x12141cf41f78c66 0x7dc3aa8ae8873f 0xdd44bc8633130a))) (q (q (w 0xdd6618863883ef 0xdfc319cb4b04b9 0x2c8e5e98a3295d3 0x2f3e35a82550c6d) (w 0x162a5f8c6230c6d 0x1a0c3a94c39947a 0x30d618e8c34998b 0xd743a08179147d)) (q (w 0x28fe29d86e482f3 0x115266bc05b0521 0x5143d64cd98db6 0x213427389df0276) (w 0x162453d864299bb 0x33ae53d864699cb 0xec44b584111981 0x2304382874112da)))) (q (q (q (w 0x7dc47c878b130a 0x16562ca879312de 0x1e6a460c493099d 0xb4075479b9696) (w 0x33062088ce881d7 0x2e5651e8ad71729 0x1cc23a81110041 0x2a943d6823f0156)) (q (w 0x6b429184e704e2 0x190c55e81ab035e 0x2e740ea81d90f9a 0x216c42f81c5146e) (w 0x2b542fa842d10c6 0xbfc310893703da 0x124c341833712f6 0x25f40a387cf12ea))) (q (q (w 0x1c9c39e865b12da 0x254c3aa8759155e 0x7dc47c897f12e2 0xbe4207891b081a) (w 0x10444c289811686 0x33044c18aa712ee 0x2b0a010c59512f2 0xc3c14840ab8862)) (q (w 0xb9452945238742 0x1d643858b9106f6 0x8422e8a538eaa 0x2ae0558b389983) (w 0x25b41df8cc11305 0x260422b845d0156 0x2ae01081f711f2 0x2e4c12e82c70881)))))) (q (q (q (q (q (w 0x2e441be837b0d06 0x260c3aa87590e16 0x7dc47c896d077e 0x33062af86e89727) (w 0x845c98aaf19cd 0x16544bc80ab0426 0x2ac52984548157 0x16544bc8ce70042)) (q (w 0xec466789828043 0x23e4010896b0792 0x2abc4c1402183ee 0x845ae896f079e) (w 0x2e5a010c1f711f2 0x157c30e40ab82ea 0x8ac116838e83ef 0x294e0a3858c8b2b))) (q (q (w 0x1c625aeca431155 0xd846384b938c46 0x63a667c38306fa 0x33b60fe8ce98226) (w 0x2986232846314c1 0x26e2677c4a30c9d 0x2422f49b98f22 0x33c62a7845f801e)) (q (w 0x33ce1be8ccf19bd 0x275a67ac20b0341 0x82c0da4cf78f1e 0x1d0c2ce4cf9842a) (w 0x33f63c489e899f7 0xbbc12d4cff8ba2 0x2a2e3a18a8a9a03 0x119e233846317b9)))) (q (q (q (w 0xe0a5eec55919e1 0x120c2bf4cf1849e 0x341620a877a9a07 0x220a683c5510c39) (w 0x1c242bf4d098f72 0x166c296859c9a17 0x4fc1d883909a1b 0x142c2bf4d0f86a2)) (q (w 0x1ce433384669a23 0x2f764f08bdc88cf 0x1d62689c42d1a1d 0x15c42cb4d158cb6) (w 0x165c02e859a9a2f 0x346e25785989a33 0x1fb44154d1d82e2 0x348602d859c9a3f))) (q (q (w 0x18d2691c0790325 0x21c15f4d258906 0x34a6337874e9a4f 0xe42695c4ab09c1) (w 0x2a3268fc1d51a3e 0xd441b74d2d8bfe 0x34c61a386e89a5f 0x41a5eec00d17b9)) (q (w 0x56c08d83610af2 0x2404106893e9a67 0x11942318a5314c2 0xef4335874e94c3) (w 0x34de2b88a8a9a6b 0x116a22fc00d08bd 0x61a69cc2bb062a 0x27845ee41878d62))))) (q (q (q (q (w 0x34ee2828bdd8a9e 0x164269ac72f1a69 0x18044e9893f02a2 0x177c2328463173e) (w 0x117e4f0845e9a7b 0x34ec22f8d3d0c39 0x346e0b28d1a88bf 0x136a69dc5751a05)) (q (w 0x203c4124d3d8946 0x3506110861c9a7f 0x19dc4e7846713b9 0x16ac4804d438d1e) (w 0x117a530ca61041a 0x24fc530861d0bf6 0x2c6c55389d310c2 0x119c135888d173a))) (q (q (w 0x1f3c34889cf12e2 0xa644ee87390eb2 0x33fc4f289a308c6 0x171c5ee445f8b9e) (w 0x1a443ac446788be 0x117c2828466927f 0x119e2bc8a8a88bf 0x28ca530c68f14bd)) (q (w 0x2c6c55389d30bca 0x25c44ee8d43111a 0x11943ac86910cee 0x273c22f89d71346) (w 0x14a437049a38f9e 0x117c67b49dd8dd2 0x136a22fc9a313ca 0x12842a586850906)))) (q (q (q (w 0x2f7636886e09347 0x165a67bc2950d2d 0x177427885bb096e 0x98c1564cff9a22) (w 0x35162bb859a9a87 0x2bf26a3c12b0345 0x18d26a4c74702ce 0x340431a4d4b8e26)) (q (w 0x35363898d018c72 0x33f26a7c55f09c9 0x278622f89e119b6 0x69267ec11d1a75) (w 0xb7a6a8c1630112 0x22b43a742df82c6 0x35563a383aa9aa7 0x117a4f0c22113c1))) (q (q (w 0x1a3c3ab4d57955e 0x1e3c6ab89e49ab3 0x275c4f089b89ab7 0x26e66ab89e51ab6) (w 0x206a4f0c281074d 0x206e3a3805100a6 0x317a6abc715074d 0x46c1bf4d5b825a)) (q (w 0x28dc6a94d5d849e 0x93c58a4d53878e 0x24604884dc9abf 0x32aa6b0ca550725) (w 0x1d0c2cc859b0962 0x93c1af837a9957 0x2a4e1988a929ac7 0x359613e8333057d))))))) (q (q (q (q (q (w 0x12ea6b3c7450745 0x136c272852f00a6 0x194c3a184b49ad3 0x10ac5524d6b8ca2) (w 0xd412d4d6d884a 0x35c631a82eb1adf 0x1bac1c84d738c6e 0x3c42a4d758de2)) (q (w 0x35de4888009001a 0x326bcc3e90371 0x1d3a6bdc5490aaa 0xe426bec3c90e3e) (w 0x51c39d8d7f94aa 0x33a26c0ca3d1486 0x57c06b4d8383da 0x35e06c83a100aa))) (q (q (w 0x36601880250571 0x782453c8a706dd 0x4742bf41e19af2 0x1b0431d4d798e12) (w 0x1c3420b877a8d83 0x63c631874e9b0b 0x3626553895c9b0f 0x124c55e8a7b0b11)) (q (w 0x1f42498a389b17 0x1cdc24986469473 0x308a6c6c22f0456 0x203c316856908e2) (w 0x8bc114822d146e 0x36460b3859c9b1f 0x259a403c131100d 0x36565578d938f12)))) (q (q (q (w 0x259a6cbc79512bd 0x366e5578d998f1e 0x257c6ca85d112d1 0x318c0ca4d959b36) (w 0x366e21a8acc98c7 0x25a26cec35d100d 0xa1c0c44d9f8f12 0x368631689608313)) (q (w 0x6926d1c0770329 0x4b44454da59036 0x36a63ac89669b4f 0x2b3e116822b159d) (w 0x36ae4148b9d0c89 0x36346d6c68f12b5 0x1c5c1bf4daf8cb6 0x1d3c5ae83929b63))) (q (q (w 0x31626d9c22d0456 0x51c1c94db580c6 0xaac03e8dac9b6f 0x51c1c988290ffe) (w 0x8a4116822b0776 0x1d6432d893f12a6 0x36b66ca89570e76 0x1a3c4b18d8d12b5)) (q (w 0x196c4148b9d0cee 0x82c22b4db98eb2 0x2b3c4ac84111b77 0x16540a8841d126a) (w 0x8b41158db90726 0x23dc6ca89570e76 0x10642194db99b5a 0x2594105845d08ae))))) (q (q (q (q (w 0x10b449a49658822 0x36e41da895912ca 0x24fc4a98d9512ae 0x32e26decdad11ee) (w 0xa644b14cb98d12 0x2e7465c895b1b1a 0x5446de83971052 0x25642088965126a)) (q (w 0x36b447b8db9076a 0x255c116822b0e76 0x196c49f89531b2a 0x340a4b2cd890eb2) (w 0x1bbc2c54cb98ae2 0x17443c7895e9b5b 0x25964b289671b73 0x36226dec2470575))) (q (q (w 0x36fe6ca89570e76 0x258a6e0c6910ea5 0x116a6d7c7591b5e 0xc8c47b8dc38442) (w 0x31645dc841d00fa 0x2cc41688030b2a 0x1a446c68953111e 0x256c4b187590cb6)) (q (w 0x36544ab87cf0532 0x3716553895d1b7e 0x25a46e2878d12b1 0x4d45364dc592ca) (w 0x54449a814711ee 0x8b41158dbf0726 0x2a9c4ae8d9512ae 0x223c41688031b6a)))) (q (q (w 0x257433b89631b1a 0x1a3c4ad865b154e 0x221c3ae8d8e9b6b 0x258c4b08d8d0e42) (w 0x25944b486770d06 0x196c553895d1b7e 0xeec47b868f12b6 0x25766ca89571b6a)) (q (w 0x257c4ae879312b1 0x1a444a9495d9b8a 0x2f9a4aec95d1b1f 0x1d626cac7570e16) (w 0x25946cf495d92ba 0x4aec95d12ce 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163423802475829895813851561988),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,11274756136),(17,515044718053547161499015979150),(32,68915449876284992429301785),(35,108203214755541699262603271),(37,129659876868988179732037639),(70,720660062952104069),(72,7674750867053080617093),(85,1108003719122182279),(86,2150158270771006118234128973406212),(87,1026936177184374916),(89,15099961385),(107,7600914342913118437519),(108,792726454291046533),(112,9297978755151536250903),(117,53198824209243672341971077),(126,1135011022027219100),(128,38884624925633510633441467725497163912),(140,108203214755541699464142895),(143,1026936177184645267),(146,869294245831483545),(170,118476722705714804257079302),(188,1121500773102297223),(189,136901277958196),(195,139103590383803),(196,74357719601440902503391407),(204,3449191),(206,1040432131183132807),(217,869299194304913553),(221,1116991673835397161),(224,13245311748956566044734),(226,3547423),(228,109964048474184),(233,936859236700430472),(240,4503234731599910820776388678795406),(251,123709957939360),(258,8412562074958963245224),(289,28317776298905680239081928889019472716925268705284),(290,10773348927599370608644),(313,10846928735012546469894),(314,10847144907794660253702),(315,10847144912193109417990),(331,139104999669933),(332,2040039),(334,1116976274297233449),(335,7084369471805827055673),(336,9150404799263056273449),(337,136901277696052),(338,89467041051108773781078024),(354,14499618255385133416482),(367,9076622340863711936647),(369,126034501461787381667758092),(383,8634089642526913167519),(390,128452426897000134244352014),(393,968373437633560709),(407,262462633281657466569179283472),(415,1053948428160475281),(429,14646976032994075500562),(437,11363464596172608667668),(442,8560320682280187363476),(452,9076798001593969991833),(454,11437260579666835849238),(458,6715326459403781218327),(463,905331838540906661),(464,104465886920854),(468,2892073),(470,855784546259615879),(486,846786653983331405525146026057),(494,126035017979635242799349786),(521,1053948428361777309),(524,139100369068205),(531,1053948427959181472),(537,1053948428495978655),(543,864796144500588702),(559,1491011),(560,22972247214591635890520070),(563,1040449724912681107),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(572,1459208065542299652),(573,1459221259950268420),(576,8560226111637156855941),(582,1026932878649892996),(590,9335178529859219923118),(591,12027736546106405347334),(601,103367511454560235886788630),(602,963883583378350214),(603,1035941177416278150),(604,1035945575462789254),(605,1035945575865442438),(627,15053020595190753755202),(629,112709740839044),(631,113809252466820),(634,120406322233476),(636,8634116662475879710870),(637,1139547059797999736),(640,15827792847988184350732),(647,887303695062114436),(649,609133602644441514852582883474),(654,108203214755541699263078479),(655,13208332683068297371689),(657,69520245214845237038596230),(672,126035128835749417312296977),(685,869295344537821334),(701,9150485846462082768921),(708,12617996333166656798742),(711,15237433991633413128214),(713,869295345141809302),(714,11437512784544570728483),(716,122060220711062),(719,103366375415961),(731,963857191877664901),(732,15385134048311459332122),(738,70730204155725630730969234),(752,732891939128536614101445804040),(756,626468390599044454747500437649),(777,70730573144653599589597332),(786,15436906723),(791,1139547610291863733),(793,68915450241121649538793604),(805,9187586565073144701154),(830,16711999689),(846,13134604256868827963428),(854,1639370194458083372),(855,1639378441399271468),(862,9335097462319832735940),(864,8449626711987856973988),(865,1135037413527748780),(869,1648378493358686254),(874,131407076245678),(889,1906764406486890619787100750528520),(891,9335178529309933928608),(893,105565330874422),(897,130568490055422470280331314),(950,138555311210682),(973,70427197824966591354544276),(975,14351864145614343290884),(976,11437233557518174904345),(977,14499438098204019703812),(978,14647012050793696116740),(979,89767095817241578590060582),(980,14352044302795457003554),(981,14942159955973048942596),(982,15089733908562725355524),(983,7785431306752970793092),(984,12433582936723997425730),(985,874017103053775739517267157009),(986,2089320948503085798942478038278166),(987,3514653),(988,3547445),(989,124825944559043676800860182),(990,14499618272979467206722),(992,74357571847317936231596180),(994,3318031),(995,136899398647832),(996,3481873),(997,3547409),(998,107599010100150317097787465),(999,2040009),(1002,2924825),(1004,3514649),(1005,3547417),(1008,3416349),(1010,1134991228737126452),(1011,3547421),(1012,3383583),(1013,127008492937417),(1014,3514655),(1015,1116992775226073129),(1018,3252519),(1022,103669226351082535891025928),(1023,3481897),(1025,3547433),(1026,14942340130748496445506),(1027,99517749076101),(1028,309521885896220999687650746397),(1029,2474746158744072567560718739095614),(1030,15089914065743839068194),(1031,126035018231867610875183154),(1032,3252549),(1034,3318085),(1036,2531609),(1037,968374535467376775),(1040,2150098843603384418178676142686212),(1041,2924855),(1043,3137847),(1046,3547447),(1048,129202415255684),(1049,756685010740740136),(1050,1026900988382969956),(1051,900800198816596040),(1053,2941239),(1056,5608458756888971116553),(1057,3481929),(1058,3514697),(1060,864771401797632064),(1061,1134987379439861884),(1062,14610298737421724516418),(1063,963850593599782998),(1064,819735405523927094),(1065,1035908187637710950),(1066,684627416702812184),(1067,1040453574143393993),(1068,1116992766971650089),(1070,1139539361538744494),(1072,15643230826159879274527),(1074,135800424702085),(1075,1008886589873487968),(1076,1121524412534521910),(1077,810728206269186100),(1081,3514721),(1082,657604719426961424),(1085,2040019),(1086,1053948428294553759),(1087,3481957),(1090,106115020202144),(1092,9076870068535266418886),(1093,1139516820744831124),(1098,269902968788186869195566759980),(1099,307042075775525141743355133986),(1102,38884340957047103400135936313234882695),(1103,1040449725382860936),(1104,59156893081821415007425470384019152916),(1105,124826092412252981700476978),(1106,1032473428561865710277509947433),(1107,28135200106132086874089517689335148245979349696516),(1108,28135200106132086874089517689335148249828580032518),(1111,7896021713497137275014),(1115,125908041670792),(1116,125909182521480),(1118,3416445),(1119,8412530547011919970441),(1120,812120101642945084477869203464),(1122,9076811512392852299974),(1123,1117012568181407864),(1126,1035950523265114246),(1136,1031448023215964293),(1153,8560329705973257527462),(1168,139101106339868),(1169,8560329705973257527465),(1183,2039977),(1184,711649014467035166),(1198,1482787),(1209,11437526309087281061919),(1222,113945538413550667857018900),(1233,125908511482057),(1234,1031423831812767891),(1244,1253443),(1245,14094073925),(1256,74357424376962982666748038),(1258,1013420430365892744),(1260,32519705015408352836630375904680141983094006906914),(1261,8486403092793753395252),(1262,129757943029936),(1263,540425225560827177691266369660657860788228),(1264,9076838516396282683542),(1265,138553766912117),(1267,131407076188334),(1269,125356406153333),(1305,103366958043230825345597513),(1306,1107989974220185750),(1307,3416421),(1308,255044967753976253774043537433),(1309,11363739315200122454036),(1310,3383639),(1311,130857722839121),(1312,2089320948503085798949074168365064),(1313,3383607),(1314,1785005566613209172068741805162504),(1315,19607897943394122334570776875350802452),(1316,1071984270166614182),(1317,9298185943824139755625),(1318,103668635803040358059900936),(1319,84931392682915844300881942),(1320,19608019699756604890786126845876289553),(1321,846786653429897554816791928857),(1322,12617996333166656643094),(1323,93696104730989123407880214),(1324,93694961032856553415680031),(1325,1117021912418426921),(1326,3383679),(1327,16712007895),(1328,16711868617),(1329,1013428127551529110),(1330,115462211010693),(1331,115462211281029),(1332,762606125262424593148619759641),(1333,9297884160865784561694),(1334,869282149525799048),(1335,108203214782563847118823494),(1336,9150310206077084893214),(1337,869283249036984350),(1338,5645379301272462032926),(1339,2892119),(1340,255046176052530008154142220296),(1341,2941271),(1342,2548021),(1343,36572293687334791633207316),(1344,16711753897),(1345,15200554017583478210592),(1346,1139538264443338948),(1347,12654903335411560087584),(1348,869295344739147911),(1349,1040449725517078678),(1350,999917328266420359),(1351,8412724170455587283040),(1352,135802303979668),(1353,1053948428160475305),(1354,93696104703966975552249871),(1355,106115489931424),(1356,106115489980583),(1357,1013428127618302111),(1358,819739254820618292),(1359,1116976830227611700),(1360,139104060145843),(1361,16712007863),(1362,2150158270771006118241827568320546),(1363,2040023),(1364,136902620135496),(1365,109959216545864),(1366,9076622340864785694855),(1367,2039991),(1368,12617949331),(1369,1040442026653720711),(1370,136905708085417),(1371,106115624304809),(1372,968384434159108228),(1373,3088693),(1374,13208332683068834390054),(1375,107598678058756988312379428),(1376,1044947826982305928),(1377,1053947328648847525),(1378,3416373),(1379,1116972980930379896),(1380,84931429423264009921380372),(1381,9076766473647195152519),(1382,855784546259771542),(1383,1396151622371303459),(1384,7895931627206777421888),(1385,900799093062967305),(1386,12618036865012607475737),(1387,3383655),(1388,2941285),(1389,87971199090823),(1390,107900983300638041969311782),(1391,14905446625006743552034),(1392,8634089650774794084512),(1393,26125523834744210752942738446213621525698821931025),(1394,1071984268623323333),(1395,1053948427824783505),(1396,8412530547011919970436),(1397,1013430327111630998),(1398,106115624149152),(1399,1139538263033618601),(1400,968374537145335958),(1401,128655813984433),(1402,905329639316308104),(1403,1139516820409262233),(1404,1108009218089869510),(1405,125908175454341),(1406,135254830145686),(1407,2231322579063310946018978504687638),(1408,15772082296),(1409,2531625),(1410,1044961022799585444),(1411,3449161),(1412,2892105),(1413,129659360333134167904780296),(1414,14610298719827390726178),(1415,9076843046387410083975),(1416,7379566923722537549840),(1417,93091568025198314727579684),(1418,100617461989524),(1419,12618009843965539008582),(1420,93696104730989123407880230),(1421,3514711),(1422,2810167),(1423,732891939054749636707565772838),(1424,2352974934330993490893130210467860),(1425,487341176321185540725606491530273262977062),(1426,1053948427959009437),(1427,130857454665901),(1428,11474298200596664598550),(1429,76171108339870595209101516),(1430,103669742715787666243502102),(1431,1053948427489239197),(1432,589330793883496443754443243664),(1433,76171108339870595208839340),(1434,812119194395110487953636663321),(1435,693273020434064477219409018897),(1436,103366375415972),(1437,1062963874222170272),(1438,8634116660276118233255),(1439,93696104897625608222597158),(1440,812120101089475198925517692953),(1441,1053948428361834670),(1442,93392766444406249623814152),(1443,19275915564526235909572324747032952840),(1444,118210789040275),(1445,99517749108884),(1446,99437395542479395497361416),(1447,756683907134595081),(1448,9335097462319832473764),(1449,93694038668630719277031449),(1450,864776896871931929),(1451,17281748935912820717339926705188536328),(1452,1785067471473744751977227037753366),(1453,7121298999746992791697),(1454,3088695),(1455,3449113),(1456,9224227824150620070042),(1457,84931318724783519685705748),(1458,38365811920806453311848010813489267740165451972625),(1459,1044961022799282309),(1460,693273020434118520414937350149),(1461,732891031327367257607480066056),(1462,8633945524590527905937),(1463,10367340402996542652436),(1464,732891031327367257607480066073),(1465,963862685744357416),(1466,1126035161940942995),(1467,7748434239113395355795),(1468,2941225),(1469,2548009),(1470,87971199107093),(1471,905316444572688532),(1472,8264789916147530276873),(1473,93998262389909286474366996),(1474,14430011540),(1475,869295345209041056),(1476,130857454641328),(1477,7047444454062500708488),(1478,89765988985562362099695624),(1479,1026918033095172228),(1480,103366241173637),(1481,9224480049372071608498),(1482,8376927353406708660923870835425302),(1483,135254360244374),(1484,8633945525689905315985),(1485,2040037),(1486,3481959),(1487,123709488226464),(1488,76473192193778621430956192),(1489,17614360195764927671581866039235985412),(1490,62870636662092569238446216),(1491,1026924081684324520),(1492,119988322814686348131360772),(1493,217894373905014535678849130504),(1494,869298644079460476),(1495,1062975421308764229),(1496,1130538760830238870),(1497,9150661547879103561848),(1498,812120101089506725772176728081),(1499,9150553435095270719608),(1500,10920940896786848227363),(1501,945866434814476435),(1502,7932901679850289528979),(1503,950361786426810514),(1504,136905708314825),(1505,14094388899703167893566),(1506,109413554888838),(1507,68915708509054978382692484),(1508,9076667379610442522774),(1509,1013416031648350365),(1510,93696104730989123407626259),(1511,1044961022799421613),(1512,1107994922022486151),(1513,108203214755541698256355366),(1514,815249399827603589),(1515,1117012568382709880),(1516,108203325436006141721624614),(1517,93696104825568014184669206),(1518,1062977069301235887),(1519,136352327770232),(1520,1135024764445753439),(1521,886400735277397602011667947561),(1522,8633945521841279074461),(1523,99517749035161),(1524,7674777890300112208007),(1525,138555109081185),(1526,3449189),(1527,136904970149960),(1528,1062977070912282788),(1529,9150589481488032718968),(1530,123709957988512),(1531,139104999022653),(1532,9335169512214403211384),(1533,1002751380351690879196421210116),(1534,3189150858733221330172583010611119795462086660),(1535,1107986125592780823),(1536,87971199107205),(1537,115458654150789),(1538,70730204196258027646017668),(1539,103366241173657),(1540,869299193432563872),(1541,3137817),(1542,767558489734897463723628347399),(1543,71937838568131166416920721),(1544,1053948428294742176),(1545,1040435979809603759),(1546,138548666638360),(1547,103366240837765),(1548,7121289989798958989471),(1549,693273021061321334668216442902),(1550,68009752068147399820951688),(1551,1013416029299327124),(1552,139105000005820),(1553,115461875736729),(1554,767558489956262898957153460249),(1555,869298093987987519),(1556,968387732626989206),(1557,108202698242201285109932073),(1558,1031423832416747653),(1559,1071982620496699568),(1560,124806717800596),(1561,118210654806169),(1562,1108016912255041711),(1563,84629862033119411643269140),(1564,124825944730198607066185750),(1565,3166850110876437549465608523531967169692860433),(1566,1107986125795221654),(1567,136354542354552),(1568,9150553421901131186296),(1569,108203214782563847118823462),(1570,963870386419851397),(1571,108203325436006141721239559),(1572,188188649182078803550041849860),(1573,103366375415956),(1574,122060220588191),(1575,118210990350469),(1576,108203214755541697383784486),(1577,9298127387684947132540),(1578,609136625549358428175966994566),(1579,767558489734897463724165423142),(1580,10920940896786378416136),(1581,299614134341578315137754267684),(1582,869298644079050780),(1583,1139516820879220884),(1584,5132014188719394347099830604890280),(1585,113944505377854945593819144),(1586,20106967047813607907177487843408920584),(1587,107598678076773038438522948),(1588,732891938021731961982089986073),(1589,1139516820879220900),(1590,1044949476249747589),(1591,812120101089506725772310945817),(1592,108312969494662),(1593,9335119979764321132676),(1594,732891937394475107831146151941),(1595,732891939054749633958316810245),(1596,108203325463028289376133158),(1597,9297974246605583335548),(1598,128452205509049651562856456),(1599,84930876002923001273434120),(1600,3088713),(1601,138551350992993),(1602,767558489734897463723427094553),(1603,9298167939327006572692),(1604,7637744768021773295756),(1605,115461875736723),(1606,9076843046387410460847),(1607,981902380337037398),(1608,869298094457880751),(1609,869298094457880735),(1610,74961592138865116760277112),(1611,14462598659849064669190),(1612,74961333834901890245099640),(1613,136352327729249),(1614,16644571233),(1615,108202919607636520111366185),(1616,11437661403332273954854),(1617,812120101569158100485777981445),(1618,106115154485405),(1619,16913490106),(1620,999917328266616967),(1621,1040453574142902404),(1622,7674633752569565028492),(1623,117660629868630),(1624,1117002665260949529),(1625,887312492833161380),(1626,7895918079571503816727),(1627,9335165015761937146024),(1628,125908511432852),(1629,1108007568553951303),(1630,231979223474086450316355096171151171724534633090662404),(1631,1062955626676879441),(1632,1062977070509400240),(1633,104465885880343),(1634,16712122597),(1635,87971198992517),(1636,905323041642455173),(1637,1013431975842226336),(1638,1013423729102028959),(1639,887312492832915590),(1640,1044961021591658672),(1641,87971199107219),(1642,1035950524204638342),(1643,1035923583082487959),(1644,1067481217745010876),(1645,1139539361538695328),(1646,255925562459833196645845100537817212301548029609189380),(1647,107764287692953),(1648,815239503753060485),(1649,138549739921448),(1650,19608344260406572436277187413438677014),(1651,136354542714920),(1652,693273020434118520415205924886),(1653,103669742931986839857840166),(1654,693275741697817796392014520342),(1655,74357719601440902302261449),(1656,1031427680908943508),(1657,846776246016835718),(1658,869282149525799060),(1659,9150634525732254580777),(1660,8043649699386536173714),(1661,1040449725517054102),(1662,125907571515539),(1663,41875671909507474157613376688515874950),(1664,70126147164355531113824388),(1665,125908175888532),(1666,1139548160517480621),(1667,1013431975841890449),(1668,2924853),(1669,16577495188),(1670,1108003719927685270),(1671,93696104730988573517668377),(1672,14094540948),(1673,11437512780696078508057),(1674,2039913),(1675,135254830145734),(1676,1108007568553951367),(1677,999917328669024391),(1678,999917328669073543),(1679,19608019637851744244579809760379093014),(1680,9076766473646993891463),(1681,693273021061321329719944331281),(1682,1062977070778040521),(1683,8560081976655523029127),(1684,930967483902603376592316465193),(1685,8560329692229227577479),(1686,1013428127148531847),(1687,93091568025198314727579668),(1688,1062977069368484009),(1689,968373436022988947),(1690,113643491678314068152082473),(1691,127008023060630),(1692,70124818773590697047261344),(1693,125907571474579),(1694,8560329696078257004740),(1695,93998484012079937745469490),(1696,1013431975909269657),(1697,89466672332408328712167432),(1698,1108007568822427798),(1699,84122706968709),(1700,122060220588185),(1701,1062977070777917636),(1702,70126147096801536703266948),(1703,1044958822098567304),(1704,905324141154082951),(1705,883925762409758934943249375273),(1706,7932955736241568268438),(1707,1108010315185176726),(1708,16712122569),(1709,1139516820879220889),(1710,8449424035159406223507),(1711,1031424932129874068),(1712,56830784658964547859598665067161501718),(1713,1031427681311695017),(1714,1044962118888398984),(1715,1040435979809603750),(1716,72241878047169870420320452),(1717,589329584920792348176835461254),(1718,2150158270771006118244576951369762),(1719,887308094182588581),(1720,584377824689863841435209760933),(1721,71335183677961894706446504),(1722,11437508280944943357974),(1723,981897982155882520),(1724,135802840621203),(1725,8634089656273023344775),(1726,113643491687322916674248729),(1727,56830784658964547859598668365763633174),(1728,1022566885453503855081363529753),(1729,693273020434118519865450110998),(1730,1139540463332106397),(1731,20106967047813607907177487843408920596),(1732,16710811683),(1733,255046176938117856474140295190),(1734,13208337187767973388323),(1735,136904834351139),(1736,9076766473646994022553),(1737,16644022307),(1738,1121523862712123545),(1739,123153691910179),(1740,16643792931),(1741,869295345141883030),(1742,100617462030469),(1744,881482221023021842933630664739),(1745,693273020434064477219409002513),(1746,7932924198398115102855),(1747,1139516820744831129),(1748,15570239523),(1749,93998336402091954316001318),(1750,103367511535625029246705686),(1751,1612425571232047139),(1752,116010624778388),(1753,2454463750953809558981628477595670),(1755,767558490878600102642631098393),(1756,16979533859),(1757,869299194304913561),(1758,8560104498502420471974),(1760,16712122537),(1761,1013416031782568089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677564,get4 s2677564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2596110812d16fd 0x35aa5ddc5751775 0x358a6b5c6530a4a 0x7e40ca4d638806) (w 0xdcc1ff89189b3f 0x8a41168109024e 0x36d64ae89550e46 0x1d3632d874d1b51)) (q (w 0x18b46d4c68312c1 0x15fc238874d0eb2 0x2554391822f0452 0x2b146da8a3712ba) (w 0x1c8c40785691b26 0x8b4117895d12aa 0x174c3c5895e8e9b 0x1d341b683ff1232))) (q (q (w 0x25543918ac50452 0x365a3a6c22d12ba 0xdc408989190ba6 0x8b456287230792) (w 0x259c4ae89550452 0x365e3a688f7155e 0x25541d885ad1b65 0x36826d9c14712ba)) (q (w 0x8a42bf8d0308e2 0x8ac6344da1845e 0x37044a94c698452 0x36344b1873d18d2) (w 0x36cc4b38da112b6 0x20a45ce87ff0e46 0x25541d881470726 0x31a6116822b12ba)))) (q (q (q (w 0x4246348d151b25 0x365c4ab83b106e2 0x203c2b4874d11ee 0x1c8c1178229045a) (w 0x28dc562895d12aa 0x31a612482c08e9b 0x36ba3a6c75d0e99 0x259c3a688870532)) (q (w 0xec46db474d8f12 0x25744aa822d0456 0x36361d9874e9a2b 0xdc408985db1231) (w 0x25541d78d8e9233 0x342c3aa4d8f92ba 0xdc4316810908e2 0x223c44387b9146e))) (q (q (w 0x25844b18725157a 0x1a54345867f12b6 0x8bc114822d0456 0x363c32d895d12aa) (w 0x19fe3ac8aaf12ae 0x24d40cf820b12b1 0x54403184450212 0x2ee41b8836d026a)) (q (w 0x1ee42ca839318b2 0x8b4115882d1006 0x196c4ae89550452 0x1d6455789571b1e) (w 0x116a222c67f12a6 0x2b3c4ac895b8416 0x10740a88323126a 0x1ffc2ca83931772))))) (q (q (q (q (w 0xdc440b881d1486 0x11c443d857f0212 0x8ac22288830c5a 0x363c1178229045a) (w 0x2abc4ab867f12a6 0x255439287590cb6 0x2b1448c422b92ba 0x8ac47b8d15104a)) (q (w 0x2554114822d0e4a 0x2abc4ab8d8f12ba 0x36a43ac874d12d2 0x36e44b442298eb2) (w 0x8a611489670e9a 0x622115c5d112bd 0x1ccc11441898e8a 0x1a4452f42299b12))) (q (q (w 0x8be0ad8466845b 0x8ae11582291b31 0x25a2222c5650c39 0x8a46c9422b8456) (w 0xfbc22e42298456 0x26e4480422b8646 0x165632e8bd888cf 0x311a33fc65d18f1)) (q (w 0x1cf4325474d8cba 0x21ee38e8d348c97 0x3592055c7470155 0x197462d48f78cf6) (w 0x246639d8a529203 0x2e5249ac3311a71 0x1c9445049538e6e 0x25563308b469143)))) (q (q (q (w 0x182a4abc73b1ac1 0x195a303c60709e2 0x3572305c6530e0e 0x198464f465386c2) (w 0x47e2ba811e8caf 0x2566332866b142d 0x18b24aec24718d5 0x257e31082390e4a)) (q (w 0x2586114811117f5 0x24122e2c00f0b89 0x257a420cad31082 0x258e395865d1aa6) (w 0x1c7c6be83c91319 0x3d4023882092cf 0xdc41b682fd07ae 0x1ee458c8393054e))) (q (q (w 0x1ce41a8882d1006 0xdb2410c22904d6 0x1ee441082a705b2 0x208613583511006) (w 0x46418487a7054d 0x195c13587390cc2 0x11c07a87aa8f4f 0xdc43168393003a)) (q (w 0x1fe45628a371486 0x117c1a887250ff6 0x8e439c8621070a 0x11e114826b0cc2) (w 0x1ee4410801506e1 0x20861c2845f06a2 0x6426084ff08f1 0x2084441862d0c56)))))) (q (q (q (q (q (w 0x2b7c40a80470556 0x9ac33086470e4a 0xd443d386210e72 0x8a432b869b0472) (w 0x1d942b78702808f 0x213440884788adf 0x15bc624470389fe 0x13fc16d80470e06)) (q (w 0x220c316862b0982 0xe1422f87251042 0xa9c32b869b0a3e 0x198432382ab007e) (w 0x8a4310873904d6 0x147e12083708983 0x15be13680670555 0xd0e35c83430dd1))) (q (q (w 0x2682381caa7137d 0x1bcc0a38765955e 0x17444e08b550bca 0x271438184930bb6) (w 0x1a3c4de807d0cee 0xa7a3d3c69112de 0x1a4447f87a7155e 0x308c3cd8be6853f)) (q (w 0x4b43aa87090e16 0x23fc2d5829e8f37 0x1a3c4de87030f36 0x255a14fc7590d22) (w 0x18b2381ca43147a 0x1e9e39283711a12 0x20561eb83d9071d 0xc0417e8b3f0c89)))) (q (q (q (w 0xd4318848c85fb 0x4b46118d110c63 0x1cb439b8a249043 0x25a6249864292af) (w 0x26ac506865712f1 0x26e63108968931b 0xefc529c1470321 0x2cfe3c78a0a959f)) (q (w 0x6540c980f508c1 0x4ec2c54b478452 0x1cdc249858c96ab 0x2af441d8392972b) (w 0xd641c94bb98e76 0xb5c1224bd9829a 0x236094808c848b 0x2fee0ad811b0341))) (q (q (w 0x51c43d87031155 0x2f9a623c3bd0b5a 0x69a319c12d0c66 0x9f467f4c498442) (w 0x13dc62282b91686 0x68c643820b08a2 0x1c2c0498005034e 0xe0c207841106ba)) (q (w 0x1c5c533812d049a 0x1e2c5044807900e 0x31663c48a2a988b 0x316e27584f50bb9) (w 0x31e62f585e51289 0x327e396872f1351 0x327c4da873b140d 0x29de53b8588993f))))) (q (q (q (q (w 0x47a67fc27b0571 0x2b6c5bf88670ca6 0x1e245094d09825a 0x2a0468aca151a17) (w 0x194c1be811f0822 0x2082329c12d06c2 0xe0c38b810115ea 0x59402d8a1106fa)) (q (w 0x21c0d18d090416 0x201c3298867025a 0x34e63c48a149a6b 0x208269acd350822) (w 0xae43aa8a810e12 0x20826a9c451057e 0x1c2c38b8101156a 0x284c6a9837d0706))) (q (q (w 0x68c0b2805b1a6a 0x82c3298867010e 0x201c0968a111a12 0x68c02d8af48203) (w 0x15fc24684690136 0xdf438b83611a22 0x2faa329c12d19e2 0xac415a81a71aa6)) (q (w 0x4043298411025a 0x349c62d42b1900e 0xad62078411100e 0x208622882b3034d) (w 0xafc15a809b023d 0xad60968821049e 0x28ac16983191665 0xac441082b50eb2)))) (q (q (q (w 0x1044206812d049e 0xac640386530806 0x21c5498cff05a5 0xd846438c5b09ee) (w 0x103c158837f0e2e 0x194c20684110806 0x402158c807025a 0x21d2080c2b10f1e)) (q (w 0x23b40068009001e 0xad651b88a08563 0x194e09189a5023d 0x201e02d805f0b31) (w 0x208602780530b31 0x21d63a184a715f1 0x228621681510719 0x162a048c4850121))) (q (q (w 0x127a55ac1410bde 0x17cc552449f907a 0x2ff241ec2290bda 0x8a45b24af98452) (w 0x2ff61148c3a96cb 0x2e8a454c2291151 0x8a44ec4ba38452 0x1e7e114879e93b3)) (q (w 0x1eb23d1c2290f45 0x8a43d247ad8452 0x1eae11487aa8f4b 0x2b8a56fc22915bd) (w 0x8a44064ae38452 0x2c361148b0c901b 0xb123d4c2290f51 0x8a44ef42c58452))))))) (q (q (q (q (q (q (w 0x2a961148aa493bf 0x1182197c229065d 0x8a400144618452 0x225e11488968007) (w 0x32f25d4c2291751 0x8a466e4c3b8452 0x32f61148d6c98b7 0x26ba114c229114d)) (q (w 0x11cc31448a78e7a 0x12142704cdd954a 0x1eac3fb827499e3 0x33fe2dd86088fef) (w 0x3de07a80f703a9 0x25da684caa311f9 0x23c269ac9ff0472 0x1b8a6a9c9fb0a8a))) (q (q (w 0x1efa371c2ef05ca 0x219a03fc07f0f3e 0x28440078009001a 0x35763d684e68f7f) (w 0x34a25e5c4131795 0x169458b4d29878e 0xe4c37f86449ac3 0x22ac4168d6595ae)) (q (w 0x5b42cd4d6d916a 0xdc26c4c5790e8e 0x1cbc6c64d8f8472 0xafc01382ba9b1b) (w 0x7cc0fc89169b27 0x6ee0dd80209b2f 0x2efa6ccc72912cd 0x59c1d24105820a)))) (q (q (q (w 0x5525dfc7170e12 0xc0436541558f46 0x27863a289e08603 0xe426d0c3bb0081) (w 0xd4439d83b1028e 0x17d40a0858a9b53 0xa3432c4daf8e66 0x36d61a389809b67)) (q (w 0x36de34f86a50ef5 0x31626dcc0530969 0x112c6db8a2f0532 0x36fe3c48a2e98b3) (w 0x24426e2c239055d 0x28ac1e88a5b0b3e 0x4b456d8cf28b3f 0x33ce6db8dbe94b7))) (q (q (w 0x371e225844f14b5 0x69a6e4c44b19e5 0xab26e5c1a501f6 0x9ac58c8b7b96f6) (w 0x18c15b8981075e 0x373639c865b0646 0xebc1358b7b0721 0x11025bdc73906a2)) (q (w 0x6946e5883102ba 0xb4416783851b9a 0x3164511844f083a 0x28ac3ac8dc71336) (w 0x58c41842d19b92 0x2abc4d9483182b2 0x372451582d11b9f 0x1d546798a2a85a3))))) (q (q (q (q (w 0x37460498cc699e7 0x3004225839d19e5 0x37421cec44f05a2 0x331a679c2d1089e) (w 0xcc31e4dcd9b9a 0x8c411c81a71436 0x19945bd82a700c6 0x1ffc6e687591456)) (q (w 0xebc13583911052 0xd4439c8cf31302 0x300409a839d1366 0x107434f832305a2) (w 0x266c62c8a23089e 0x9ac58c40339b8e 0x1a841a58b3085a3 0xe7634f84f309da))) (q (q (w 0x2d4a598c6651b69 0x1a7c6924b5384d6 0x2e445e34b7b8d46 0xe3c168834f1336) (w 0x9ac15687f91486 0x2f1e4c082cb0776 0x2b54679caa7191d 0x8e415787f9147a)) (q (w 0x1d4c4cd8bef078a 0x10dc3a08205129a 0x13b41658bc71366 0x1cc420e84f709e6) (w 0xac44c080770c4e 0x35dc191834b068e 0x13b427984f70066 0x37245158c591446)))) (q (q (q (w 0x19846da40338896 0xce62c8a230066 0x28ac0198b9b1435 0x2b6c63840339b92) (w 0x323c110812d17f6 0x13442da85a91222 0x2cc1578801108a 0xc8c4fb839d00f6)) (q (w 0x13dc279834b0562 0x8c431a847109da 0x1b7c29d86a30c6e 0x35bc5bd86a10d3e) (w 0x1a7c16586350c6e 0x2e6c51589810d46 0x13441188bae840b 0x22cc4018845055e))) (q (q (w 0xf1c694839d916a 0x2dee351869f0e3e 0x1a8c34f839d0e9d 0x167c3ca8bac873b) (w 0x2dec4cd82cf073a 0x28ac03d85450b5e 0x28bc5d6877a873b 0x2dec4cd839d0e36)) (q (w 0x1a943df85450b5e 0x13dc27984ed059e 0x1ec515872b0d3e 0x167e0f98192873b) (w 0xe742d7c5d11b7d 0xc8c102868513ee 0x13cc1a582b11302 0x28ac59884ed09ee)))))) (q (q (q (q (q (w 0x1a243ac42059736 0x8161028a1a8563 0xe8a1cec26b188d 0x56c0d046898522) (w 0x9ac15646a5823a 0xd2c4764b31877a 0x28425bdc98100ee 0x2f1e3c78baf8b5e)) (q (w 0x11a5fdc78f0f7d 0xb441b6842505c2 0x290c562873106a2 0x28dc31587f915ae) (w 0x198431082390ff6 0xe8c66b83a4988f 0x13cc27b8cf298b3 0x2f1c5158cd789da))) (q (q (w 0x5e41ae868899e7 0x1e6c3ac41798e82 0x26041dd89110d13 0x28bc5d68db68f37) (w 0x1f453c4d25859e 0x1a246bb8bef0926 0x13dc27984ed0eb2 0x5e44d98cf30f36)) (q (w 0x260416780330c7e 0xe320bcc2050646 0x1744508479b8f0a 0x5e45e38a2a9b6b) (w 0x18ce533863282f3 0x124c1b8856d08c1 0x17d42c48a550b16 0x2dec488815f129a)))) (q (q (q (w 0x98c13683a1026a 0x1ee451e82a7055e 0x13fc45a88ab1006 0xc8c4b1874f1202) (w 0x33cc39886610066 0xf1c10282390e4a 0x25360bc899b1302 0x2545bdc12b1891)) (q (w 0x354414883a11062 0x284448889f70442 0x25342d285ad0b52 0x33cc31f8033059e) (w 0x20c63ec8d828067 0xa9a019c0331601 0x9ac1d7894d988e 0x1c9411c80331366))) (q (q (w 0x198419181791336 0x402019c981040a 0xd1c019417992ca 0xcc14c8a228067) (w 0x8160a387028067 0x127a4b2c1470b11 0x16bc515449f8f5a 0xcc5158bfb0066)) (q (w 0xce27684f309ee 0x13b631b8d6f0c69 0x162a279c48b0c75 0x2cc01044f7829a) (w 0xcc3c889c88b5f 0x56c08e81a293ef 0x2f1e4fb8a2a9603 0x1a845e386770c95))))) (q (q (q (q (w 0x2f6c48c464b8d46 0x22d441681470d47 0x28aa5e3c8ab147a 0x1d645154bdb8f22) (w 0xd741d149f793ee 0xb74170862a99e7 0x8e4392894c85bb 0x2e8a170c66104d6)) (q (w 0x2c8a4a6c35306aa 0x31441c74b238926 0x87c65081a49747 0x1f44478911105a) (w 0x107c53c8abd00c6 0x16bc55789b304d6 0xd344c089c90646 0x2fbc24986831436))) (q (q (w 0x27dc16780330596 0x2722165c64b1446 0x284401982cf8f26 0x27dc3488cd70596) (w 0xd36385837a8597 0x2f6a325c07d055d 0xce01989c90596 0x2c8a165c05f1a41)) (q (w 0x2e524fbca3d15ae 0x27dc5f74bdb947a 0x8e4135836d102e 0x196c2f2893f1302) (w 0x36d439283510eb2 0x26cc5028b9b1436 0x1d5439387410e7e 0xfbc4cd82991446)))) (q (q (q (w 0x28ba628cdb70822 0x2442517cc510f16 0x266c2d584711846 0x21145b584cf0996) (w 0x1ec447888d1006 0x159413588ed0c8e 0x1b9424989810a76 0x1a7c3508bef0d22)) (q (w 0x18843ac865b0066 0x26cc5028a2f1422 0x1cf43a0873f1446 0x132e3aa87090e4e) (w 0x1d6426586831435 0x266c1d78dce8997 0x1d6434889811a4a 0x1e2c50849118996))) (q (q (w 0x1d6426586910b5e 0x24fc4c044cb9222 0xb3e26582ce9223 0x1ec1958a791b9d) (w 0x28442d7856511da 0x27245028493059e 0x2fbc48882950996 0x1a0c50d86771446)) (q (w 0x1a7c35086e50eb2 0x682019caa70066 0x2040d242cf824e 0x132e53e836c8103) (w 0x1a7e11c872506d9 0x132e11c87250995 0x1a86019878f1455 0x2592476cba91619)))))))) (q (q (q (q (q (q (q (w 0x320426749118bca 0x22463d4889092cb 0xc9e11a8327055d 0x2dda2a3c7b10a8d) (w 0x1ec62ba836502d2 0x260658682690f49 0xdc24cdc56d0f49 0x5143d649b394aa)) (q (w 0x17fc57e49c98276 0x9d416287f2940b 0xcc5d78a2a84eb 0x28462b286e48067) (w 0xb3a019c6a10065 0xbec13b42cf842a 0x2542350c2ab055e 0xab250dc9b70ab6))) (q (q (w 0x136a122c2ab048a 0x2b7a511c6790abe 0x2244254a2b86ae 0x29e6208845c945f) (w 0xb4a5bbc28b0ca9 0xcc1d28431086a 0x2ebe00a8c749753 0x222a5f7c7f30d41)) (q (w 0x317c47e89ab0442 0xc961928b0c98a3 0xdaa53cc22114f1 0x90a63ac23305b2) (w 0x90e11c83510466 0x32063c887891399 0x328648f84171341 0x18f2192c3290649)))) (q (q (q (w 0x75a66bc6b10d0a 0x18ea182c303060a 0xc1c0614d218ef2 0xe3c1ed88a28187) (w 0x8cc1fd836a860f 0x3496135864887b7 0x18d26dac1631095 0x5345e64db78ce2)) (q (w 0x7c00c82aa979b 0x96a6dfcbd90f5a 0x188c6db46bf8d7e 0xb4e01982d29b6f) (w 0x2b8244ec0331139 0xcc2194ae18066 0x13e601984f88867 0x2cca597c033165d))) (q (q (w 0xcc5a14b338066 0x104e01984129687 0x2f92595c0331655 0xcc43e4be58066) (w 0x109e019842690fb 0x3042561c0331585 0xcc17f4c118066 0x2176019885c85ff)) (q (w 0x2e623e0c0330f81 0xcc0044b998066 0x2e860198ba08013 0xcfa5b6c03316d9) (w 0xcc006433f8066 0x3e019800e801b 0x12722f4c0330bd1 0xcc309449d8066))))) (q (q (q (q (w 0x2b9e0198ae68c27 0x336a579c03315e5 0xcc5924cdb8066 0x30160198c04964b) (w 0x35ea549c0331525 0xcc2e24d7b8066 0x2f2e0198bca8b8b 0xc1a019c0331679)) (q (w 0x3d40aa430786ae 0x55c42540f588ce 0x242410988f482ab 0x8844944b3d94e6) (w 0x244354dc7842a 0x2854628899290d7 0x2400788509b93 0x373e007884a9b9b))) (q (q (w 0x15542a48d7b0012 0x3c00688529af7 0x88c2224dd18012 0xd1c44282fe888b) (w 0x26c3498d4e9ba7 0x3c006886a9bab 0x93c49a8b4290d7 0x2400788329baf)) (q (w 0x3766549845a9067 0x2a4a6edc411152d 0x377622e84570862 0x101c42e8a93170d) (w 0x18843154b879bba 0x3440f081e69bbb 0x1a341ba40d182ba 0x240068dce83c3)))) (q (q (q (w 0x373e04d89d486eb 0x33026efc6210c59 0x1a4c15f4de18d26 0xcf416943498692) (w 0x5046c14de38666 0x379e109893a9bcb 0x37a60a081ed1b0d 0xb4a6f5c72d0792)) (q (w 0x78221dc43d0876 0x1d7c2dc41e1849e 0x157c34986e68b73 0x36d66da89b68ebf) (w 0x3732419c00d1065 0x10c41694dcd801a 0x278438a89229bdb 0x37be353862a9247))) (q (q (w 0x26aa6f8c2811acd 0x317c50a4de79bce 0x35a43af4df39356 0xb026fac3470d26) (w 0x93c6b1868d1526 0x117419d84329bef 0x10d46f6433b9b76 0x17ec300886a9b77)) (q (w 0x248e33d89229bdb 0x37e66c982610575 0x35f46fdc78f1211 0x37fe2a586d49bfb) (w 0x38060b78169158d 0xd745a58ba90f81 0x36e66dc82be9c07 0xd225a8c24b16a1)))))) (q (q (q (q (q (w 0x57456343498132 0x1b3c3284e0582ae 0x33ae67589189c0f 0x231a704c147031d) (w 0x1b443724e0b8c02 0x383e0288ac69c1b 0x384604980871095 0x26e2709c05f0525)) (q (w 0x91c1694a7b94f6 0x38561be838306be 0x7860f089a508d1 0x84c17f82eb08b9) (w 0x38663058a249c2f 0x386e431882d1ae9 0x133a70eca431ae9 0x378c6dc4e1f9086))) (q (q (w 0x248c1b18a490a5e 0x552491c28113c2 0x149425d415582ba 0x33924f0c4e109ca) (w 0x292639985f30932 0x18e26dcc4951ab9 0x20640c74e218e0e 0x29ee53d8a329c47)) (q (w 0x212a5e8cbd108d5 0x1ab20b7c16902de 0x2b846ea46ad9122 0x1ba2448c55f1b9e) (w 0x12646ae4ae18aae 0x32c0784dcf8936 0x101c2198dd89bab 0xcee105833b082a)))) (q (q (q (w 0xd1c35c8dbb08a9 0x6c60d881da9bb3 0x13020edc43308ad 0x8dc1214e2595ae) (w 0x2cb6596858a8487 0x285a713c5451769 0x3892714c6770d06 0x18ac44188791006)) (q (w 0x38961a886210472 0x2cda183ca43060d 0x80c6d14b378406 0x368e1e280208407) (w 0x2db422d8407067d 0x32da715c437041e 0x2a6462c4e2d8822 0xf6c4544e2f8746))) (q (q (w 0x25a639b89689c63 0xdc2719c6cd0c15 0x20640c842438486 0x115435c84329c6b) (w 0x84c49b4e378ef6 0x38ee3e7898e9c73 0x262271ec2eb04b5 0x1b343734e3f853e)) (q (w 0x231c5eb8af31c83 0x35bc68287670ed2 0x1ac431a863708fe 0x18e2682c6730c46) (w 0x2b1a35fc6350d7e 0x96431c4d6f8112 0x16c32a4487890e 0x39162a286169c87))))) (q (q (q (q (w 0x11fc2e2854b0dd1 0x18dc31a876715e6 0x25e43358a0a8b8b 0xf1e1e380209c8f) (w 0xafc04d819b1245 0xd8c6b349238502 0x392e54982be9c93 0x30840c3870d0b89)) (q (w 0x56427c45c58d62 0x171450e4e4d9b76 0x164a727c65b0cc2 0x2ff20afc20b02be) (w 0x2d5a2c9c1c70152 0x1712728c07703f2 0x36ac1c945c58d0a 0x36ea6d5c6f10dda))) (q (q (w 0x1714505495d92ba 0x379a72ac9ef1ca7 0x309a72bc1470282 0x9e46fc4c2783d6) (w 0x396640c836a9bf3 0x38ca72dc18715e5 0xecc6974e338946 0x1af623f86bc9cbb)) (q (w 0x27e2720c54b1c81 0x2e9272fc6770cf2 0x2546b743398672 0x33be3668cee974b) (w 0x37726b7c30f0dc1 0xc646b74ddd8cc2 0x1c1c6b98c209adf 0x35ce34186b10e0a)))) (q (q (q (w 0x398627682e50c6d 0xb4a731c2630c15 0x39963868769191a 0x2d5a5f8c67117e1) (w 0x162a100c0770402 0x19c0c94b1d963a 0xf3639b83cc9ccf 0xdb2734cd810fa1)) (q (w 0x1ac1564e6b8466 0xbe017850e80d7 0x257a287c6791c65 0x1cec5ec495f8cc2) (w 0x363638f8d8c97b3 0x39725e6c73b1799 0x1d146464e338e3e 0x33be33c8cee991b))) (q (q (w 0x258a44bc2db112d 0x15ac55a49638e3a 0x147e392851e956b 0x2b3a4dcc7371371) (w 0x19945984acf8b5a 0x34a638f8d289663 0xb425a9c3bb16a5 0xebc17042d18e72)) (q (w 0x127e231849e85c3 0x2442692c7391a49 0x86c59249118b4e 0x11e1d780469cbb) (w 0x311a4fbc73713ed 0x1cec5e34c47875e 0x34600580d0978f 0x36aa6e7c4631b9d))))))) (q (q (q (q (q (q (w 0x1cdc6724dab8e72 0xbf613782fc99cb 0x37aa591c7371645 0x19847124deb8226) (w 0x2cb639d8b2c9c4b 0x2b8a260c2390981 0x16ac62d4ae383de 0x26e632f89b898b7)) (q (w 0x311a168c3af05a1 0x13c40684c478e4a 0x374e1098dd281a3 0x37aa17ec73905f9) (w 0x1ca46fe4deb8b5a 0x38963928e249bfb 0x294a260c3af0981 0x98c4fb4a5380fa))) (q (q (w 0x152c36886e69cdb 0x39c614c89969cdf 0x1302739ca7d05a1 0x349273acad70ffe) (w 0x209444383930b06 0x10b452c4d2584d6 0xe342c186469cef 0x39e639b8825110e)) (q (w 0x2a122fdc5fb1c15 0x2242714a858d0a 0x15542a480089c17 0x39ee41d86468aab) (w 0xa323ddc7bb0fa1 0x19e42878e41061e 0x39fe24d85909cfb 0x1cec67586ff16b1)))) (q (q (q (w 0x1b1432b4ceb828e 0x102e2058ba69d03 0x17d40a88b1d1141 0x2e745d14b1d8e76) (w 0x2e8e431885f105a 0x25644bd865d12f9 0x25e43328a0c92b3 0x188c6b88bf09d07)) (q (w 0x2a3e5478a0c9ae3 0x3a16485865d1219 0x34007800908dd 0x3a263a889129d0f) (w 0x4ec527ca4f031d 0x2b1415a413b8ada 0x239c7158946856b 0x2f92745c1f903da))) (q (q (w 0x12245d942198432 0x18d473086e10b96 0x2ece31186710d62 0x1f445628a3d1365) (w 0x174450949b38fa6 0x39861a783aa97cb 0x79a350c2370d41 0x2c12746c6010196)) (q (w 0x652747c6230ce6 0xbbc1304b819702 0x13ea748c2bb1b26 0xc4416944fb8b96) (w 0x387e70f87d68623 0x15fc0148c710571 0x1c5c1b18a9301b2 0x156c1d181691c02))))) (q (q (q (q (w 0xa043a28a89086e 0xd1c6ec86e881b3 0xfc41fd8ade82d3 0xdac11e82288ab7) (w 0x147c23a8abe8453 0x643164a898482 0x38061a9836e957f 0x162c215856d0fed)) (q (w 0x1cec51e8d810e06 0x3a4e0a3838508be 0x90a6c7c7251b1d 0x10942c586ef0ada) (w 0x9a41c2845f0bca 0x36a41a8873b0726 0x1f445628a43147a 0x169c51481470fa6))) (q (q (w 0x1b4e36986588487 0x11a22bdc5ad0af5 0x122c244800d001e 0x133c2398db89d2b) (w 0xfc24f44d189a2 0x2fbe3d18bee893f 0x24426dcc1451ccd 0x28f43818e930092)) (q (w 0x1622488c5e5028e 0x51c3818e930092 0x1f440c94e67947a 0x16342f1849e9d27) (w 0x51c1ca449f8b16 0x1e940a789de872b 0x13de2b684f68bc7 0x3a5e21582651631)))) (q (q (q (w 0x3a6608e812b10cd 0x18aa606c1531819 0x1a9c3588a0b0472 0x19ec1a389229d37) (w 0x13e66dd84f89247 0x3a7608781170f55 0xabc581cb0306d5 0x6940d080630212)) (q (w 0x3a7674e855a9d3f 0x2b1a750c3510d3d 0x2c9c1458c6d1c9a 0x2f5c366850f0946) (w 0x363a593c5cb09f6 0x347c41281bd158a 0xd441b387ef14b2 0x390427d4ea382a2))) (q (q (w 0x3a9e4c183471d4b 0x2c9c4da842d1d46 0x1ccc1f785c5143a 0x82c4a782151262) (w 0x2962754c9131396 0x341450e87ef0996 0x26d41a88367052a 0x341675389ca8997)) (q (w 0x253c4da842d0995 0x244c1058ea9164e 0x39f2265cd051396 0x13ec5eb84a31c16) (w 0x132c66d8b278b96 0x272c72f8d05052a 0x1e4c14c891313f2 0x18542d185a50b4e)))))) (q (q (q (q (q (w 0xc5442e44cb8c22 0x13ea705c45b08ba 0x16c1498ea79cde 0xb24130405b8346) (w 0x9ec2e284550882 0x4ac2c98ac707de 0x2fc02d8109023a 0x1f843f681d9017a)) (q (w 0x5441cb88251056 0xd9c4da8351085a 0x253c16089571452 0x2bdc49882630676) (w 0xafc705821d11de 0x16e1a3809b0d26 0x5a43bd876717ad 0x16c13c885d1bb2))) (q (q (w 0x1a4c1a3809b057e 0x272c48984671306 0x34943c08e7880b7 0x1984310869f158a) (w 0x2172149c26b06a2 0x17142038af31d4e 0x3a746c74d258d0a 0x20b43dc8e97181a)) (q (w 0x24c41f88047111e 0xb8414982d90bb6 0xd9c4da87ef06a2 0x11341d64e0b9452) (w 0x114470643ad90ba 0x36ea753c85d0ef2 0x3aa622a86e90d72 0x2c0ac82910741)))) (q (q (q (w 0x1da41b183ed19f2 0x336c19b8af3089e 0x13fc2c18ae29d57 0x257c6ee86430b07) (w 0x232c0e28a370332 0x1b143c388cf1192 0x1ae43bd86e50eb6 0x115420e8dbb05aa)) (q (w 0x13ec5eb8ea71d56 0x24c4477894f0b96 0x336c10a821d0416 0x198431082391c16) (w 0xa546928a1d0e4a 0x18543c989cb00b6 0x169c48984670c22 0x28942d189f91452))) (q (q (w 0x184626589570b4a 0x223c20e882d05a1 0xc8c1f7804708aa 0xb8414983fb07e2) (w 0x1a9c51b8ddc808f 0x18563e786108527 0x27c41d780471249 0x24fc6b989750bb6)) (q (w 0x269c39b83670eaa 0x18544f981c9155e 0x11e2d184cb0c22 0x127453382c704b9) (w 0xdf420587110e2e 0x40420885c50706 0x1c2438586328393 0x1a146a58d028817))))) (q (q (q (q (w 0x326a265c6b10906 0x26744fc8a9f0392 0x16942d3860f1226 0x1a22308c0470b46) (w 0x18ce4c78615927e 0x1f3c4824c9b8f9e 0x11c3088c9b1a97 0x147a023c5a70b46)) (q (w 0x9ac3814611822e 0x9ac3dd818e9c17 0x1302756c14706a2 0x1ffc5ce8d8f022e) (w 0xd444128829158a 0x1ffc6df4eaf875e 0x45c28f87a7103a 0x3abc6068bd90f46))) (q (q (w 0xd4411c86610c42 0x24c26dfc3af04d6 0x149c3724eb18bb6 0x63c40c8e329d67) (w 0x4247194eb58766 0x1de451f86169d6f 0x3ae611c8900947f 0x36043e88de51d61)) (q (w 0x124c53b4eb18762 0x16c36889f9147e 0x29de51285e509f6 0x29da57ac09b15e9) (w 0x3ac40a88443052a 0x2bcc42e85e5085a 0x105c49881f1080e 0x349450e4a77929e)))) (q (q (q (w 0x1ed475789f91d77 0x29dc4c183af05a2 0x28942f284171262 0x29de4a78151085a) (w 0x176c50e8eaf1261 0xb443da89f91a4a 0x5442168983075e 0x29de0238a769d7b)) (q (w 0x124c2a28a870b11 0x23bc54c8af513f2 0x3afe1a3845d043a 0x29ec42d877d101d) (w 0x15a44fc858b0cbe 0x1c94310871900b6 0xf9c0c38a1d0c4a 0x2adc75f84410ed2))) (q (q (w 0x2bdc49881f114ee 0x244c75e8295068e 0x253c21681511d62 0x17942218733008e) (w 0xe143a48351144a 0x36b41b7405b8b02 0x1f4c3e88ac5147a 0xec40fe8113031e)) (q (w 0x79a1f3c351028e 0x1b4406986e50a4e 0x244a3a4c4fb0ef2 0x10cc57983e712b6) (w 0x105c20a84071262 0x256e2f2873307de 0x2942a180c301c5 0x30ec55287c500da))))))))) (q (q (q (q (q (q (q (q (w 0x9c424c856b0ab6 0x1f242c4858b0856 0x290c51e8d810e06 0x4ec0c787d10fae) (w 0xf9c08983fb07e2 0x81c107893111de 0x179451489e503d6 0xec40a381cf06a2)) (q (w 0x24c43e88cec80db 0x116420e85db1b02 0x244c0a383b100da 0x30e2f2833b068e) (w 0x1b6489806d10f9 0xc8c72d82e11439 0x27e43338b2281c7 0x2e7458d8a1d1a4a))) (q (q (w 0xb44414882b1d5e 0x24c40718459083a 0x9ac036820b0bb6 0x16c4ad80c31306) (w 0x28942f28733008e 0x2954377836e80b7 0x1f445628a3d0b16 0x44c6c1806d8fa6)) (q (w 0xd9c48981bb0282 0xc8473689f88187 0x14ac2a5886d0cb6 0x1b447538a3f0dc2) (w 0x2bcc42e84fb0ef2 0x330c2c440e3880e 0x210c41f885f13ee 0x38e0718cda8933)))) (q (q (q (w 0x10544988dbb03e2 0x253c51285e5082e 0x232c0cc89b88f8b 0x1a1c3c389f9143a) (w 0x1b9457786c50d26 0x27dc5ff858890bf 0x21b4249865b147a 0x14a430b89f90dc2)) (q (w 0x36ec42f853b0a96 0x1c14388875b083a 0x1dec0f5845509f6 0x17941a38dd9170e) (w 0x27e46c78eba90bf 0x2b1451e8ad514aa 0x44c6c187d30fa2 0x5041b381bb1306))) (q (q (w 0x172c755495b9226 0x2be423b895e94ef 0x23240e28a3715c6 0x1b943628787119e) (w 0x27946928bd7143a 0x162223bc9831452 0x199c03d85450ffa 0x179423b89f90926)) (q (w 0x27dc54144779306 0x18d44fc865b0a8a 0x15f417b825f1a4a 0xa4400282df016a) (w 0x11dc09a83a704c6 0x1c1438687110eb6 0x1ae43bd85cb0bae 0x107421a8dbb05aa))))) (q (q (q (q (w 0x8744778a7708aa 0x24c40f8895b19b6 0x253c3e2885f0bb6 0x28942f2873306ce) (w 0x38e21b80e285bf 0x28ca036c06d031d 0x2b1451e8e310dde 0x1f40ca87d30fa2)) (q (w 0x38a23bc1fd0226 0x105c498891303fa 0x1f161058cda81c7 0x46444b40e381c6) (w 0xad46c78e5106a6 0x34947278a1d0472 0x185c2a2854313f2 0x1f6c5628ad710ee))) (q (q (w 0x1dbc10187d30fa2 0x24c40fe81131306 0x6ec0d988ef0bb6 0x1f1448980e310be) (w 0x16c4da82df086e 0x1ccc1b38047144a 0x1de4370405b8bca 0x21cc51f40e38cf6)) (q (w 0x10b41d78a591056 0x14c432c41198bca 0xc8410e871501ae 0x36ec1438cdb1ace) (w 0x30c08c89b50e8a 0x253c0f880e31306 0x10541f785e50e66 0x101c57984171262)))) (q (q (q (w 0x26d2061c85d0d9e 0xcec06c891307ce 0x23bc3ec820281af 0xa1c1b58c0f103e) (w 0x44c50e89b50472 0x244c5d981bb07ce 0x35c4c186cf06ce 0x149c0dc81e481c7)) (q (w 0x1d2406986e502ae 0x4662e584fb0ef2 0x79635886711ae1 0x10cc071820b0231) (w 0x24c457986cf0186 0x105c20a840710ba 0x30e2f2873307de 0x38e2f2842d1d61))) (q (q (w 0x5a411380e9057d 0x38c4da8281170e 0xd1c4a7860f1226 0x98c74840e38cf6) (w 0x1b8441686b1072e 0x13ec30b86cd10ee 0xd440a885450cf6 0x248c10e89b511de)) (q (w 0x341420e845d13f2 0xd1c33d80e3156e 0x110c3998367052a 0x176c49881f10bca) (w 0x38e4a780c30b02 0x379439282391365 0x6ec0a08113143a 0x260c1b389131766)))))) (q (q (q (q (q (w 0xb1408b83da81d3 0xc2c36588990f46 0x148402186f90f0e 0x233c0ec85890b16) (w 0x6b456287ed1636 0x2094415882d0356 0x5441d78a591a3e 0x1e8a021c351085a)) (q (w 0x125444c8af90296 0x389c267830108ea 0x297458382a90f0e 0x98c11c8803038a) (w 0x287443b886d10e2 0x19c403d86170cb2 0x27e429d85250cb6 0x1b3467786e50dc2))) (q (q (w 0x13ec386875b0a2e 0x36ec16a86b90ef6 0x26d43a28455083a 0x179431f81f10086) (w 0xfb208cc9e51452 0x1da41b185cb19f2 0xd04579844f1c9a 0x336c10e88ef0232)) (q (w 0x260c0748043136a 0x176c49881f101c6 0x28a44f28733129e 0x38e061863f0bca) (w 0x1c0c000842b04e9 0x63c3e889111b02 0x44c0fe83fb07e2 0x18fc2f28a2901ae)))) (q (q (q (w 0x26d41d88147052a 0x35e19d891301b2 0x3660a38243031d 0x13ec13182a51c81) (w 0x27e472f81350756 0x363c722834f14aa 0x2b1451e87ff10ee 0x1f4c3e887d70fb6)) (q (w 0x6cc47780770406 0x3644da8745086e 0x44c0fe8a1d0472 0xd9c4898bb30376) (w 0x3664c185db1262 0x149c29280d11b65 0x1dec37287050e1a 0x116421984390d72))) (q (q (w 0x3a636687c50416 0x1ec15783a90c2d 0x2c9c4fc866d0a8a 0x7fc3bd82390db6) (w 0x396c4778769143a 0x3a4191834b15e6 0x3643e287ef09f6 0x176c49880d71306)) (q (w 0x179402d80c301c6 0x16e3998367008e 0xf240a0811300d9 0x1a4c2a581688187) (w 0x3660a88e0a81af 0xcc37086b11d21 0x98c28740338cf6 0x1e3c02d40e3963e))))) (q (q (q (q (w 0x20c4415405b993a 0x3a60a88da90762 0x46608981fd1d59 0x162406c849312e9) (w 0x296206cca3d02a2 0x6ee21681511652 0x10e2f281f10085 0x9ac34f89f7102d)) (q (w 0x35fa0ffc65f06a2 0x22d4455882d147a 0x19ac121c72d0e9e 0x1d3a13ac71d077a) (w 0x2cda152cdab1ada 0x91c1bd42a9828e 0xc06659863a85bf 0x38dc219871105bd))) (q (q (w 0xea62088347156e 0x9721f6c20b1741 0x27e220cc4191cb6 0x1342290c8ef00f2) (w 0x2c1c0ea84f7035e 0x21c400981c5147a 0x19b412e887710da 0x1ec50e86b90c2e)) (q (w 0x30843bd85170a8a 0x27e4216815111de 0x26d410e871109f6 0x222c1be81c90706) (w 0x2794307812d1ab6 0x24c40f885e71452 0x13464c184110bb6 0x76436486c7192d)))) (q (q (q (w 0x1fb446787870f46 0x15b4038806700ee 0x2eac415882d0df2 0xeec1358b53163a) (w 0x1a5a033c141085a 0x31c75480ed010a 0x95417684fb0aa6 0x2b1c1a584551b76)) (q (w 0x109c0918131044e 0x19c4da8c5f18d6 0x253c2ed89e50c7e 0x31e48989830822) (w 0xd2c4fc8e5f1d49 0x2cdc0c988ef00fa 0x10b41dd8d810fa2 0x176c49881f10bce))) (q (q (w 0x1b3437240ed8282 0x36ec27d86b90aa6 0x109c113834b08aa 0x31c51280ed136a) (w 0x183c4c184d11226 0x24c44a781f10bce 0x2272063c4110bb6 0x93429c8ac700a6)) (q (w 0xb1c18e831b06c2 0x13a470a837d0706 0xb2422040ed89e2 0x20c44e82ed858e) (w 0x3b40918131158e 0x13ec27484f10aa6 0x2a5c55b822712ba 0x10440638101068e))))))) (q (q (q (q (q (q (w 0x16043998c9d0c0e 0x26742ed80470c1e 0x369a063c05b0f1e 0xd2c6ea40ed8416) (w 0x64c4778063041e 0x27e43e88bd7166e 0xeec13587b50e06 0x1062268c4f1028e)) (q (w 0x31ac1ae8c931722 0x185a20cc4110752 0x21040c987db10ee 0x51c29d854b0aa6) (w 0x1f6c43b8e448a63 0x6cc0c988ef0a87 0x1ae472f843300fa 0x181e0fe86e50dce))) (q (q (w 0x1b6c2478e630e05 0x2cdc3bd86f30fa2 0x2bcc477876900ee 0x1b3429886070696) (w 0xa840a384d1144a 0x244c0fe8419136a 0x13ec2f2898301da 0x31c64e83a90822)) (q (w 0x1e3c4ce85db1262 0x1a7a02dc04700b6 0xf9c47c40c7902e 0xf9c47a40ed9236) (w 0xf9c48642a1922e 0xebc01044d1925a 0x181e6c08e928a63 0x18ee0a8814711e9)))) (q (q (q (w 0x1b40c786f51591 0x24ac38180c680db 0x3b41f3826b028e 0x1cec1f340c786a2) (w 0x196624981ba87cf 0x1a5e298893712ea 0x7fc40b80d91285 0x36629883510d3e)) (q (w 0x24b4510804312f9 0x27c20ffc7271296 0x1dea32cc9490cb2 0x36432c474999b2) (w 0x31e429881ff0d2e 0x14ec3d940d98b02 0x8747538a3f11be 0x7c4249845b0da2))) (q (q (w 0x25b44d38af310ba 0x24ec6e68ca1135e 0x1d241f7840701b2 0x1c140c084670886) (w 0x1ece2c08c790cb6 0x8e43bd82931049 0x19641f782d10e4a 0x14c40ff80d90d2e)) (q (w 0x3662c08c790e0a 0x21dc08487e70b25 0x154c51f857f11be 0x2cec17c831d091a) (w 0x1134225885d10ca 0x60423383ef0ef2 0x172c6e685171362 0x247c0f887cf0bae))))) (q (q (q (q (w 0x1d5438485db155e 0x21cc72288de8527 0x377422e8881043a 0xa4c3bd86a70db6) (w 0x269c392823903e2 0x26b44d7891f12da 0x1ecc20e80d91276 0x604233858118f2)) (q (w 0x172c3ac8aaf0532 0x1d5438285d70bb6 0x3abc16840d98f9e 0x2bcc219845a8527) (w 0x82c37b8415080e 0x1d643828d7301b2 0x3abc45040d98eaa 0x9ac479890b0db7))) (q (q (w 0x134407682a1018e 0x160463c83ef082e 0x10b407440c78a62 0x1ee45d78d8e81d3) (w 0x38946ee88831006 0xd4439286610472 0x1a5c32c82a184d6 0x176c35381ff0f9e)) (q (w 0x31e429880c70ef6 0x1cf439387050b02 0x1b2063c74108be 0x7fe1f78ca10226) (w 0x247c6ee87d51b05 0x7fc3bd85db0d4e 0x7d46d187250472 0x26b44d7896d0282)))) (q (q (q (w 0x1cf4063893b11fa 0x31e422187050e82 0x286402140c78b02 0x3a447c44d19256) (w 0x23ca32cc9371236 0x1a5e13588f50db6 0x46448b81f500cd 0x117c39d858118f2)) (q (w 0x1a5c4854067870a 0x2884021406780ce 0x117c39d894b125a 0x10c4794697870a) (w 0x117c39d890f11ea 0x20646c74043870a 0x1bde0898d830db7 0x2494216807d0c0d))) (q (q (w 0x51c1a881f50dee 0x7f436d81928c0f 0x250c48b807d0226 0xd442c08c790c0e) (w 0x13444a44607828e 0x1a5c33e80430c0e 0x14c439d865900ce 0x10e2ed838508be)) (q (w 0x28f44be8ad512e9 0x360c3e882991ab2 0x8448d88f90282 0x1c0458b4067926e) (w 0x98c09a8d8a89a3 0x3a9a303c3a3074a 0x172c2eb8d770aa6 0x202a34bccdb0cb3)))))) (q (q (q (q (q (w 0x35dc2a986e50d8a 0x1dec2e585d70eb6 0x115420e8dbb0d72 0xd2c24986970db7) (w 0x336c6ac8227120a 0x242c47e86210cc2 0x1cdc2c08c790c1e 0x1bdc51e8a548d2f)) (q (w 0x1bde6f281410fa2 0x28e437b87cf1249 0x28f42688d8e8f67 0x6543e987d1158a) (w 0x250c268c49300fa 0x245c08981fd1ab2 0x1ece2c08c790f66 0x252451c8d5913e1))) (q (q (w 0x89a34bc6970f66 0x1b6c3078cdb0cb2 0x188424982270696 0x23f4482865b19b6) (w 0x368c6ac87531216 0x160463c87370d2e 0x31c02180670c1e 0x196614c890c8087)) (q (w 0xa644a586f71259 0x1b6e14c8a168d2f 0x10c32c8da30d2e 0x31c2c08c7900ce) (w 0x35cc3a840438bb6 0x36402180678d06 0xc0c61d89108087 0x290c3818d810a3e)))) (q (q (q (w 0x63c3e987d1158a 0xfec1f881470276 0x23e4076811303fa 0x2dcc4bf891b12f6) (w 0x14c41a8873b0b02 0x1e92063c38508be 0x1094586832f00de 0x2f646068e9705b6)) (q (w 0x3abc1508b190556 0x9ac62382e10cc2 0xe1422f83510e76 0x1cf4744406f8472) (w 0x242c037890d0cee 0x110c3a5890f11e6 0xaac03884c081db 0x311c11c8661173a))) (q (q (w 0x4641c9892b1052 0x51c1a8873b04d6 0x7f47118d8e8233 0x285c49686978226) (w 0x3b40a381190532 0x176c2988351018e 0x124c70f8194818f 0x25f432d80790a8a)) (q (w 0xa643a988db12ea 0x7f43a08e2b1ab2 0x246c4b688f90226 0x1f3c4d340ed8042) (w 0xbe40a284770233 0x110c1f7885d03fe 0x7f42f289b108be 0x6cc10188de828b))))) (q (q (q (q (w 0x1ae415a84330fa6 0x44c0a2877b0d4e 0x19843828741123e 0x1f64569819483ff) (w 0x5141b5881f1c56 0x7f40898d5907de 0x44c26889a6828b 0x1c44717447783fa)) (q (w 0x11dc21b87530e92 0x356411c863f028a 0x211c3dc869e828b 0x15143a484cf07de) (w 0x1d4c46b834f0e22 0x38ac249807d0c0e 0x247c49285e5086e 0x19840ff8d59028a))) (q (q (w 0x124c70f414581da 0x27c432d85450406 0x35643a988e915a6 0x26b408987411c56) (w 0x3b43e381451256 0x1d044534145818e 0xd4c17d832e83ff 0x363c63a82ab1c8a)) (q (w 0x1f6c56287ff10ee 0x6545ab87d30fae 0x269c2f2866d00fa 0x8e40fe81131362) (w 0x6542f2854286a7 0xa6456988eb13e6 0x44c0fe83531c56 0x24b21a9c6590886)))) (q (q (q (w 0xd4c36d44778532 0x5140ff8d5908ee 0x3d20a2c0c701da 0xdcc2c4826d022e) (w 0x20fc3dc8a3d13ee 0x1d2426783ef108e 0x21041a787110a8a 0x38ac249860711aa)) (q (w 0x1c9411c8741086e 0x1964482865b0bca 0x3424479890b11fa 0x3b40a28da30f9e) (w 0x10c2ed80c7039e 0x133a021c06701b2 0x18c42e8779197e 0x24e41058a6d10fa))) (q (q (w 0x27dc09a8151107e 0x124c4c3826b1b16 0x326c5578e710cbe 0x17944ca805b008e) (w 0xc0d78d5c818f 0x7140c681d501ee 0x1b1c23984750fb6 0x2904431826d0f02)) (q (w 0x1f456a8d8b19ca 0x263c4ed86210cc2 0x7d414c87cf1ce2 0x266402d80470282) (w 0x8a06cc5e51316 0x1b9c20b885d063e 0xd2c2b183430bd2 0x2cdc46e85d7041e)))))))) (q (q (q (q (q (q (w 0x1c0c4c787d10d1e 0x51c1dd826b0f6a 0x1b3c42e81b281db 0x98c722860b11ba) (w 0x36043818877083a 0x64c24787d10fb6 0x247403e81fd0de6 0x19dc33e85db131e)) (q (w 0xeec0a380ed132e 0x151424c8c6e81db 0x263c4ed866111ba 0x1f3c73884371c56) (w 0x24e407689870532 0x179406388fb01b2 0x19c021896b132a 0x25ba021c05b008e))) (q (q (w 0x2fdc34f40478f26 0x270a063c3510542 0x1e4c4e240d98f26 0xb44223869e81db) (w 0x3d61a8882d0f72 0x1a643c9806f1241 0x16c55786fb0542 0x1bc03380d880df)) (q (w 0x2abc07686fb0a62 0x10c023805b0532 0x2af45bc8b6a80df 0x3b672c819481b3) (w 0x262207bc3f70226 0x10e021806f0f26 0x10a037cb4d099d 0x39ea021c05b127e)))) (q (q (q (w 0x5165ac83930dfa 0x29143eb844918f9 0x5120ffc3bb0326 0x195a136cceb0e02) (w 0x18bc71643539076 0xa7c1b9c4110eaa 0x10c02d8793053f 0x2832021c05b127e)) (q (w 0x284c4bc8a0b1d72 0x29f44b9405b9326 0xd444a383f786da 0x336c22d89ab0866) (w 0x101c579841507de 0xfde1a883f6888f 0x1ec45a880316d5 0x239c2d48d2904c6))) (q (q (w 0x14ac2a989ef0642 0x1b442268ea70a96 0x101c42e844715e6 0x251a223c2390e66) (w 0x336c43e89ab12e6 0x363c0df8ea28893 0xd441fb85f5158a 0x26ac4a3841d104a)) (q (w 0x336c43e84570892 0x112611c8a130e66 0x26ac2168ea307ed 0x17d411c8a130e66) (w 0x11de0de8d8e87ef 0x4d452a81d506da 0x1dec3828711074e 0x115420e8dbb0d72))))) (q (q (q (q (w 0x2dac15782630646 0x714401823900f6 0x22ac51e88b50f72 0x13463a28cee8933) (w 0x1a9c74d805b0c3e 0x264c1e38e4712f2 0x2f0a02dca1313d6 0x2bcc71786e5083a)) (q (w 0x1c443ad876919de 0x150e3bd87050e1a 0x12644f7854b00b6 0x239c2fa8e470e66) (w 0x7ac53983f7043a 0x284c1e389eb0892 0x28dc4c989791416 0x16e4558a5d115a))) (q (q (w 0x377430f84d11419 0x126611c86a71d36 0x16a44f7854b0a86 0x22ac51b8a5d00b6) (w 0x17d47238733115a 0x11240f58a7307ee 0x282c50983c713d6 0x3aaa02dc99312f2)) (q (w 0x1154401832301c6 0x1ae424c8dbb1106 0x160c53740e392f2 0x28dc0cc8ddd12be) (w 0x233c46488cb038a 0x36ec36282d50f0e 0x283471786e5083a 0x1d6c3b48cef15e6)))) (q (q (q (w 0x1dec382870d0e22 0x16a44f7854b01c6 0x239c1fb805b0e9e 0x1ccc539821d0bea) (w 0x8e47238a0f13ae 0xf1c4f5844903d6 0x264c4bc8a0b1426 0x38ac3ed8b8080b7)) (q (w 0x361c4a388b51cae 0x16b40898deb0e9e 0x11240f5805b1212 0x175c49487bf088e) (w 0xf1c4f585db0b96 0x284c4bc8a0b1c8e 0x16e39980431326 0x30e2fa81ed0185))) (q (q (w 0x1d3a02dc5d100b5 0x16a4249807b12ca 0x152c2a989ef11ce 0x1efc36886e50a76) (w 0x283474185cb0bae 0x101c0f2885d15e6 0xf1c35889790e66 0x2832071c9930e3e)) (q (w 0x14ec338807b1182 0x87437286e111ce 0x37ac3c389090d8a 0x16a438f87330bea) (w 0x36a44d541e58cde 0x7944a38b3d086e 0x22cc4168a5d108a 0x1d3c20e88b51156)))))) (q (q (q (q (q (w 0x19bc3ad845508ba 0x39546108e5b0b52 0x24a41e3871f01c6 0x1ccc4c98a1312f2) (w 0x38e35885db0c4e 0x38320f2c5330dc9 0xfde203885d15e6 0x10c02d85d101c5)) (q (w 0x38e3c889c080b7 0x174402d80431426 0x111e1358abc80b7 0x28344c6877f0739) (w 0x90a224c9ab12f2 0x17d40a8842d0b52 0x37240e4894713de 0x1dbc0c0812d07da))) (q (q (w 0x282c38e8e4706ce 0x10441ae8c608393 0x239c21981b287db 0x12660f681f9128e) (w 0x152c73e834b1139 0x1f403b89ef11ce 0x51c24c819300c6 0x25e41f689ab0892)) (q (w 0x1efc20885db1252 0x22ac56b88b50fb6 0x72448485ad0e9e 0x282c38e87911382) (w 0xfb639680431c8e 0x251c0848141031d 0x106620c8c5f1d16 0x1f447381f90325)))) (q (q (q (w 0x33bc37289ef0aa6 0x26ac22481470d9a 0x1274382870d0832 0xb1c16483410d72) (w 0x22ac3ed8ad707da 0x24242d6874f116a 0x172c2eb87bf0392 0x1cb42ed892912f2)) (q (w 0x2704505871d1c8e 0x10c509805b0f22 0x24240968c508393 0x27040e483d1077a) (w 0x25e4509805b0f22 0x124c03741c98086 0x51c338853b141a 0x1b444d586e10dca))) (q (q (w 0x95424c82d31922 0x242403e830107a2 0x1d9c2eb87bf180e 0x16a4337870d0e22) (w 0x39546108e5b030e 0x189c2ed89290822 0x25e40e480e30d62 0x16e02d80431426)) (q (w 0x5442fa842d0485 0xfb62d68de88393 0x10662fa81ed149d 0x19b411d84750c59) (w 0x16e2e8805a8893 0x30a24cc6931cdd 0x722061c5ad0e5a 0x14ac75344d18766))))) (q (q (q (q (w 0x9e46dd8ab70642 0x1b441638347170e 0x16a424c89ee8a57 0x2a3c29589ab09a2) (w 0xb1c16686d10066 0x1efc1a38a0b0e3a 0x251c4c985d70b96 0x39044f740338676)) (q (w 0x282c32d8669151e 0x16245ff8abc8933 0x14ae2498a3d15ae 0x20fc24989bb0991) (w 0x7044dc44c98a56 0x132429d86e50d8a 0x2ab20e0c5f50e5a 0x27bc0e08e99032e))) (q (q (w 0x1c3c388875b01ae 0x248c3bd8a0d0e0a 0x160426889ab1bb2 0x107419d89470e3a) (w 0x35e1a3845d156e 0x390427189e70dcd 0x27bc349809b0a96 0xcc42e80d70b52)) (q (w 0x172c3df84991416 0xce4c983470bae 0x26ac33f87811b51 0x98c13e8279141a) (w 0x1b4421c80d30642 0x309c6c340d7868e 0x20b41e481471b52 0x1cb42d68d7d116a)))) (q (q (q (w 0x70464989aa8383 0x20b456b80d710ba 0x37ac45a88ab128e 0x24242d681131afa) (w 0x1c7439689930066 0x12642ed89291416 0xd1c2eb85cb0f7e 0xefc0e440338086)) (q (w 0x251c4ae85ad1356 0x4041d48ab71212 0x1efc24c80330822 0x16c1a385cb0bae) (w 0x10c5098a0b0e3a 0x35e2a584e28067 0x10c509803301c5 0x172c2eb87be8067))) (w 0x383 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(16,11274756136),(17,515044718053547161499015979150),(23,108313439338637),(25,1139547060469235799),(32,68915449876284992429301785),(33,16979337303),(35,105564391350312),(37,129659876868988179732037639),(45,139104865288279),(51,1139547610291798184),(53,732891938021731965830582026247),(54,15620214017937585642841472216059789332),(55,17281748995341499459411999600389832712),(63,178283314408939000453610389508),(64,720660063086321799),(70,815239503753126021),(72,936859236700397701),(85,118210789040263),(86,2150158270771006118234128973406212),(87,1026936177184374916),(89,15099961385),(97,36573216047056474777821209),(99,6247608631146257103082712321138729),(104,67103020661321796974485639),(107,1044948926493933704),(108,2089338279360887753965761592606728),(112,9297978755151536250903),(113,123158188204128),(116,26599578012717785949642777),(117,53198824209243672341971077),(118,1785000614852978234564148115701768),(122,1072087207587529462419015770153),(123,1785012994253371088366897375420424),(126,1135011022027219100),(128,1008912431551160473),(130,116010960257179),(140,136901412061238),(143,125357748822163),(146,869294245831483545),(157,2393557092557860778727296989298707),(162,160630559239934251580816217814850313961494),(170,9297875169613139968124),(175,869295345141801113),(180,76473118316730334515224745),(183,9297983259302731743356),(188,905329640121639065),(189,136901277958196),(195,139103590383803),(196,8781695141208258961583),(204,3449191),(206,1040432131183132807),(216,389329884951174371177438964367626783047694),(217,869299194304913553),(221,232759326963731765112273805343),(224,139103254986848),(226,3547423),(228,299616552193149982702964236319),(233,936859236700430472),(237,869298093719552159),(240,69218419579299602711494788),(242,1062972121566273712),(251,123709957939360),(255,17281748958197857044670104453683265544),(256,17281748958198159534392938140816015377),(257,693275741697817789794676277265),(258,1022566885453503851782761398297),(268,869295345208893585),(276,3434472669206286910189872893732426283600625668),(277,106113609998385),(278,16711868585),(279,1040449724912705683),(289,20106926453280817346578104861594148886),(290,49187358565167906968323662714765377540),(310,160630559239934251580816217814849508548630),(313,10846928735012546469894),(314,2454421654342791547861161648398358),(315,10847144912193109417990),(329,31133566376633007601950749),(331,139104999669933),(332,2040039),(334,1116976274297233449),(335,1139547607070474304),(336,32644797613768524266119209),(337,136901277696052),(338,20106967032958327989299375140134764566),(340,5679314875989667099701046549880849),(344,16711983305),(346,1032474637598514405937420509204),(354,1769972931565568044),(357,1108003719927357575),(359,106113409425558),(360,11437445230550093045801),(361,12483674284),(366,107598678058756990325727277),(367,846776247694762153),(368,3800484172986658979881),(369,126034501461787381667758092),(374,105015575683230),(382,886458763716739079472035536943),(383,1013416030843011231),(384,71335072983965762309210276),(386,86441664302022468498087962),(387,8376927355219875934825392908984358),(390,128452426897000134244352014),(392,105015844151468),(393,968373437633560709),(402,14610298719827592028177),(403,732891939054790170753278222344),(407,32038895664264827462058000),(412,7674633752569565028488),(415,106115355779217),(417,1139538263033618577),(420,110512261349521),(422,135802303979684),(425,11474370266437979136041),(429,14646976032994075500562),(437,11363464596172608667668),(441,1139547607875887272),(442,1135026966690889852),(452,9076798001593969991833),(454,11437260579666835849238),(458,819741999438700567),(462,299612623073582792313586130969),(463,905331838540906661),(464,104465886920854),(470,76471679385118692879810695),(483,92367097372725),(486,103366958029716727928602697),(493,93089354384378223936118804),(494,126035017979635242799349786),(499,1967626490881175717851449484615705),(502,20106967047813607870283999146502463508),(507,9335115465172194959549),(517,9113718503640625643673),(521,106115557081245),(524,19607898005298982353461693016292114452),(531,106115154485408),(537,106115691282591),(541,105015642783903),(543,864796144500588702),(546,123709957873809),(547,108202661339699891323461673),(548,107598678045244540498288645),(559,1491011),(560,2804229396311583113222),(563,548888),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(571,6247232240250835160568904196268059),(572,1459208065542299652),(573,1459221259950268420),(576,8560226111637156855941),(579,8560320698774204096645),(582,1026932878649892996),(590,1139548157161939118),(591,3813588059175547798050338205386086438236397572),(601,103367511454560235886788630),(602,963883583378350214),(603,1035941177416278150),(604,1035945575462789254),(605,1035945575865442438),(608,7261835529744121302002566739337220),(613,139103590490260),(627,15053020595190753755202),(629,112709740839044),(630,71335183677961894102401192),(631,113809252466820),(633,1062975421308764293),(634,120406322233476),(635,103367511432038939214929939),(636,1040437629076996246),(637,139104865599608),(640,15827792847988184350732),(647,127007486189734),(649,609133602644441514852582883474),(654,108203214755541699263078479),(655,93091014604860055328292869),(656,9150485859658302169097),(657,69520245214845237038596230),(664,92362802389045),(672,126035128835749417312296977),(675,262472305868950137102397882384),(682,1013429776953188485),(685,14905446626656480772125),(695,732891939128536606404528775175),(701,1117002664724062233),(708,12617996333166656798742),(711,15237433991633413128214),(713,386578382675321619935310031556661039235089),(714,13208413748962578186278),(716,122060220711062),(719,693273020434019437374643249160),(727,15100870713),(731,963857191877664901),(732,15385147559110341443610),(738,1139536613296578748),(752,732891939128536614101445804040),(753,540425225560827177691266369660657659428868),(765,9150598493085333971064),(771,40877614981350712287078843122203680841),(773,1071984270166769830),(776,93091014604860055328366597),(777,8412697197792869286036),(778,16711590041),(786,15436906723),(792,1049450876786745509),(793,1121506268646277172),(797,711652309847171095),(805,732891938021731965830582009881),(809,109963310866579),(811,13208364209366676987945),(831,13208413752811003355174),(836,136901345738905),(843,16783471058410490938723294546621571094),(846,13134604256868827963428),(847,93091014622876103306788905),(848,402943173672859391873706653453362273501189),(849,465557787926222720482502222486873475063830),(850,118208238657683),(854,32947139744644019507281964),(855,1639378441399271468),(862,9335097462319832735945),(863,626467786025566774630070681732),(864,8449626711987856973988),(865,1135037413527748780),(869,1648378493358686254),(873,74357461319989076585472166),(874,131407076245678),(881,1071984268623061157),(889,1906764406486890619787100750528520),(897,1022566885453503851782761398294),(934,13208413748962577801223),(943,1071980419862626473),(946,136902083084342),(950,138555311210682),(973,93695846625190879177261078),(975,1751936540138848260),(976,11437233557518174904345),(977,1769950938648330244),(978,1787965337157812228),(979,2109620692288900960889202582781972),(980,1751958533056086060),(981,1823994134176776196),(982,1842008532686258180),(983,7785431306752970793092),(984,100615985537171),(986,2089320948503085798942478038278166),(987,3514653),(988,3547445),(989,84931392511760914035556374),(990,14499618272979467206722),(991,1008926177124515936),(992,9076662876011016405140),(995,136899398647832),(996,3481873),(997,3547409),(998,107599010100150317097787465),(999,2040009),(1002,2924825),(1004,3514649),(1005,3547417),(1008,3416349),(1010,1134991228737126452),(1011,3547421),(1012,3383583),(1013,127008492937417),(1014,3514655),(1018,3252519),(1019,252559716987521837668862312452),(1023,3481897),(1025,3547433),(1026,14942340130748496445506),(1027,122060220457095),(1028,309521885896220999687650746397),(1030,1842030525603495980),(1031,126035018231867610875183154),(1032,3252549),(1034,93696104726487173115076646),(1036,2531609),(1037,968374535467376775),(1040,122060220211335),(1041,2924855),(1043,3137847),(1046,3547447),(1049,981897982156013608),(1050,1026900988382969956),(1051,900800198816596040),(1053,2941239),(1054,262472003526792244406432153644),(1056,900803498021822473),(1057,3481929),(1058,3514697),(1060,864771401797632064),(1061,1134987379439861884),(1062,14610298737421724516418),(1063,963850593599782998),(1064,819735405523927094),(1065,1035908187637710950),(1066,684627416702812184),(1067,1040453574143393993),(1068,1116992766971650089),(1070,139101174472878),(1072,15643230826159879274527),(1074,135800424702085),(1075,1008886589873487968),(1076,1121524412534521910),(1077,981897982156111924),(1081,3514721),(1082,1040455223679312073),(1085,13872496534515737878569),(1086,106115489857695),(1087,3481957),(1090,106115020202144),(1092,9076870068535266418886),(1096,1013420428419661977),(1098,269902968788186869195566759980),(1099,4575283464424686755886),(1102,4422080338314117699579800034803847),(1103,1040449725382860936),(1104,11437373169657520111647),(1105,124826092412252981700476978),(1106,1032473428561865710277509947433),(1108,3434472669205577010997255577311419464090288134),(1111,7896021713497137275014),(1115,125908041670792),(1116,125909182521480),(1118,3416445),(1119,8412530547011919970441),(1122,9076811512392852299974),(1123,1117012568181407864),(1126,1035950523265114246),(1136,1031448023215964293),(1142,2150098843603716468584700197396484),(1147,127005338443912),(1152,36573991003988746660413476),(1153,8560329705973257527462),(1164,103366404595866019574505497),(1178,8560158541147924627616),(1183,2039977),(1184,711649014467035166),(1190,2150190453584401461496005454520324),(1193,1022571721747150195846537592854),(1194,2353014560199572512209739983388680),(1195,136354877857879),(1196,1035953269896061033),(1198,9334921801040758481065),(1199,13134545706772720951337),(1200,14942159953224739758086),(1201,36573806527533662142373929),(1203,2454463747326441678224943078383636),(1204,108202919607636519910301769),(1216,17613609726801645310645872814238875652),(1229,14647106653327127003140),(1233,125908511482057),(1234,1031423831812767891),(1252,15089828501747556081668),(1256,74357424376962982666748038),(1258,1013420430365892744),(1260,3969690553638714945877731433676775144420655140),(1262,129757943029936),(1263,65969876167093161339265914265216925700),(1264,70126184003803232857030790),(1265,138553766912117),(1267,131407076188334),(1282,1108009217820975254),(1288,1071986468787191953),(1293,76169447826614099730939934),(1297,1040455222471213252),(1301,14905446623357811671084),(1303,76169742915970285777748092),(1306,1107989974220185750),(1307,3416421),(1309,11363739315200122454036),(1310,3383639),(1313,3383607),(1314,1785005566613209172068741805162504),(1315,19607897943394122334570776875350802452),(1316,272378244514564321168350371862),(1317,9298185943824139755625),(1318,103668635803040358059900936),(1320,19608019699756604890786126845876289553),(1321,5679292592766211999118377204523028),(1322,12617996333166656643094),(1323,93696104730989123407880214),(1324,93694961032856553415680031),(1325,103366241026201),(1326,3383679),(1327,16712007895),(1328,16711868617),(1329,1013428127551529110),(1330,115462211010693),(1331,115462211281029),(1332,762606125262424593148619759641),(1333,9297884160865784561694),(1334,869282149525799048),(1335,108203214782563847118823494),(1336,9150310206077084893214),(1337,869283249036984350),(1338,5645379301272462032926),(1340,9335065917328211706009),(1342,2548021),(1343,36572293687334791633207316),(1344,16711753897),(1346,1139536614974365892),(1347,12654903335411560087584),(1348,59156893081820205970799290523020591109),(1349,1040449725517078678),(1350,999917328266420359),(1351,8486529217774857560160),(1352,135802303979668),(1353,106115355779241),(1354,93696104703966975552249871),(1355,106115489931424),(1356,106115489980583),(1357,1013428127618302111),(1358,819739254820618292),(1359,1116976830227611700),(1360,139104060145843),(1361,16712007863),(1362,262470492037476332793191841836),(1363,2040023),(1364,136902620135496),(1365,109959216545864),(1367,2039991),(1368,12617949331),(1369,1040442026653720711),(1370,103367511418528140332621849),(1371,106115624304809),(1372,968384434159108228),(1373,3088693),(1374,13208332683068834390054),(1375,881448370657337264746679836677),(1376,1044947826982305928),(1377,105015844151461),(1378,3416373),(1379,1116972980930379896),(1381,9076766473647195152519),(1382,855784546259771542),(1383,84629271876933285769805832),(1384,7895931627206777421888),(1386,12618036865012607475737),(1387,3383655),(1388,2941285),(1389,87971199090823),(1390,107900983300638041969311782),(1391,1819512527466643500),(1392,1062977069167222960),(1394,1071984268623323333),(1395,106115020087441),(1396,8412530547011919970436),(1397,1013430327111630998),(1398,106115624149152),(1400,968374537145335958),(1401,12953534641),(1402,905329639316308121),(1403,1139516820409262233),(1404,389300641935207681905832873525591345864708),(1405,125908175454341),(1406,135254830145686),(1407,2231322579063310946018978504687638),(1408,118207768846472),(1409,10957636226550998532116),(1410,1044961022799585444),(1412,2892105),(1413,129659360333134167904780296),(1414,1783483730447679532),(1415,9076843046387410083975),(1416,7379566923722537549840),(1417,93091568025198314727579684),(1418,100617461989524),(1420,93696104730989123407880230),(1421,3514711),(1423,732891939054749636707565772838),(1424,2352974934330993490893130210467860),(1426,106115154313373),(1429,9298230997419579539660),(1430,1906764406487333341657515841339414),(1431,106114684543133),(1432,89464975227449398050234376),(1433,9298230997419579277484),(1434,812119194395110487953636663321),(1435,693275741697817789794676293649),(1436,103366375415972),(1438,869283245211238424),(1439,125359358943332),(1440,812120101089475198925517692953),(1441,106115557138606),(1442,93392766444406249623814152),(1443,46524764892705826080664320922651525126),(1444,118210789040275),(1445,99517749108884),(1447,756683907134595081),(1448,9335097462319832473769),(1449,93695551328666361425813529),(1450,846786653651262990050518048787),(1452,1785067471473744751977227037753366),(1453,7121298999746992791697),(1454,3088695),(1455,3449113),(1456,9224227824150620070042),(1457,84931318724783519685705748),(1458,4683326650489069007793946632492502229574647825),(1459,1044961022799282309),(1460,693273020434118520414937350149),(1461,732891031327367257607480066056),(1462,869298094457749649),(1463,10367340402996542652436),(1464,732891031327367257607480066073),(1466,1126035161940942995),(1467,74357498236005667501957255),(1469,1013416029299212421),(1470,87971199107093),(1471,905316444572688532),(1473,93998262389909286474366996),(1474,14430011540),(1475,1139516820879122592),(1476,130857454641328),(1477,7047444454062500708488),(1478,89765988985562362099695624),(1479,1026918033095172228),(1480,103366241173637),(1481,9224480049372071608498),(1482,103366958002694580072947734),(1483,135254360244374),(1484,869299193835159697),(1485,2040037),(1486,3481959),(1487,123709488226464),(1489,6957158679337665959704388629356582),(1490,9150490368207477612664),(1491,1026924081684324520),(1492,9076667379610442629270),(1493,217894373905014535678849130504),(1494,869298644079460476),(1495,89464347826474012186419205),(1496,1130538760830238870),(1498,812120101089506725772176728081),(1499,9150553435095270719608),(1500,2089338279360887753966861708214294),(1501,110513066672275),(1502,7932901679850289528979),(1503,968389931113570457),(1504,136905708314825),(1505,14094388899703167893566),(1506,109413554888838),(1507,933433389199257004003780124697),(1508,9076667379610442522774),(1509,1013416030843027613),(1510,11437373172956122243091),(1511,1044961022799421613),(1512,9076694401208206639236),(1513,108203214755541698256355366),(1514,815249399827603589),(1515,1117012568382709880),(1516,11437373169657520111635),(1517,124825391300854247923982358),(1518,1062977069301235887),(1519,136352327770232),(1520,1135024764445753439),(1521,886400735277397602011667947561),(1522,139104864895072),(1523,99517749035161),(1524,7674777890300112208007),(1525,138555109081185),(1526,3449189),(1527,3300651863796167059305211869282711465090924548),(1528,129757876101284),(1529,9150589481488032718968),(1530,123709957988512),(1532,9335169512214403211384),(1533,1008926177124515961),(1534,386578382675346380550001040468561434411025),(1536,87971199107205),(1537,115458654150789),(1538,8043748802220925706372),(1539,103366241173657),(1540,869299193432563872),(1541,3137817),(1544,106115490046112),(1545,1040435979809603759),(1546,138548666638360),(1547,103366240837765),(1548,7121289989798958989471),(1549,693273021061321334668216442902),(1550,68009752068147399820951688),(1551,1013416029299327124),(1552,139105000005820),(1553,115461875736729),(1554,767558489956262898957153460249),(1556,968387732626989206),(1557,108202698242201285109932073),(1558,1031423832416747653),(1559,1071982620496699568),(1560,124806717800596),(1561,118210654806169),(1562,1108016912255041711),(1563,84629862033119411643269140),(1564,124825944730198607066185750),(1565,28317776302989068642133190450579977017154502541316),(1566,1107986125795221654),(1567,136354542354552),(1568,9150553421901131186296),(1569,108203214782563847118823462),(1570,138552827191382),(1571,10957829906074121445417),(1572,1013416029299310728),(1573,103366375415956),(1574,122060220588191),(1575,118210990350469),(1577,9298127387684947132540),(1578,609136625549358428175966994566),(1579,767558489734897463724165423142),(1580,74357424264358147099312296),(1581,3813588059840100953665745196412329075820142596),(1582,869298644079050780),(1583,1139516820879220884),(1585,113944505377854945593819144),(1586,20106967047813607907177487843408920584),(1587,107598678076773038438522948),(1588,8560081978854747472005),(1589,1139516820879220900),(1590,1044949476249747589),(1591,812120101089506725772310945817),(1592,108312969494662),(1593,9335119979764321132676),(1595,732891939054749633958316810245),(1597,9297974246605583335548),(1599,84930876002923001273434120),(1600,16913006713),(1601,138551350992993),(1602,767558489734897463723427094553),(1603,9298167939327006572692),(1604,7637744768021773295756),(1605,115461875736723),(1606,1044962122311065775),(1607,981902380337037398),(1608,869298094457880751),(1609,869298094457880735),(1610,74961592138865116760277112),(1612,74961333834901890245099640),(1614,16644571233),(1615,136353804632183),(1617,812120101569158100485777981445),(1618,106115154485405),(1619,16913490106),(1620,999917328266616967),(1621,1040453574142902404),(1622,7674633752569565028492),(1623,117660629868630),(1624,1117002665260949529),(1626,7895918079571503816727),(1627,9335165015761937146024),(1628,125908511432852),(1629,1108007568553951303),(1630,262470492037476332793527459884),(1632,1062977070509400240),(1634,16712122597),(1635,87971198992517),(1636,905323041642455173),(1637,1013431975842226336),(1638,1013423729102028959),(1639,887312492832915590),(1640,1044961021591658672),(1641,87971199107219),(1642,1035950524204638342),(1643,1139536613296603300),(1645,139101174423712),(1646,266401423530833523479219857332663364526229284976967724),(1647,107764287692953),(1648,815239503753060485),(1649,138549739921448),(1650,2231322579063310946033274303594518),(1651,136354542714920),(1652,693273020434118520415205924886),(1655,1108012517094449353),(1656,1044945627757215877),(1657,1107989974220185766),(1658,869282149525799060),(1659,9150634525732254580777),(1661,1040449725517054102),(1662,125907571515539),(1663,123160269275294),(1664,70126147164355531113824388),(1665,125908175888532),(1667,1013431975841890449),(1669,136354475253856),(1670,1108003719927685270),(1671,93696104730988573517668377),(1672,14094540948),(1673,11437512780696078508057),(1674,138555109933152),(1675,135254830145734),(1676,1108007568553951367),(1677,999917328669024391),(1678,999917328669073543),(1679,19608019637851744244579809760379093014),(1680,9335083949869669785764),(1681,693273021061321329719944331281),(1683,8560081976655523029127),(1684,113643491687314119574593577),(1685,8560329692229227577479),(1686,1013428127148531847),(1687,93091568025198314727579668),(1688,1062977069368484009),(1689,968373436022988947),(1690,8412679160296561352741),(1691,127008023060630),(1692,138553498476640),(1693,125907571474579),(1694,8560329696078257004740),(1695,93998484012079937745469490),(1696,1013431975909269657),(1697,89466672332408328712167432),(1698,1108007568822427798),(1699,84122706968709),(1700,122060220588185),(1701,136899398795288),(1702,70126147096801536703266948),(1703,1044958822098567304),(1704,905324141154082951),(1705,9298059812248247607377),(1706,7932955736241568268438),(1707,1108010315185176726),(1708,16712122569),(1709,1139516820879220889),(1711,1031424932129874068),(1712,12618117935304398225478),(1713,1031430430090764457),(1714,68627683121560512525266279196591964182),(1715,1040435979809603750),(1716,72241878047169870420320452),(1717,589329584920792349826102902918),(1719,129757942767783),(1721,9335174033409303806120),(1722,11437508280944943357974),(1724,135802840621203),(1725,9298172442926567202940),(1726,113643491687322916674248729),(1728,1022566885453503855081363529753),(1729,693273020434118519865450110998),(1730,1139540463332106397),(1731,20106967047813607907177487843408920596),(1732,122060220588179),(1733,255046176938117856474140295190),(1734,13872496536165005320245),(1735,93091014604860055328464916),(1736,9076766473646994022553),(1737,1044931881915957381),(1738,1121523862712123545),(1739,711654505246302225),(1740,299612924825269208975067521044),(1741,869295345141883030),(1742,100617462030469),(1743,693273020434010430175254290440),(1744,68915449876284992362192921),(1745,92362802372633),(1746,7932924198398115102855),(1748,11437373172956055117849),(1751,12617969311018800898073),(1752,116010624778388),(1754,76167972019532010070442038),(1755,129757876101316),(1756,693273021577830168732083888135),(1757,106115691372716),(1758,8560104498502420471974),(1759,556767253001527639625914131648641593843741),(1760,16712122537),(1761,1013416031782568089),(1762,732891939054749636707565772808),(1763,869283249036984348),(1765,87971199082632),(1767,262474421489161483201370275844),(1768,1035947774888738918),(1769,1013416031178530975),(1771,70126147015732895187017888),(1773,1139516820744904864),(1774,107598678076772488547999780),(1775,107598678058758090038738980),(1776,1062973220607885481),(1777,12483698857),(1778,693273021577830175329086578713),(1779,7121262956101197283358),(1781,299616552193145460409961259033),(1782,8302039248048468779060),(1783,107603142224867673034735652),(1784,1040435979809603753),(1785,67706967156864590407270454),(1786,569520428044771572128929030313),(1787,8449514115399096279176),(1788,574473093752453557095543177385),(1789,123155503849496),(1790,113647291869733835095343157),(1791,1076486768806142126),(1792,93091568025199964062130196),(1793,1107986125795016852),(1794,9150301217023463555192),(1795,9076843046387410395302),(1796,693273021577830176428665282580),(1798,1062963875161702575),(1799,9150337241971252297848),(1800,9297920205609078169724),(1801,1035937327917416615),(1802,846776247426293908),(1803,1013416030842953887),(1804,74962182511230070920511590),(1805,12654993389809773764630),(1806,15237537560129110990870),(1808,1112516666678870180),(1812,136904834859108),(1813,1139516820879040657),(1815,609136019684333936175377432744),(1817,11363739317949035880468),(1818,93392766444402401131790344),(1820,8301904120267162320926),(1821,136901277843508),(1822,851279296895164548),(1823,1139547607807819828),(1824,1044962121036144816),(1825,74357498236005667501695111),(1828,1040435980078080166),(1829,8560158547195238596744),(1833,76472823137299957770125408),(1835,58337386136381010359820311),(1837,1139536612759666865),(1838,123708011634845),(1839,128108607766600),(1840,9076653868810755031091),(1842,76473819464163364680687788),(1843,68623464320935181372710996273331904516),(1844,695750715082163462507994734617),(1845,762606125262424593148619890729),(1847,1044948926493753519),(1849,11400551742402673942569),(1850,8621046651157975999391358970568708),(1851,11437373169657520234527),(1852,69121965406459675224003245069211983910),(1855,846786653983331404975054176263),(1856,13208945173718607781929),(1857,8486511172590022500448),(1858,8486529178192438960152),(1859,124809201172684),(1862,68009715161141307633746065),(1863,127008962584740),(1866,125908712800453),(1867,93696104703966975753576489),(1868,1008890439170834528),(1870,262463237855265752723526688774),(1871,26587663495781122234436587527891918884),(1872,93091014622876103441031209),(1879,93997782959210404992327709),(1881,1071986468653228208),(1882,2454389457624683023001919437324308),(1883,11363865452274042462261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677564 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d446f18bdd05a5 0x1a1c358870d0ed2 0xd1c5ee885c8677 0xcec61080e30753) (w 0xcc35886870382 0xce02d80431426 0x38ca02dc1f91a45 0x16a448244998226)) (q (w 0x17d40dd44c98b5a 0xce2e880328377 0x13461e686fd12d1 0x9ac136c14704d9) (w 0x9ac249826c8a57 0x160e07d81328a87 0x28322f4cb831b51 0x2abc4d5462f8532))) (q (q (w 0x3d444784468cb3 0x1a2414c8993141a 0x10c4bc83b50066 0x264c6df8a0c81eb) (w 0x24fc344829912f2 0x1cec46988d113ae 0x44c5b18a52876b 0x264c39283510472)) (q (w 0x16ac4bc829f0776 0x282c1da8909127e 0x1d2c3b7879d0cb2 0x3d21dac0430066) (w 0xe4207ac033127e 0x1c042b58473197a 0x182c2478919166a 0x210c33b86cd064e)))) (q (q (q (w 0x28345218a3d0ffe 0x98c13587d10fae 0xcc03e81ff0326 0x1cec28b8a0f13ae) (w 0x24240a383b70b56 0x25e2193c04301ea 0x24240fd8327127e 0x24a40e0803301ea)) (q (w 0xed432c80430bb6 0x176c4948a0b0066 0x3d602189ef0086 0x308214fc29f00cd) (w 0x70414f833b0752 0xa7e34186b11382 0x51c0ff826b0c5d 0x26ac2d581fb00fa))) (q (q (w 0x19c3448aa31212 0x27bc4bc85db1252 0xcc07a829f0d06 0x10e019893f0086) (w 0x19e39b83bb0a55 0x10a07ac5db1251 0xca021c0330f9e 0xce021865b0eb2)) (q (w 0x1b92021cb9d10c1 0x174401941ff8daa 0x153c300861c8067 0x16ac39d8542853f) (w 0x28f424786a2864f 0x98c3e8860b1486 0x51c39d8a450326 0xc9e33383268677))))) (q (q (q (q (w 0x31a1d4c33710b9 0x88444840c79ce6 0x14ae3538ddc876b 0x1efa2a1c6791c81) (w 0xbc4011462f88fa 0x7f4704467d81de 0x118c23285868d47 0x3c2378d2088c7)) (q (w 0x172c00680091d2a 0x337c60344658bae 0x277c0a585e28db7 0x178e03889c88297) (w 0x2a2237bc55b06dd 0x51c67446fb822e 0x45408687ac8e93 0x1a3424184de821b))) (q (q (w 0x2da41208abe8ea7 0x10444ae8ab68483 0x141c28186348eb7 0x1c0c32085888a07) (w 0x11bc31a4507947a 0x3c74a8009001a 0x1b842e585050a52 0x14a635883471a62)) (q (w 0x3922320c00908d9 0x2d023cece4b0862 0x38e44b747b38926 0x139402984da8f8b) (w 0x51c1df818e8fdf 0x44c6c347fd8b5a 0x155c004480b8792 0x1cc65148318a96)))) (q (q (q (w 0x211e2b68b549087 0x2b5c4a9838b0c91 0x19260f681928717 0x10c45b0485f8282) (w 0x21c61a28b5a90db 0x222e140874519e5 0x30b2279c25909e5 0x2546a348918262)) (q (w 0x229e631874e9133 0x1a72444c6cd1111 0x198411c8a6f15b2 0x260234dc69b0e4a) (w 0x6b41ee469d84ca 0x287c45c89fa87bb 0x1bf42c348c1942a 0x344a28dc51d0a36))) (q (q (w 0x100c579451d8e6a 0x221443e82ff0b0f 0x234e18a8c0891a3 0x23f246ac13f1b0d) (w 0x229a46dc3c90766 0x16ba46ec07703f2 0x17c1d548eb9b26 0x243e557857a91e7)) (q (w 0x106639981410831 0x165a488c71f1bd5 0xbec15749178942 0xabe11c807d16d6) (w 0xbee2268acd10b9 0xaea48ec52f0dc9 0x1bd4118880b0cb6 0x1f4c562836f06d6)))))) (q (q (q (q (q (w 0x245a37ac3c9031e 0x31b4236480b8bfa 0x12844058ca91b12 0x245e2fe87470a92) (w 0x365c46b8d8311b1 0x1d3c45a87db1b0e 0x24862fe8cca91b3 0x36422cfc0770b3d)) (q (w 0x2d7458c49238e8e 0x255611c895492b7 0x2ec24aec5fd1a0d 0x140bb49658e0a) (w 0x25ce0198bea92d3 0x26060ba816d08d1 0x63a24cc3ff0931 0x9b24c4c193002a))) (q (q (w 0x9b639d82710936 0x3c211fc23f0c55 0x16f42ee498b8446 0x1054219498d8afe) (w 0x26c61fe8e6a9333 0x2d9a4d9c7171a21 0x191a4dcc2591862 0x1d340c9803d007e)) (q (w 0x1c2c38b8596807b 0x1d366ab8b0e807f 0x2bca4ddc2151649 0x316422d89c986c6) (w 0x15ac2f683cc93b7 0x17a61a885e8879b 0x34024efcb431c29 0x20ec22349eb8d06)))) (q (q (q (w 0x167250cc2d113ef 0x1d1c0b38d49119a 0x19943a748cd8ae2 0x28ce553884e9443) (w 0x295a51ccaaf10a1 0x39d440e4a3f8766 0x2a6a520c351102e 0x17f468b4a4f8426)) (q (w 0x5cc21b83aa94af 0x17fc6264a778e8e 0xd745a1837c94f7 0x2ab61e880409507) (w 0x346300820d01a1 0x346255fc5fd1a31 0xcc5184ac98bf2 0xae2569c78d159b))) (q (q (w 0x4ac2bf4ad984fe 0x21c049884e95c7 0x2f346d4800295df 0x15fa001c38508be) (w 0xe0c318cd110c62 0x2c3e2568888960f 0x333207bc1fb01ed 0x120c6a64b178426)) (q (w 0x2c8e3a08cc4963b 0x340a593c6b30c69 0x180c6a24b1d963a 0x9ac24981449653) (w 0x1eec0c941458e76 0x1a8a034c06904e2 0xc42bf46a38b4e 0x1a1c29447bb806a))))) (q (q (q (q (w 0x14bc29985988a53 0x178603e85e09677 0x97a5a0ce4318a9 0x12b4462425f8f76) (w 0x171c00447bb8e86 0x1f42da88a6918b 0x2d462da8d7c969b 0x1e9a5aac6c31bc1)) (q (w 0x188c4814b578c42 0x44c1ff836a96b7 0x2d8e2ba8c8a96c3 0x15fa5b9cd6b0dcd) (w 0x19bc3254b798aea 0x11ee27e847a9703 0x35125abc23916ad 0x16c460d4b838bf2))) (q (q (w 0x2ec61a382ba9743 0x2b72571c48515c5 0x1984310895f04d6 0x2b7423a8a4095bb) (w 0x2b7639c83510d3e 0x16425d9c68314bd 0x21845d18b9d17a6 0x16bc4c2826b0cce)) (q (w 0x124c0a885f50e66 0x1086210893f10c3 0x10845e9c299144d 0x26da210c5d113f6) (w 0x17442108bdd955e 0x8344e689510f9e 0x287a210c5d10442 0x289c13580d91736)))) (q (q (q (w 0x26144fd87550e7a 0x212c70880890b5e 0x3004031811d0fca 0x174421081a50342) (w 0x3abc1588a1e8843 0x2614430839113f6 0x10b41a887350b5e 0x5744a8893f10c3)) (q (w 0x1cf42108a27026a 0x1f9455387551412 0x24cc095811d1096 0x28220aec5d1024e) (w 0x287c51389851432 0xa6449f8aa713f6 0x107c2e887cf1736 0x267a3f2c5d117ba))) (q (q (w 0x18562e887e50c2a 0xdfc4a88861133d 0x2bc31881570d16 0x4d449984d908d2) (w 0x289c2e98c4915b6 0x1cf40ae84210afe 0x26dc43287090e16 0x1d6411087551412)) (q (w 0x18544e68aa7155e 0x1aec57041578ba2 0x10862d587b282bb 0x177226cc15b0b39) (w 0x2230ac4e909e2 0x21aa39ecc050942 0x37b430e854f0b8e 0x267a3d9c20d0b9e))))))) (q (q (q (q (q (q (w 0xc7c06d47e58066 0xc7e1ef844081b7 0x9ac45089f71c75 0x264455789870166) (w 0x265414c8997154e 0x24e449f896b1736 0x15b469f47b38f66 0xb4a2b6c35917b2)) (q (w 0x1cf42ce4861863a 0x15c42eb8afd0c06 0x14099486b82e6 0x5ee3f2817a9273) (w 0x2d4a3f2c1ed1755 0xc9c151435386a6 0x1a3c4b585af131e 0x265c3d988fb0d22))) (q (q (w 0xa8e3ac8aa71322 0x1ba437382f310c1 0x2c245da47b387be 0x104c22c48618c2e) (w 0xd5e1ab869c91f7 0x5ea4b5c9c908a9 0x104a4c3c99d0f16 0x2cbc103887d066e)) (q (w 0x264c14c82a2840f 0x3342151c99d130e 0x217472d44138aae 0x1d0c5874987866e) (w 0x26463598db6931f 0x1d1c2d049959d2a 0x14dc06d499782e6 0xe263a3838881b7)))) (q (q (q (w 0x36da29bc7431a2d 0x21742e249c98d6a 0x83c064867c93ef 0x2543d74a19866a) (w 0x264e2e889928f5f 0x1dbc0bd878f1339 0x19c44c7417b9326 0x264e17880b6931f)) (q (w 0xe9a4cec4b119f5 0x2b863a3836502da 0x1d4e04584a50ea5 0x2132508c34b1421) (w 0x1e24151499b9336 0x300a0bdc17b133e 0x1d0c2cd42a38256 0x24e600589389613))) (q (q (w 0x146a536c16114d9 0xb9c18845198a32 0xcfc4c542e787be 0x241c08989268623) (w 0x11e600c84788a37 0x4de09b813d0f49 0x4f63a284ab16ed 0xa1c0c4831d0755)) (q (w 0x48c62541898e8a 0x1d142ba871907ca 0xe021f2c35d0c46 0x18dc1798b0f8246) (w 0x188c14382d304aa 0xe9a597c3e506ba 0x1d14597835d01f6 0x18dc1798380976b))))) (q (q (q (q (w 0x1d9c007463784aa 0x12d438c8ca70d7a 0xb4c0c4816d0206 0x19442978bb50c6e) (w 0x2c1f28b2f1206 0x6261ae86230e8a 0x15cc74a8b270019 0x1741d583eb0e32)) (q (w 0xb4c1ae864d096a 0x1d143118c8d179e 0x1e2456343e58d9a 0xa2c12c884b07d7) (w 0x18e45b384688c6f 0x1ac455186368c9b 0xf9432a828b0c9a 0x18d43a286230312))) (q (q (w 0x1954145864d18e2 0x1d140c4862307ca 0x11ac12c864c87cb 0x188c328864f0516) (w 0x136a31bc7450312 0x120c23586350dae 0x18dc1f2813d090e 0xfaa09ec1890c46)) (q (w 0x954732884b1546 0x1c640c4864d04b2 0x188c1ae813d0ae2 0x12c45bb41898e8a) (w 0x4f40c483e58e8a 0x16d44f6413d8c46 0x15ec50381898992 0x12c612a86c087d7)))) (q (q (q (w 0x36ec5a182551671 0x4f6338813c8993 0x18d20cec1750339 0x173449c46379d2a) (w 0x13ba326c5730afe 0x20ca32ac11d0256 0x272235ec5c70b9e 0x19e427046c18906)) (q (w 0x25724e4c46b08d2 0x44c6cf495d8446 0xaa61dd82a89547 0xe344c480490005) (w 0x20b40a38bc70ffa 0x231a001c8b50fb6 0xa32593c5c70b9e 0x14e43a28057062e))) (q (q (w 0x70202bc64f0c16 0x6041f541c18ba2 0xa861d782a0851b 0x3a3216fc40d05bd) (w 0x1cec27b43eb8422 0xc9e1dd832689ef 0x2f22327c1311371 0x19c444449b98e82)) (q (w 0x2b262bb8ac89113 0x1362209c6850825 0x10d426444d98af2 0x3de1e180f68993) (w 0x28821e1c3af1d2d 0x1c8c4d84a218e56 0x108633384209363 0x2e023d9c2e70f65)))))) (q (q (q (q (q (w 0x58c6d24b2f87a2 0xaa62d382a896ef 0x2922260c3510981 0x1c1473246c78d8e) (w 0x2e0639c8ba29493 0x294a5d1c2c71bf1 0xec43a44a538776 0x17a61d885e88e93)) (q (w 0x1462157c3c5055d 0xebc56e45198e6e 0x178633385e095bb 0x2d5a2b6c73b0ad9) (w 0xcac100473b8cc2 0xcae1e286968403 0xa921f6c72d07d9 0x1c9454442a58e72))) (q (q (w 0x52e231814a8d2f 0x1bea1c5c7390715 0x199c0a244638e4a 0x31e1d780c6828b) (w 0x164a034c14300d1 0x1c94120414383de 0x9061e488d883df 0x1bd201ec65d0079)) (q (w 0x198c51345938226 0x197450f46f593f6 0x2a4c6de46fb944e 0xa0444584311b76) (w 0x23666dd8df09117 0x2642544c22103ed 0x1994513499188fe 0x287c335898496af)))) (q (q (q (w 0x2b965728b2a976b 0x26125e4c54f0a71 0x21425ecc9fb0cde 0x248e235846d1246) (w 0x2fde505895f1419 0xdba5ffcaaf1359 0x300e1a883b10e46 0xa9a602cdbb0745)) (q (w 0xffc53442a798ae 0x5944334a698e46 0xf5c1c84c0982b6 0x4a41c143d787b2) (w 0x6400a87a687b3 0x311c58982ab1482 0x8e4310835104d6 0x662078456802b))) (q (q (w 0x35523d3c5051535 0xcc4994a4182ea 0x2c2e585881e9537 0x3712606c93f1309) (w 0x7ec4994c0f8cda 0x2f4e1938bd283f7 0x30360ab8915181a 0x306e2e385cf06e9)) (q (w 0x3034613caa71411 0x1302606c7cf13f6 0x4542604c2d973a 0x1ffc4128ac51b1e) (w 0xe4c618c829173a 0x2f766068bdc989b 0x27ea606c48b1709 0x278a628c5b514ce))))) (q (q (q (q (w 0x34ec25c4c559972 0x22444cf400b8016 0x24cc25281131096 0x171c2e9871706ea) (w 0x4242e7800b1a06 0x299c12c8db08017 0x120c5b1884b178a 0x267c3c18a3e8973)) (q (w 0x290c51e84b90b12 0x18c0298acf0fa2 0x1cdc31f800b1172 0x2f7451885ad028e) (w 0x1622005c48f1412 0x28f425cc9530f0a 0x1e163a788ab178e 0x123c00589e30df6))) (q (q (w 0x16b40a387370c7e 0x28245ee8a31077e 0x51c25c8bc68017 0x1bec3a788ab147a) (w 0x1cdc4f185ad0c7e 0x12e65ee8a31077e 0x2b7a5e3c5c71af5 0x16141c683070612)) (q (w 0xe741358657046a 0x275423889850c5a 0x31944b0806309ba 0x174c0f589331b0e) (w 0x51c4f48a2d0c3a 0x20b41368a1f0c42 0x2b5c4568a37116a 0x18fc37d874f1156)))) (q (q (q (w 0xefc39b89e30b5a 0x2f1c25c8bdd1462 0x2b94299837484db 0x261434984db08fa) (w 0x171c13685df073a 0x2f745188a1f178e 0x35ec34284da84db 0x2c13684830b8e)) (q (w 0x1794596400b9412 0x320a136c6ef0de2 0x2a4c15d43079762 0x93c34683068613) (w 0x9b4131826b130a 0x285438f89e3133e 0x93c6b1830884db 0x278c127899e860f))) (q (q (w 0x1e3c50a43098e3e 0x12e63438306873b 0x2cb638f89e3133e 0xfbc0f585931265) (w 0x1c7c22a845b0432 0x1e444e64219868a 0x23c07d884a8b27 0x2ec615c837f009e)) (q (w 0xd2422a8379015d 0xe845d8824f049a 0xd161d18709068a 0x164c1a28219133d) (w 0x28c41d081350b5a 0xe8c3a38a090e82 0x26c3298e108433 0xd2604b8c68868b)))))))) (q (q (q (q (q (q (q (w 0x28ba4cfc2510581 0x5646da4a2f812a 0x2f1e3c989cc9763 0x2f7450a8c578202) (w 0x30e63778c3898c3 0x318663085931461 0x318408083451891 0x1ed43678a26868b)) (q (w 0xc844db80e1077a 0x22402683a113f6 0x25442f385a500a2 0x212c67e80a08f6b) (w 0x2eb4228844d0f6a 0x261445f837d1122 0x8740d18c1f142a 0x21823dac1a10416))) (q (q (w 0x2244fd8bd91aa6 0xa8c611884b08e2 0x179c3da871706c2 0x87410588f112a2) (w 0x26140d081a303d6 0x1ed660f8a150b4a 0x22cc2c586ef0e9d 0x1641904c1f947a)) (q (w 0x16633882890c16 0x28c2144c3450f69 0xd1414487b58d12 0x278c5da81c88513) (w 0x26dc2418c61877a 0x16944c28c4b0db6 0xd1410589510f6a 0x36d236dc221142a)))) (q (q (q (w 0x26145338d0318c2 0xd145dd8a150b4a 0x17433c84ba98c3 0x13a428284dd09ca) (w 0x1c5c1bf839f131a 0x160436d840d18c2 0x82c4a887b50336 0x66e11083450512)) (q (w 0x15a4611847110c1 0x2f646a98a870b16 0x1cb42d2819b13f6 0x23c44a885e70f6a) (w 0x88410e820b142a 0x4d41a2898503d6 0x334077419b8512 0xe742e38e950aa2))) (q (q (w 0x2845b18335005e 0x22bc45f8bd51096 0xd141448581039e 0x296c2068bad15b6) (w 0x552017c19b034e 0x69c017895119c2 0x26da017c19b0512 0x2b6c42540cd9762)) (q (w 0x1ed20aacbbb1992 0xd140cd8155005e 0x1a243c88a30805f 0x3a7451d4155868a) (w 0x66e1d9871f1626 0x212c2b980311a05 0x13842a584ab06ea 0x3a3c67e8a2f09ca))))) (q (q (q (q (w 0xe72144c9910906 0x2e4a19acbd90abe 0xdd41b1876b0ae6 0x1d146468cef05a6) (w 0xd164c886c10c46 0x28542e38d3d06e9 0x120c4c883350f1e 0x289c5ec8bb50cb6)) (q (w 0x2d0219ac9850cca 0x129c3118d37068a 0x1fe415545e78e86 0x137c2ef80630e06) (w 0x152c366805704c6 0x171c1ce40578a1e 0x51c02b84df86ea 0x264411889150b5a))) (q (q (w 0x282474784830512 0xd144db83bd0bce 0x15e3118335130a 0x15c251899109bd) (w 0xa265d68b3880af 0xd160b2815b1095 0x282401781551399 0x6840d38ce1068a)) (q (w 0xbe50a85d3025a 0x28c401782211901 0x28c2017ca1517ba 0x315c01786890f1e) (w 0x36c2017c02f0c1e 0x55609682a3004e 0x2b621a2c35d15e1 0xef66cd884b009e)))) (q (q (q (w 0x1bac26fc5e50b15 0x1224258450f8dde 0xc261848b048963 0x6522f3c2810f39) (w 0x1b0a2f1c18f0bc6 0x36a17ac2f50a2a 0x145607780f3009a 0x2d1c2f1883908f1)) (q (w 0x3162360cdb908c2 0x25c24046db986a 0x1bae0128b848903 0x1c4c6a680271609) (w 0x1e763378c6e8ed7 0x267a1c4cbbf0711 0x5042c447b5812e 0x1e40f98c6490c3))) (q (q (w 0x22ac3cd8204917f 0x1e6e0a388b5105a 0x2da0cfc161033d 0xc6c5c580f10a12) (w 0x2de5a1840d05ce 0x3c622b858708b5 0x14264c38ba715e5 0x8842088a791bb6)) (q (w 0xd1c20885088b0f 0x1e3c3448a068a13 0x161c080858713fa 0x263611081008b0f) (w 0x375c5994991952e 0x2bba4cfc40d068e 0x4b40808c49023e 0xc7457a899f0d0e)))))) (q (q (q (q (q (w 0x2d0c4c6845b11a6 0x26361a385871322 0xa9a4c8c78b13f9 0xa9e132882d1006) (w 0x27f24cfc3f70ef5 0x16ba517ca090ba2 0x2d0c0bd4a5b95da 0x256e4ad8d8c94f3)) (q (w 0x2a1e3c78789145d 0x2a5e2e8878f13f9 0xb8a56cc55f1be9 0xb7411a8329014e) (w 0x2822053ca370d56 0x10440bd42e38f12 0xa2409183bc8653 0x358c5498d5f1b3a))) (q (q (w 0x8143c1838c877b 0x20b4455814704c6 0xefc2d684b9116a 0xefc3a7802f122a) (w 0xbc48a85ad0e5a 0x48c4d244b98066 0xc1c16080511096 0x2a4c25c865b0c9e)) (q (w 0x12e6019824f1ac6 0x2d0c4ef8ab118f5 0x2f142698b78934b 0x1b3c04b860b1096) (w 0x2acc4d288f704fa 0x196c37d8a4b068e 0x31940fc88f091ef 0x1a0472580630132)))) (q (q (q (w 0x1604005839c9527 0x2ace019802f122a 0x116c11385cf16a9 0x32943498347060e) (w 0x5bc01789150432 0xd7416f8dbb0742 0x289c55989b71b3a 0xcc5964ab38066)) (q (w 0x12e41de89b695db 0xc821dec033049e 0xd1c0ec8bad0172 0x1b143c081c5156e) (w 0x7e456a8ce510c6 0x5bc478895117c2 0x36ec1d08219026a 0x367465282df1536))) (q (q (w 0x24542d6858106ba 0x27ec24986f5005e 0xef450f86211566 0x2e60198a2715da) (w 0x26dc0a383bf0f09 0x1bd42498aed0172 0x1cb45138ab313f6 0xcc01789150b5a)) (q (w 0x86633a83068173 0x2f842f28dd31429 0x1d3a183c0330b02 0x2e225cc9e311ee) (w 0x9f44d242198432 0x124c51386758506 0x1bbc10c826316b2 0x51c2d683bd0de2))))) (q (q (q (q (w 0xcc0178915077e 0x22ac18382048f0b 0x16b439683bf0972 0x2a6e019802f122a) (w 0x23661ae82df11b1 0x21c4183841d0485 0xfb40fc895111e2 0x42409789331b0e)) (q (w 0x16b43968b4313be 0x19d410c88f713c6 0x23644db83bf028e 0x21c6019802f122a) (w 0x4444fd8073159d 0x7ac2298c5d1526 0x107402487f71312 0x90c2c4820509ee))) (q (q (w 0xa542d689e90e5a 0x24541df81470c7e 0xcc41838a3d005e 0x1f6c43882cd05f2) (w 0xefc25c88b51156 0x278c47b88d9136e 0x16b439686750432 0x866019802f122a)) (q (w 0x23dc25c879b0549 0x98c51385ad0e5a 0xbc48a83bf028e 0xb3610c80b90066) (w 0x1ed40f0812308dd 0x1e144fd868d0612 0xcc413d82cd077a 0x78610c80b90066)))) (q (q (q (w 0x1443c28df713f5 0xcc0f089a51536 0x78610c80b904c6 0x26dc13c827f1349) (w 0xcc10c80b903c2 0x2b5453584568173 0xaac3fc8a3d0f1e 0x7861e8844300fa)) (q (w 0x191c37e8d611181 0x86656b8a3d0e5a 0xb362e38d7b09b9 0x27ec1cf8307873a) (w 0xcd4264825503c2 0x8c40178915130a 0x14402f82630512 0x2e44425828b144e))) (q (q (w 0x17e5a18ab106ba 0x83c535820311e1 0x22d44a88c190fb6 0x97451083ed05ca) (w 0xa2c513805f13c6 0xcd465289330886 0x24542d6898507a2 0x312c0848289005e)) (q (w 0x2ac41ae8b911096 0x5bc50d405f9686 0xfb20b7c9b712a2 0x5bc0f0c4190dde) (w 0x312c5c8810900be 0x3294499835d1686 0x26141e88335136e 0x17e01789150b5a))))))) (q (q (q (q (q (q (w 0x23c20f0c5ad03c1 0x278c6c381f915ce 0x7844a8816f1122 0x16b43968ca51266) (w 0x26dc1ae802f122a 0x11842b58b948407 0x377c3d684ff09ce 0x200c51b8a3d0ade)) (q (w 0x1b1c45a88ad1156 0x278c31089010e9e 0x1cb44f48a2d143e 0x2302144c5ad07a2) (w 0xb96031807d0f1e 0x16b41e8872d18ca 0xb9442f43098c4e 0x1bbc2c588630fb6))) (q (q (w 0x5bc2fa81ed0612 0x8c414486271122 0x424085811106fe 0xd741d081350406) (w 0x1cb44db8ca51266 0xbc48a85ad07a2 0x23c452889fa82df 0x29ac1118c2f0bea)) (q (w 0x1e3c22d8a1503d6 0x278c377872d0886 0x385c50a420387a2 0x80c0a089510f1e) (w 0x4241bf802f122a 0x3aa101c9b706ba 0x123c18340eb841e 0xe7c14486270432)))) (q (q (q (w 0x18c03e818513f6 0x22d445588030556 0xdfc11882030e9e 0x24cc084810b0222) (w 0x16b41e8872d194a 0xc64131802f122a 0x304c513816f061e 0xb1c4db843506ba)) (q (w 0x61602f8985066a 0x261403e8bbb13f5 0x234a101c02f122a 0x20043ec819503d6) (w 0x86613183d10556 0x23c2101c2031095 0x18c03b820301d6 0x24544c282310432))) (q (q (w 0xc5c1428335005e 0x48c63d40eb861e 0x80c075837e8407 0x2542075c35d050a) (w 0x5bc0c280eb03c2 0x17c21a8c13144e 0x261419a83d10b5a 0x24cc1ae802f122a)) (q (w 0x28c202fc9b7194a 0x17e4db805f155e 0x5d462982030625 0x80a075ca0906ba) (w 0x3ac1d38e030596 0x17c50485710e8e 0x361a02fc9b706ba 0x1a8c0fe87d11c3a))))) (q (q (q (q (w 0x1d3a075c1470e5e 0x1f6452188b31aea 0x10ca0b7c72f0fa2 0x25440628561183a) (w 0x7b403189fb11e2 0x1ff45678a5303f2 0x16b40758a1502de 0x3ae20e83bb028e)) (q (w 0x27ec50a8d2d12a1 0x63c03e81fd03da 0x17844fd41858322 0x285445a8d2d1006) (w 0x95450f804110f6 0x10cc5a1837b0462 0xbc48a83bb0872 0x5bc0c741e19412))) (q (q (w 0x7844a8813f03da 0x2454075841d0776 0x2bac1ba41e1805e 0x27ec2548a630b9e) (w 0x7842d985b5142a 0x28242b8899d144e 0x4bc101893301d6 0x78601789150212)) (q (w 0x2e144fd848315d1 0xbc48a85b518a2 0xb405b42198ae2 0x64c47880631716) (w 0x10741dd816f0b3e 0x4fc2268bad081e 0xbc48a8c5d03da 0x16b410c8a08805b)))) (q (q (q (w 0x2d2c2198951005a 0x24544c2837d06fe 0xb619a805f005e 0xdd205bc39f0599) (w 0x113449082858b8e 0x173c17680b706f6 0x16cc2da8a1513f6 0x5c4027805d070a)) (q (w 0x4bc49980eb1412 0x80c01789150212 0x17c19a802d03c2 0x5bc0c240b7930a) (w 0x4d450480b7030b 0x80c0f0893301d6 0xeec0168109025e 0xbc48a898500be))) (q (q (w 0x612016c41d066a 0x12c455640b78776 0x17fc5948a15001a 0x4fc68689510866) (w 0x42468c80b7026a 0x160420e802f122a 0x1045028a14830b 0x2d0c1c1825503c3)) (q (w 0xbc48a84390866 0x31544fd42898b02 0x64c455807d0e9e 0x7b4612816f1486) (w 0xb3639783bb027e 0xb344a881710511 0xbc48a83bb030a 0x174c1ce4185883a)))))) (q (q (q (q (q (w 0x6160c282e59266 0x10cc5a182550705 0xc265f083078872 0x42409780eb1265) (w 0x1bbc4f1858b0612 0x290c58d88ab0e9e 0x28240a383911056 0xbc48a83bb030a)) (q (w 0x32075c41d0e5e 0x28245648abf0b9e 0x3ac2d985ad142a 0x2452075c02f122a) (w 0x28220c2c02f18a2 0x4d40a389510512 0x24541dd8391184a 0x162a144c41d005e))) (q (q (w 0x4fc1668a870612 0xc1c1c1895118ba 0x1d3c37789e304b2 0x20ac5218b1b1156) (w 0x80c42581850512 0x1c5438b836101d6 0x1074016870b069e 0xbc48a89850776)) (q (w 0xb602f872f066a 0x6143a78afb13c5 0x784338864e81d7 0x9ac4a88a09144e) (w 0xe3c6128135028e 0xbc48a83bb0722 0x13342fe8cba83c3 0x15fc2e384710012)))) (q (q (q (w 0x27ec50a807d1366 0x24542c08c4f0082 0xa2638b870b005e 0x2cd45d6848f0da5) (w 0x299c2388ccf13f6 0x80c01789150afe 0xb362e785c70012 0x27ea184c33f08a9)) (q (w 0x7f42bf8ba1090a 0x23c41af830918ba 0x1f6c0c28a15166e 0x1cbc38b80eb116a) (w 0x24541dd8a09028e 0x9ac51382cd005e 0x28240a3839304c6 0x6141a78a1f0512))) (q (q (w 0x22cc42288b5105a 0x1c5c1b0884b01d6 0x1cbc101870b0e2a 0x61601789150776) (w 0xb5c21281391875 0x9ac2f08b310726 0x19c44fd8a2700fa 0xe0c5d682f90d0a)) (q (w 0x7840c282590c9e 0x3ac45a882d1006 0x1c5c1b0884b0026 0x27a4516870b069e) (w 0x1cbc01789150776 0x35ec2ee40eb8406 0x78a0c2c4dd0a0a 0x217c632895103d6))))) (q (q (q (q (w 0x177c0c289fb00fa 0x28f448c858b091e 0x21ec45a88ab0fb6 0x28240be81470b5a) (w 0x15a42b885bd020a 0x1cbc48a83bb070a 0x18ac27f86c0820b 0x4142bf417d8c5a)) (q (w 0x9c01a8a1f13c6 0x317401780071122 0xdfc1be840f0806 0x137a082c20301d6) (w 0x15a0c2c1470e5e 0x16140c240578ce6 0x19120c2ca3d040a 0x1bc4376838f0f02))) (q (q (w 0x290c56b88b10e9e 0x9ac2f087f90ffe 0x7862da872f0776 0x100c3a18ca71725) (w 0x2e64478428986fa 0xbc48a81eb03f2 0x1e0c0b742cd98ba 0x1f4451e858b05af)) (q (w 0xb3463281930dde 0x289c1448a09028e 0x27ec2da807d03c2 0x212c57485751776) (w 0xbc48a83bb020a 0xdf41bf82310e5e 0x17c19a802d01d6 0x32075c203130a)))) (q (q (q (w 0x1c2c082c5c7157e 0x28242b885cf0432 0x24542d98a150b5a 0x88c5cc4219805e) (w 0x62c144c07711e2 0x289c5a9882b0fb2 0x86408481050e86 0x173c09f81ed085a)) (q (w 0x34b42b8893312a2 0x28544fd8a090ba6 0xeec2d985b50b5a 0xbc48a898500be) (w 0x2ba210cc0eb005a 0x2dc03181091172 0x4fc0f6842d1756 0x24541dd8d2d12a2))) (q (q (w 0x24cc0028335005e 0x289c135870b0ba6 0x2da166c9850e86 0x9ac1dd82a50f02) (w 0x33c2ff81e6854b 0x4d409f895114d6 0xdfc5d68109054a 0x27ec0f0823106f6)) (q (w 0x1c2c3a18a27059a 0xbc48a89850886 0x864016833500be 0x3ac2e989330c1e) (w 0x4fc21680b683c3 0x17fc68889510212 0x24cc0f08d19020a 0xbc48a89850ba6))))))))) (q (q (q (q (q (q (q (q (w 0x864075833500be 0x143a05bc39d0ae2 0x2e8463287d1147a 0x51c39783bb00fa) (w 0x1d3c0c288aa820b 0xeec135806704da 0x4144fd81470e5e 0x5f2033ca1503fa)) (q (w 0xd3c37e83930536 0x28dc51e8ae9093e 0x424085882d0fb6 0x22d445688ab00e2) (w 0x278c43d8c651b0e 0x19c5138057143e 0x28540fe810513f6 0xcd44c283bb13d2))) (q (q (w 0xbc48a81470e5e 0xbc144891480e3 0x2141af8310820b 0x23c457480c50ac2) (w 0x217c0fc810912a2 0x1f6c0828193159e 0x15c50f887b116a 0x26141dd800b144e)) (q (w 0xbc48a8147005a 0x86405b8a0900e2 0xb602f80eb000a 0x110c4a88a6b11a1) (w 0x10b40b740c58c1e 0x1f4062885f020b 0xeec038802d13f6 0x3ac0028335130a)))) (q (q (q (w 0x2dc50481470432 0xb94017891500be 0x188c3388bce805b 0x319461c87d080e3) (w 0x230205bc5ad0326 0x2dc13a806300fa 0xeec2d685f50f1e 0x316216813f0e5e)) (q (w 0x171c2e78b9f06e9 0x173c3dd837481d7 0x2e820bec5710b8e 0x10402b89fb020a) (w 0x16040be8a150b66 0x25440f6813f0776 0xcd4172802f122a 0x2822020c98500be))) (q (q (w 0x25440f68041018a 0xcd4172802f122a 0x19a020c98500be 0x16b419389fb0016) (w 0x3ac1ce400b9412 0x24540208a270016 0x17c19a82e5005e 0x2f4c4fd400b930a)) (q (w 0x28c40178915130a 0x28c43e7805f005a 0xb45188c27005a 0x15e0b2899c8083) (w 0x2492033c35906ad 0x107410a8b191d5e 0x541f7845508ba 0xb8439285310646))))) (q (q (q (q (w 0x3164ba826b0e72 0x314075c68902f5 0x1a4432d829913e6 0x269c3ac868313e2) (w 0xdfa062c7cf155e 0xaac0c582310212 0x2844471884103e6 0x27bc36285cf0d86)) (q (w 0x1e2c57f87ff0fb2 0x27ec31088291056 0x27c41dd8b5304d6 0x1a0c2fa897506e6) (w 0x2aac385865b0d22 0x250c09f87550eb2 0x1d2c48289a713e6 0x3c4219841d0532))) (q (q (w 0x142422e40f1910a 0x1f3c07841058822 0x3c6062817b155e 0x31320bec077065d) (w 0x20540be418584d6 0xaac34c82db0786 0xb846238c31002a 0x1cc411c86610542)) (q (w 0xb420bec26b06a2 0x27ea0f0c3511862 0xaa210cccdb0f16 0x17940a387030fa2) (w 0x24942f283e684db 0x1cfc1f7841713da 0x9d61a38dc108ba 0x27cc4f8872502f9)))) (q (q (q (w 0xa261d886770d06 0x25d401989ed14be 0x269c3c589fb04ea 0x3c422187cf0432) (w 0x269c14489748433 0x27b452f8aaf0d22 0x1f3c13ac0f10886 0x3146a582190b4e)) (q (w 0xa6e0f9818a8433 0x2b1453485d31249 0x27ec1358393104a 0x51c14c803313e6) (w 0x25d439a83510762 0x352c3e789ef127e 0x9d407880c50432 0x3c63e780c51a96))) (q (q (w 0x269a10cc23916c1 0x3c63e780f1155e 0x110c5578289134d 0x1f3c3ac893f12ea) (w 0x1ba46ff86e084eb 0x19843b880148513 0x9d46a542a58542 0x9b44f74275818a)) (q (w 0xeec4a18b110426 0x27bc111884084db 0x7ac136878b1756 0x6c0c5426d8776) (w 0x1f643f68af90556 0x20a441580a70ffe 0x17d421688a11cf2 0x24944a188e31082)))))) (q (q (q (q (q (w 0x27bc10d82130446 0x1884390826d0b4e 0x27c41dd826b13f6 0x1a0c0a3897506e6) (w 0x1d644d3865b0d22 0x273c0f58d4b155e 0x1f3c14c89f313ea 0x314078827502f6)) (q (w 0x6c3e78aa88037 0xec439c81848037 0xbf418640f186a2 0x10ac54a86c904de) (w 0x9b625284da830b 0x21aa13acccf1709 0x14d40ef42a98e8e 0xd2436141df83c6))) (q (q (w 0x1a4c66087b50902 0x157c2d781e3868e 0x157c2e881e2859b 0x106c1f08c5883c7) (w 0x25ac71742db81fa 0xbf628886c285cb 0x19e436d835d05b5 0x17442288cc10dca)) (q (w 0x129c63643098abe 0x279c52b430d8cf2 0x17f429c430f8daa 0x1b9435d88c50942) (w 0x36ec21a80d5061e 0x30441728223089e 0xc345278747000a 0x1b9206ac1e30abe)))) (q (q (q (w 0x10d422582f3061e 0xc463a3855f1b76 0xc4e19b845113b5 0x1b9418482c7061d) (w 0xc2622d87470abe 0xc3e2e882f305f9 0x1d1c18883130611 0x9458a43099cba)) (q (w 0xc3c16d825911c2 0x1744172830905e6 0x157c1868e5d0e8e 0xc4406a425983c6) (w 0x3562af830d04b2 0x295a12cc1130569 0xd040ae42b58942 0xc262518a2285b7))) (q (q (w 0x2542187c44f0a45 0x9040a083118f12 0xb8c60a89e30b5a 0xdc084813102f6) (w 0x135c17a86c305de 0x1b9c3728c2f0cb6 0x84c11185b7061e 0x33542978a890c3a)) (q (w 0x174c39480050abe 0x231418481e30ba2 0x365c46b4037890a 0xc440a0885f0326) (w 0x16b43a788b50fb6 0x2a1c3948c1500c6 0x25458b85d113c6 0x24426e865b0d0a))))) (q (q (q (q (w 0xb34462803718da 0x157c2e885d3090a 0x78e2dd861c806f 0xde06a85cf006d) (w 0xdd206acde502f5 0xb362e882418f12 0x24ca171c42702f5 0x1e24005895101aa)) (q (w 0x278c3a788b50fb6 0x136c56c865b0d0a 0x174c2af85d11446 0x5ea06ac5ad0e5a) (w 0x26145138a1f12c6 0x1a4c33c87890016 0x354238848315ca 0x187466685330a5a))) (q (q (w 0x2e2d6855f0ba2 0x356028804f0741 0x35a448884830df5 0x2e43af854302f6) (w 0x24cc2af83470d26 0x24440bd43098ba6 0x24cc184805f066a 0x110c005878914d6)) (q (w 0x174c2e8860f070a 0x88460a400b859a 0x19540d0405f8ba2 0x1e2448a80cd1aa2) (w 0x2c2e8838500be 0x2a4280400b859a 0x2a1c2e3800a80bf 0x120c56c400b806e)))) (q (q (q (w 0xd7416f888b0d86 0xd1c6f086930ba2 0x5ec1e48c14819b 0x16bc1da85d1019a) (w 0x11ac26d400b8016 0x3360ba816d1302 0x5b45a48b830e79 0x298c00642cd8e8e)) (q (w 0xb7e3a381751592 0x174416687891095 0x2e01b800b05be 0x10d457986bb03fd) (w 0xde27484311b76 0x2a0ffc34b1315 0x1e244fd400b8b9e 0x2e00585d105bf))) (q (q (w 0xc26005878f13dd 0x1ba2187c49d02f5 0xc4633886b1130e 0xb650480b90059) (w 0xf6205cc02f1229 0x1e3c69c425384a6 0xda18bc00b0627 0xde2ab815d0cf2)) (q (w 0x19e404284ef0da9 0x158c372834309ba 0x356c558822717a2 0x15f465b825d0d72) (w 0x17146488c930396 0x317c08285091722 0xc5c3ad841118d6 0xc24005817b06ba))))))) (q (q (q (q (q (q (w 0x1214015857e82bb 0x13bc5708a868057 0x5d454343438522 0xd2457e8a868693) (w 0x1b9436a85330686 0xbdc01580b50ac6 0xdc21a867904be 0x1c142188af31b76)) (q (w 0x3524113402b8e1e 0x152c2b18609191e 0x10dc66d802b0dd2 0x2bcc01b843513ee) (w 0xcc3bd87670862 0xae6dd86b90bb6 0xde304854b03c9 0xaa05ac033152d))) (q (q (w 0xc240ae83670016 0x240c6c282268057 0x179c140809b09aa 0x2e1c0b482890ac6) (w 0x2bcc35c802b0d26 0x10c4184800b1b76 0x10d442e8435086e 0x5a601284ee8057)) (q (w 0xac55b874705c9 0xa2601989fc84bf 0x6d212fc25f0169 0x34dc2ed82a901fe) (w 0x3fe43680b50b82 0x3fe07f829705a5 0x292467782db17f5 0x1d1407f870d0ece)))) (q (q (q (w 0xc24005825f0cf2 0x3fc19b845481ff 0x15bc23040ff8056 0x44c315892d09fe) (w 0x22941b586ff06aa 0x1ee440182390d3e 0x6d64568a37116a 0x44c01e81ef0451)) (q (w 0x25f448d862103fa 0x2b5c0da897f12e2 0x22ac3ed87b9146e 0x16cc3a788b5115a) (w 0xfda01ec3c70e3e 0x1a9c2e587bf0a96 0x20742eb887f1bba 0x24a411c811306d6))) (q (q (w 0x2cfc01e8979141a 0xfbc38f872912b2 0xf1c42e82f9082e 0x182c25380b4807b) (w 0x6d633c86cf050e 0x283201ec85d007a 0x2b5c3c78b3f0b2a 0x68c084836f102e)) (q (w 0xd9439e84f5012a 0x1adc3ba8719069e 0x18941e383ef0e3e 0x1d1c0b3859d091e) (w 0x7bc2dd803683df 0x59c1d083ad04c6 0x336c05a8389177e 0x6d419b8dfb02be))))) (q (q (q (q (w 0xcc4ff403790ba 0x2c01e803682bf 0x57407f802b0612 0x11bc2e58008806f) (w 0xeac05a8a4102da 0x13b46b787070e2a 0x1a1435884131cde 0x5741b38309006e)) (q (w 0x217419b84150056 0x160c265402b81fe 0x9e45d18af51b26 0xac3498b8705f6) (w 0x3fc20b885d066e 0xae0ae83670612 0x270201bcbdd1429 0x10d4609403d8f1a))) (q (q (w 0x6d65a28d8e81ff 0x28520f7c1131265 0x12fc2c842298066 0xcc55389fc84bf) (w 0x17540044297942a 0x12b430542a98b92 0x33454542db8d9a 0xb9617986c2819b)) (q (w 0x184a17cc361161d 0x16ac52942fb8f76 0x54c24a85888613 0xe44033838c82a7) (w 0x3372033c38508be 0x9d40bd434385ba 0xd260b08c2884eb 0x287a096c12d02f5)))) (q (q (q (w 0x144305415f82be 0xd662aa8c6c86af 0xda1c4c1471969 0x4bc0bd439d8f1a) (w 0xe7e0068640825f 0x1cc5b488190a3d 0x20ac3ec81908757 0x6d603e81b4875b)) (q (w 0xe4a1d5c1150755 0x2b145218d8f0306 0xd445b587fb0ff2 0x291a0c1c07d0762) (w 0x1e2c4e043b58762 0x6c4de43bd8f1a 0x63c40c8c02878f 0x38d453443d98762))) (q (q (w 0x7b41ec43e18226 0xf9e2e8803687b3 0x26f41f6c60f0f1a 0x166a208c01b0f9e) (w 0x5ea209c57902d6 0x154c1fb440f881e 0x10663c58978882b 0x26140198aa712ed)) (q (w 0xa7c41944198832 0x24dc3e285c70b9e 0x7fc5a7429f8886 0x16ac0f686f300c6) (w 0xffc0848b20884f 0x1a24432817b015e 0x14d448d842711f2 0x842a7861d0ba6)))))) (q (q (q (q (q (w 0x10b43aa8709097a 0xa644be801b0926 0x2a9c4bb81510bea 0x1c8414f8aaf12da) (w 0x17444c28b9b12f6 0x109e20c86bd0832 0x23e42d58b4f0de5 0x109c0f582210446)) (q (w 0x25dc24985f502a2 0x2abc553896d053e 0x6c14c897d0042 0x1cfc15a429f8832) (w 0x954206837a856b 0x109e0b08cf48833 0x642225cb9102f5 0x2352227c073022a))) (q (q (w 0x12841a444538e5e 0x116c1d4845688c3 0x343c53e84988753 0xd6643a83588903) (w 0x2f0a24ac7231a5d 0x12663e886e514ba 0x25bc4bb803319c5 0x12766738aa7053e)) (q (w 0x127e24e878f12f1 0x127c4c1829f008d 0x5ea023c49d12f2 0x5440a2429f86c2) (w 0x12760b28d3686c3 0x5ea123c24702f5 0xdec0bd4125824a 0xdfe1bf817a86f7)))) (q (q (q (w 0x5ea24fca3502f5 0x100c0bd437d86fa 0x1036206817a8807 0x5ea1c0c38102f5) (w 0xd9c09943838706 0x46e08d817a8267 0x5ea091c12302f5 0x4c40bd41298252)) (q (w 0x936126817a8263 0x106a1aec35d02f5 0xddc0bd441b86ce 0xd7e1af817a86ef) (w 0x5ea204c40902f5 0x9540bd424f849e 0x96e1b3825a84ab 0x5ea130c36704c1))) (q (q (w 0x2ce40bd437986f2 0x12c658a817a894b 0x5ea25cc88502f5 0x308c0bd44cd982e) (w 0x137e619817a89af 0x5ea276cb4b02f5 0xd9c07e44f79732 0x1406457817a81fb)) (q (w 0x5ea287cc5f02f5 0x312c0bd451198d6 0x47e08f817a8a3f 0x5ea291cbbb02f5) (w 0x31740bd453994ce 0x1586573817a8aab 0x5ea2b7cccf02f5 0x2f9c0bd45859a66))))) (q (q (q (q (w 0x166e1b38d4c8b23 0x5ea2cecc4f02f5 0x4040bd45a79b2a 0x236046817a8203) (w 0x5ea2dbc65302f5 0x5e40bd45bd978a 0xd361a6817a82f3 0x5ea2e4cc3d02f5)) (q (w 0x2a440bd45d59be6 0x19061b386be8bcf 0x5ea322c3671ae5 0x301c0bd4487890e) (w 0xdce1b9817a8ca7 0x5ea180c30102f5 0x13cc0bd440b8816 0x193e327817a89e7))) (q (q (w 0x27aa33ac8d102f5 0xd9c2c1467786ce 0x1a26583817a8b07 0x5ea346c3671c79) (w 0x2d8c0bd46a39506 0x1af6558817a8d77 0x5ea09ec13d02f5 0x1f040bd44c98992)) (q (w 0x19361b3864c8d7f 0x5ea360c3671271 0x640bd46d39122 0xd161a2817a8033) (w 0x1daa017c02f02f5 0x5540bd46db86ce 0x1bb66d0817a82ab 0x5ea05cc0b902f5)))) (q (q (q (w 0x161c0bd4105820a 0x1bc64c6817a8b0f 0x5ea016c02d02f5 0xbe40bd4307860e) (w 0x94e129817a85f3 0x5ea101c20302f5 0xd9c58e45098a12 0x106020817a86cf)) (q (w 0x5ea038c07102f5 0x2a1c503417b8832 0x1c0e119836a8833 0x23b238ac0791545) (w 0xf0e1a883930786 0xf0a1d6c3ad0725 0x8cc1d88b19084a 0x2e6c69a43c3846e))) (q (q (w 0x1914662475b852a 0x363c504864593fe 0x81c493851b14d2 0x1fe45218c85128a) (w 0x1ce40c0801b0bc2 0x9ac14a83b106a2 0x1d6e3ad82991402 0x290c3ff83c30bc1)) (q (w 0x9ac3ad8817103a 0x280439c89d31406 0x281a3b5c3b10532 0xe023baca87155e) (w 0x6da1c0c35f0812 0x286453c41b78b82 0x1e16019802e8813 0xd4431688230721)))))))) (q (q (q (q (q (q (q (w 0x1eaa3cdc23910b2 0x1fa035c69d00d6 0x7641fd803b15f2 0xee308836f0316) (w 0x231a03fc5fd164d 0x4ea1b7c5bb0a0a 0x1e34518413b8216 0x1f063c489b68f6b)) (q (w 0x10b43cd89d511f1 0x23f447a871f0c42 0x18fc4898e851216 0x1f6461b89d48f37) (w 0x3c4089882b130a 0x2454499851d03da 0x12023e2c78912a2 0x24ac4858a1f085a))) (q (q (w 0x236c3e087c51292 0x147453e8a688903 0x253c51883b106a2 0x120448989b51262) (w 0x1f161a38de08903 0xb943e282250c39 0xfc4ea809906fa 0x5ac40587270902)) (q (w 0x15242fe8571026a 0x32e42e9873d056a 0x3c531815b01f6 0x17442e782cd0b8e) (w 0x202c39384810a46 0x15c409a816b02b6 0x174c166873d056a 0x3c53180fb1972)))) (q (q (q (w 0x8962e885cf0b8e 0x2892166c78d144d 0x894240ca270f12 0x3c3dd82b50ba2) (w 0x8962b885cf0b8e 0x15f426e882102d1 0xad63c48a1e82d3 0x1eec53085d10901)) (q (w 0x10464044818ae2 0xad43c4898501e2 0x10b41a942b58f82 0x26d450e894f1306) (w 0x1e2405c42b5856a 0x11c415a89130f36 0x5dc02784dd13aa 0x29842af82250ba2))) (q (q (w 0x128453181351346 0x15c440587470e4e 0x299427741778902 0x5a6250857102d2) (w 0x157c11281771a5a 0x1540b441778bfa 0x8940bb86c51792 0x12842fe8a630abe)) (q (w 0x15468d816880ab 0x1562af82250bfa 0x298402a8241164d 0x1562e885c70b9e) (w 0x5a61a883b30725 0x27044f78e531429 0x89601f837e82ef 0xdfa046c21f0119))))) (q (q (q (q (w 0x254678421f8e16 0x1acc3428634812b 0xbbc12d424188fe 0x388431a857f0062) (w 0xc63a887070e12 0xad6342883109c9 0xd4e1d4899910f9 0x26a223fc21f0ea9)) (q (w 0x1e340ab4481955e 0x1bc40754157940e 0x5411582e08a93 0x24fc39289770b5e) (w 0x27fc14c8a010a92 0x196c3ba89a915a2 0x183c0ab89bf0eb2 0x55e5038b9b140e))) (q (q (w 0x8ae23f87090c61 0x1912170c93f140d 0x28042c382d11d5e 0x281c17089770532) (w 0x32bc10a892708ff 0x1204216815713fa 0x27f43c58a09140e 0x1e4c4fe454982ae)) (q (w 0x26fc318c1570b0f 0x15262a489450416 0x363c4af801d0981 0x55c4c8401d86a2) (w 0x11fc20e83a88983 0x282455789a90a92 0x281c31889bf0982 0xd7c579845c8753)))) (q (q (q (w 0xb42092c125081e 0xab420e87f91486 0x2394202807b08ae 0x199c191834b15e6) (w 0x2bdc622440584d6 0x26a40928531080a 0xa64500801b1376 0xb844bb815713fa)) (q (w 0x281c31889bf0a92 0x2a1c092c3a9124e 0x16cc2af89fc82af 0x10620c4c9070312) (w 0xb864d489770ed6 0xb86170801b0831 0x340a1d4c2130ce9 0xcc5034405824e))) (q (q (w 0x33f43d788b688ff 0x247c1ff89b68983 0x14142a5839e8a93 0x13062608cfd0ae6) (w 0x2d4318c0330249 0x15362a68be8816b 0x284a322c6731a55 0x224235467397d6)) (q (w 0x19da272c4e509b6 0x2b1c23784e10136 0x120c26b8cfd08d6 0x19d634284c115c6) (w 0x130426b8a810061 0x284a018c4830d0a 0xc433946778f16 0x141433a800d0b96)))))) (q (q (q (q (q (w 0x1a14272854b0abe 0x120c67e84c115c6 0x1e3c3c488c08063 0x189c044800d0b96) (w 0x13942a58505097a 0xc467e8ae30d0a 0x1902018c4830982 0x11bc27085dd0136)) (q (w 0x157c018846b09ea 0x2b8c34284e50a0a 0x33f426084d7080a 0x1ac431b40318906) (w 0x3b2202c5dd1d0e 0xffc0fc85ad0792 0x285449488e71212 0x19cc118878f13fa))) (q (q (w 0x1a140188b051502 0x13062b1855f00c6 0xf2272cd5917d5 0x13945098a150036) (w 0x1c1c189855f097a 0x2742c185990982 0x172c6818109004a 0x152c20285730b76)) (q (w 0x136c282855f0ac6 0x1a14018848309c2 0x175c2e584048983 0xa22272c9a30d0a) (w 0x190669c85838ba2 0x14bc37346758f1e 0x4cc12d800f0566 0x18d4681802705de)))) (q (q (q (w 0x120c38387091c42 0x171c2af86850062 0x272378c8b90b9e 0x1b6c1118d03004a) (w 0x120c66a8ad90c3a 0x22e42af86850062 0x9c007846a813b 0x1dae3118e8f19de)) (q (w 0x1bc43b5809d1901 0x171c2e7878f0b06 0x160e26086751172 0x25c01286db1a05) (w 0x139469c46758906 0x160e3c7858300aa 0x1543428a5f0ce5 0x13962c1805509ca))) (q (q (w 0x1b8c12d82b30ebd 0x135433a86150a5e 0x1a1424189e10976 0x19da36dc4e50982) (w 0x28c436d84a3164e 0x281c01985830982 0x2f7a251c4e50b06 0x12ec5188615013a)) (q (w 0x120c2518e8f19ae 0x27627285830982 0x1b7a208c4bd0821 0x14bc20886150d62) (w 0xa644f084bb09aa 0x120c26084e5013a 0x22e42ee409d8d0a 0xd9c389808b0482))))) (q (q (q (q (w 0x1b043268d030996 0xc4241809d000a 0x152c3a9409d8d0a 0x15d41cf859b08da) (w 0x9b21b3c6850906 0x2b1a136c00d0a96 0x1b743e7845d1906 0x11bc43384db0c6a)) (q (w 0x4840e681cb08d6 0x176c2e983671a06 0x2742ec85cd04da 0xad2090c4830d0a) (w 0x2742e681210cea 0x13ba04ec6850906 0x1c4c1cf826d090e 0x4bc2ec8d030b9a))) (q (q (w 0x120c04e86bb0d0a 0x136c2af84048243 0x1a1423584eb09de 0x484241809d0d76) (w 0x9b42ab87ee8397 0x121c3898538839b 0x120c0e681ca84db 0x72e342809d04da)) (q (w 0x2452010c3d10041 0x62215ac9090f2a 0xc4c33941898b5a 0x72c2e585c706cf) (w 0xe541c489a8873f 0x1c1c3a8839e8713 0x2084270439f8d0a 0x25cc50344058952)))) (q (q (q (w 0x802243ca130823 0x23c419a89850042 0x1e5402080b9139a 0x1912020c2310b4a) (w 0x2372100c4ab06ae 0x239c4bc8e830e36 0x860108a151252 0x6240108041150d)) (q (w 0x10142438201056a 0x1b5c38c87cf0e4e 0x2c1431a824f06ee 0x16fc3f78563073e) (w 0x13d468181090b76 0x72c2e385730b96 0x27435d812104da 0x8634280310906))) (q (q (w 0x3862020c05d11e5 0x24c202ec26304d6 0x2142a6409d8ba6 0x9ac63f818a810b) (w 0x36e40864121828e 0x17dc273410d8bc6 0x11451f41898be2 0x2aec51d41cb9632)) (q (w 0x1c4b442019b1a 0x3084639877a800f 0x117c0358ade84db 0x10b41da406b870a) (w 0x7d639a81f5027e 0x27b215ac79111fd 0x17442c343358f9e 0x1f45c685e086af))))))) (q (q (q (w 0x368c03e80ec86ef 0x2dc21cfc0471a6a 0x6d41fd8463129a 0xe7c5628a370ffe) (w 0x2c8c3e987d713fe 0x146c6d182e1032a 0x241c03e89d31406 0x11c333874b024a)) (q (w 0x249c00d82991402 0x16c449381fd06e6 0x27f41ab89bf0036 0x1d2c09289070ba2) (w 0x71a170c5db127e 0x12a45cb40a38146 0x14e402a84691812 0x5e4018840b0a46))) (q (w 0x34520bcc57109be 0x312410f87550652 0x1415180350ade 0x137c2b8812d015e) (w 0xbcc15702f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,62642323690829945701165248857747193881),(3,819742003801809029),(4,119860593524869),(5,1013416031312355400),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,2353017036685331495901418404356137),(12,869299192425848884),(13,16711688264),(14,59490174111854413818046196602341072937),(16,1876169),(17,515044718053547161499015979150),(21,1139516820878729288),(22,9298122889581065871412),(23,138548733771828),(24,15369576601),(25,2072663),(27,138555176222816),(29,570688104229188489383943569168029190613265315077993221769926861961944383310954514),(30,123158188236896),(31,122060220711091),(32,9076694405056833142919),(33,13245154096577637564447),(35,1376296),(37,129659876868988179732037639),(42,15101255881),(43,1040449725516685447),(44,71939609694261269792940167),(45,693273021061321328070676889617),(46,614090199131996715687700930599),(47,129661279010719206201335825),(51,51509978423460749717120252819319996420),(52,19608202243916197124102777795615334407),(53,27038962371686821130885031877121731659566615248900),(54,15620214017937585642841472216059789332),(55,17281748995341499459411999600389832712),(56,127008962355252),(63,1117016417613045880),(64,720660063086321799),(66,932355636938809479),(70,1013394038529761332),(72,936859236700397701),(74,1044945627757355141),(78,136354542321692),(81,10478385674401981112340),(83,69288544868722721246115820953237954577),(85,118210789040263),(86,2150158270771006118234128973406212),(87,1026936177184374916),(89,15099961385),(90,16980295833),(91,20106967018100024612885836525474070536),(92,138546787024920),(97,36573216047056474777821209),(98,136902150922312),(99,626473221542612510257459929129),(102,574474001627545014367587590276),(104,8301967165713808564359),(106,104465886683271),(107,1044948926493933704),(108,2089338279360887753965761592606728),(109,131402243891334),(112,9297978755151536250903),(113,123158188204128),(116,26599578012717785949642777),(117,136900473200692),(118,1785000614852978234564148115701768),(120,31133566345106709893292054),(122,139103254085660),(123,26598766346961997491544072),(126,1135011021691519029),(127,1040437629077045423),(128,1008912430745722932),(130,139101174235188),(134,67962460577096589955951836202591846425),(140,136901412061238),(141,84122639949876),(143,125357748543540),(144,141574580214264433019223854479122104483848),(145,10000425012),(146,117658012811350),(148,84122639835188),(150,10268876852),(151,10537312308),(152,10000310324),(153,5756068780064155664437),(155,14647012049144898576388),(157,2393557092557860778727297257775123),(158,127008962437172),(161,47189743978921096183509524786616369169),(162,2089306092919866334079714331009046),(165,8052963399303364421297108674666500),(169,103366625961301252696891399),(170,84121834528820),(171,14362550358),(174,869295341517209652),(175,125358687879268),(180,93696215663654594907783190),(183,695758875921746175213257023510),(187,67706782432692284393324608),(188,8412584576458720722996),(189,1031430429486719028),(190,2353014560199424938257151112323097),(193,2393574419183758345369718553321497),(194,70622499146270254552027594074687422511),(195,139103590383803),(196,15053020597939398524959),(204,3449191),(205,51177732271744540592822693277680771078),(206,1040449723704950919),(207,7932820615056929751176),(216,389329884951174371177438964367626783047694),(217,869299194304913553),(218,16783288479585856895128070774587596820),(219,102265185861787),(221,26599578080273431238451231),(224,16980230240),(226,3547423),(228,299616552193149982702964236319),(229,767559398716689968332360032263),(230,1044954973807870087),(233,936859236700430472),(237,869298093719552159),(239,7637807818416556556438),(240,255046175757382102975124938777),(241,123709756670112),(242,1062972121566273712),(247,9297861642864761708565),(250,29319698000338849011802132),(251,123709957939360),(253,9297861642865567080473),(255,8301971688004395319432),(256,36573843362456871457030164),(257,1134989028707237940),(258,1022566885453503851782761398297),(259,12953313437),(268,762608846858151740107842101273),(271,135800693096500),(274,8191322751509583790132),(276,123153624596567),(277,9187591065921844838452),(278,16711868585),(279,1040449724912705683),(287,881448370804924729788666847237),(288,125909249663177),(289,20106926453280817346578104861594148886),(290,49187358565167906968323662714765377540),(291,95119098552372),(294,92919806599220),(295,125905424130100),(297,846771847970201652),(298,125905692565556),(300,8458032231207030013439348811472921),(301,774711505958502453),(303,6936876266711183307981994496401430),(304,1026915284114505781),(310,9335178504569244393604),(313,10846928735012546469894),(314,968377283910877236),(315,10847144912193109417990),(322,1135030814981587068),(324,139103255052384),(326,1117010368754556953),(329,31133566376633007601950749),(331,136904231059552),(332,2040039),(333,693263348105098293408602136584),(334,1116976274297233449),(335,12013690932),(336,3984960646211910934569),(337,115458989695109),(338,309520072470598066507396587561),(339,8782575543664582236356120462827556),(340,123708883837061),(343,732891939054826197901163962393),(344,16711983305),(346,105563317805080),(354,1769972931565568044),(357,1108003719927357575),(358,138553900974145),(359,106113409425558),(360,11437445230550093045801),(361,12483674284),(363,695758875921777714704299778070),(365,1044962121573064870),(366,107598678058756990325727277),(367,138551887863880),(368,139104932773974),(369,106115154313268),(370,1135037413527748797),(371,12819341489),(374,105015575683230),(378,138554371768461),(380,103365100068916),(381,571997215223580456966013124756),(382,138554371768492),(383,1013416030843011231),(384,71335072983965762107768884),(386,86441664302022468498087962),(387,8449478085501089120308),(388,84628017435285879810891796),(390,1040449725382860933),(391,1139548157161881652),(392,1139537714687377601),(393,16913268857),(395,1135013221251358792),(399,860291444891828382),(402,14610298719827592028177),(403,3800421132487614603289),(404,139101174472756),(405,2048763556934763688188181169250326),(407,32038895664264827462058000),(410,136903559659592),(412,7674633752569565028488),(413,323987365606065701964321156655131144691720),(415,106115355779217),(417,266401423530833523479219857332663364526229285178392622),(418,968374536339898420),(420,968387732626989209),(422,135802303840308),(425,139101174235295),(428,70126220946838673094656133),(429,14646976032994075500562),(430,12282388532),(431,12550823988),(432,2089306092919866334079714331009055),(435,16913465568),(437,11363464596172608667668),(439,1117015317161820280),(442,1135026966690889852),(443,17115595478532085937100463689070485524),(444,103914923008052),(445,103366039732276),(446,103366039601204),(447,97867541938228),(448,842263300809064500),(449,103365100077108),(452,963870386418819095),(453,8376907544552654404374835960995895),(454,11437260579666835849238),(458,819741999438700567),(462,138555175993409),(464,104465886920854),(468,123708011438132),(469,2048741269480695421768562722938885),(470,19607897928538539447156311339269521416),(474,2393542229418190921537392270819348),(478,15033958525),(481,51509978423461958606037370452352213017),(483,136902620020800),(486,12618036867212637823049),(491,93696104726487173115076630),(492,20770972434753861260879126160298131476),(493,93089354384378223936118804),(494,1032478867289171909012273487901),(496,2535519094830290084594336280002568),(498,8560329705974398378119),(499,136904298168416),(501,8301967182756440096913),(502,16711950401),(507,9335115465172194959549),(513,106115557187636),(516,515044718680813020649050218548),(518,106115557072948),(519,106115556941876),(520,136353804124257),(521,1108007568553533587),(522,9335115464621499588753),(524,16644751446),(525,9298010295745312423989),(528,99135717629532080812924953),(531,968380033428299924),(537,106115691282591),(541,105015642783903),(543,864796144500588702),(546,123709957873809),(547,108202661339699891323461673),(548,107598678045244540498288645),(549,103366039478324),(551,693273021061321341264816422917),(553,20106926453279002777112930517992546324),(559,1491011),(560,968387732828315801),(562,1139536613632090276),(563,548888),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(571,6247232240250835160568904196268059),(572,1459208065542299657),(573,1459221260285812740),(575,139104865665144),(576,136903559659574),(582,1026932878649892996),(586,93091900066591641499508756),(588,695793636376379212890335068222),(590,1040449724912705671),(591,1107989974219931700),(594,103366375276596),(600,100616321007668),(601,103367511454560235886788630),(602,963883583378350214),(603,1035941177416278150),(604,106114483224628),(612,1031430430359216180),(614,103363288014900),(616,7261949422343466637973225424478281),(619,115461875507252),(620,1108003719121936531),(623,118210654576692),(627,15053020595190753755202),(629,112709740839044),(630,97868145918004),(631,113809252466820),(633,1062975421308510260),(634,120406322233476),(635,869299192425750580),(636,1040437629076996246),(637,139104865599608),(640,7896012694752540540980),(641,1044961022799651021),(643,8376895164849698054275101964558358),(644,139101174374452),(647,1139516820878950452),(648,1139516820879081524),(649,609133602644441514852582883474),(650,72240992360230262313984140),(652,886468435123296014099766976591),(654,1396146124611641369),(655,103366375145524),(656,9150485859658302169097),(657,110512194084916),(660,139103590424745),(661,107603142224867123278454820),(664,92362802389045),(667,127008492937414),(668,115462210887732),(672,126035128835749417312296977),(673,127007486189744),(675,262472305868950137102397882384),(676,9297978754047796494389),(682,869298640253255708),(685,14905446626656480772125),(688,106113543577652),(694,302092432050355293726123016211),(695,887312490618208308),(701,1117002664724062233),(706,968358592548855860),(708,12617996333166656798742),(711,15237433991633413128214),(712,97867541979188),(713,138551351017593),(714,13208413748962578186278),(716,122060220711062),(718,118210989957172),(719,693273020434064476669653205009),(723,1121523861571182644),(727,15100870713),(731,109962505379892),(732,15385147559110341443610),(734,109411407282228),(738,1139536613296578748),(740,1107986125392363572),(746,67706967008232606685118516),(752,732891635790277066021579030553),(755,135802303709236),(756,287228385538451353318900047892),(765,9150598493085333971064),(771,40877614981350712287078843122203680841),(773,1071984270166769830),(776,93091014604860055328366597),(777,8412697197792869286036),(786,15436906723),(791,8265123243003834048608),(792,139102583464056),(793,1121506268646277172),(795,8707908163813708087502),(797,711652309847171095),(800,123159664599136),(804,693273020434019439573867872264),(805,732891938021731965830582009881),(807,127558717841460),(809,103366039642164),(810,113809722351750),(811,13208364209366676987945),(812,136904230830134),(825,138555109933176),(827,136354475253880),(830,515044718533180521813973803150),(831,13208413752811003355174),(836,8597128604234179313716),(838,851272699623800885),(843,7221300421399992346251369870688261),(845,35667259745789626152296489),(846,2150098843603716459575852614696964),(847,93091014622876103306788905),(848,402943173672859391873706653453362273501189),(849,869295345074602036),(850,118208238657683),(854,32947139744644019507281964),(855,1639378441399271468),(861,13154541620),(862,12617670708),(863,9076662876008936013876),(865,1135037413527748780),(867,31435871780660690543042582),(869,1648378493358686254),(873,125906027847732),(874,131407076245678),(885,118210654445701),(886,68912350773723970624888857),(889,1906764406486890619787100750528520),(890,9298194951023394496617),(891,67132261056530304010834898273878384660),(893,9298194966416557285481),(897,93089501971846010809688084),(906,693273021061321341265084882961),(925,255046175978743030759926603796),(926,981902929958609095),(932,693273021577825671729526317081),(934,609136625549164755797656281223),(941,6247598716748930789887573974392857),(946,136902083084342),(950,138555311210682),(962,84120961736756),(974,812125239024240087946303447065),(975,1751936540138848260),(976,11437233557518174904345),(977,1769950938648330244),(978,1787965337157812228),(979,1013428127416975519),(980,1751958533056086060),(981,1823994134176776196),(982,1842008532686258180),(983,950370032562618505),(984,100615985537171),(985,127557309030589),(986,138555109081153),(987,3514653),(988,3547445),(989,1040455223410835663),(990,14499618272979467206722),(991,1008926177124515936),(992,138550679904310),(995,136899398647832),(996,3481873),(997,3547409),(998,107599010100150317097787465),(999,2040009),(1002,2924825),(1004,3514649),(1005,3547417),(1008,3416349),(1010,217894373905014535128959098888),(1011,3547421),(1012,3383583),(1013,127008492937417),(1014,3514655),(1018,3252519),(1019,252559716987521837668862312452),(1023,3481897),(1025,3547433),(1026,14942340130748496445506),(1027,122060220457095),(1028,309521885896220999687650746397),(1030,1842030525603495980),(1031,126035018231867610875183154),(1032,3252549),(1037,968374535467376775),(1040,122060220211335),(1043,3137847),(1046,3547447),(1048,119860794826885),(1050,1026900988382969956),(1051,900800198816596040),(1053,2941239),(1054,262472003526792244406432153644),(1057,812120101569158100485778120709),(1058,3514697),(1059,103367511432038939214684179),(1060,864771401797632064),(1061,1134987379439861884),(1062,14610298737421724516418),(1063,963850593599782998),(1064,819735405523927094),(1065,1035908187637710950),(1066,684627416702812184),(1067,1040453574143393993),(1068,1116992766971650089),(1070,139101174472878),(1072,103366625961301252495368217),(1074,135800424702085),(1075,1008886589873487968),(1076,1121524412534521910),(1081,3514721),(1086,106115489857695),(1087,3481957),(1092,1108012517295775942),(1098,269902968788186869195566759980),(1099,4575283464424686755886),(1100,110511187476613),(1102,4422080338314117699579800034803847),(1103,1040449725382860936),(1104,11437373169657520111647),(1105,124826092412252981700476978),(1106,1032473428561865710277509947433),(1107,20106967047813607907177487843408904200),(1108,3434472669205577010997255577311419464090288134),(1118,3416445),(1119,164716274055689075976225277801401795395601),(1123,1117012568181407864),(1126,8486470657789723353222),(1133,819738703185780789),(1141,8560302656885554716729),(1149,7121298993149788815517),(1159,900820536761442329),(1160,36573843357952170841579545),(1163,8560302678328783478967),(1166,1062963875161890992),(1169,7932789082711437377590),(1178,8560158541147924627616),(1183,2039977),(1184,711649014467035166),(1190,2150190453584401461496005454520324),(1193,1022571721747150195846537592854),(1194,2353014560199572512209740788736008),(1195,136354877857879),(1197,2454463747326441687233791936340006),(1198,1013428127551463569),(1199,13134545706772720951337),(1200,14942159953224739758086),(1202,138003139313814),(1203,2454463747326441678224943078383636),(1209,136347495702615),(1219,139103590424753),(1223,127008962699471),(1224,123159664631894),(1225,918838238302544004),(1226,1040457422635385037),(1227,8191322758108935544991),(1229,2150158273491347520844867620093956),(1231,9335178530960208158913),(1240,93091900048575593386975273),(1244,9187347844052699832470),(1252,8523301065852391047300),(1256,74357424376962982666748038),(1260,3969690553638714945877731433676775144420655140),(1262,129757943029936),(1265,138553766912117),(1288,1071986468787331217),(1301,14905446623357811671084),(1303,117656066457686),(1305,1121476580557750358),(1307,3416421),(1308,1121476580557750326),(1310,3383639),(1311,93696215663658443332821014),(1313,3383607),(1314,1785005566613209172068741805162504),(1317,9298185943824139755625),(1318,103668635803040358059900936),(1320,19608019699756604890786126845876289553),(1322,12617996333166656643094),(1324,93694961032856553415680031),(1325,1013416031782436921),(1326,3383679),(1327,16712007895),(1328,16711868617),(1332,93091900048575593386844185),(1333,9297884160865784561694),(1334,968380033428299912),(1335,108203214782563847118823494),(1336,9150310206077084893214),(1337,869283249036984350),(1338,5645379301272462032926),(1339,7932969247040450379935),(1340,106115557081140),(1341,123709488029855),(1343,36572293687334791633207316),(1346,1139536614974365892),(1347,14362288214),(1349,1040449725517078678),(1350,999917328266420359),(1351,8486529217774857560160),(1356,106115489980583),(1358,819739254820618292),(1359,1116976830227611700),(1360,139104060145843),(1361,693273020434118518765669982216),(1362,262470492037476332793191841836),(1363,2040023),(1365,109959216545864),(1367,2039991),(1370,103367511418528140332621849),(1371,106115624304809),(1372,968384434159108228),(1374,13208332683068834390054),(1376,1044947826982305928),(1377,105015844151461),(1378,3416373),(1379,1116972980930379896),(1381,9076766473647195152519),(1382,136347764326487),(1385,136347495620673),(1386,12618036865012607475737),(1387,3383655),(1389,87971199090823),(1390,255046176163273525740431646761),(1391,1819512527466643500),(1392,118209782268051),(1393,115462211051653),(1401,12953534641),(1402,905329639316308121),(1404,389300641935207681905832873525591345864708),(1406,135254830145686),(1407,2231322579063310946018978504687638),(1408,118207768846472),(1409,10957636226550998532116),(1412,1040453574143393942),(1413,93391585744695292663595016),(1414,1783483730447679532),(1417,93091568025198314727579684),(1420,93696104730989123407880230),(1421,3514711),(1423,732891939054749636707565772838),(1424,2352974934330993490893130210467860),(1425,16711983287),(1426,106115154313373),(1427,136354543026296),(1428,1108005919286091926),(1429,9298230997419579539660),(1431,89464975092337560468619289),(1433,9298230997419579277484),(1437,131406069620886),(1438,869283245211238424),(1444,118210789040275),(1446,20106967047813607353775170580394483732),(1448,113643491687322915667615769),(1449,93695551328666361425813529),(1451,9298194909241751183401),(1453,8560329707622524969126),(1454,3088695),(1455,3449113),(1456,93091900048575592447320089),(1458,4683326650489069007793946632492502229574647825),(1459,1044961022799282309),(1462,869298094457749649),(1463,10367340402996542652436),(1464,732891031327367257607480066073),(1465,589329584920792344876689965190),(1466,1126035161940942995),(1467,968374535937269895),(1469,1013416029299212421),(1470,87971199107093),(1471,905316444572688532),(1472,849258302821425414186044153894),(1473,1108009218089869462),(1474,14430011540),(1476,130857454641328),(1479,1026918033095172228),(1483,135254360244374),(1485,2040037),(1486,3481959),(1487,123709488226464),(1490,9150490368207477612664),(1492,9076667379610442629270),(1493,217894373905014535678849130504),(1495,89464347826474012186419205),(1497,16711983319),(1499,9150553435095270719608),(1500,2089338279360887753966861708214294),(1502,7932901679850289528979),(1504,136905708314825),(1507,138551351017569),(1509,1013416030843027613),(1510,11437373172956122243091),(1512,9076694401208206639236),(1515,1117012568382709880),(1517,124825391300854247923982358),(1518,138555177050236),(1519,136352327770232),(1521,886400735277397602011667947561),(1522,139104864895072),(1525,138555109081185),(1526,3449189),(1527,3300651863796167059305211869282711465090924548),(1528,129757876101284),(1529,9150589481488032718968),(1530,123709957988512),(1531,881482829618542753614930550825),(1532,9335169512214403211384),(1534,386578382675346380550001040468561434411025),(1535,136904499298358),(1536,87971199107205),(1538,9076667379610442629286),(1540,8265109703064537825376),(1541,3137817),(1542,125908510998661),(1543,732891031327367257607949852680),(1544,106115490046112),(1546,138548666638360),(1549,138553566281852),(1551,71122074709276463996325580106931568662),(1552,139105000005820),(1557,108202698242201285109932073),(1558,1052338497703708889209842769924),(1562,1108016912255041711),(1567,136354542354552),(1568,9150553421901131186296),(1569,108203214782563847118823462),(1571,10957829906074121445417),(1572,1013416029299310728),(1577,9298127387684947132540),(1581,3813588059840100953665745196412329075820142596),(1587,107598678076773038438522948),(1590,1044949476249747589),(1591,812120101089506725772310945817),(1592,108312969494662),(1595,732891939054749633958316810245),(1600,16913006713),(1603,9298167939327006572692),(1604,7637744768021773295756),(1608,869298094457880751),(1610,74961592138865116760277112),(1612,74961333834901890245099640),(1614,16644571233),(1615,136353804632183),(1621,1040453574142902404),(1622,7674633752569565028492),(1624,1117002665260949529),(1630,262470492037476332793527459884),(1632,1062977070509400240),(1635,87971198992517),(1638,1013423729102028959),(1641,87971199107219),(1645,139101174423712),(1650,2231322579063310946033274303594518),(1655,1108012517094449353),(1659,9150634525732254580777),(1663,123160269275294),(1669,136354475253856),(1670,1108003719927685270),(1671,93696104730988573517668377),(1672,14094540948),(1675,135254830145734),(1676,1108007568553951367),(1677,999917328669024391),(1678,999917328669073543),(1679,19608019637851744244579809760379093014),(1683,8560081976655523029127),(1684,113643491687314119574593577),(1691,127008023060630),(1696,1013431975909269657),(1697,89466672332408328712167432),(1699,84122706968709),(1700,122060220588185),(1701,136899398795288),(1703,1044958822098567304),(1708,16712122569),(1714,68627683121560512525266279196591964182),(1715,1040435979809603750),(1716,72241878047169870420320452),(1717,589329584920792349826102902918),(1724,135802840621203),(1726,113643491687322916674248729),(1728,1022566885453503855081363529753),(1729,693273020434118519865450110998),(1733,255046176938117856474140295190),(1734,13872496536165005320245),(1735,93091014604860055328464916),(1740,299612924825269208975067521044),(1748,11437373172956055117849),(1751,12617969311018800898073),(1757,106115691372716),(1760,16712122537),(1761,1013416031782568089),(1763,869283249036984348),(1765,87971199082632),(1767,262474421489161483201370275844),(1768,1035947774888738918),(1774,107598678076772488547999780),(1775,107598678058758090038738980),(1778,693273021577830175329086578713),(1779,7121262956101197283358),(1783,107603142224867673034735652),(1790,113647291869733835095343157),(1792,93091568025199964062130196),(1794,9150301217023463555192),(1795,9076843046387410395302),(1798,1062963875161702575),(1799,9150337241971252297848),(1801,1035937327917416615),(1803,1013416030842953887),(1805,12654993389809773764630),(1812,136904834859108),(1813,1139516820879040657),(1817,11363739317949035880468),(1823,1139547607807819828),(1835,58337386136381010359820311),(1838,123708011634845),(1839,128108607766600),(1840,9076653868810755031091),(1843,68623464320935181372710996273331904516),(1844,695750715082163462507994734617),(1851,11437373169657520234527),(1852,69121965406459675224003245069211983910),(1855,846786653983331404975054176263),(1856,13208945173718607781929),(1866,125908712800453),(1868,1008890439170834528),(1871,26587663495781122234436587527891918884),(1872,93091014622876103441031209),(1879,93997782959210404992327709),(1881,1071986468653228208),(1882,2454389457624683023001919437324308),(1883,11363865452274042462261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677564 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c20181b70b09 0x109c26f856f08d2 0xca42ee4357825a 0x20845cb85bb0bce) (w 0x68c167822100a6 0x142c096816515b6 0x122c0bc437389be 0x55c26f837306ae)) (q (w 0xd5e41884dc82f3 0xdf2160c2c1008d 0x93c023439f8652 0x101619b845c849f) (w 0x94a205c29f06fd 0xdcc13a4253881a 0xdce0178329025a 0xdca231c83b1855))) (q (q (w 0x55e0bc81570f16 0x117422b835f1585 0xdce0b385c882f3 0x56e0ad8165158d) (w 0x1172040c21d0101 0x120e1c1820b171e 0x82c241830708ad 0x94c0ed43078202)) (q (w 0xdf20edc20b060e 0x1a243ab42538e22 0xc1e32987170bce 0x342a0bcc1790ca5) (w 0x55c3c284578f16 0x1f3c22b4307860e 0x14e41364457860e 0xd7c2208a9915ea)))) (q (q (q (w 0x143c1cf84550e2e 0x76c22b802f0a12 0x76e1c18253060e 0xe0c0ed822102f1) (w 0x1604291817e82f3 0x2b6c0d083a902ae 0x19f20edc22116fe 0x15fc6888e950aa2)) (q (w 0x2342e3859104ba 0x29e419f84f70636 0x16040bf85010206 0x100c206840f02ae) (w 0x8840d08adb02f2 0xd2c0ee845a811b 0x8840d0808d088a 0x55456d80a0811b))) (q (q (w 0x76c04682211892 0x2862db817e811b 0x10342c082b305fe 0x55649a8a788207) (w 0x10cc0ab85810141 0x40c0aa82b708b6 0x55c56d81a70342 0x76c0468221081a)) (q (w 0xc4505408d82f2 0x4040758d0a8143 0x5e4194802f0f16 0x27ba046c08d01d7) (w 0x88417141018042 0x11a046c0eb011a 0x4b40464087810e 0x11c2988144811b))))) (q (q (q (q (w 0x12f406240eb86a2 0xfbc105887c8207 0x3ac50f8add01c2 0x168c49f8683008e) (w 0x26dc08189fb0926 0x289c01b8aaf0eb2 0x2a9c0928299011a 0x2a9c31840e18e96)) (q (w 0x1aa070c0e10e96 0xfcc40182a7065e 0x223c0a6807500f6 0x111c5dc80d915ba) (w 0x197c39c83510926 0xa84355823904d6 0x1e2c070406b8a62 0x252c5218e7681b3))) (q (q (w 0x214c6c780d1102e 0x171c6bc81091ba2 0x219424680af0ba6 0x31425e82210b9e) (w 0x49449f8047075e 0x1d54384874b154e 0xd443ac8e290d06 0x23414c8aaf135e)) (q (w 0x3ac3c58a0c81d7 0x2ba075c0e10532 0x1c2410a812710ca 0x40e3ac86830eaa) (w 0x24aa0a6cb771199 0x20d20aac91f15ba 0x23a20abc85115ba 0x320bcc8df15ba)))) (q (q (q (w 0x3462e785c701a2 0x5fe4d58add1415 0x76e11c8b03181d 0x21a44a4842d1641) (w 0x2ff4508817883bb 0x37743e682670d4e 0x2b5c43f87b7157a 0xdac40b881d103e)) (q (w 0x5411c869b1276 0x187429981dd0c42 0x34400685170a9e 0x171c6bc810902ae) (w 0x16bc432848d015e 0x5540bf82210b9e 0x384391818108ce 0x2abc06c8731011a))) (q (q (w 0x24fc02384bd0206 0x1a0c32d87550e12 0x2a9c09284930eb2 0x34606280eb0e96) (w 0x1524495892f00d5 0x49434180d107fe 0x40c5538759008e 0x2342218aaf127e)) (q (w 0x12f4070876f0e96 0x2af2035c0eb018a 0x343467f40438086 0x34635a86e4818b) (w 0x69411080c51a31 0x29b4580892302ca 0x172c2be81cc818b 0x1e3c4d540d98d26)))))) (q (q (q (q (q (w 0x8840628747136a 0x1ac4918165034a 0x88433b40c59602 0x3860b2806b034a) (w 0x28c4075c5cb0c11 0x884536852d01c2 0x3860358165034a 0x29b4030853501d5)) (q (w 0x884509878b1462 0x40e0358165034a 0x13143d280a501cd 0xe5c32380f90c2e) (w 0x1f2c56b88a310e6 0x220c43c8881105a 0x347a073c5450e72 0xda40d787ab0292))) (q (q (w 0x18a43158343003e 0x1ea4409832d01ce 0xd441fd855b161a 0x197c31087250e72) (w 0x18a425f861681cf 0x2b5c5f6886f0c8e 0x18843ef87e30fc2 0x1d8407340f98cbe)) (q (w 0x3e42168143154a 0x18a423987390a8a 0x1c9432f862b047a 0x6bc42641558c42) (w 0x5240e287a503ae 0x2f46218aff111e 0x7c23981550d92 0x10b439c86290c56)))) (q (q (q (w 0x55632f86210e4a 0x1b243be80e70285 0x55443c8ad71886 0x1c9432f83d501f2) (w 0x14a455b8a1d0882 0x1de454c828f052a 0x60423384430d4e 0x289439c8a29070a)) (q (w 0x1e2c518894f085a 0x1ac04689f90a8a 0x145c293899f04c6 0x1e2c518810301d6) (w 0x3142ef80e112ca 0x68c08481eb0072 0x29b402b82cf1262 0x23bc0d282211426))) (q (q (w 0x2060b2808100d6 0x346c3c584fb1461 0x8840358a130102 0xc4a040c165034a) (w 0x3860b281a50442 0x2e7432384bf18cd 0x20944148621146e 0x1ac458c895b1416)) (q (w 0x1844cf82630d4e 0x12bc29a85270e0a 0x10b42e586091a1a 0x27bc59e866301c2) (w 0x15c5368181141a 0x1cbc0b281a50442 0x1e3c04683b30e3e 0x32030c0c50102))))) (q (q (q (q (w 0xc4c070c5d70b96 0x2040308d1b01cf 0x1860b281a50442 0x10b406380d9008d) (w 0x283459e8a0b0626 0x23401882210302 0x2c0455c89650f1e 0x2060b281a50346)) (q (w 0x1e2c51880d90345 0x5940d282211426 0xa4c02340d980d6 0x253c50e842d01b2) (w 0xc40408931144a 0x59402b82cf00c2 0x314536806b011a 0x1ffc44b8b1e80c3))) (q (q (w 0x13fc40e84230852 0x1cec6c78a7f0ede 0x2e1408481270bba 0x8e432e83b306a2) (w 0x1a4c023826b0542 0x11ac27584f509c2 0x25044e4885308d2 0x1545808061106a)) (q (w 0x206536808d0062 0x3160c0842d1679 0x1ba43bd876915e5 0x4045378a0a81b3) (w 0x259c40b85b515ae 0xd4439481131c66 0x40450540eb9356 0x27bc57a8047002a)))) (q (q (q (w 0x24244d583b30e3e 0x11940bf40f981d6 0x14693868d008e 0x242407c84bd096e) (w 0x2bcc19483ef01d6 0x1b1420b8929080e 0x1b3c50686d10632 0x2a3a075c48f10ba)) (q (w 0x283407586630202 0x363a075c85d0d9e 0x11c4089862d0dfe 0x15c42ed857f1252) (w 0x1efa07cc7250472 0x170c3d78cef1582 0x1efa080c6790e26 0x282a081c6050c06))) (q (q (w 0x1cf2093c71d0042 0xbda0aac5d70b96 0xa6450041578682 0x5542e889ee82cb) (w 0x2d420bcc5710b2e 0x1b9a0bfcd0f16ba 0x8b402341cd8aca 0x776019884e83af)) (q (w 0x212c2e8878f10cd 0x231c55381dc842b 0x13ac27a84ef042a 0x1a4c02341dd9096) (w 0x8b66e08046842b 0x25ca129c03305c1 0x181468e42678f1e 0xa3e293836e84db))))))) (q (q (q (q (q (q (w 0x28fa081c5ff0205 0x86c00c42938e5e 0x7fe2b281fe8033 0x3a82150c4e91329) (w 0x1cbc0b442b3875e 0xabe33682ae82d3 0x301215bc3bb0bc1 0x16d43ce42f786ba)) (q (w 0x166367805885ff 0x72a183c3c516e1 0x1a6435641cb8e5e 0xcb634c88948633) (w 0x102219fc72f12b5 0x124c0214343881e 0x1a639c80688087 0x2da00ac6610029))) (q (q (w 0x1c8405340b78e5a 0xda61df8452814f 0x720dac3c50369 0xf14086401d875e) (w 0xdbe1dd8376821b 0xa1bbc3d11699 0xebc0be40038b5a 0x616398818482fb)) (q (w 0x4821e8c5b5117d 0x1a4402341218776 0xcf619e80468807 0x11a124c249008d) (w 0xcc40234247848e 0xd1e1a380468663 0x11a203c68b008d 0x1a1c02344098d2a)))) (q (q (q (w 0x10a633d80468847 0x11a222c681008d 0x26402343338666 0x26e04d80468133) (w 0x11a049c093008d 0x20c023408f811e 0x22e04580468107 0x11a126c24d008d)) (q (w 0x9ec023427984f2 0x9f613e804684f7 0x11a141c283008d 0x92c02342818502) (w 0x94612880468497 0x11a04bc097008d 0xaec023427f84fe 0xae615c80468577))) (q (q (w 0x11a15fc2bf008d 0xa541484047857a 0x97614a825c8523 0x77212dc29504b5) (w 0x132424f42958f12 0x2e142e98132857b 0x114e14a8ac6888f 0x18d431c82ef04b5)) (q (w 0x115e1a382be84b7 0x11964e180311379 0x1d62233c42d0525 0xa54563846b8806) (w 0xa543ac8ac68907 0x11b423484d6890f 0x214c00a8a3888db 0x1a0c41a87210532))))) (q (q (q (q (w 0xf040ee83f9090e 0x1ac424848308da 0x96a1e0c295158e 0x11a4223425b8d06) (w 0x298441b43f98782 0x219c2d985b1158e 0xfe61e0885507f2 0x1ce4135818306dd)) (q (w 0x1a3c41b8aaf10a2 0x96c41a823914be 0x2e14429810903ae 0x215423784690532) (w 0x60e22983f90782 0x21443a883270805 0x6c55788530e12 0x215423482990afe))) (q (q (w 0x174c09984530782 0x75e0c1884f0782 0x8e403e85ab01ed 0x1a0c2018837106a) (w 0x15fc38487511ab2 0x4cc0088797158e 0xf0442a846903ba 0x75c4248183109e)) (q (w 0xd1c22d40118ba6 0xc8c607834681ef 0x219c3c581dc8267 0xbbc15d40118022) (w 0x1b1413186e11666 0x20dc193846a8307 0x214c1e088550f9e 0x28cc5638a390532)))) (q (q (q (w 0x96e14a81d7958e 0x296a17ac2f50dc9 0x23c21fcc213086e 0x1b3402d86e70696) (w 0x174c1ba89330a9e 0x7ec4e685cf0b8e 0x10b470d41fb8ba6 0x111e37781471b5e)) (q (w 0x1b341a582f51911 0x16c1ba867111e2 0x24cc2e785c703f6 0xa120fdc1eb0ba6) (w 0x28540fd854f0ab2 0x16d45138951139a 0xb44e641fb877e 0x64a142c3c9079e))) (q (q (w 0x51c2d680b705ae 0x17d416b81fa816f 0xdc51882850b5a 0x307a16bca09028e) (w 0xdd639687d10fb2 0x111c3c8878f03f5 0xa142d6872d0e9e 0x7ea223ca09064e)) (q (w 0x3604216841f04ce 0x1d2c19384471156 0x28242d6828506ea 0x113c73388aa888f) (w 0x16b41ba872d16a2 0x22ac249858e88a7 0x32040168b5108a6 0x28242d6872d088e)))))) (q (q (q (q (q (w 0x113c3fb4447850a 0xdc2024c0490926 0x5e08a8191002e 0x1eac516842515bd) (w 0x22d43dc871f002e 0x16b4142872d1afa 0x27ea08ac9e91412 0x114e50f83718042)) (q (w 0x27a4119823d0092 0x45412140499412 0x211c38f8a550092 0x35f44558a3d0b12) (w 0x16b414283750e5a 0x124c22940499412 0x12413982770472 0x27a43d187f30b12))) (q (q (w 0x28f452a8017108e 0x22d43dc871f1156 0xa141ba872d1afa 0x18aa024ca090b5a) (w 0x8450f8ddf09fe 0x28b42498dcf13f6 0x192c1b841159412 0x2c3416e82d9143e)) (q (w 0x4543fb827707ae 0x200c4168a2d06da 0x1bf42c488ad146e 0x1fcc3d2858b0ad6) (w 0x5c42389e90f46 0x1c7c4558a3d14aa 0x1cb46be88b50f72 0x28242d6828506ea)))) (q (q (q (w 0x2d6c37a40178092 0xd1c2c940499496 0x22c14082bf022b 0x8ce50f86fb0cd6) (w 0x9ce13f828b16ad 0x11a119c0210465 0x164a13bc33d0496 0xb4c1b180411b76)) (q (w 0x188c0298e0704ee 0x1bd4024866f0e8a 0x9cc11989fb1496 0xb4c1b183a68083) (w 0x1d143118e0704ee 0x94408a80468467 0xaea08ac23318a6 0x9c014863d0db2))) (q (q (w 0x92c15d423398a6 0x96a139c34709f2 0x2fc213bc02715c2 0x9cc64042858d6a) (w 0x14bc25a81150466 0x19bc3a286230ca2 0x27ec52586f50092 0x12f418b8c808093)) (q (w 0x32c60d40498092 0x122065c21101de 0x6c4e340418082 0x14ac4cf40499452) (w 0x287469b8965144a 0x13c0ee41158042 0x2e1426e80fb004a 0x28c408a895f08e2))))) (q (q (q (q (w 0x1ac4e240258472 0xb4a07dc299121a 0x218208ac33d0666 0x27e4503828d0926) (w 0x1acc244863c83bb 0x8ce51e8ad48423 0x136079804d01dd 0x96a079c09316f5)) (q (w 0x58e6e581a502c6 0x96a0acc15919a5 0x96a139c16301aa 0xb660b1828b810e) (w 0x52c00080750d41 0xb2c4e840018fea 0x92612482b880eb 0x532049c0931a8d))) (q (q (w 0x245450a89b70442 0xb2e0438060829b 0x1d1c0b38d0d0381 0xb762b885d11356) (w 0x4d40b384671355 0x15dc67f8596862f 0x73c186854b1062 0x32aa199c4a70e86)) (q (w 0xccc6048a8b0202 0x4063a184a7045e 0x2702199cc09172d 0xccc384879100c2) (w 0xac4e040898112 0xcce25e83130f22 0x363c08480f90625 0x28dc56283c90cd6)))) (q (q (q (w 0x176c18940f9904a 0x7cc0c581131252 0x138c031809911ce 0x20ac3ec80f9042a) (w 0x24241e489470a3a 0xdb64d58351026a 0x31b450680f10429 0x5ac0b8825b061a)) (q (w 0x4d419989ab06da 0x782199c9091416 0x2e5a0f0c17d083e 0x15dc42b436d8666) (w 0x155c2a581030f7e 0x3e428e894706da 0x784506874306a2 0x282c38e89090792))) (q (q (w 0x1c740f08a0d094e 0x3e64848a0b0792 0xd544a6804517dd 0x8e46c786970322) (w 0x22b451b87b90fb6 0x22d4401830700fa 0x167435d8866808b 0xd562a587be83c3)) (q (w 0xe8a1b6c253006d 0x13c5cb43718522 0x16ac4fe43758952 0x270400d83d7954e) (w 0x2141368226883f 0x176c2f380e10afa 0x167419486bd04b6 0x13c42a5889c810b)))))))) (q (q (q (q (q (q (q (w 0x2b2c67f822705da 0x96c042817906ea 0x14242eb86bd08aa 0x15c42ed8329020a) (w 0x852042c9ef0b3a 0x5e637486e51d02 0x27f40c080850625 0x27042da815d0b5a)) (q (w 0x219a042c41f1426 0xdd6546859902d6 0xa7c5de85c10c5d 0x219c0f084a10b7a) (w 0x7862ce8a8d06ea 0x152c1bac10319fd 0x129c3f583330aae 0x284c01081811a6e))) (q (q (w 0x2144e084bd0036 0x284c01583128667 0xc4a20fc4bd0036 0x1f540c544538bae) (w 0x44c0fc813518ce 0x1ba44948b3b0d4e 0x1e2450a85db0dce 0x11c4031809911ce)) (q (w 0x1cf42a584db09c6 0xf2450587250f7e 0x60407c8347042a 0x2a3c20f89ab08a6) (w 0x284c1998a0d0042 0x2144e084bd0036 0x2642e583128133 0x12f44e0801b1426)))) (q (q (q (w 0x3c420487588133 0xac450540f9828e 0x2143a089ab01f2 0x16b45098299141a) (w 0x284a158c09913fa 0x1962199c5ad1782 0xac41998a0b01f2 0x16b45098299141a)) (q (w 0x216042809913fa 0x27bc2da83d71425 0x21c53a4085810a 0x26604d8a74810f) (w 0x15c4002881b00c1 0x3a642138cfe80c3 0x15c46a48d0d00c2 0x214484874702ce))) (q (q (w 0x70418940f99382 0x24240358a130563 0xa8a199c9c1010a 0xf5e04289090ae2) (w 0x41c61083e3036d 0x1c143858c87015e 0x302443382cf1a1a 0x15c419984f107ae)) (q (w 0x2144848e99084e 0x1dfc33f41079382 0xae411e826315f2 0x28345fb8ddf068e) (w 0x282c38f8a0f13ae 0x2ec11e819a836f 0x177c0ec8af9017a 0x6dc3a184ad1a2e))))) (q (q (q (q (w 0x122c6388a0b0cd2 0x23450789d708e2 0x4c216806b1426 0x26ac2bf8b0104b6) (w 0x7ac09a857101f2 0x69c10e88e71b8e 0x2e744128a37158a 0xc5c41587ed1052)) (q (w 0x109c4a3808d0346 0x24240358a131d32 0x41c15889c1010a 0x27040358a1313de) (w 0x251a083c0851212 0x9b407341a3862e 0x1ac5098107128e 0x39e4e080851212))) (q (q (w 0x3aca070cd1b01c1 0x261c07086090a66 0x15c416540e18d62 0x172c07041b7800a) (w 0x2e7400e8a0b0626 0x20a45628a370ffe 0x10b40db82d1104a 0x15c50680e7039e)) (q (w 0x3e44d58571020e 0x24240358a13011a 0x284a070c9c1010a 0x144e0806b0112) (w 0x21448480e10952 0x58459488308113 0x19e44a3825b18da 0x40411784a70e86)))) (q (q (q (w 0x22407080851212 0x251c539819e81cf 0x21404a89088203 0x26c040409581c2) (w 0x282c3c48a15018e 0x3e44d5842d0062 0x27040358a13011a 0x25940738a0d01c2)) (q (w 0x2544338c090af2 0xc604289090112 0x18c505847112a9 0x155c560824109b6) (w 0xc44a380990206 0x219c2cc84d90e0e 0xecc38f80951812 0x284c04680f91356))) (q (q (w 0x2704042890900d6 0x39c506808901c2 0x20a45d78c2c8063 0x40421682d114fe) (w 0x311c15580631d32 0x1a141358a0b0472 0x26ac1d9865b042a 0x1ac509808d01f2)) (q (w 0x3844e080851212 0x2060738a0d0112 0x165204ac46305a1 0xafc131838f1076) (w 0x19743108095068e 0x28404683510766 0x284c07c89ab0e52 0x2704042890900d6)))))) (q (q (q (q (q (w 0x123c0738a0d01c2 0x282a050c0810062 0x187c3108313150a 0x26c2698665012a) (w 0x23407c89ab0142 0x214484806b1426 0x39c50680e11382 0x2860408031091e)) (q (w 0x1ac44c380eb0dc1 0x20401883130b8a 0x1ac50980e101f2 0xc64e080851212) (w 0x3a6415580630201 0xc45058239188e 0x58404c866504d6 0x2834050842d128e))) (q (q (w 0xecc070808901ce 0x284c04680f91356 0x2704042890900d6 0x24240358a130c82) (w 0x35a018c9c1010a 0xc2040c7bf0e7a 0x331c0b140858f22 0x4b411587588113)) (q (w 0x2a9c12940998eaa 0x21414b8a128143 0xc60188443077a 0x216094824d0705) (w 0x2ae5e880ab03ad 0x1baa063c053172d 0x13c06340d78052 0xe9418a8290818f)))) (q (q (q (w 0x3861b2816d15c2 0xf6114806b0079 0xee41d9808d1381 0x3ae12784b081cf) (w 0xf450985810c81 0xa0421482be807b 0x4061f98e0081f3 0xc4a083c12304b5)) (q (w 0xdd43f541298066 0x2a1c0108a8f0a86 0x196c374850d0252 0x4a63c889c1068e) (w 0x283450583110625 0x1e444e086650cd6 0x2a3c25384da82c7 0x4a418982890d62))) (q (q (w 0x27040b183470dd2 0x1dea094c65b0f22 0x58e36b86cf10ba 0x4a6094854b0561) (w 0x1b843df876702c5 0xc44358898f0a06 0x282c31183130512 0x198c3348347141a)) (q (w 0x196c09489ef0cde 0x3982094c7911382 0x44c6c18967026a 0xf241f784171252) (w 0xc46be88b50fb6 0x64c03e824e82c7 0x1c3438881ed0602 0x176c3588c211252))))) (q (q (q (q (w 0xc438e8a0b02ee 0x172c31b419f8ede 0x1ac43118671131e 0xda4084839e83af) (w 0xd3c2ed892903da 0x1d3c45a882d0722 0x4fc39783bf0062 0x10b409f816f033e)) (q (w 0xca41df84430062 0x2bcc0bc8a0c833f 0x1dec06c87690cf2 0x1dbc22184bd02ee) (w 0x155c1aa40d98652 0xca43bd80d90ece 0x1adc08181e081b3 0x1d3c4558ad701b2))) (q (q (w 0x1cbc1448031024e 0x3660cf8947077e 0x7040dc80d303d1 0xd7c14f830f0b96) (w 0x4241cf85db0e22 0x16c0fc88a7026a 0x10cc0d988e700f2 0x176c49483290d72)) (q (w 0x1cbc3a788b50fb6 0x2472093c3bf0062 0x5e62cb81778a4a 0x1c143b481c115e6) (w 0x15c419481270ef6 0x5ac14a41278512 0x1c342d084f302e2 0x30840e081770e0a)))) (q (q (q (w 0x1c7450586b1130e 0x67c4a38329024e 0xa242b880d913de 0x3642eb810281b3) (w 0x3660cf89470512 0x165c3df8af302ed 0x1c1438787670ed2 0x175c08181278ef6)) (q (w 0x8542e5808082d7 0x1c5455189ef00c6 0x10cc6c781b311ce 0x1ac435c86b71416) (w 0x44c71983ef02d6 0x14744a385db1252 0x22d441687db0f72 0xefc06c8dfd06a2))) (q (q (w 0x60414481290062 0x1c5471588e68103 0x24a46fe88b50fb6 0x60401885db0056) (w 0xddc13c40d98792 0x1ca40f6811302c6 0x21740158929086a 0x1c7c1448747082e)) (q (w 0x5ae0f285a082c7 0x7040b8c1770aa6 0xd1c22a8dbb0d72 0x360c1bb88e7026a) (w 0x1d1c0f681130e2a 0xa242b883c90e3e 0x1ca406c894702c6 0xc46fe88b50fb6))))))) (q (q (q (q (q (q (w 0xac4d580f50302 0xae04081291356 0x282c123871d06ed 0x115439484c91b76) (w 0x1444084850903d6 0x57419485d505c6 0x4a404089ab0056 0xe1416e402b8ede)) (q (w 0x40c0d140818512 0x175c0e081271a1a 0x1c14358808d0512 0x22d44168c210e1e) (w 0xaac032832e81b3 0x66c087869d163e 0x363c15383fb07e2 0x184440182b30472))) (q (q (w 0x2c22032c3510f72 0xc1450685710bbe 0x2c4c0cd81bd030a 0x1c7c50789d70402) (w 0x714458835101ce 0xc5c4558ad70f72 0xc46c688b5105a 0x2c343b183dc81eb)) (q (w 0x10a450681850ab6 0x3d4118823d0576 0x98c0a487a50f56 0x31419f81cb0526) (w 0xd1c22e81eb167a 0x176c494861100ca 0x1ee456b80d91416 0x22b445588b1105a)))) (q (q (q (w 0x39c1a88d8d116a 0x275c39480811356 0x110c0948031141e 0xac484808d0512) (w 0x267c2938d1680cb 0x1de43bb81c102ee 0x20642e83370512 0x149c4a383170b31)) (q (w 0x7040bb83f70692 0x363445a882d0ef2 0xcdc04087471356 0x2424046806510ba) (w 0x4a401882890056 0x29e413c82f68057 0xac1894065881a 0x9fc22b402b81c6))) (q (q (w 0xae2040c08b042a 0x96c187827b018e 0xdec098871106be 0xca417c834d0706) (w 0x5dc0b5408b868e 0x10a413e8e06818b 0x38e194877a81b3 0x96a015c78f0055)) (q (w 0x26004800d001e 0x452006c5d10055 0x3e36f86e519ee 0x3202073c44918b5) (w 0x1cac0bf40f5801a 0x289c48a89b712a2 0x289c19389b68207 0x28f40a98016821f))))) (q (q (q (q (w 0x5a46d483031156 0x363445a882d028e 0x88422e40178b52 0x4a6266809e824f) (w 0x1bd20a4c21b11f5 0xb7a0a9c00d0f12 0x10b4168415d801a 0x58e51389b712a2)) (q (w 0x25441f781b311e1 0xd440898d990e2a 0x26dc48a89330a3a 0x20b40ae80f5001a) (w 0x1c7c3a788b50fb6 0x1e2446d872902a6 0x30520b4c02b0ba6 0x173c004416b801a))) (q (q (w 0x66e2fe85f902ff 0x5ac0b4c5b502d1 0xd1c0ae802b1b86 0x171c004419f81ea) (w 0x173c0dcc54f0347 0x2e7c00441bd9a82 0x70610987a70b8e 0x57400687890205)) (q (w 0x36a43e0410382a6 0x20b408181c1150e 0x5ac2da8d7d116a 0x57407a800d0056) (w 0x40e20e81530e52 0x4d43dc8eb70341 0xecc6c68243116a 0x343e041cb8e3e)))) (q (q (q (w 0x5ac081816883c3 0x57407a802b037a 0xb443c084d082d3 0x28f456b8789144e) (w 0x363445a88ab105a 0x54c0ae800d0b52 0x7a40cd8a8683d3 0x177c0f0802b033e)) (q (w 0xfbc0e5419f82d2 0x16a40f48347024e 0x40c110819b150e 0x5a42ef819f083a) (w 0x54c0ae80f50056 0x5bc02d410383c2 0x23c40b4c42d027e 0x16d400689510aaa))) (q (q (w 0x2340b583bf02ba 0x84c111878901ea 0xac1a3845508b6 0x1f944a8419b81ea) (w 0x2a1c2e981c11266 0xac513810f04d6 0x7841df85b5001a 0x2340b5815d00fa)) (q (w 0x67e3c480f50206 0x23c4688895d0345 0x5bc0c7805b0212 0x2544499813f03da) (w 0xb41d485710ba6 0x5742da800d0056 0x3d4046816b077e 0x67c3c4819b083a)))))) (q (q (q (q (q (w 0x40e0a981e10206 0x14432836306e1 0x116c139834715e6 0x3cc16c419b82b2) (w 0x22a20cfc22102b2 0x1b2409a814f16fa 0x28f456b84d10b12 0x34a445a88ab0f72)) (q (w 0xb544a8819f0166 0x124c0cd8dbb086e 0x2a1c1f780fd0b52 0x6f40a68c110bbe) (w 0x183c48a8221164a 0x1ca40ae80f50056 0x1c7c081838502a6 0x345138a2d13d2))) (q (q (w 0xbc428a800e829b 0x36ec21b842305e6 0x2db422d87b30862 0x1c5447882230aca) (w 0x53e1a38e5d1266 0x68e5cf85c702fd 0x7ac10d81ef06ed 0x1c7c07a800d0056)) (q (w 0x303c11b847a8397 0x43440880df165e 0x1464273884d0a8e 0xf3421082ff09fa) (w 0x72c0d18a870926 0x2b5c422814f00fa 0x22cc3ed8803147a 0xf246be88b51156)))) (q (q (q (w 0x28b4513814d0b6a 0xac307874b13d2 0x1ca40ae80f5001a 0x37e3c4810302a6) (w 0x115425282471b75 0x278a086c34700ca 0x4d462983d10da6 0x1d41a2414d86ba)) (q (w 0x15c408680b3029a 0x1d1c1118a6b11e2 0xac307802d05c6 0x1ca40ae8443001a) (w 0x2340b5810302a6 0x1d63c480f501be 0x49c6e181b90f65 0x173c03a8429068e))) (q (q (w 0x2206fc02b01ea 0x359a081c5c70c02 0x2dec1b180631a86 0x116c139832315e6) (w 0x53611081590166 0x11cc37f86af0c55 0x287c11c88a50d3e 0xb5417982eb17e2)) (q (w 0x30441f7814d1b76 0x72400089b71126 0x28dc51e810312a2 0x22b445588030f72) (w 0x2cc3378d29116a 0x177c54385a901be 0x1ca40de81a30b9e 0x1d431f815d001a))))) (q (q (q (q (w 0x3d40b582210e3e 0x1d22000c7890056 0x1e0c16b800302de 0xac30780171b1a) (w 0x1d431f80f50886 0x341e4815d0b6a 0xe0008a87028e 0x524367827d0c15)) (q (w 0x30c0dd8933091e 0xf240ae85b50056 0x1d4214800d0002 0x2dca00bc0f5068e) (w 0x10a4367827d00b2 0x1f640fd40598c46 0x44c7198eb5103e 0x5c02c81491266))) (q (q (w 0x110c307845907de 0x5742da80750c7e 0x45438147068e 0x340d180031496) (w 0x23c200bc0f50056 0x1e1c0f986c5039a 0x36bc26386f90326 0x1f640a381bb0bea)) (q (w 0x20b4467882b1636 0x92c14240599b52 0x107402c89510866 0x2a1c0018a4b002e) (w 0x5742da802b0346 0x3439480010792 0x3d41a380750852 0x10b408983b4802f)))) (q (q (q (w 0x86c5358933027e 0xac307801703d6 0x42da80f50886 0x5e006872902ba) (w 0x44c4a881ed114d 0x10403189331c2e 0xa0407c8e5d0576 0x10a41a38017136e)) (q (w 0x1c7c03a80f50056 0x41e4815d0b6a 0x24ca00bc00d0e52 0x2a1c07a8911164a) (w 0x72c0d18003136e 0x19bc01587290002 0x106006815d002e 0x34c06782a90021))) (q (q (w 0x52436782870642 0x264a008c4370f62 0x19c4311821116ce 0x287c11885650196) (w 0xf6c022836b11e2 0x4449981130e2a 0x28b44f4845907de 0x10dc45a87b90fb6)) (q (w 0x1b643284011936e 0x98c338862317e2 0x2cbc1568a1f0462 0x254400883230266) (w 0x200c4db87450082 0x34a40d188b50006 0x5c337807d0396 0x3d4006802b0e52))))))))) (q (q (q (q (q (q (q (q (w 0xf240ae85b500ea 0x2cca000c7890002 0x29e436780d90c46 0xd1c21484b908ba) (w 0xaec1278a4a8007 0x2eac02d826302de 0x16d41df813f085a 0x674094401180f2)) (q (w 0x26dc1ae806501f2 0x88c49988f10022 0x254400181eb0436 0xac01683a90e86) (w 0x2340b5815d001a 0x3d41a380750852 0x14c15f40118002 0x1b3c13e8d6b0c16))) (q (q (w 0xc53c87b30e0e 0xd1c214845b08ba 0x463c480108007 0x51c05b82d7088d) (w 0x18fc221860f150e 0x19bc01580b300ea 0x5ac0ae801100fa 0x3407a8001011a)) (q (w 0xac17181e10346 0x9d200bc0f50002 0x3fc0ce8a790406 0x403a835d005a) (w 0x782020c00d01ea 0x24cc478804102d2 0x5c10d822314d6 0x16d4221800d0c1e)))) (q (q (q (w 0x3d4000808d02d6 0x44337802b0166 0x4bc1c0400182ba 0x63c480008023) (w 0x7dc0f185330011 0x8541a386e70b9e 0x4015855f01ea 0x289c7578a1e802f)) (q (w 0x19e43c4893302c6 0x40c00485331656 0x7dc2e9802103c6 0x2c0f080170b9e) (w 0x3d4006802b0abe 0x24ca00bc001097a 0x16b43c4895101d2 0x2c0f08055150e))) (q (q (w 0x86c109822102d6 0x3d4006802b002e 0x2d4a00bc001097a 0x1e240164041905a) (w 0x15400b80f5001a 0x1832000c02b0002 0x78c59581030a66 0xb02006c5cf0c3a)) (q (w 0xd1200bc2e905de 0x27f2015c27f02ea 0xf3c15a403d807a 0xf601e8908808b) (w 0x14e4d0808d11f9 0x26c202cc167093d 0x172c004407586a2 0x30e09f8648816f))))) (q (q (q (q (w 0x3442065c12b0781 0x136a067c571025a 0x34e23e84a70a0a 0x217206cc20b06a5) (w 0x110c64e40df84f2 0xb4c1b183a481d3 0xa8446340f58876 0x19b450e80ff931e)) (q (w 0x1cfc20387508253 0x53610b81a28293 0xada0a7ca7b1369 0x207452187ff0786) (w 0x54e1358731102e 0x32420aec3fd0e05 0x15745f941638662 0x5a6064833903ce))) (q (q (w 0x68a0b5c05513f1 0x12fc537416f8436 0x11140698bf2833b 0x28c65640d38fd6) (w 0x6cc10783ef10ba 0x185c29d854511de 0x1f6c3c187e110ee 0x7f40c783b50fa6)) (q (w 0x44c0fa894f0762 0x1ac44ee84fa8147 0x1bda0c7c3470846 0x2b145218ad7030a) (w 0xd443e987d10fae 0x83c0b4885c830b 0x65447780630366 0x4e43d581850e2a)))) (q (q (q (w 0x279451480a3026a 0x44c0fa894f0e72 0xd440fe83b100d2 0x5dc38285a080d3) (w 0x175c27d877b17e6 0xed442e86b9026a 0x15c420e84390866 0xeac32f80688147)) (q (w 0x1c941d8835113f2 0x253c051818f143a 0x7f4089873903ea 0x3262034c3471262) (w 0x172c0aa8bd718da 0x1a42eb82150273 0x24c408981f5129e 0x175c09c406997d6))) (q (q (w 0x1fb40d5803a8273 0x20ac68f8ac50fb2 0x14742f5842d104a 0xec41a8811303fa) (w 0x4e44a7813f0e4a 0x287410a89e51452 0x16c45f5803b8042 0x24c439c80691962)) (q (w 0xe8406f845480d3 0x4e60b9843701bf 0x36ec35c817109f5 0x15c43a3834701be) (w 0x13ec3bc841481bf 0x36ec1cc824882d3 0x2edc047816908aa 0x4e4113834701be)))))) (q (q (q (q (q (w 0x26d45f58cdb068e 0x244c5098a2500d2 0xc84064856680d3 0x1b3c16d8b890dce) (w 0xeb2047c42904fa 0xb6c2d08263026a 0x13ec2908bf3095a 0x23c42e81b30bae)) (q (w 0x10a43a185710146 0x26d439a83b106a2 0x284c65883470272 0x34c0898a1303fa) (w 0x23e03489131262 0xaec113808304ed 0xd1c14080f919b6 0x16c401d40a38852))) (q (q (w 0x26d439a81f51962 0x284c047894f0146 0x1a448989310226 0x19cc2ed8a1317d6) (w 0x166201dca13193a 0x253c09a8bf302aa 0x44c1a881f50656 0x1a62eb8021143a)) (q (w 0x26d43f5817d1449 0x28743928bf917e6 0x13ea047c5d70042 0x4fc4da87471a1a) (w 0x28e2b88913026a 0x1cf46868091176d 0x26d43a385cb09f6 0x158c44f8a2501e2)))) (q (q (q (w 0x62c031807711de 0x9ac1e1836e8123 0x28944cb8731136a 0x13ec07f8bf302ee) (w 0x1ac44c385cb0bae 0x1f4452189e51452 0x3262b8807d032a 0xd441318a771369)) (q (w 0x28740da8307069e 0x6543eb87ff0192 0x6bc05640c980fa 0x3b40e181c7046e) (w 0x1f4c56283db0fc2 0x55a056c113032a 0x2edc16982570162 0x61c27d80c50da2))) (q (q (w 0x1d1c2b886b10dca 0x225c60740b18696 0x28743368259055e 0x2b41f783f10162) (w 0x14fc29e854511de 0x7d430b89b50a76 0x28a4064894f0bd6 0x1f5c3ff87d313ca)) (q (w 0x1f40ca87db10ee 0x2fac3b7811303fa 0x35c1ab40ad93f2 0x1cf46868bb7090a) (w 0x26d43a385cb09f6 0x244c2b885d700d2 0x2b4498803b1426 0xec14e89311396))))) (q (q (q (q (w 0x284c5f589131426 0x2892034ca1301d2 0x34340128bb7061a 0x13ec3a384a10a96) (w 0x28dc521851d136a 0x1c942b887d30fa2 0x2443b78021143a 0x175c047894f0146)) (q (w 0x44c0fe803b053a 0x8450e85711262 0x244c50980691962 0xc9407240259396) (w 0x2940c5813703a2 0x2faa01dc1ad00ee 0x284c0748a13004a 0x965098beb0bb6))) (q (q (w 0x1252034c95d164d 0xffc08983b11616 0x24603b829a811f 0x68a047c13f011d) (w 0x290c307851d14e2 0x28c41a88a69102e 0x244c1d880250ba2 0x28c0b789308147)) (q (w 0xb02051c0251396 0x2b6211825101ae 0x2c6214828111d5 0x1dcc3538177164d) (w 0x4d40c587d3117a 0xd1c3918afd1a2e 0x24c41ff81130e8e 0x28c405189b51cba)))) (q (q (q (w 0x14840d181eb0ba2 0x244c01289cb00d2 0x1744518875d00fe 0x36c50840c5804a) (w 0xbc4179804d01de 0x2db422d84371b76 0x190a026c5650446 0x71456b8af90efe)) (q (w 0x115446188bb083a 0xbf4172877305aa 0x197c27481770d4e 0x289425b87310c42) (w 0x4c05680b1143a 0x346464a8135091e 0x27945148afd1a2e 0x3974498874713f2))) (q (q (w 0x1d741a3804d11de 0xfe44a785d11462 0xffc391807f0ae2 0x397449885d11462) (w 0x272c05189b5018a 0x28e0128055004a 0x25c1608c711a9d 0x24c204bc21504b6)) (q (w 0x253c0f5821b011e 0x28c448981c10346 0x26d401289cb0ba2 0x2b648980a300fa) (w 0xcb421785f715f1 0x6bc05280a90632 0x71c0ae81010ee6 0x2b1445e87e90386))))))) (q (q (q (q (q (q (w 0x62c3e987d10fc2 0x1d741ff81130e46 0x4d403f8afc814b 0x27945148627014a) (w 0x1f414e85d11462 0x2b43a389130146 0x23bc0f581c1129e 0x68c10d893100d2)) (q (w 0xea052c0251396 0x1edc0e181c701ba 0x207440f87c90fb2 0x1f411c81db16c2) (w 0x287201dc3ff0226 0x23bc498803b014a 0x1a44a781eb0436 0x279451481c10346))) (q (q (w 0x272c2e88a311226 0x27e4051829d004a 0x9201dc02500aa 0x1e3401d40258ba2) (w 0xd62012c0251462 0x4ac606403b894e 0x2c04571825a8147 0x26e04d8571036e)) (q (w 0x2be2052c78d187d 0x28dc3f68ddf047a 0x23bc1cb88251056 0x4d415c821d04c6) (w 0x24c2388035034e 0x2bc5c280130546 0x10b432a87250cbe 0x253c27d8a1d0bd6)))) (q (q (q (w 0xd1c0db80d9031e 0x27e449889e51452 0x15c439c83511396 0x3640124013804a) (w 0x166414786e48127 0x1ac40ad81771676 0x3abc50e80a3130e 0x24c4a7842d05a2)) (q (w 0x172c00985d7118e 0x26d450989cb1262 0x284c5f58025144a 0x1b9c14785368027) (w 0xd1c27d86cd095a 0x284c5f589cb0852 0x2b1423b88a48127 0x10b468f8391104a))) (q (q (w 0x177c4a7847103e2 0x14dc1a48135170a 0x13ec2568d0d0caa 0x15c0948a1d0e6a) (w 0x942b885cb01fe 0x1d0c1a889f91262 0x4c04988590ce6 0x19ca009ca13136a)) (q (w 0x1d1c2b88d0d09f6 0x4e009802502ce 0x272c00982210345 0x15e0748013804a) (w 0x15c50980a50025 0x272c012809b0027 0x10b4230894e80af 0x287475782d109f6))))) (q (q (q (q (w 0x4c49880250042 0x24e02b8a25136a 0x1c8c00a80211439 0x21640498a3107fe) (w 0x28940098931136a 0x384563401580ae 0x1d1c0b380611132 0x272c0128013002a)) (q (w 0x5650980e900ae 0x12742b88ae3158d 0x940098015045e 0x2faa009c01300aa) (w 0x53450980130bb6 0x4e55380250026 0x104200ac5fd02fd 0x7e40c640258026))) (q (q (w 0x281a02bc8ef0a42 0x24e0098061959a 0x2f6a04dc11307b1 0x11fa051c7d10e02) (w 0x28c1f040a98026 0x27e4503852100ae 0x28e0898013051a 0x28c056c34b0099)) (q (w 0x397449840a39226 0x28e4da83f90146 0x1e043c185070715 0xffc53485e9102e) (w 0xec41a887230226 0x124c489828d013a 0x281c1338a1313f2 0x99c50980a30026)))) (q (q (q (w 0x28940548a311396 0x399a051c013140e 0x17a440b80730f06 0x1c8c1ff8a6907c2) (w 0x27e404e83b106a2 0xcc518863f051a 0x244c4da8013140e 0x316103893080e7)) (q (w 0xa344fc807d07c2 0x26d41d883510026 0x44c06240c99226 0x28c406480731226) (w 0x1ce0098a070066 0x28742478889164d 0x2d8438082390b1a 0xcc518891314d2))) (q (q (w 0x1f4c5628013140e 0x44c0c887d1147a 0x3dc03e85d31262 0x10dc3a283f90e66) (w 0x945098a7100e6 0x73c4e58a070146 0x244c009828d13f2 0x7e45b7871480e7)) (q (w 0xfac0ef88ef0352 0xffc59389130226 0xfe451885d31262 0x945098a710ba2) (w 0x4d414689f9039e 0x1cc0a389b5086e 0x272c0098a071226 0x157c010800c80e7)))))) (q (q (q (q (q (w 0x29c46668b26801b 0x73c03980251426 0x26e1ff809a80e7 0xec44fc84930375) (w 0x1cc4a78013140e 0x8cc3e840a39226 0x134498811300ae 0x289405189b51cba)) (q (w 0x281c039894f0282 0x9450989130026 0x28e4e5834713f2 0x1b2c161830b0361) (w 0x1e1c0a587dd1136 0x233c2278ab5108e 0x20b43e887ed1636 0x14742488d811056))) (q (q (w 0xec40dd809b085a 0x3162fa875d0282 0x9c04f804f0e99 0xa0407c804d0576) (w 0x1ccc06289b50e8a 0xd1c051863f0852 0x253c4898013140e 0x284c2e88a3100e6)) (q (w 0x9e4fc89cb004a 0x26d464f83270189 0x4c5038073129e 0x284c2e88a311226) (w 0x13e01389f9004a 0x7b41ff85f500d9 0x1cc4a781410226 0x17445188013140e)))) (q (q (q (w 0x9c14e80251426 0x397450940279226 0x24c402789cb004a 0x26c04e4027804e) (w 0x281c039894f0282 0x174451889130026 0x1e1a027c0251426 0x18c20e818d1816)) (q (w 0x1b0c172801708aa 0x17d40108d6908fa 0x174451881410eba 0x33040098a0712ae) (w 0x157c10a86e70d8a 0x7b40898347004e 0x13c4da8e5d1262 0x253c0128a131396))) (q (q (w 0x287200bc91300e6 0x1f4c0108ac50432 0x244c0098a071bca 0x17445188073129e) (w 0xa7401380251426 0x94509809d002e 0xaec1778260802f 0x1b414080b10042)) (q (w 0x7b404d83ff136a 0x28c448981410226 0x1cc4a785f50ba2 0xd1c6608013140e) (w 0x9c25e80171cbe 0x2744e580251426 0x1b200bc0251426 0x50408981ed07fe))))) (q (q (q (q (w 0x17d400b829d013a 0x4c5038073129e 0x284c2e88a311226 0x384c2714017804a) (w 0x26d40478063008e 0x1db45ba402783da 0x25c1cd86d509e2 0x9c04084550576)) (q (w 0xb9416382c905de 0x35a4312847d0d86 0x17445188073129e 0x33042e989310042) (w 0x284c2af83470dce 0x15ec10a89cb004a 0x244c0098a07002e 0x9c2a18b26804f))) (q (q (w 0x281c00b857b068e 0x9450989130026 0x14d459340279396 0x7fc11181f7008f) (w 0x62c048806311de 0x8e45b0881f0fb2 0x44c0f68027053a 0x842e98a1d1262)) (q (w 0x174451880170af6 0x253c0a080251426 0x4c50389cb00e6 0x1e3404940179226) (w 0x22200bc017004f 0x32a027c159174a 0x381404381a1023a 0x284c0798221039e)))) (q (q (q (w 0x174c509406d9396 0x17bc0d785b880e7 0x106c03682ec810f 0x49c2e88dc307be) (w 0x945098017068e 0x9c01280731396 0x284c0cf8016804f 0x28c45ef8027004a)) (q (w 0x11c01140278152 0x1b141a5856501a2 0x2be43c38a1d11de 0x1fb446782b300ea) (w 0x20ac4168117158a 0x10b452c8b21104a 0x177c2fd894f02a2 0x6f4391875d07fe))) (q (q (w 0x8842e885cf1462 0x4c5038a2913ca 0x9450980270166 0x272a011c931002e) (w 0x284c0118047814a 0x4c64f85d3004a 0x1b60128a13136a 0x884039cad31395)) (q (w 0x284c00b8013140e 0x66c0364075804a 0x18640f24089802e 0xb9c17981bd164e) (w 0x304407e80891b76 0xcc518878d1396 0x284c00b8013140e 0x1d603a806d004a)))))))) (q (q (q (q (w 0x1a7c380825f14a9 0x4d456288a5147a 0x4cc74f87fb0ff2 0x8e433686e50646) (w 0x14b44448a1d05ca 0x2c9c2ef86190a66 0x4c50381bd0b9e 0x1d144fc80270166)) (q (w 0x5c110806d1822 0xffc39980251426 0x4c50380331462 0x27e401388ef00f6) (w 0x281c0198a3117be 0x2b45ef40278026 0x1d40198a31004e 0x945098013140e))) (q (q (w 0x11a013c93100da 0x9450980271cba 0x8c4da402780da 0x1e344e58221009e) (w 0x5c01380a91462 0x281c39980251426 0x9450985d30026 0x3ec0a389ae802f)) (q (w 0x4c12940238532 0x1ac4e64025802e 0x4c1b64027922a 0x173c0814047802e) (w 0x1b60928906809f 0xd8203ac2e11411 0x1d6a03dc351075e 0x28044f689bf02a6)))) (q (q (q (w 0x5c14c80131406 0x24f2044c38508be 0x51403d863b00d6 0x1ac47a407b86a2) (w 0x1ac3e3408f927a 0x26e23580168127 0x120204ec78d00e9 0x5c00987cf0112)) (q (w 0x4c00b809d0136 0x27641387868113 0x43a012c0250739 0x5c14c801304a6) (w 0x28e3c580890136 0x51c07880211385 0x6c4de89c51342 0x22400b82990146))) (q (q (w 0x174450640a38136 0x26aa052c0170532 0x22405283270ba2 0x174c49640a58136) (w 0x26bc011835107c2 0x1f42d583c5141a 0x22405180a5021e 0x8e04d80170532)) (w 0x17d429d8de70c39 0xf14379806f0bbe 0x124c333807d0b56 0x37c3271356))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,76170849932309730903359528),(3,819742003801809029),(4,14631420108),(5,1013416031312355400),(6,9298203971972585037984),(7,614090199279714842849350058170),(8,102815344336948),(9,14429388853),(10,123710025187543),(11,16643981365),(12,1013416031782412340),(13,16711688264),(14,7261984144513478249273217291558953),(16,1876169),(17,55010552470450616203124761),(18,1121462284355903541),(19,1135044003617046552),(21,968374534258720808),(22,9298122889581065871412),(23,138548733771828),(24,15033172057),(25,2072663),(27,138555176222816),(29,8560329705424642711685),(30,123159664394264),(31,122060220711091),(32,130870020281816208548028441),(33,31133566489232894025056287),(34,864774699459551289),(35,68177774772277),(36,65977878904896),(37,129659876868988179732037639),(38,1013416031312806033),(39,15101321375),(41,819690320177823768),(42,15101255881),(43,46528010385273302637171533040167600148),(44,9076766462650870865972),(45,693273021061321328070676889617),(46,614090199131996715687700930599),(47,129661279010719206201335825),(48,136353804157048),(50,9076667382909312073768),(51,51509978423460749717120252819319996420),(52,9150598488686549147768),(53,16711688345),(54,117655797940248),(55,262728229289194500590328645193562482483222),(56,127008962355252),(57,136352327729239),(58,136903559970902),(61,338947491795477554617877329300543116845097),(63,1117016417613045880),(64,905329640255578152),(65,79723788034088),(66,846760851511083048),(67,126035128790718919200727069),(68,65976469463065),(69,9335020881330796134440),(70,12953264180),(71,1121483172929060888),(72,693263348474060198129959075857),(73,136902150111256),(74,257522661627091298389806456873),(75,8301940153461221933096),(76,136902620684340),(77,8053497896),(78,11474424317880449089598),(80,2072825),(81,6715155328116170596377),(83,8458074321168365905515481684746257),(85,74356870830507987494273144),(87,1026936177184374916),(89,15099961385),(90,16980295833),(91,16980230348),(92,138546787024920),(97,693273020434127527064704851976),(99,135254359744647),(102,574474001627545014367587590276),(103,118211258556468),(106,104465886683271),(113,1139548160517480500),(115,17879282284589851341294028131688178508545904571088041083740185),(117,1031424929914322984),(122,9076622338665963839638),(125,136896043286552),(129,123710025072799),(130,139101174235188),(131,81922609938484),(134,1107991623486570536),(135,623991299749632836744430034969),(138,12483698728),(140,136901412061238),(141,84122639949876),(143,125357748543540),(144,17282053248811273806551123588829839368),(145,10000425012),(150,10268876852),(151,10537312308),(152,10000310324),(157,2393557092557860778727297257775123),(158,127008962437172),(161,47189743978921096183509524786616369169),(164,136904567349288),(167,9150598488684267241526),(175,125358687879268),(177,869298094457872424),(178,136903559790678),(181,1117016417075396680),(187,129756265242800),(188,74357645769419814023585968),(189,1031430429486719028),(193,76170886951889318751567911),(195,139103590383803),(196,15053020597939398524959),(204,3449191),(206,7261394825205866787613918974517317),(209,15101255840),(217,869299194304913553),(224,123709488111775),(233,936859236700430472),(235,139103724937431),(238,6937198167393267421107041014636569),(241,123709756670112),(251,123709957939360),(255,1013416028762390664),(257,1134989028707237940),(258,1022566885453503851782761398297),(266,15638011944),(271,135800693096500),(274,8191322751509583790132),(276,123153624596567),(278,16712122408),(281,15237474523479363805209),(287,881448370804924729788666847237),(290,49187358565167906968323662714765377540),(291,95118829191208),(294,90718635196456),(295,125905154768936),(297,16980582614),(298,125905692565556),(301,9798992004),(302,1026915284114505769),(307,16643792983),(316,100617059360808),(320,127005875298344),(321,127004801294376),(325,689131016531509288),(327,136354408833144),(332,2040039),(335,12013690932),(338,309520072470598066507396587561),(346,105563317805080),(348,792724804889280552),(349,1044931881714614312),(350,9076829514694921470004),(351,1044931881714384936),(352,1044931881580167208),(354,1769972931565568044),(358,138553900974145),(361,12483674284),(369,106115154313268),(370,1135037413527748797),(374,105015575683230),(378,9298230995219213844621),(381,571997215223580456966013124756),(382,138554371768492),(384,71335072983965762107768884),(388,84628017435285879810891796),(399,860291444891828382),(403,3800421132487614603289),(404,139101174472756),(408,106114751782952),(410,136903559659592),(413,323987365606065701964321156655131144691720),(414,11879686184),(417,62871669760841433184608308),(419,12953460776),(422,135802303840308),(429,14646976032994075500562),(430,12282388532),(431,12550823988),(435,16913465568),(441,9076766458802043297844),(444,103914923008052),(445,103366039732276),(446,103366039601204),(447,97867541938228),(449,103365100077108),(452,963870386418819095),(454,11437260579666835849238),(458,819741999438700567),(464,104465886920854),(468,123708011438132),(478,15033958525),(483,136902620020800),(498,8560329705974398378119),(499,136904298168416),(502,16711950401),(513,16712015912),(514,106115489980576),(517,90169886793780),(518,106115557072948),(519,106115556941876),(521,1108007568553533587),(524,16644751446),(529,15638241320),(532,15638257704),(537,106115691282591),(543,864796144500588702),(549,103366039478324),(559,1491011),(562,864775247806136384),(565,2039848),(572,1459208065542299657),(588,695793636376379212890335068222),(594,103366375276596),(600,100616321007668),(601,103367511454560235886788630),(604,106114483224628),(614,103363288014900),(623,118210654576692),(627,15053020595190753755202),(630,97868145918004),(633,1062975421308510260),(649,609133602644441514852582883474),(655,103366375145524),(656,9150485859658302169097),(668,115462210887732),(672,126035128835749417312296977),(688,106113543577652),(694,302092432050355293726123016211),(701,1117002664724062233),(706,968358592548855860),(716,122060220711062),(719,693273020434064476669653205009),(723,1121523861571182644),(734,109411407282228),(755,135802303709236),(771,40877614981350712287078843122203680841),(777,8412697197792869286036),(793,1121506268646277172),(807,127558717841460),(811,13208364209366676987945),(827,136354475253880),(849,869295345074602036),(850,118208238657683),(862,12617670708),(863,9076662876008936013876),(867,31435871780660690543042582),(873,125906027847732),(874,131407076245678),(886,68912350773723970624888857),(889,1906764406486890619787100750528520),(946,136902083084342),(975,1751936540138848260),(976,11437233557518174904345),(981,1823994134176776196),(982,1842008532686258180),(986,138555109081153),(989,1040455223410835663),(990,14499618272979467206722),(998,107599010100150317097787465),(999,2040009),(1004,3514649),(1005,3547417),(1008,3416349),(1011,3547421),(1012,3383583),(1014,3514655),(1023,3481897),(1026,14942340130748496445506),(1027,122060220457095),(1028,309521885896220999687650746397),(1030,1842030525603495980),(1031,126035018231867610875183154),(1040,122060220211335),(1046,3547447),(1054,262472003526792244406432153644),(1057,812120101569158100485778120709),(1102,4422080338314117699579800034803847),(1104,11437373169657520111647),(1159,900820536761442329),(1163,8560302678328783478967),(1193,1022571721747150195846537592854),(1200,14942159953224739758086),(1219,139103590424753),(1224,123159664631894),(1229,2150158273491347520844867620093956),(1244,9187347844052699832470),(1260,3969690553638714945877731433676775144420655140),(1288,1071986468787331217),(1301,14905446623357811671084),(1303,117656066457686),(1307,3416421),(1310,3383639),(1313,3383607),(1314,1785005566613209172068741805162504),(1318,103668635803040358059900936),(1320,19608019699756604890786126845876289553),(1326,3383679),(1327,16712007895),(1335,108203214782563847118823494),(1340,106115557081140),(1358,819739254820618292),(1359,1116976830227611700),(1360,139104060145843),(1362,262470492037476332793191841836),(1363,2040023),(1365,109959216545864),(1367,2039991),(1374,13208332683068834390054),(1378,3416373),(1385,136347495620673),(1386,12618036865012607475737),(1387,3383655),(1391,1819512527466643500),(1401,12953534641),(1404,389300641935207681905832873525591345864708),(1406,135254830145686),(1407,2231322579063310946018978504687638),(1414,1783483730447679532),(1421,3514711),(1425,16711983287),(1427,136354543026296),(1429,9298230997419579539660),(1433,9298230997419579277484),(1438,869283245211238424),(1444,118210789040275),(1449,93695551328666361425813529),(1455,3449113),(1458,4683326650489069007793946632492502229574647825),(1472,849258302821425414186044153894),(1473,1108009218089869462),(1474,14430011540),(1485,2040037),(1486,3481959),(1492,9076667379610442629270),(1493,217894373905014535678849130504),(1497,16711983319),(1499,9150553435095270719608),(1507,138551351017569),(1509,1013416030843027613),(1510,11437373172956122243091),(1518,138555177050236),(1519,136352327770232),(1521,886400735277397602011667947561),(1522,139104864895072),(1530,123709957988512),(1535,136904499298358),(1536,87971199107205),(1542,125908510998661),(1562,1108016912255041711),(1568,9150553421901131186296),(1569,108203214782563847118823462),(1587,107598678076773038438522948),(1591,812120101089506725772310945817),(1595,732891939054749633958316810245),(1604,7637744768021773295756),(1608,869298094457880751),(1614,16644571233),(1622,7674633752569565028492),(1624,1117002665260949529),(1630,262470492037476332793527459884),(1650,2231322579063310946033274303594518),(1676,1108007568553951367),(1701,136899398795288),(1714,68627683121560512525266279196591964182),(1716,72241878047169870420320452),(1728,1022566885453503855081363529753),(1733,255046176938117856474140295190),(1774,107598678076772488547999780),(1775,107598678058758090038738980),(1783,107603142224867673034735652),(1798,1062963875161702575),(1799,9150337241971252297848),(1823,1139547607807819828),(1835,58337386136381010359820311),(1838,123708011634845),(1844,695750715082163462507994734617),(1852,69121965406459675224003245069211983910),(1855,846786653983331404975054176263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677564 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x171c0818bf50011 0x395c1c480a58b9e 0xc9c4d5801300de 0x247a037c0890136) (w 0x29449d81ed0ba6 0x26ac03780a983d6 0x26c01183271342 0x26f2011c0a30112)) (q (w 0x5c011801b0f9e 0x28342e882cc8047 0x5c14c80230f26 0x1e341f389aa80df) (w 0x8c3c9806f064e 0x1be00b80890136 0x27ba044c7930045 0x28e01b85d10f9e))) (q (q (w 0x8c03780890f1a 0x8240524023802e 0x2262fa86f280df 0x2abc01140ad8282) (w 0x9400b4023802e 0x1e2c1298026804b 0x9e0098023002e 0x84c47f40b18f26)) (q (w 0x3ec03d80a5041a 0x5c009802300da 0x834052407b8166 0x1ee3c6807a818b) (w 0x1ec049878d0ec9 0xf404d8017008e 0x11e00980230162 0x352a03dc0a3002d)))) (q (q (q (w 0x1192051c0170046 0x5c00d80fb054a 0xf405187230166 0x1e3400980230162) (w 0x11c058809b00f6 0x1ec557811880f7 0x292023c017008e 0x12ca03dc08f167a)) (q (w 0x17d421680951702 0x2560a8826b0e6e 0xf4059809300f6 0x11ac2d184930cce) (w 0x4c03688ff0036 0x8c00b80fb008e 0x124c3338094808f 0x1ffc5ce801d08ca))) (q (q (w 0x20944148ac5146e 0x314135808f1142 0x1ac07d806d0eca 0xf40598017008e) (w 0x26c0098023004e 0x96a009c0b1004a 0x17f40bc401787ca 0x2ea200ec00905ca)) (q (w 0x8e3a3816d06ca 0x28ba012c5d7016d 0x13c0fb40278066 0x26f400589a6808f) (w 0x13e1a386e68017 0x2412009c0010025 0x2a9c64e406b80aa 0x17445098013011a))))) (q (q (q (q (w 0x4c0178001154e 0x1b405a802e80db 0x4c04c402f8026 0x80c205825a80db) (w 0x193c15d82c100a2 0x4c1278423068e 0x3ac369810680a3 0x23e009835d0056)) (q (w 0xda045c0130115 0x2a9c51840938f26 0x52464e40958002 0x26e0988c0c8133) (w 0x22e009824f0115 0x5245f280950132 0x2f9204cc0950002 0x2ecc04a8001193a))) (q (q (w 0x1684620894e8147 0x1b94135828f1756 0xb4c64886d1136a 0x7f4279830104aa) (w 0x24c4382870d02ee 0x38c5508a25004a 0x75c4c385db030e 0x1f419485710d62)) (q (w 0x17445098cb113f2 0xbc48980130042 0x404a80a30132 0x40304095954e) (w 0x1444e64099812a 0x28e04c80518126 0x24e04c80931399 0xa64591810f0035)))) (q (q (q (w 0xbc48a80a30126 0x94c04a809900ea 0x272a049c0950132 0x28c41db83bb0116) (w 0x401789130126 0x2edc15e89ca8117 0xd7404786d30796 0xbc48980930e8e)) (q (w 0x26d2047c0130002 0x184000808f0116 0x14602880618002 0x1441dd8b23136d) (w 0x18401789150126 0x1e34017c0610142 0x1863c5802e80a3 0x272a045c0011225))) (q (q (w 0x22a047c0510002 0x22e009808f011a 0xd3415c833114f1 0x4c68c8821100e) (w 0xe441328a2a811f 0x15ac0434093871a 0xa7c091837e810f 0x16642de821e812b)) (q (w 0x26a04cc01315fa 0x184509409b8026 0x1e6401740a18002 0x4c04a40a39426) (w 0xb0470782ba812b 0x25421183470c9e 0x2564e58013049e 0x52052c00100a2)))))) (q (q (q (q (q (w 0x28200acafd1706 0x449880a18ba6 0x2ec24b804a8163 0x44412287f10f3e) (w 0x1ffc3ec818b0216 0x4fc3d088291056 0x68c4a788ef03d6 0xe1422f81c100d2)) (q (w 0x4c333826b00fa 0x189c4fc878d1396 0x84052808b005e 0x281c0308a130162) (w 0x1eec593404b8002 0x184509804b144a 0x12e0008a070ae2 0x23bc2b283430365))) (q (q (w 0x17d473480c280c3 0x123c02e40b1885a 0xcec3c186f3040a 0x1b34593405d828e) (w 0x16c02e87d0816b 0x28940a3807d03f2 0x284c05a8061064e 0x2c44a784330f16)) (q (w 0x19c43c689cb00e2 0xc9c51280a11262 0x27e403e804b0af6 0xbc04580a50042) (w 0x284c2e780130002 0x12e000802f0f16 0x117c4028cbd0125 0xedc04a405d870a)))) (q (q (q (w 0x22c02583bf0776 0x5b40ba825a8097 0x28c3a380150136 0x402589b5140e) (w 0x2ea43698bb6802b 0x1d1c00a89cb02f6 0x44da835d140e 0x2b200ac0130096)) (q (w 0xea4171894f03d6 0x1e2c50980618026 0x15ec052807d005e 0x27e400a84930116) (w 0x272c09e8a250042 0x12c00089b500a2 0x2cc33b40158026 0xbc0008015014a))) (q (q (w 0x290c6b240159736 0x241c04689be8043 0x4c008402f8026 0x12e009837a8023) (w 0xdf2028c01306fd 0x4c20640718026 0x24e00983828117 0x46a04ac013025d)) (q (w 0x4c091409b8026 0x28e00981308143 0xd72052c01307a5 0x4c1af40ad8026) (w 0x2ee0098378816f 0x2a72061c0130651 0x4c54f40c58026 0x32e00984a48193))))) (q (q (q (q (w 0x29e2068c0130961 0x4c25c40d38026 0x36600984cc81af 0xb8a06dc01309bd) (w 0x4c27640dd8026 0x386009835a81bf 0x47a071c0130a3d 0x4c29c40e58026)) (q (w 0x3ae009844a81d3 0x169a076c0130b09 0x4c71f40ef8026 0x3ce00985e681e3) (w 0x1af207bc0130d45 0x4c35f40f98026 0x66009801881fb 0x1bb207fc0130c65))) (q (q (w 0x4c05c41018026 0x40e00981048173 0x4b2016c0130059 0x4c2b041058026) (w 0x42e009840e820f 0x892089c0130751 0x4c04641178026 0x466009824c811b)) (q (w 0xdca08dc013048d 0x4c042411d8026 0xe0098002810b 0xaa086c0130219) (w 0x4c032402b8026 0x14e009805280cb 0x162067c013019d 0xc9c4fc40138026)))) (q (q (q (w 0x42c0384059940e 0x241407f89f8823f 0xde01b8a3081ff 0x2892091caa71225) (w 0x5945034125954e 0x4a60008a12824f 0x4ae39487351369 0x96a096cc9d0251)) (q (w 0x972097c0f901d6 0x28c12d413181d6 0x46402841338142 0x5b407e41378146) (w 0xac09b825b0142 0x42050c747015a 0x4600a80b70262 0x24c1f4811b05a5))) (q (q (w 0x21412d809b01da 0x30c1a384548137 0x24e08c809281db 0x1d1c0158065025d) (w 0x28c04940fd815a 0x8c12d409384b6 0x8e015811b0232 0x24a04ac095023d)) (q (w 0x2a84025409381f2 0x3b4219811b0d72 0xfd440640a38186 0x176c1b341198802) (w 0x172c2a9889c8237 0xbb404180250bae 0xd1c06180fd0126 0x40c11380a301da))))))) (q (q (q (q (q (q (w 0x42402b40258146 0x281c08d80248107 0xd9c096808d0002 0x2b407c80aa804b) (w 0x30c05680eb0e8e 0xd9c0128101136a 0x45098a071226 0x9600a812d011a)) (q (w 0x264403a40a3954e 0x99c012c0250146 0x9e421e83a080eb 0x2f1c01980248147) (w 0xcc4e640c38f16 0x3e606f825c81db 0x972079c0f30ead 0x3cc38482eb01d2))) (q (q (w 0x54082875701de 0xb451840ef8d1e 0xcc3c580b8805b 0x4060c18ce481e7) (w 0x197c6c583470806 0x289c08784930c42 0xa642c08253143e 0x540a383850b46)) (q (w 0x6c01280f30bca 0x362a081c0c300ea 0x124c310865f0202 0x1e2c0814101802a) (w 0x46e00a8bfe8207 0x50456a81091499 0x10dc226895101c6 0x1d0406e860703d6)))) (q (q (q (w 0x94c513810f015a 0xa642f285810236 0x6c235807d0b46 0x94061807501e6) (w 0x57a03ac78b0206 0x8a401240c3802a 0x15ac4ec40f380ea 0x38411d8c77101e)) (q (w 0x3ca070ca370f56 0x1d40944103877a 0x254c0c18abc821f 0x5432f849315ae) (w 0x47e17e86e88237 0x133c084853b01be 0x46c3e8883f031a 0x41c47381f900f2))) (q (q (w 0x2542fa8929128e 0xd1c201870b0202 0xf40a38327045a 0x3cc3b780310b02) (w 0x283432f80250926 0x6c03a8a0b0532 0x1e600a8103021e 0x251c13184370745)) (q (w 0x28f456b8ad5157a 0x160403a803d1416 0x25600a80ad004a 0x4d40a089b9128d) (w 0x37e0568581007a 0x30d41188def0dc9 0x42407b80d1066e 0x31bc29d80df031a))))) (q (q (q (q (w 0x2543e8883f10f2 0x37411681eb00fa 0x1e44d580ad0e82 0x283431084930cbe) (w 0x40c08782990036 0xc40128581007a 0x1d450580f30e42 0xc62e88025802a)) (q (w 0x27fc0008aa71439 0x1604061403d802a 0xbea03ac78d007a 0x15c402a81050b8e) (w 0x1540124079802a 0x242c3e7806c812b 0xc9c4d640c3802a 0xa6450b8aaf08d6))) (q (q (w 0x1d44e1801b002a 0x450e803d0186 0x3004145403d802a 0x8340b086a5034a) (w 0x45c0cb859880eb 0x1e3401880b88187 0x157c10a804e81a3 0x22c1768454809f)) (q (w 0x15c4072851281bf 0x2a9c4e540f3802a 0x409180f7811a 0x5a017c0d1005e) (w 0x129c0668b490e26 0x5e2af86790076 0x2f2a01dc0a11341 0xd1c10d810b080a)))) (q (q (q (w 0x2e02a800a819b 0xda078c0f11395 0x9430780010ba2 0x40e2e980248203) (w 0x50a083c78d0201 0x84315826f0ee2 0x1f4c3e887e1146e 0x12c08482310316)) (q (w 0x188409b80d3015e 0x289438586c50da2 0x145c3dd80f30dca 0x2c9c03f82fd0c36) (w 0x1a40d188ef0a42 0x1c843b781810ae2 0x37c514845f0e6a 0x7b409f8385068e))) (q (q (w 0x44c4a780cd1262 0x50a025c015004a 0x17dc0c482650232 0x15045218b650f42) (w 0x1f4c3e88b5f0fc2 0x1f41c2845f0316 0x262079c42d027e 0x1fc01a8005000e)) (q (w 0x3cc0848b85015e 0x68c49888ef03d6 0x6042b885d300d2 0x12c0128a29070a) (w 0x544a789f9007a 0x40404a81071396 0x272c0e08001005e 0x2a9c0008025020e)))))) (q (q (q (q (q (w 0x13c0b186d4800f 0x1d1c10a891700ca 0x72025c025002e 0x3ac2e784510b8e) (w 0x3742b880e50156 0x1d1c04a878d1396 0x401289b5015a 0x5400381010ede)) (q (w 0x2d40924007954e 0x2ccc04a89f90cbe 0x1dbc00ec34701be 0x943c689cb0cb6) (w 0x19b40b5404f802a 0x492027c025009e 0x19b433089f9002e 0x13c3c689cb01fa))) (q (q (w 0x44c5ef4017804a 0x4040008025002e 0x196c52f8007007a 0x442204007800e) (w 0x33400c840501ae 0x41c4df821b0216 0x2abc0378007004a 0x940038001140e)) (q (w 0x8c408480508023 0x1ffc3ec82ab0316 0x1f438588291056 0x11ac3aa826b16a6) (w 0x10b43c689bf0036 0x4044a2838903da 0x281c55789a9024e 0x44493802f0002)))) (q (q (q (w 0x44c4df4011800e 0x9408080110f1a 0x197c19a4011800e 0x1c50381270022) (w 0x3a003c001007a 0x30c17280b70a5e 0x3e0428137034e 0xa401a854f0bfa)) (q (w 0x33c03c8613015e 0x3142b885c701b6 0x2cc15a83b900aa 0x3a008c0150886) (w 0x1fc01480350a9e 0x33c03c8613015e 0x3242b885c701b6 0x3e02a80150166))) (q (q (w 0xc401280111226 0x47421f809a8023 0x4e01587470026 0x4400982b51225) (w 0x4601280b30886 0x2dc01f811502ed 0x21409b85fd05ca 0x171c06780af0c26)) (q (w 0x2cc02a8571020a 0xafa009c0150ede 0x1d0c2148283018e 0x407b8912802f) (w 0x6746ef40118022 0x1f6c51b819900ae 0x6646788c91196 0x1dc43d681ab0385))))) (q (q (q (q (w 0x377c315818908ea 0x1c843f08a370a82 0x17c55240298c42 0x1f9c0a187710802) (w 0x130c6ef88831102 0x9bc02b8721097e 0x1f4c4438c4314de 0x643c385f10052)) (q (w 0x1b1418e844107aa 0x145c04786e50462 0x2c9c03f82fd0c36 0x24c40f689e51452) (w 0x10b409f812b0206 0x1c843ae80df129e 0x23bc0d185d11462 0x272c1a3845500d2))) (q (q (w 0x42401c89b5076e 0x2cc0498005015e 0x5401280550ae2 0x1400b8124800b) (w 0xedc4e583470126 0x1601280b3136a 0x2bc12d80bb011d 0x15c4289870b026e)) (q (w 0x1403f801501ca 0x2cc0c080551556 0x26d41db89cb004a 0x9405980a0800b) (w 0x400280fd002f 0x1c059803d0022 0xefc01d4005804a 0x2cc03a8045056a)))) (q (q (q (w 0x4601280070226 0x244c4e583b7029d 0x1403a81130022 0x106401280070166) (w 0x9400380b308d6 0x174400980b8800b 0x19a4012806b004a 0xf3c1df800a8023)) (q (w 0x1c01e86690022 0x3a005c005004a 0x3e01289130ba2 0xedc4e585d10039) (w 0x196c01280b3136a 0x36404f4011802a 0x194025804d0582 0xac00b83470046))) (q (q (w 0x9405980110e8e 0x25a008c1810cb6 0xcf432f89f90826 0x28c14080f5144a) (w 0x1d1c0158173074e 0x272c1db89b5015a 0x3c00885ff0226 0x1c059803d0016)) (q (w 0x1e5538005004a 0x1f3c500865f13d9 0x1400384190532 0x3444e54005807a) (w 0x1e0008913011a 0x183c013802d01d9 0xcc01b400b8b02 0x47a007c0250c1e)))))))) (q (q (q (q (q (q (w 0x54012855f042a 0x117418d831e8023 0x148411181ff08b6 0x442bd80b100c6) (w 0x3c3b7838501be 0x24c4089894f068e 0x24a009c025019a 0xd1c04080110116)) (q (w 0x14842498060802f 0x289400b857b13f2 0x26d4026810d0e8a 0x41c4e583470026) (w 0x1c000800f0ede 0x377a007c005004a 0x1eac11d82ab08f2 0x4e4068adf1072))) (q (q (w 0x66002800115a5 0x1f0c4b080910181 0x126c0d682c515be 0x1fb45f181d503b2) (w 0x20ac3648b9d0fb2 0x2d4c4048aff1052 0x289428b862104d6 0x78c32d86790012)) (q (w 0x160401e800d0b9e 0x51c4f28a290e66 0x17d42e88a310eba 0x7b44da842d000a) (w 0x400785d31262 0x26012855f000e 0x319c6ee801f15f1 0x20ac51b80a70fda)))) (q (q (q (w 0x18841358b531cf2 0x196c33c86a7144a 0x279451486e70dca 0x482006c721028e) (w 0x2dc0388a250212 0x2bcc228865b0cf2 0x28c40068b2b0646 0x3600a807703da)) (q (w 0x1e1c5128041119d 0x2c9c00686c50d9a 0x1c399803d0b9e 0x17d42e88a310eba) (w 0x24c44da842d000a 0x23bc2af800f0ba6 0x944a780090446 0x2c400080191396))) (q (q (w 0x2411188ef00ee 0x253c4da8007000a 0x644e585d31262 0x260008025001e) (w 0x15ec4fc807d0161 0x942e989310012 0x26d4003800f000a 0x272004c001129e)) (q (w 0x1aac50880670d8a 0x4440df87730d4e 0x16c184819311de 0x1ccc6c088bb0fa2) (w 0x1d744da81471452 0xf42e88a310e42 0x174c49880050af6 0x84c02389f900fa))))) (q (q (q (q (w 0x9400c89cb0012 0x3600780070002 0x1eb437f86ab047d 0x139c5e6839100ba) (w 0x9a451b85411486 0x16c52287d30fa2 0x19b4390814703f2 0x1b3417a401d80fa)) (q (w 0x15941a58b271912 0x17cc2f6801d11de 0x28a4399803d001a 0x15ec2e88a3113ca) (w 0x28942e9893113f2 0x24109804700b2 0x26d401280191396 0x142c08007001e))) (q (q (w 0x32f2006c0150002 0x15ac2488541014e 0x294437987d30dfa 0x51c39981f900b6) (w 0x1f401e866d000a 0x1b3c17a8cac803b 0x15941a581b301a6 0x7200fc0150426)) (q (w 0x107400f88ef0f06 0x1644988a25001a 0x11c2e9857b13f2 0x2794514800f0b02) (w 0x28c40028007136a 0x272c00482130ba2 0x2601280010032 0x3600a80f900a1)))) (q (q (q (w 0x34c22882e51c19 0x12640484019802a 0x974084834105de 0x6406580e301d6) (w 0x17d439985cf164e 0x1744518875d0282 0x1cc06e822311de 0x253c004800f015a)) (q (w 0x1c2bd855f0002 0x7600a8025000a 0x3ac22a834104b9 0x173c59380190196) (w 0x15ec2af801d083a 0x2b403980dd0ba2 0x1c0128009001e 0x6600a8001000a))) (q (q (w 0x29c58680e115bd 0x2f43628b2b0cb6 0x7643c381ad017e 0xe144f28a2903aa) (w 0x174451887210eba 0x1f4c0f5813b007a 0x1f5c3ff8a5d0fd2 0xe42e7855f0dfa)) (q (w 0x15a4074800d0266 0x167c3e88a3d0b16 0x17d406e822311de 0x24c40a080190e66) (w 0x3c05680731cba 0x253c00380250012 0x7600a8001000a 0x7420e80d503a5)))))) (q (q (q (q (q (w 0x157c074800d0266 0x15a403b8061091e 0x167c3e88a3d0b16 0x9406e822311de) (w 0x3c00480ad00e6 0x50400c87330bea 0x140038001129e 0x12442a080e6801b)) (q (w 0x162c37e800d13f2 0x1f4451b8087147a 0x642cf80610fa6 0x88c39088ef00ee) (w 0x397406e8a311262 0x17d40a080730ba2 0x1ccc01e8025129e 0x2794514800f000a))) (q (q (w 0x2600480070002 0x44c4e580310f69 0x2600080250012 0xfb4004400d88d6) (w 0x6c47f400f804a 0x23fa00cc4bd01de 0x3fc036804300f6 0x1401e860f0032)) (q (w 0x3ec13580250e96 0x3c029800d0012 0x20f473f80128033 0x1aa421584250e02) (w 0x319c1c68393046a 0x21e44168b1b1bbe 0x11c4447888d0ff2 0x1b146b486570042)))) (q (q (q (w 0x2cac3ae87210ada 0x1884330826b028e 0x27144d085cf17ba 0x1a3c00d804901e2) (w 0x160401e84bd0abe 0x1d2c14c80050e66 0x3c00c845f001a 0x4e00a80250012)) (q (w 0x44c49680b11295 0x9419389c50ba6 0x6e03e85ab0532 0x44c1ca80891275) (w 0x268405489af0926 0xf1c2d5807d0036 0x2414c80050026 0x3c00c800d004a))) (q (q (w 0x42004c009155e 0x94089834701be 0x272c0468912801b 0x3c3c4800a801f) (w 0x266c407400f804a 0x9c404388430f9a 0x216c41f8879070e 0x7741198d8b0d8e)) (q (w 0x1604310865f0926 0xf4390875d0e66 0x27e42bd81471452 0x1c2008c0050bea) (w 0x233c05b87db0106 0x1b3c3c380d305a6 0xc59982230d8a 0x10b40088a250852))))) (q (q (q (w 0x253c06f857b0bea 0x44c1a3800d1262 0x26d44e58147019a 0x2c3b7875d0002) (w 0x117c01280b30e66 0x140048107001e 0x15043de4003802a 0x774363885b010e)) (q (w 0x23bc51286210cbe 0x1d144fc85f50282 0x20bc498894f009a 0xd1c0868017121e) (w 0x272c05280cd0226 0x1c0008a2913ca 0x160401e800b0ede 0x9400480b3000a))) (q (w 0x11ac0018385020e 0x1280090166 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h81 h92 h106 h108 h110 h120 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3514,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,Z4126,Z794,Z794⟩,Z1520,Z2417⟩,⟨⟨Z172,Z3782,Z172,Z172⟩,Z971,Z1751,Z2683⟩,⟨⟨(R u65 Z446 65),Z3926,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1133 21),(R Z1931 u46 46),(R u57 Z2928 57)⟩,⟨⟨Z565,Z4029,Z565,Z565⟩,(R Z1339 u122 122),Z2170,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨Z61,Z3570,Z61,Z61⟩,⟨Z822,Z4148,Z822,Z822⟩,(R u63 Z1563 63),(R u57 Z2490 57)⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,Z1006,Z1796,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z492 106),Z3946,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1180,(R u37 Z1971 37),(R u57 Z2951 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4050,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1388 u92 92),Z2222,Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,Z903,(R Z1605 u127 127),Z2604⟩,⟨⟨(R Z323 u5 5),Z3876,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1041 u92 92),Z1822,Z2798⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,(R u120 Z1223 120),Z2024,(R u121 Z3029 121)⟩,⟨⟨Z692,Z4070,Z692,Z692⟩,Z1405,(R u110 (R u101 Z2311 101) 110),Z3372⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,(R Z934 u81 81),(R u37 (R u1 Z1666 1) 37),Z2651⟩,⟨⟨Z374,Z3905,Z374,Z374⟩,(R u21 Z1085 21),(R Z1868 u108 108),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z545,Z4001,Z545,Z545⟩,(R u121 Z1271 121),Z2055,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,(R u85 Z1478 85),(R u63 Z2385 63),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z807,Z4131,Z807,Z807⟩,Z1532,(R Z2432 u127 127)⟩,⟨⟨Z176,Z3787,Z176,Z176⟩,Z981,(R u106 Z1755 106),Z2687⟩,⟨⟨Z459,Z3931,Z459,Z459⟩,(R u21 Z1144 21),(R u101 Z1935 101),(R u121 Z2937 121)⟩,⟨⟨Z585,Z4035,Z585,Z585⟩,Z1349,Z2192,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1570,Z2562⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,Z1012,Z1800,Z2770⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,Z1194,(R u101 Z1987 101),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z618,Z4055,Z618,Z618⟩,(R Z1392 u92 92),Z2231,Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,Z921,(R u64 Z1615 64),Z2619⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,(R u85 Z1062 85),Z1839,(R u63 Z2824 63)⟩,⟨⟨Z524,Z3973,Z524,Z524⟩,(R u120 Z1227 120),Z2042,(R Z3050 u127 127)⟩,⟨⟨(R u110 Z706 110),Z4074,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1410,(R u110 Z2359 110),Z3395⟩⟩,⟨⟨⟨Z150,Z3737,Z150,Z150⟩,Z944,(R u101 (R u65 Z1692 65) 101),Z2661⟩,⟨⟨Z397,Z3910,Z397,Z397⟩,(R u85 Z1106 85),(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z550,Z4013,Z550,Z550⟩,Z1299,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z776,Z4099,Z776,Z776⟩,(R u85 Z1487 85),(R u63 Z2390 63),Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3540,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z812,Z4136,Z812,Z812⟩,Z1539,(R u64 Z2441 64)⟩,⟨⟨Z180,Z3810,Z180,Z180⟩,(R Z985 u81 81),Z1770,(R u120 Z2691 120)⟩,⟨⟨Z470,Z3935,Z470,Z470⟩,(R u85 Z1157 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2941 121)⟩,⟨⟨Z589,Z4040,Z589,Z589⟩,Z1364,Z2196,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4165,Z883,Z883⟩,Z1580,Z2583⟩,⟨⟨Z285,Z3862,Z285,Z285⟩,Z1019,Z1811,(R u120 Z2790 120)⟩,⟨⟨(R u106 Z505 106),Z3958,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1213,(R u101 Z1997 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z643 u5 5),Z4059,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1397,Z2241,Z3330⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,Z925,Z1646,Z2642⟩,⟨⟨Z344,Z3888,Z344,Z344⟩,(R u85 Z1073 85),Z1844,(R u120 Z2842 120)⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,(R u57 Z1239 57),Z2046,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,Z1414,(R u110 (R u106 Z2367 106) 110),Z3432⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,Z956,Z1712,(R u120 Z2674 120)⟩,⟨⟨Z404,Z3916,Z404,Z404⟩,(R u85 Z1110 85),(R u101 Z1895 101),(R u57 Z2918 57)⟩,⟨⟨Z556,Z4020,Z556,Z556⟩,Z1312,(R u121 (R u106 Z2093 106) 121),(R u64 Z3173 64)⟩,⟨⟨Z781,Z4106,Z781,Z781⟩,Z1506,(R u63 Z2398 63),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z817,Z4142,Z817,Z817⟩,Z1544,(R u110 Z2463 110)⟩,⟨⟨Z186,Z3820,Z186,Z186⟩,Z991,Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z484 u42 42),Z3941,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z593,Z4044,Z593,Z593⟩,Z1384,(R Z2218 u108 108),(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,Z898,Z1587,(R Z2591 u122 122)⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,(R Z1036 u92 92),Z1815,(R u120 Z2794 120)⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,(R u120 Z1218 120),Z2009,(R u57 Z3014 57)⟩,⟨⟨(R Z669 u69 69),Z4065,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1401,(R Z2299 u46 46),Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,(R Z1656 u128 128),Z2646⟩,⟨⟨(R Z349 u69 69),Z3897,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),Z1860,(R u120 Z2889 120)⟩,⟨⟨Z541,Z3987,Z541,Z541⟩,(R u57 Z1251 57),(R u120 Z2051 120),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z749,Z4086,Z749,Z749⟩,(R u21 Z1452 21),(R u110 (R u106 Z2373 106) 110),Z3437⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,Z967,(R Z1734 u42 42),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z421 1),Z3922,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z560,Z4025,Z560,Z560⟩,Z1331,(R u121 Z2106 121),(R u110 Z3204 110)⟩,⟨⟨Z788,Z4111,Z788,Z788⟩,Z1513,Z2409,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4127,Z795,Z795⟩,Z1527,Z2421⟩,⟨⟨Z173,Z3783,Z173,Z173⟩,Z972,(R u106 Z1752 106),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z447 65),Z3927,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R u57 Z2929 57)⟩,⟨⟨Z566,Z4031,Z566,Z566⟩,(R (R Z1340 u92 92) u122 122),Z2179,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z823,Z4149,Z823,Z823⟩,Z1565,(R u121 Z2516 121)⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,Z1007,Z1797,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z495 106),Z3948,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1182,(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4051,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1389 u92 92),Z2228,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,Z906,Z1606,Z2615⟩,⟨⟨(R Z326 u5 5),Z3879,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1050 21),Z1823,Z2804⟩,⟨⟨Z520,Z3969,Z520,Z520⟩,(R u120 Z1224 120),Z2026,(R u121 Z3039 121)⟩,⟨⟨(R Z694 u46 46),Z4071,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1406,(R u101 Z2313 101),Z3384⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z936,(R u37 (R u1 Z1672 1) 37),Z2655⟩,⟨⟨Z375,Z3906,Z375,Z375⟩,Z1102,(R Z1869 u108 108),(R u120 Z2908 120)⟩,⟨⟨Z546,Z4003,Z546,Z546⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z773,Z4094,Z773,Z773⟩,(R u85 Z1481 85),Z2387,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,Z4133,Z809,Z809⟩,Z1533,(R Z2433 u127 127)⟩,⟨⟨Z177,Z3789,Z177,Z177⟩,Z982,(R u106 Z1758 106),Z2688⟩,⟨⟨Z460,Z3932,Z460,Z460⟩,(R u21 Z1145 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2938 121)⟩,⟨⟨Z586,Z4036,Z586,Z586⟩,Z1358,Z2193,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4157,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u63 Z1571 63),Z2563⟩,⟨⟨Z264,Z3858,Z264,Z264⟩,Z1013,Z1801,Z2771⟩,⟨⟨(R u106 Z500 106),Z3953,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1199,(R u101 Z1988 101),(R u57 Z3001 57)⟩,⟨⟨Z619,Z4056,Z619,Z619⟩,Z1393,Z2232,Z3325⟩⟩,⟨⟨⟨Z113,Z3663,Z113,Z113⟩,Z922,Z1634,Z2630⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,(R u85 Z1064 85),Z1841,(R Z2829 u56 56)⟩,⟨⟨Z525,Z3974,Z525,Z525⟩,(R u120 Z1228 120),(R u120 Z2043 120),Z3052⟩,⟨⟨(R u110 Z710 110),Z4076,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1411,(R u110 (R u106 Z2361 106) 110),Z3399⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,Z945,(R u101 (R u65 Z1698 65) 101),Z2662⟩,⟨⟨Z400,Z3911,Z400,Z400⟩,(R u85 Z1107 85),(R u101 Z1890 101),(R u57 Z2914 57)⟩,⟨⟨Z551,Z4017,Z551,Z551⟩,Z1309,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,(R u85 Z1488 85),(R u63 Z2392 63),Z3463⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z813,Z4138,Z813,Z813⟩,Z1540,(R u64 Z2443 64)⟩,⟨⟨Z181,Z3813,Z181,Z181⟩,(R Z988 u81 81),Z1773,(R u120 Z2692 120)⟩,⟨⟨Z471,Z3937,Z471,Z471⟩,(R u85 Z1158 85),(R u110 (R u101 Z1940 101) 110),(R u121 Z2942 121)⟩,⟨⟨Z590,Z4041,Z590,Z590⟩,Z1365,Z2211,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1582,Z2586⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,Z1027,Z1812,(R u120 Z2791 120)⟩,⟨⟨Z506,Z3959,Z506,Z506⟩,(R u120 Z1215 120),(R u101 Z1998 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z645,Z4060,Z645,Z645⟩,Z1398,Z2242,Z3333⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R Z1653 u92 92),Z2643⟩,⟨⟨Z346,Z3892,Z346,Z346⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1848,Z2851⟩,⟨⟨Z532,Z3981,Z532,Z532⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z738,Z4083,Z738,Z738⟩,Z1416,(R u110 (R u106 Z2368 106) 110),Z3433⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,Z957,Z1724,Z2676⟩,⟨⟨Z405,Z3918,Z405,Z405⟩,(R u85 Z1111 85),(R u101 Z1896 101),(R u57 Z2921 57)⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1313,(R u121 (R u106 Z2096 106) 121),(R Z3183 u46 46)⟩,⟨⟨Z782,Z4107,Z782,Z782⟩,Z1507,(R u63 Z2399 63),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z819,Z4143,Z819,Z819⟩,Z1551,(R u110 Z2476 110)⟩,⟨⟨Z187,Z3821,Z187,Z187⟩,Z992,Z1785,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z488,Z3943,Z488,Z488⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R u57 Z2947 57)⟩,⟨⟨Z596,Z4045,Z596,Z596⟩,Z1385,(R Z2219 u108 108),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,Z899,Z1591,(R Z2592 u122 122)⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,(R Z1037 u92 92),Z1817,(R u120 Z2795 120)⟩,⟨⟨Z516,Z3965,Z516,Z516⟩,Z1219,Z2011,(R u57 Z3015 57)⟩,⟨⟨Z671,Z4066,Z671,Z671⟩,Z1402,(R u110 (R u101 Z2304 101) 110),Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),(R (R Z1657 u92 92) u128 128),Z2647⟩,⟨⟨(R Z352 u69 69),Z3900,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),(R Z1865 u108 108),(R u120 Z2898 120)⟩,⟨⟨Z542,Z3993,Z542,Z542⟩,Z1256,Z2052,Z3105⟩,⟨⟨Z750,Z4088,Z750,Z750⟩,(R u21 Z1462 21),(R u110 (R u106 Z2374 106) 110),Z3439⟩⟩,⟨⟨⟨Z160,Z3776,Z160,Z160⟩,Z968,(R Z1737 u42 42),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z434 65),Z3923,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),Z1905,(R u57 Z2925 57)⟩,⟨⟨Z561,Z4026,Z561,Z561⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2152 106),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z789,Z4112,Z789,Z789⟩,Z1517,Z2412,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4128,Z796,Z796⟩,Z1529,Z2426⟩,⟨⟨Z174,Z3784,Z174,Z174⟩,Z979,(R u106 Z1753 106),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z450 65),Z3928,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1933 101) 110),(R u121 Z2935 121)⟩,⟨⟨Z567,Z4032,Z567,Z567⟩,Z1341,Z2181,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z824,Z4151,Z824,Z824⟩,(R u63 Z1566 63),(R Z2537 u81 81)⟩,⟨⟨Z258,Z3835,Z258,Z258⟩,Z1010,Z1798,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z497,Z3949,Z497,Z497⟩,Z1188,(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4052,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1390 u92 92),Z2229,Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3658,(R u1 Z102 1),(R u1 Z102 1)⟩,Z908,Z1608,Z2616⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,(R u21 (R Z1059 u5 5) 21),Z1827,Z2806⟩,⟨⟨Z521,Z3971,Z521,Z521⟩,Z1225,Z2029,(R u121 Z3040 121)⟩,⟨⟨(R Z695 u46 46),Z4072,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1408,(R u101 Z2317 101),Z3388⟩⟩,⟨⟨⟨Z147,Z3733,Z147,Z147⟩,Z941,(R u37 (R u1 Z1677 1) 37),Z2656⟩,⟨⟨Z378,Z3908,Z378,Z378⟩,(R u85 Z1103 85),(R Z1870 u108 108),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z547,Z4006,Z547,Z547⟩,(R u121 Z1277 121),(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨⟨Z774,Z4097,Z774,Z774⟩,(R u85 Z1482 85),(R u63 Z2388 63),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,Z4134,Z810,Z810⟩,Z1537,(R Z2434 u127 127)⟩,⟨⟨Z178,Z3791,Z178,Z178⟩,(R Z983 u81 81),Z1761,Z2689⟩,⟨⟨Z462,Z3933,Z462,Z462⟩,Z1154,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z587,Z4037,Z587,Z587⟩,Z1362,Z2194,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u63 Z1572 63),Z2565⟩,⟨⟨(R Z270 u5 5),Z3859,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1014,Z1808,(R Z2776 u56 56)⟩,⟨⟨(R u106 Z501 106),Z3954,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1204 u56 56),(R u101 Z1995 101),(R u57 Z3002 57)⟩,⟨⟨Z621,Z4057,Z621,Z621⟩,Z1395,Z2233,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,Z923,Z1635,Z2639⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,(R u85 Z1066 85),Z1842,(R u120 Z2838 120)⟩,⟨⟨Z528,Z3976,Z528,Z528⟩,Z1229,Z2044,(R u64 Z3070 64)⟩,⟨⟨(R u110 Z716 110),Z4077,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1412,(R u110 (R u106 Z2362 106) 110),Z3417⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z946,(R u101 (R u65 Z1703 65) 101),Z2663⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,(R u85 Z1108 85),(R u101 Z1892 101),(R u57 Z2916 57)⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,Z1310,(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨⟨Z778,Z4104,Z778,Z778⟩,Z1496,(R u63 Z2394 63),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3557,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z815,Z4139,Z815,Z815⟩,Z1541,(R u64 Z2454 64)⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,Z989,Z1774,Z2693⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z591,Z4042,Z591,Z591⟩,Z1366,Z2214,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,Z896,Z1584,(R Z2588 u122 122)⟩,⟨⟨(R Z295 u69 69),Z3864,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1031,Z1813,(R u120 Z2792 120)⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,Z1216,(R u101 Z1999 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z666 u69 69),Z4062,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1399,Z2243,Z3335⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,Z927,(R (R Z1654 u92 92) u128 128),Z2644⟩,⟨⟨(R Z347 u69 69),Z3895,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1076,Z1851,(R Z2858 u127 127)⟩,⟨⟨Z533,Z3983,Z533,Z533⟩,(R u57 Z1245 57),Z2048,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z747,Z4084,Z747,Z747⟩,Z1447,(R u110 Z2370 110),Z3434⟩⟩,⟨⟨⟨Z157,Z3763,Z157,Z157⟩,Z959,Z1728,Z2677⟩,⟨⟨(R u1 Z408 1),Z3919,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u101 Z1898 101),(R u57 Z2922 57)⟩,⟨⟨Z558,Z4022,Z558,Z558⟩,Z1314,(R u121 (R u106 Z2100 106) 121),Z3193⟩,⟨⟨Z784,Z4108,Z784,Z784⟩,Z1510,(R u63 Z2401 63),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,Z4145,Z820,Z820⟩,Z1553,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,Z994,Z1787,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z489 106),Z3944,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u57 Z2948 57)⟩,⟨⟨(R Z612 u92 92),Z4047,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1386,(R Z2220 u108 108),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,Z901,Z1596,(R Z2593 u122 122)⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,Z1038,Z1818,Z2796⟩,⟨⟨Z517,Z3966,Z517,Z517⟩,(R u120 Z1221 120),Z2016,(R u121 Z3027 121)⟩,⟨⟨Z677,Z4067,Z677,Z677⟩,Z1403,(R u110 (R u101 Z2307 101) 110),Z3347⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),(R (R Z1658 u92 92) u128 128),Z2649⟩,⟨⟨Z369,Z3901,Z369,Z369⟩,(R u21 Z1081 21),(R Z1866 u108 108),(R u120 Z2901 120)⟩,⟨⟨Z543,Z3997,Z543,Z543⟩,(R u121 Z1265 121),(R u120 Z2053 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z769,Z4089,Z769,Z769⟩,Z1470,(R u110 Z2379 110),Z3445⟩⟩,⟨⟨⟨Z161,Z3778,Z161,Z161⟩,Z969,(R u106 Z1749 106),Z2681⟩,⟨⟨(R u65 Z441 65),Z3924,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z562,Z4027,Z562,Z562⟩,(R (R Z1337 u92 92) u122 122),(R u110 (R u106 Z2161 106) 110),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z790,Z4124,Z790,Z790⟩,Z1518,Z2413,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4130,Z806,Z806⟩,Z1530,(R Z2431 u127 127)⟩,⟨⟨Z175,Z3786,Z175,Z175⟩,Z980,Z1754,(R u120 Z2686 120)⟩,⟨⟨Z455,Z3930,Z455,Z455⟩,(R u21 Z1143 21),(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨Z574,Z4034,Z574,Z574⟩,Z1343,Z2191,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z825,Z4152,Z825,Z825⟩,(R u63 Z1569 63),Z2541⟩,⟨⟨Z261,Z3841,Z261,Z261⟩,Z1011,Z1799,Z2753⟩,⟨⟨(R u106 Z498 106),Z3951,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1193,(R u101 Z1986 101),Z2999⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4053,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1391 u92 92),Z2230,Z3322⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,(R u1 Z103 1),(R u1 Z103 1)⟩,Z920,(R u64 Z1610 64),Z2618⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,(R u85 Z1060 85),Z1828,(R u63 Z2823 63)⟩,⟨⟨Z522,Z3972,Z522,Z522⟩,(R u120 Z1226 120),(R Z2035 u56 56),(R u121 Z3041 121)⟩,⟨⟨(R Z697 u46 46),Z4073,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1409,(R u110 (R u106 Z2356 106) 110),Z3393⟩⟩,⟨⟨⟨Z149,Z3735,Z149,Z149⟩,Z943,(R u37 (R u1 Z1678 1) 37),Z2657⟩,⟨⟨Z379,Z3909,Z379,Z379⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,Z1288,Z2059,(R u121 Z3137 121)⟩,⟨⟨Z775,Z4098,Z775,Z775⟩,(R u85 Z1484 85),Z2389,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4135,Z811,Z811⟩,Z1538,Z2435⟩,⟨⟨Z179,Z3792,Z179,Z179⟩,(R Z984 u81 81),Z1765,(R u120 Z2690 120)⟩,⟨⟨Z465,Z3934,Z465,Z465⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z588,Z4038,Z588,Z588⟩,Z1363,Z2195,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u63 Z1573 63),Z2580⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,Z1015,Z1809,(R Z2777 u56 56)⟩,⟨⟨(R u106 Z504 106),Z3955,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1206 u56 56),(R u101 Z1996 101),(R u57 Z3003 57)⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,Z1396,Z2240,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1640,Z2641⟩,⟨⟨Z343,Z3886,Z343,Z343⟩,(R u85 Z1068 85),Z1843,(R u120 Z2839 120)⟩,⟨⟨Z530,Z3978,Z530,Z530⟩,Z1235,(R u120 Z2045 120),Z3076⟩,⟨⟨Z724,Z4079,Z724,Z724⟩,Z1413,(R u110 (R u106 Z2366 106) 110),Z3424⟩⟩,⟨⟨⟨Z153,Z3759,Z153,Z153⟩,Z954,(R u101 (R u65 Z1704 65) 101),Z2667⟩,⟨⟨Z403,Z3915,Z403,Z403⟩,(R u85 Z1109 85),(R u101 Z1894 101),(R u57 Z2917 57)⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,Z1311,(R u57 Z2083 57),Z3158⟩,⟨⟨Z779,Z4105,Z779,Z779⟩,Z1500,Z2395,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z816,Z4141,Z816,Z816⟩,Z1542,(R Z2457 u46 46)⟩,⟨⟨Z183,Z3817,Z183,Z183⟩,Z990,Z1775,Z2697⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,(R u85 Z1167 85),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z592,Z4043,Z592,Z592⟩,Z1367,(R Z2217 u108 108),(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,Z897,Z1585,(R Z2589 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1034,Z1814,(R u120 Z2793 120)⟩,⟨⟨Z513,Z3963,Z513,Z513⟩,(R u120 Z1217 120),(R u101 Z2000 101),(R u57 Z3013 57)⟩,⟨⟨(R Z668 u69 69),Z4063,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1400,Z2276,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,Z928,(R (R Z1655 u92 92) u128 128),Z2645⟩,⟨⟨(R Z348 u69 69),Z3896,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1077 21),Z1854,(R u120 Z2888 120)⟩,⟨⟨Z539,Z3985,Z539,Z539⟩,(R u57 Z1248 57),(R u120 Z2049 120),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z748,Z4085,Z748,Z748⟩,(R u21 Z1449 21),(R u110 (R u106 Z2372 106) 110),Z3436⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,Z962,Z1731,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z411 1),Z3920,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1128,(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨Z559,Z4024,Z559,Z559⟩,Z1322,(R u121 Z2102 121),(R u110 Z3194 110)⟩,⟨⟨Z786,Z4109,Z786,Z786⟩,Z1512,(R u63 Z2402 63),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z4146,Z821,Z821⟩,(R u63 Z1560 63),Z2488⟩,⟨⟨Z189,Z3824,Z189,Z189⟩,Z1000,Z1788,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z491,Z3945,Z491,Z491⟩,(R u85 Z1171 85),(R u37 Z1970 37),(R u57 Z2950 57)⟩,⟨⟨(R Z613 u108 108),Z4048,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1387,(R Z2221 u108 108),Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,Z902,(R Z1603 u127 127),Z2594⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,(R Z1040 u92 92),Z1820,Z2797⟩,⟨⟨Z518,Z3967,Z518,Z518⟩,Z1222,Z2022,(R u121 Z3028 121)⟩,⟨⟨Z683,Z4069,Z683,Z683⟩,Z1404,(R u110 (R u101 Z2310 101) 110),Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z933 u81 81),Z1659,Z2650⟩,⟨⟨Z373,Z3902,Z373,Z373⟩,(R u21 Z1082 21),Z1867,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z544,Z3999,Z544,Z544⟩,(R u121 Z1268 121),(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,(R u85 Z1475 85),Z2382,Z3451⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,Z970,Z1750,Z2682⟩,⟨⟨(R u65 Z443 65),Z3925,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1132 21),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨Z564,Z4028,Z564,Z564⟩,(R (R Z1338 u92 92) u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z792,Z4125,Z792,Z792⟩,Z1519,Z2415,Z3512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
