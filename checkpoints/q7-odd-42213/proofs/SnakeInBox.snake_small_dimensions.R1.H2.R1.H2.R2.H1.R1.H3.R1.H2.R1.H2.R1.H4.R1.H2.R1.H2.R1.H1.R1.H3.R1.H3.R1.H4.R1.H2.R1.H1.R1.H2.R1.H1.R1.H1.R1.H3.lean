import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2695053 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 869298094524989600) (lf 132506789388457)) (node (node (lf 24740957888517) (lf 15771762704) (lf 24740957888517) (lf 24740957888517)) (lf 483375) (lf 13758931085) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 16711950551) (lf 114852565098911132447113276)) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703129) (lf 15101304993) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 6778560517) (lf 1941613)) (node (node (lf 96216999387271) (lf 126454038577176) (lf 96216999387271) (lf 96216999387271)) (lf 11879686309) (lf 16040845519) (lf 2023635)) (node (node (lf 100615582834823) (lf 105565196386356) (lf 100615582834823) (lf 100615582834823)) (lf 12282388627) (lf 53332555816989) (lf 1024113)) (node (node (lf 122606218076311) (lf 126459138850916) (lf 122606218076311) (lf 122606218076311)) (lf 94905178124558541550665754) (lf 1062977070778040516) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 963883583311200390) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850312) (lf 125354795368476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 123709085556881) (lf 991351)) (node (node (lf 1261021641035644936) (lf 123157516910646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846777897163571364) (lf 139103322218653) (lf 8121098305)) (node (node (lf 35736342732825) (lf 16913358972) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 8781695141208057757862) (lf 3506485))) (node (node (node (lf 1140924421) (lf 3506559) (lf 1140924421) (lf 1140924421)) (lf 10920940892388331913224) (lf 1794255) (lf 7584211025)) (node (node (lf 29139004465171) (lf 15771877406) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672361) (lf 1810629) (lf 1117028512710705334)) (node (node (lf 102815008792731) (lf 131954281152576) (lf 102815008792731) (lf 102815008792731)) (lf 135801968320663) (lf 6376054863) (lf 3514795)) (node (lf 123705863938193) (lf 4362592315) (lf 7584161893) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 106115221553312) (lf 1080992019110461608)) (node (node (lf 112709673787525) (lf 85772107743256) (lf 112709673787525) (lf 112709673787525)) (lf 1925293) (lf 1695823) (lf 958515)) (node (node (lf 30238650343447) (lf 11274838056) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320616) (lf 1843353) (lf 139104127525053)) (node (node (lf 88521223348365) (lf 14362173526) (lf 88521223348365) (lf 88521223348365)) (lf 136901614280857) (lf 15504023779) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 15369543813) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 136349643374616) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 1712209) (lf 2056371)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 68725718491165) (lf 991329)) (node (node (lf 999887088878043286) (lf 136354743648356) (lf 999887088878043286) (lf 999887088878043286)) (lf 16845856923) (lf 1062977070777794724) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 7047012361) (lf 7584211047)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (lf 91277957943850287122137102) (lf 1080978823360118928) (lf 974951)) (node (node (lf 10805780631) (lf 15772074038) (lf 10805780631) (lf 10805780631)) (lf 846777897163456660) (lf 139103053652125) (lf 3162371)) (node (lf 53328528744465) (lf 106115557138605) (lf 1908841) (lf 3424567))) (node (node (node (lf 1677860873) (lf 85771570872336) (lf 1677860873) (lf 1677860873)) (lf 128105521160359) (lf 1053962173398220994) (lf 132507192107241)) (node (node (lf 29139004465157) (lf 11274616867) (lf 29139004465157) (lf 29139004465157)) (lf 91882494649641645491191824) (lf 120960373522580) (lf 16712016057)) (node (node (lf 120407194820755) (lf 14362894422) (lf 120407194820755) (lf 120407194820755)) (lf 9076626847213796245654) (lf 123710025097375) (lf 3211535)) (node (lf 123708011454609) (lf 4362592287) (lf 7047258153) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 680003) (lf 1925227)) (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 128655344124076) (lf 5302181903) (lf 1007699)) (node (node (lf 47832447000599) (lf 125355600674856) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 8117414155484147122316) (lf 138552827412566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614182553) (lf 107598678076773038304280612) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137479) (lf 6912925767) (lf 132507057823949)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 7584096337) (lf 1126035161941164210)) (node (node (lf 118209782145159) (lf 15772057652) (lf 118209782145159) (lf 118209782145159)) (lf 11363716796102272647188) (lf 16980353243) (lf 794689)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 108203214782563847118798886) (lf 3391789))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1477237857751449608) (lf 132507192058063)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 12470404365078690807826) (lf 7986798647)) (node (node (lf 12416393353) (lf 12885450816) (lf 12416393353) (lf 12416393353)) (lf 11437512784544503578662) (lf 6510338139) (lf 3252619)) (node (lf 106113677910173) (lf 139101174472877) (lf 57731273498665) (lf 3391803))) (node (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (lf 128105521225897) (lf 7315497029) (lf 132507057856689)) (node (node (lf 12147925139) (lf 1597475) (lf 12147925139) (lf 12147925139)) (lf 132504104607919) (lf 12618104422856248672278) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 15302418532) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 1004422578034032798) (lf 3391763)) (node (lf 319523) (lf 1581121) (lf 8121032745) (lf 3162443)))) (node (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 1728707) (lf 1941739)) (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 14027448463) (lf 679987)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 14967070875) (lf 778303)) (node (node (lf 86441664369572614550765582) (lf 15772418144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9150449853405299277976) (lf 125909316706469) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 10469531676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 132506252353743) (lf 8389566565)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995749) (lf 16980386013) (lf 8389533793)) (node (node (lf 35736342749209) (lf 16108052592) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 127008828350631) (lf 3375413))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 1679555) (lf 1080995317913796814)) (node (node (lf 7748434236364146507923) (lf 117658348077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 14698602707) (lf 16712130743)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 93696104730988573316399126) (lf 6510338127) (lf 3350935)) (node (lf 123705863954577) (lf 139100905971869) (lf 8121032807) (lf 3440961))) (node (node (node (lf 756688309946753156) (lf 117657408552976) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560081976655523119240) (lf 15906513101) (lf 1085498367919587504)) (node (node (lf 10537312389) (lf 15435874339) (lf 10537312389) (lf 10537312389)) (lf 132503030833321) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 51131384569883) (lf 16107724912) (lf 51131384569883) (lf 51131384569883)) (lf 106115288719513) (lf 6510223393) (lf 3375385)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 136905372803303) (lf 3391821))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 106115490054320) (lf 136904835899561)) (node (node (lf 9887797121270329483268) (lf 131951059927056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 15906611405) (lf 974965)) (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 15101255833) (lf 139105067180253)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184565) (lf 1013431976714698912) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 11953940561512599404548) (lf 68727060930661)) (node (node (lf 113809185431687) (lf 10201423896) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 14966972559) (lf 2023603)) (node (node (lf 118209782161559) (lf 12080144436) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 68725718605853) (lf 1024097)) (node (node (lf 122606218076303) (lf 15301697636) (lf 122606218076303) (lf 122606218076303)) (lf 12685107355) (lf 1062977070778040484) (lf 3506473))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 1035945575395639430) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 132505178579089) (lf 8121147495)) (node (node (lf 1261025489527685128) (lf 125356540198966) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163571348) (lf 16980353229) (lf 8120967233)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 9076843046387410583718) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335525) (lf 1925327) (lf 7584210993)) (node (node (lf 15944596496389) (lf 131951999451166) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 1810581) (lf 2039929)) (node (node (lf 120407194837147) (lf 136352327729216) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 6376054815) (lf 3547567)) (node (lf 123708011454621) (lf 35738356211743) (lf 62129454227497) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 869298094524989600) (lf 1117020816129425576)) (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 5436465223) (lf 974931)) (node (node (lf 47830836387863) (lf 13087604776) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 2039961) (lf 139105000063196)) (node (node (lf 103914386137229) (lf 15772336214) (lf 103914386137229) (lf 103914386137229)) (lf 106115288604825) (lf 1053968771944571074) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1026932878448541828) (lf 110016382146554406048989228)) (node (node (lf 96217938911367) (lf 138548666662936) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 6510223439) (lf 1859795)) (node (node (lf 100615985488007) (lf 125356405981236) (lf 100615985488007) (lf 100615985488007)) (lf 11363464594523139899412) (lf 15101305051) (lf 991297)) (node (node (lf 999887088878043278) (lf 138553766936676) (lf 999887088878043278) (lf 999887088878043278)) (lf 1126003273486450842) (lf 1892455) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 1477237857751449668) (lf 7449927759)) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 1728595) (lf 974935)) (node (node (lf 12416393367) (lf 131953610063926) (lf 12416393367) (lf 12416393367)) (lf 1499191) (lf 9298167940976811278492) (lf 3187075)) (node (lf 53330676293657) (lf 106115557138589) (lf 62129454243941) (lf 3473719))) (node (node (node (lf 2751602697) (lf 9663963152) (lf 2751602697) (lf 2751602697)) (lf 128104984289445) (lf 1679437) (lf 132507192107217)) (node (node (lf 10182836931262867980292) (lf 12080021539) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106114751783081) (lf 1761367) (lf 136905708339384)) (node (node (lf 120409073901723) (lf 15033172035) (lf 120409073901723) (lf 120409073901723)) (lf 1107986675685179542) (lf 122610245099679) (lf 3293455)) (node (lf 7084274890716363292816) (lf 4228341815) (lf 8121098345) (lf 3457353)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 811075) (lf 893035)) (node (node (lf 774704907479523460) (lf 100065759117336) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 14027448519) (lf 1007667)) (node (node (lf 47830836371475) (lf 126455112319016) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084382990303170461848) (lf 107598678058756990325784612) (lf 3227941))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 5839052807) (lf 132507057823917)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 6510223377) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 131953475846196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363716799950764670996) (lf 14832853149) (lf 8389599345)) (node (node (lf 18144022470681) (lf 136354877866086) (lf 18144022470681) (lf 18144022470681)) (lf 35738221977629) (lf 108203214755541699262988326) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 1477237857751433224) (lf 132507192058031)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 1761491) (lf 7986667575)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 11437512784544503578646) (lf 53332690001999) (lf 3260675)) (node (lf 123705863954589) (lf 139101174472861) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 105562780467216) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521160329) (lf 100344827939109294114897932) (lf 132507057660081)) (node (node (lf 10537345173) (lf 14362001443) (lf 10537345173) (lf 10537345173)) (lf 132503030849681) (lf 12618104419007622332438) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974297) (lf 1843297) (lf 3522835)) (node (lf 417827) (lf 4362592305) (lf 132506789404901) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 1859779) (lf 1958123)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 4094009381) (lf 14966972615) (lf 111830139851395718072385586)) (node (node (lf 47832446984199) (lf 136350717116456) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 16846119067) (lf 7449862207)) (node (node (lf 86441664369572064459407374) (lf 131956428636256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4228358203) (lf 130307766132901) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 127008023109831) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 13087506460) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 123709085573265) (lf 8389566517)) (node (node (lf 10330320810210796666888) (lf 12214362166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447589) (lf 15101304989) (lf 8389533761)) (node (node (lf 53328528793625) (lf 16643981419) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 22541666164743) (lf 22541666164743)) (lf 89464347790445215167578120) (lf 1794253) (lf 1080995317913600174)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 14430134419) (lf 16577781975)) (node (node (lf 10404368998033204142098) (lf 126456722931776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957927) (lf 6510338079) (lf 3375365)) (node (lf 123708011454623) (lf 139100905906333) (lf 66527500754985) (lf 3506497))) (node (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 14027432077) (lf 8892402629997261095088)) (node (node (lf 12147990677) (lf 1925155) (lf 12147990677) (lf 12147990677)) (lf 106114751766673) (lf 1843415) (lf 16846119099)) (node (node (lf 33537319477269) (lf 16643981379) (lf 33537319477269) (lf 33537319477269)) (lf 136902151184567) (lf 12986944728738600452128) (lf 3408153)) (node (lf 24741763391493) (lf 106115557171377) (lf 132506789404841) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 106115490054304) (lf 136905372803241)) (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 15906480269) (lf 958563)) (node (node (lf 47830433718291) (lf 100066832859176) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 16711868569) (lf 139105067180221)) (node (node (lf 86322065875085) (lf 125358687682646) (lf 86322065875085) (lf 86322065875085)) (lf 101716973658265) (lf 1859683) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 15369609413) (lf 62129722662989)) (node (node (lf 96217938927759) (lf 15771828248) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 16040714383) (lf 2056419)) (node (node (lf 100615985488019) (lf 13087703092) (lf 100615985488019) (lf 100615985488019)) (lf 837769598330101906) (lf 53332555702301) (lf 1024065)) (node (node (lf 720663361889681550) (lf 15772450916) (lf 720663361889681550) (lf 720663361889681550)) (lf 16845873339) (lf 1044961022799544484) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 5436399685) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 132506252353681) (lf 8121147479)) (node (node (lf 1261025489527668744) (lf 126456051843126) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 828761849185206420) (lf 14832738461) (lf 7584096321)) (node (node (lf 53328528777233) (lf 138554572243056) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021045) (lf 9076870068535266164902) (lf 3359031))) (node (node (node (lf 1677795333) (lf 3211649) (lf 1677795333) (lf 1677795333)) (lf 101716705222823) (lf 1794243) (lf 62129722499121)) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 1613973) (lf 1693419988264583272)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 1107986675685277862) (lf 123710025195679) (lf 3383707)) (node (lf 106113677861009) (lf 4362592311) (lf 8121032805) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 565315) (lf 1117024664621465768)) (node (node (lf 112711552868493) (lf 10200834072) (lf 112711552868493) (lf 112711552868493)) (lf 1925295) (lf 6376005711) (lf 974899)) (node (node (lf 30238247673863) (lf 117659019165736) (lf 30238247673863) (lf 30238247673863)) (lf 1466419) (lf 16711950489) (lf 139105000063164)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184553) (lf 1876069) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 1630279) (lf 110016824881924623630434348)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 6510223437) (lf 1859763)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 11363716799950764785700) (lf 139103322218715) (lf 925793)) (node (node (lf 999887088878010510) (lf 15435915366) (lf 999887088878010510) (lf 999887088878010510)) (lf 1548349) (lf 57731273252903) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 819750800968704134) (lf 1477224662940811272) (lf 7449927727)) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 6107619411) (lf 974903)) (node (node (lf 12416393365) (lf 136351656640566) (lf 12416393365) (lf 12416393365)) (lf 34638307581975) (lf 1826911) (lf 3195139)) (node (lf 87046201075363972919820304) (lf 139101174472885) (lf 66527500755045) (lf 3506487))) (node (node (node (lf 2751668233) (lf 92368640737296) (lf 2751668233) (lf 2751668233)) (lf 101716168319113) (lf 5436448837) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 12214255651) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 12618104422856248672326) (lf 2056315)) (node (node (lf 837756402579759250) (lf 15033983072) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107986125593821334) (lf 122609976598687) (lf 3326223)) (node (lf 8264866511433774596240) (lf 4228309039) (lf 66528037642281) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 1614019) (lf 909419)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 14966989007) (lf 811091)) (node (node (lf 47832446984211) (lf 11275165736) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 14967087323) (lf 909407)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 107598678076773038304034852) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (lf 88859811084653856798556166) (lf 6912794631) (lf 139104396091597)) (node (node (lf 44533509529617) (lf 100066027552796) (lf 44533509529617) (lf 44533509529617)) (lf 1433647) (lf 7583965201) (lf 8121131109)) (node (node (lf 7896026202252887867526) (lf 136351522422836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916265447603) (lf 139103053766813) (lf 8389599329)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311925) (lf 108203214782563847118569510) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 12175328519692063703106) (lf 132507191861423)) (node (node (lf 12013756563) (lf 105563719991326) (lf 12013756563) (lf 12013756563)) (lf 1071953480082833550) (lf 1794259) (lf 16712130791)) (node (node (lf 17044376608787) (lf 117660629778496) (lf 17044376608787) (lf 17044376608787)) (lf 11437512780695877238806) (lf 6510338135) (lf 3293443)) (node (lf 106113677910169) (lf 103915996946589) (lf 7584161895) (lf 3375425))) (node (node (node (lf 756688309476966532) (lf 9664225296) (lf 756688309476966532) (lf 756688309476966532)) (lf 6789194545579406164104) (lf 14027432133) (lf 132506789224625)) (node (node (lf 12147957909) (lf 15033172003) (lf 12147957909) (lf 12147957909)) (lf 106114751766697) (lf 12618104422856248573974) (lf 1007675)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 6510338129) (lf 3277077)) (node (lf 811043) (lf 4362575905) (lf 136904835916005) (lf 3293515)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 810742502202318980) (lf 1613893) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 123155503644696) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 16040714439) (lf 2056439)) (node (node (lf 84023517546408279781031942) (lf 138549740404776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 9224371956933029675162) (lf 14093861976347205419070)) (node (node (lf 88521357615247) (lf 136354475212896) (lf 88521357615247) (lf 88521357615247)) (lf 4094124083) (lf 128108474179749) (lf 3408169))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 127007486173319) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 132505178595473) (lf 7852564533)) (node (node (lf 10330320810210796666888) (lf 13087719478) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447573) (lf 139103322218701) (lf 8389402689)) (node (node (lf 35736342749201) (lf 16644923512) (lf 35736342749201) (lf 35736342749201)) (lf 106115557187765) (lf 9076870068535266394310) (lf 3424565))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (lf 10920940888539839889416) (lf 1925325) (lf 1076488969238724782)) (node (node (lf 15944596496403) (lf 125354929586206) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 1810643) (lf 16577781943)) (node (node (lf 10404369013426366930962) (lf 12885778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107957911) (lf 6376087639) (lf 3416479)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 7047274537) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 125353990062096) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123400) (lf 14832738501) (lf 1085498367919390896)) (node (node (lf 12147925125) (lf 16107044899) (lf 12147925125) (lf 12147925125)) (lf 132504104607917) (lf 2040023) (lf 1135045110511911098)) (node (node (lf 51129505521685) (lf 16644595832) (lf 51129505521685) (lf 51129505521685)) (lf 136901614297257) (lf 15101321425) (lf 3473689)) (node (lf 55528357437477) (lf 106115557171361) (lf 136904835915945) (lf 3293521))))) (node (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 106115489988768) (lf 1117024664621465828)) (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 1532077) (lf 8707854109071898083468) (lf 958547)) (node (node (lf 17044108140551) (lf 105564391079976) (lf 17044108140551) (lf 17044108140551)) (lf 7084346957107568115856) (lf 2040033) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 136901614280873) (lf 6913040483) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 13758931077) (lf 68726792429645)) (node (node (lf 113810124972175) (lf 131951596797976) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 68725987057693) (lf 991345)) (node (node (lf 8191075032088930599054) (lf 131956697071716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12550824091) (lf 1062975421309026468) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 4765294601) (lf 1957999)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 7449468943) (lf 1008921229322190992) (lf 8121147447)) (node (node (lf 10268893333) (lf 12214689846) (lf 10268893333) (lf 10268893333)) (lf 846776247694688404) (lf 16980353181) (lf 14167657960940944228416)) (node (node (lf 35736342700049) (lf 138555109113976) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021021) (lf 9076870067985174806694) (lf 3408183))) (node (node (node (lf 22541666230281) (lf 83572547584016) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 1925339) (lf 7583965233)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 62125695639569) (lf 14832672917) (lf 16712130745)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 1107986675685277846) (lf 123710025162911) (lf 3178765)) (node (lf 123708011454617) (lf 4362592303) (lf 66527500738601) (lf 3408201)))) (node (node (node (node (lf 106662426886276) (lf 3375457) (lf 106662426886276) (lf 106662426886276)) (lf 125905692598437) (lf 581699) (lf 1117024664621449384)) (node (node (lf 112710479093893) (lf 92369177608216) (lf 112710479093893) (lf 112710479093893)) (lf 1925307) (lf 7449747535) (lf 1007715)) (node (node (lf 47830433718279) (lf 123156577386536) (lf 47830433718279) (lf 47830433718279)) (lf 3691421747) (lf 136354475983000) (lf 139104999932092)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 107598678076773038304280644) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 5839118407) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 10469269532) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 5436448785) (lf 1728691)) (node (node (lf 118209782210711) (lf 12080472116) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764785684) (lf 123709890977949) (lf 925761)) (node (node (lf 999886538786652302) (lf 15772467302) (lf 999886538786652302) (lf 999886538786652302)) (lf 33539064504349) (lf 108203214782563847118798918) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 1477237857080344584) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 92369580261406) (lf 10403094675) (lf 10403094675)) (lf 11745419407) (lf 5839151123) (lf 7986798679)) (node (node (lf 10805780617) (lf 138550679928886) (lf 10805780617) (lf 10805780617)) (lf 11437260579116744491030) (lf 53332690034775) (lf 3227907)) (node (lf 88521357631633) (lf 106115557073053) (lf 7047274597) (lf 3522871))) (node (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (lf 128105521160357) (lf 7315529805) (lf 132507057856721)) (node (node (lf 10537312403) (lf 12885426211) (lf 10537312403) (lf 10537312403)) (lf 106114751783057) (lf 12617996332616565440534) (lf 1024123)) (node (node (lf 981886983952629915) (lf 15301640259) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 1008928926708973774) (lf 3490065)) (node (lf 303139) (lf 4228309023) (lf 7584161833) (lf 3539273)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 1630403) (lf 876643)) (node (node (lf 918828892453732493) (lf 10201096216) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094042157) (lf 16040730831) (lf 811059)) (node (node (lf 47830836371463) (lf 15771959336) (lf 47830836371463) (lf 47830836371463)) (lf 3691405331) (lf 16846135515) (lf 909375)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9150449853405433495704) (lf 130307497681093) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 56630687948871) (lf 139104396091565)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719399) (lf 101553901350691461298487312) (lf 8121131061)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 15101305037) (lf 8389599297)) (node (node (lf 18144022437905) (lf 16107044971) (lf 18144022437905) (lf 18144022437905)) (lf 33538661785629) (lf 128108608413863) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 1695949) (lf 131407143362735)) (node (node (lf 14161240211) (lf 13087522846) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1728659) (lf 16712130775)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503480342) (lf 53332690001951) (lf 3326211)) (node (lf 106113677910161) (lf 139100905971885) (lf 62129454243881) (lf 3408193))) (node (node (node (lf 756688309946753158) (lf 13087408144) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123428) (lf 14832771277) (lf 1085498367919587536)) (node (node (lf 99516339626117) (lf 15301640227) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 103367511432038389123694614) (lf 16980599003)) (node (node (lf 33537319477275) (lf 16107044931) (lf 33537319477275) (lf 33537319477275)) (lf 106115288719529) (lf 6510321745) (lf 3277079)) (node (lf 1351717) (lf 4362477601) (lf 128108608659625) (lf 3342667)))) (node (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102788) (lf 6778626117) (lf 2056427)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 90673421238059478307602444) (lf 13893165199) (lf 2023651)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 1810525) (lf 1024121)) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (lf 4228341787) (lf 130307497435301) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 127008023044231) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 132506252353741) (lf 2023543)) (node (node (lf 1261025489527685140) (lf 117659958689846) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103915996881045) (lf 123709890863261) (lf 8121098337)) (node (node (lf 18143888220177) (lf 16912449643) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 9076870068535266394278) (lf 3473717))) (node (node (node (lf 22541129293829) (lf 3441023) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331929608) (lf 1695939) (lf 1974385)) (node (node (lf 29138736029715) (lf 126454441230366) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 1728709) (lf 16577650871)) (node (node (lf 87421711769747) (lf 15772155968) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 52232909938719) (lf 3482023)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 66528037642341) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 126453501706256) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034107016) (lf 15906480325) (lf 1085498367650955440)) (node (node (lf 6641530511650192507012) (lf 16643981347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 1761433) (lf 2072701)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 15101321377) (lf 3490073)) (node (lf 29139809902597) (lf 106115557105825) (lf 136905372803301) (lf 3277139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23224e4c43109d9 0x1a8c1b549cb8a8e 0x2124409436386c6 0x273618c836686d7) (w 0x273e07b82110691 0x13ba40ec8591039 0x2004277c4f50d16 0x1a2e3bc84f58eca)) (q (w 0x274e2ab89d18286 0xd0a4eac4810129 0x217440049d78702 0x113c27787e513b3) (w 0xd524edc4310bba 0x20a43e685b30d2e 0x2014403875f0ec2 0x10c42ee822b09de))) (q (q (w 0x21743e2475f8da6 0xd4c4eec7790ec3 0x215a4efc30f027e 0x8941a8485790b2) (w 0x1eac105828307da 0x1d3c3a587510f22 0x1d2636680010e92 0x1d2e35186ad0b7d)) (q (w 0x11a404c80a30179 0x64c1d181728147 0x27643bc40bd831a 0x50c4f0c4f10f23) (w 0x1a6427849e380d2 0xc3c1a949e58d1a 0x217442d49e78232 0x27a6072832e90b7)))) (q (q (q (w 0x27ae34c86870766 0x27b6190831f02e1 0x27be4b18391120d 0x239a4f8c69d0e15) (w 0x27ce4cf896503b6 0xe161c28381120d 0x1e124fac5870b5d 0x76c4b1478590b2)) (q (w 0x1f5a4fbc99d11ca 0xe3c4f749f990b2 0x27ec1c5891a93f7 0x75446d49ef93de) (w 0x21243de49fb83ce 0x20a441e88048f7b 0x27fe3b087b893fb 0x1eea40ac8171029))) (q (q (w 0x27e619583f913f2 0x28063ae87bb0661 0x223c44a838d1151 0xdfc44a49ef93de) (w 0x264a1c2c385111e 0x1d843ea4a038b9a 0x1f643de83328fab 0x1ef64fc83f90d12)) (q (w 0x56a3ecc20d0521 0xbd4148415b8a22 0xb0c15f835093f3 0xb0e180840a857f) (w 0xcc2502c7c506a1 0x1a241954a07861e 0x18bc389432b8666 0x2826354870c8667))))) (q (q (q (q (w 0x11543d6880d0fe9 0xc741a14a0b8506 0x3c40074a0d81e2 0x28461808402941f) (w 0x1eba509c3cd0e1d 0x211a3d7c2830eb2 0xd8a50ac7bb10b2 0x1a5c2c94a17847e)) (q (w 0x286e1ec870e9433 0x1eea50ec6f90521 0x25f40074a1f90b2 0x288631a871292fb) (w 0x205c3e045498a92 0x90436e85c49447 0x289e1ec8342944b 0x1baa514c23906c5))) (q (q (w 0x18843894a2b870e 0x28be42e8824945b 0x1a023d6c7ad0505 0x1c3a518c63705f2) (w 0x235c0074a338d3a 0x289e18c8a2691af 0x28d60ee83d30815 0x1e72507c0fd141d)) (q (w 0x15ba51bc7bb10b2 0x69424d856f8a32 0x1eec1954a39835a 0x1fa251dc75d03ee) (w 0x21243e447e99092 0x1cb445347c990be 0x934165867f1093 0x27bc44a825106f6)))) (q (q (q (w 0x219a42fc6e30e62 0x210c3a74a3d80d6 0x290600087ab147f 0x13a2521c3d70521) (w 0xf145214a458a3e 0x1fca523c3431487 0x28fe22a8001147e 0xd123ecc7d90689)) (q (w 0x217c3754a498632 0x105c27e84410926 0x16ec2db80570daa 0x1b2c2aa84ec90bf) (w 0x58c29a851c9497 0x293e18d8290949b 0xa42528c30f06a1 0x1f92529c3c707b6))) (q (q (w 0x1d643ab4a558ec2 0x1d6618e80d88eaf 0x11543b388510fe1 0x295e18f86b08ecf) (w 0x1f34403c817100d 0x296e069813494b3 0x289a52ec31f0521 0x17a42c94a5f81ee)) (q (w 0xeb42034a618402 0x19fc152867694c7 0x299e52c84ee94cb 0x9324f3c6d313cd) (w 0xd52534c2cb04ca 0xc3c2778a6b94b2 0x1b2c2aa8a6d8222 0x29c64a5893314df)))))) (q (q (q (q (q (w 0x6c40dd8a3911a9 0x42c4e94a398ae6 0x29ce40b87ec93a7 0x12c412f84510f46) (w 0x1e02172c2e50bde 0x74420447818ec6 0x29de080814294eb 0x1d3e3a8874f0001)) (q (w 0x5123a8c7651409 0xb2c2014a058ef6 0x29ee263867694f3 0x191253ec2cb080d) (w 0x29fe33c867f08f2 0x113a172c06d05c9 0x12a433f4a818bd2 0x2a1603381429507))) (q (q (w 0x4fa540c06d1501 0x29741b34a878202 0xc641a04a89848e 0xdae1b5879e9517) (w 0x1e923cfc3191261 0x1d8c3e747a58ec6 0x2a3618e800e8f9f 0xa424e7c343139e)) (q (w 0x17bc2284a8f847a 0x2a4e0368a918962 0xa0a3b1c7630f85 0xdd452447c39482) (w 0x1eae3d582829483 0x113a54ac69706a1 0x17a44d34a9780da 0x1fce3f984549533)))) (q (q (q (w 0xa4254dc3bd0521 0xe1c4e783d50786 0xd0c1088a8c8787 0xe943ec43d58692) (w 0x295a3ecc61f0d52 0x994148824d0df2 0x273e33f8a650596 0x1dea52bc1630a39)) (q (w 0x514546c7bb10b2 0x2a7e40e87e6953b 0x2a443f787a504b9 0x241c4b0806d0bde) (w 0x2a8601683429523 0x1faa551c2a70685 0x2a963be87eb907a 0x2a2a553c0d50649))) (q (q (w 0xdd44e64aa986ea 0x2ab631d85a29557 0x2abe366810906ad 0x2ac60e581c3116d) (w 0x2aba559c9dd0285 0x20f43d04ab587de 0x13ca55bc77d0f43 0x4441878a6b94d6)) (q (w 0x4042774ab98da6 0xf0e1e1824c9577 0x274a55ec1d70801 0xc7c1d54abf8376) (w 0xd5c346834e9583 0x25541bd893e869f 0x2b0e08588d286af 0x124c396867f12c1))))) (q (q (q (q (w 0x105c27e8ac58882 0x105c2204ac780ae 0x2434172898c9593 0x10b4249843b0cfe) (w 0x2b3627e8ac89597 0x16ec1658731158d 0xabc1ee4acf8b6e 0x1c3c3858a530746)) (q (w 0xcc2568c6b109ba 0x2b560a28ad3951a 0x13ac20b87311589 0x2b162dd85b700ae) (w 0x24844ac82011521 0xa845568745120e 0x88c216865f0612 0x9341ba885f0b72))) (q (q (w 0x16dc3758057159e 0x1ef2184cac50daa 0x2b440d747bd81ca 0x273c4e986a711aa) (w 0x127c249849b1472 0x241c4b0806d0882 0xd6c184873112be 0x105c126837506be)) (q (w 0x16e42dd8057085a 0x16dc36a86eb10be 0x1102184c4eb159e 0x28e620b867f0926) (w 0x13ac51c842d14e1 0xe1c132872d14e3 0x15c11183090482 0x1b54375885f0b76)))) (q (q (q (w 0x1d144aa43098b6e 0x2632548c30909fa 0x2a4427e8a399472 0x1bac2dd805704ca) (w 0x99618485b70daa 0x236445e83e90f79 0x6bc1d68a530402 0x18bc568870f130a)) (q (w 0x273c33b86a709ba 0x2b2c17282d7131a 0x72c24f84930936 0x2434564898b124e) (w 0xd7c1ad84fd12aa 0xc24132824d06ea 0x15c111842d159e 0x1bac42f85b90b76))) (q (q (w 0x28e2132c5b70daa 0xc3c1aa430994e2 0x13f4396830886b7 0x9941c1837b14d2) (w 0x15c11186d50dd6 0x99642f85bb0b6e 0x291a184c6d314d9 0x3a3dec24d0632)) (q (w 0x1abc18e84e9004a 0x834151834504fe 0x3a4e7ca0f07aa 0xd14358821109ae) (w 0x152c4e78a4f141e 0x115c23084630786 0xf543ec84fd0882 0x1b54120823d070e))))))) (q (q (q (q (q (q (w 0x15c50785b90b6e 0x99437e43c3882e 0x15c20b844108c2 0x152e21485a487ab) (w 0x1c8c56387451389 0x3c2a586450cf6 0xcec1ea86b109ae 0x16dc36a8383066a)) (q (w 0xa1413285b90b76 0x124c22b82cb0516 0x15c14684170882 0x13f42db86d50dd6) (w 0x2b3c1c18a78866b 0xdd43754335866a 0xf0c19a824d07ab 0x16dc02b85730daa))) (q (q (w 0x39c0a2433584ca 0x8042f4825c8787 0x1d943e283548883 0x2644537894e8b73) (w 0x1dfc511832e8cf7 0x27424e7c6830fb3 0x1e143bd4a2380da 0x2a940a14a3982fe)) (q (w 0x1eec4f58a4a948f 0x1dec3b2875d1002 0x1b4220475d8ef2 0x1eee2aa890c8ecb) (w 0x2006077815f01b1 0x293e0d58a5b0359 0xdec48e82e512c9 0x88c33d42e586fa)))) (q (q (q (w 0x3943ae81448cf7 0x239c0d681cf1196 0x19fc53289d3060e 0x25944e2806d0396) (w 0xdec1af82e5123a 0x264433d837d048e 0x10ec39186eb126e 0x88c24d8493093e)) (q (w 0x16ec2db842d0daa 0x2b3419a826510be 0x21743cd426580ae 0x63a183c7c505cb) (w 0x1b4c535433582c6 0xea41d386b0893f 0x1d7616780ae8cf7 0x2a6a3e2c10109e5))) (q (q (w 0x142c132485f8792 0x274e033887a84cb 0x266a52dc1b10b05 0x141c4cf4a658a0e) (w 0x27fe4ff832e94d7 0x962536c47f0b45 0x1a5c2c84a6f8f4a 0x19e2548c33114e3)) (q (w 0x51254dc67f08f2 0x17bc12f8ac5956e 0x1b412f4ac780da 0x1c72567c5ef1597) (w 0x13ba568c5af0d1e 0x16ba56bc4310ac6 0x217a56cc4f30d2a 0x2b6e204840505de))))) (q (q (q (q (w 0x1c3435482a10681 0x1e4409e4add854a 0x12d42284adf95ae 0x2b8e05280c095c3) (w 0x2b960ab81591415 0x1baa573c7211385 0x170a574c6d50bf2 0x2bae36a85f50b12)) (q (w 0x2bb600280030265 0x2bbe20481e307bd 0x2aa212dc7a504b5 0x25f2550c3191542) (w 0x13ec4c74aa98252 0x2bce26a817095e3 0x2bd61e689c110bd 0x2bde1df83cf0521))) (q (q (w 0xd0257cc41d0b4d 0x2bee143831b043e 0x4f257ec1e30815 0x25f257fc451154a) (w 0xd0c54580cd005a 0x127432d4b018632 0x2a7e54f844e9607 0x2c16325864d1415)) (q (w 0x283a583c6950b65 0x2bdc2024a0f882e 0xd12584c40905e2 0x205c4104b0b81ea) (w 0x2c3640284ec9043 0x2092414c83d1051 0x48412742e585ca 0x20961b283670596)))) (q (q (q (w 0x2c3e4c8856311cd 0xd0a40fc83d103d 0xb2c2044b1181ea 0x2c5605282d49627) (w 0xd0a58bc10106cd 0x10b42e14b198d52 0x91c1b24b1b8446 0x2c7e2bf8408963b)) (q (w 0x1c4a590c71f1155 0x8c1a44b238a72 0x5840c74b258042 0x2ca6317870c964f) (w 0x187c30c870d1381 0x2cb6218898c9657 0x1142597c04d0b85 0xd023f6c8170fda))) (q (q (w 0x10742294b318d5a 0x2cd625a84529667 0xd1259bc6ad0689 0x1d5c0004b39863a) (w 0x2cee03584528eaf 0x269a59ec2f110bd 0xda259fc5ed0bce 0x86c1a24b418496)) (q (w 0x2d1616883649687 0x16c25a3c69d1399 0x1b7458e4b498b0e 0x2d2e3938960963b) (w 0x1f72551caa30689 0xa40c947dd8fbe 0x10c42c385b2969b 0x20843bf4b4f8d9e)))))) (q (q (q (q (q (w 0x2c060988b009043 0xd925a8c1db0811 0x2d560998b5380a6 0x2d5e1e883c10521) (w 0xf7a5acc71f126d 0x16f21efc2850516 0x1f7c3c64b5b8b12 0x1cdc3a089c48f1b)) (q (w 0x102459e840496bb 0xf2417e840a967b 0x2d8635285a696bf 0xf342024b638e16) (w 0x237c08c894496cb 0xa4154821e96cf 0x275601589d496d3 0x1bf23aec04f0eb9))) (q (q (w 0x186c32e46fd8c3e 0x196630d86588cbb 0x10aa20dc41b0b15 0x105c221442b882a) (w 0x162e30d865a8887 0x190a320c6190c81 0x186432246438c32 0x196e36c8aaa8c8b)) (q (w 0xf521d3c3a7154d 0x186c58143d58db2 0x18b6309862c954f 0x8ca315c6130c55) (w 0x7c411b423383e2 0x8d60f88234846f 0x108a268c41109a1 0x103c21c4423881a)))) (q (q (q (w 0x193e30a864e8873 0x281a105c1ef0415 0x4ac50b4a078d6e 0x2a861ba8aa0942f) (w 0x2722555c5cf169d 0x1af453049c98d9e 0x2c0e0858ad694c3 0x2a2256ec3d715b9)) (q (w 0x1b245684a898dba 0x2c1630a8b0495a3 0x1d22051c00b0145 0x1d54000474983de) (w 0x1d363a680008eab 0x72000c7530001 0x1dc4065401d8eb6 0x32e3b980ca8ea7))) (q (q (w 0xa0a3adc7a70505 0x1ec414f42838f52 0xb263d982c8853f 0x11521d0c7d10741) (w 0x1fd422a47718fe2 0x11563fb84548ee7 0x1342239c7f908e5 0x202c28944d18ffe)) (q (w 0x1e9e41f869a8a27 0x1e1a34dc8410d35 0x21643a9478790ba 0xa7e42c829e8ea7) (w 0x11ca1d0c8590741 0x2164289447390b2 0x1e9e42c87a68a27 0x1dba164c83d0591))))) (q (q (q (q (w 0x205c3bf476f902e 0x1e2e40b878a8eff 0x1d6a065c7df0195 0x21443b8475b90a2) (w 0x1ea6429882e8ee3 0xa0a3a6c8530e99 0x210c3c9428390a6 0x1e5e42187968f27)) (q (w 0x23d8c8430fc1 0x20343b540019072 0x1ece40687fc8ed7 0x1dca3aac80d0ea9) (w 0x1f4c3b64773901a 0x1e3e3e9878e8edb 0x3a22fc45f001d 0x105400744198832))) (q (q (w 0x1f46478800e882b 0x3a20bc417001d 0x1194007445988b2 0x1f4e485800e88cb) (w 0x3a3efc971001d 0x260400747e192a6 0x1fd64bc800e8fe3 0x3a3fbc969001d)) (q (w 0x226400747f9927a 0x1ffe4b6800e8ffb 0x3a405c925001d 0x22ec007480d90ee) (w 0x360068468801f 0x11a2003c00708d1 0x2a241b1400b8016 0x28e00180a288d3)))) (q (q (q (w 0x165240bc2011521 0x2864196482f8402 0xc443e148398402 0xcbc0ff883d8626) (w 0x8c10f483f8656 0x20e2420c3451546 0x20e635e8a1f103a 0x1c005800d12f9)) (q (w 0x20742c84843937a 0xf8c08c835290a3 0x216636e85c290a7 0xabc387485d8482) (w 0xfbc4f348778c82 0x22ee50a832e9133 0x282a478c2131671 0x164c309829908e2))) (q (q (w 0x10c4496490b8b22 0x133c219874e924b 0x11ca49ec4f109de 0x14a420f807f095e) (w 0x8441a2407f8c4e 0x14a643b870a88e7 0x21de35986b51355 0x254e35a86b71255)) (q (w 0x16424b4c5e51355 0x1c4a4b6c7bf103e 0xbbc20449718a8e 0x13a24bcc40516ae) (w 0xb41a04981883a 0x2a2657d831b142b 0x2a461a48b690325 0x114a57dca7106a5)))))))) (q (q (q (q (q (q (q (w 0xaac3204b398962 0x1c3c1a08483169f 0x2dae34e86a30e1a 0x1c4c38782a51439) (w 0x89c11687c2854b 0xb4155821e943b 0x1c3c35483410686 0x2a241a14b6d8e26)) (q (w 0xbbc1484a898636 0x40c3a742fb85f6 0x1a5c18a890a96df 0x192411585b096e3) (w 0x8ac5a44b738b0e 0x7c40f7825896eb 0x15ac26c8a4c96ef 0x49c06c44d98dee))) (q (q (w 0x3b40af831d09b6 0x474000877681db 0x57e0868756823b 0x136e031805b0ead) (w 0x1d5c18a810306a5 0x7f411482250f5e 0x1dde130825f0406 0x40c526c31706a5)) (q (w 0x2de426d877696f3 0xdbc097836689b7 0x253447286df0632 0x2dee3d0884a8eef) (w 0x178e2f685e31351 0xd4a5bec36f1515 0x1be43874b7f8d32 0x1dd600087749703)))) (q (q (q (w 0x10aa5c1c4810131 0x1aa423f8347005e 0x3ec387871309d2 0x4fa5c2c4d30a8e) (w 0x16ca5c3c10301ba 0x1b345b94b898456 0x15b42b5884296e7 0x2e3606e87549717)) (q (w 0x1c005800d0fc1 0x2e461148354971f 0x161c5c9c6490b5d 0x2e5e1b78366972b) (w 0x7bc0fa859111ed 0x2dbe0868b6e9733 0xd4a5cdc06d0285 0x38c0af4b9d8212))) (q (q (w 0x57e0a28b870286 0x13a427c85431715 0x50c20e80db0202 0x134c0368453028a) (w 0x2e7e015842a970f 0x3ec0c984e90902 0x2e8629988428903 0x2e8e093812d12f9)) (q (w 0xe5a554c1311551 0x2e961a483470632 0x1d6e174875b0f69 0x1fea3dac0190b29) (w 0xa6431647718ee2 0xc641b783428c5b 0x4c409487f08ff7 0x2ea61e58406974f))))) (q (q (q (q (w 0x2eae15c82b7069d 0x2eb60f881ef04b9 0x3aa5d7c1d7080d 0x10c2d940eb8eea) (w 0xaec15b8b488087 0x164440f884a8eeb 0x1ad436185870dca 0x1f8c21c84509763)) (q (w 0x1b412e44398eae 0x2ece03681448fc7 0x2ed61e683cb1195 0x2e6a5dbc3cd0ff5) (w 0x2ee6372884f0f02 0x213a021c0410085 0x1b940a18bbb8f02 0x11be237862c977b))) (q (q (w 0x2a2a3dac2030f69 0x100a545c36f079a 0x1aa43874bbf86de 0xf345e1c3471783) (w 0x18b43d78832978b 0x134c274462d8c26 0x20ce2c285908f5f 0x2e5a5e3c06d08a1)) (q (w 0xbc20a4b978632 0x2f2e25984529793 0x1f7a5e6c24706d9 0x1f7e003800d0016) (w 0x2f3e101806304c1 0x2e5a5e8c6c31691 0x3f43f84bd38dbe 0x2f5e3d0825e97ab)))) (q (q (q (w 0x2f660a28ab704c1 0x5ca5edca731099 0x257c5c74bdd83a2 0x16560fb8594971f) (w 0x184e30986170b1d 0x100a30bc10906a9 0x20a44254bdf860a 0x61c05f4be18dca)) (q (w 0x2c2b684bd034e 0x2fa0c3c12d013e 0x221a0d3c0a7097a 0x16fa5f1c8690a8e) (w 0x1fda5f2c653048e 0x262c00680070016 0x1da63b4809c97cf 0x2fa6394873112c5))) (q (q (w 0x114a5f5c6d116e9 0x12cc5f6c77d0fd6 0x15142404bef8286 0x171a2a2c3cb03be) (w 0x10842274bf18876 0x13e43a7842d17e7 0x2fd60808103021a 0x2fde1e580fb0ff5)) (q (w 0xb7c1aa83151415 0x1e843f5825f17ea 0x57c3bc877d0ec2 0x221429287f308aa) (w 0x7440eb82231192 0x2b432a840705aa 0xa4442182b505e2 0x1a7435386f90dee)))))) (q (q (q (q (q (w 0x1c4c38786350c6e 0x26f44dd88ff0a3e 0x2fd603685e912f6 0x210c37b85310e1d) (w 0x28bc5ba89b30876 0x114422a87e508d6 0x13e4464842d02be 0x26ec47f84d3170a)) (q (w 0x1b44d485e912f6 0x2dd4172825c82bf 0xd1c4d981f70456 0x36c0af86a30db6) (w 0x1b44d485e9028a 0x108420f8a3e82bf 0x57c3be87eb08a6 0x23fc0808103021a))) (q (q (w 0x26a42f4897b1376 0x1a245b8415f80da 0xd3c1a98bab04a6 0x1dec3bc881d0ec2) (w 0x1c6438a815f0286 0x1b42f4897b11fe 0x15442ad87770d9a 0x271c1e6854d0ab2)) (q (w 0x26a44c78be90e46 0x150c4214a3f8e52 0x12cc5d7888496e3 0x271c1e682d7147e) (w 0x156c4728be90e46 0x107c22a4a3f8e52 0x1e843f584db08a6 0x50c3bc877d0ec2)))) (q (q (q (w 0x23fc38c871502be 0x26a42f4897b1376 0x15442ac854d00da 0x1ddc51f85750d9a) (w 0x271c1e6898f0ab6 0x57e3948be90e46 0x9741118b0106d1 0x7dc0a2877d0f42)) (q (w 0xdbc5db8a8b01b6 0x136e1e686df0632 0xfc11584210871 0x2ad45bc845308a2) (w 0x1e1c3b087eb0332 0x4240a187790efa 0x1b3403685e907de 0x14840e888c88873))) (q (q (w 0x12245c58bf5080e 0xbc437b86351086 0x1be438986370522 0x15464de851f0e1e) (w 0x154447285770871 0x18d437b88430912 0x23fc28f87130e1e 0x10e6366898f12f6)) (q (w 0x7dc2a8c22b04b9 0x1a8c36d83471366 0x42421688e5170e 0x5140a1845101b6) (w 0x204c3c087a50fd2 0x1b42f4857b1032 0x1dac41d864e8ab3 0x894349809d0e3a))))) (q (q (q (q (w 0x2ad41a9803d0456 0x1e1c3b0885b0332 0xfbc08481430ef2 0x2ebc47246938d9a) (w 0x12ac44283050d26 0x253421c85590966 0x271c1e6815f09b6 0x26a42f4806d0e46)) (q (w 0x1cb439489c3131e 0x2acc1a7415f97d2 0x136e37b88428873 0x2ad22acc305175d) (w 0xa42349c14313ba 0x1be42e185bd05a2 0x1c4c38786370d4a 0x1a4e08486928eef))) (q (q (w 0x2e8241dc723138d 0xf2c26984810a8a 0x117c04280be90b7 0x14cc0c380a7097a) (w 0x134c240885b0a8a 0xc1407683cb137a 0x23244b188e5110a 0x70c0e581bb0392)) (q (w 0x263c4e1815f0362 0x1c32076c72d0e52 0x13f4076415f8df2 0x15164108144830f) (w 0x1c3242dc6530b89 0x28fe1488a430c6e 0x2882559c0070855 0x1f3c4164a218a86)))) (q (q (q (w 0x1d463a8879a9603 0x50a54cc5ef1531 0xcf43874b75956e 0x2de60eb8ada867b) (w 0x2e1617e82f10521 0x77c2054b878806 0x40421684f89743 0x2ebe1e583489757)) (q (w 0x2fd64dc8b791105 0x26e4006800b0fe9 0x2fee18d834697f3 0x170c2de82d10499) (w 0x106e30e841a97fb 0x271250aca150685 0x25825ffc7450e7a 0x2ffe5ff89650e72))) (q (q (w 0x1bf2600cb01069d 0x1e044164c038a2e 0xbcc05280be980b 0x29de3c08a76980f) (w 0x61c604c73112a9 0x139e27383469817 0x2e1a606c10911b1 0xc1c12e4b879512)) (q (w 0x26441e68b86860f 0x61c4c582510e46 0x3b60768c0b0706 0x3b45c3c72d1319) (w 0x1a45e540ed830e 0x107c313858e830f 0xf8c1a946278d72 0x11fc21543e38212))))))) (q (q (q (q (q (q (w 0x2dbc11883549797 0x302e3d687ab0eaa 0x123e247848b0b5d 0x303e03780710fc1) (w 0x3046207840d0895 0x13a2605c6d11815 0x7c04c4c138b3e 0xd8a00fc0bf0182)) (q (w 0x305e1118c158202 0x102260cc62f0e15 0x306e20283c1170a 0x2cba5a0c6dd1681) (w 0x13f44864b2f8096 0x307e310858e983b 0x177e48885df1231 0x244a041c7670105))) (q (q (w 0x167410f47678bb2 0x2a8c10f4c21805e 0x13542744c23868a 0x2c1e58389c8984b) (w 0x18ce31982170b45 0x1baa613c5eb1231 0x9942df4c298daa 0x16242d142658b7a)) (q (w 0x30b64ec84f09857 0x1682617c5ff0dd5 0x196a618c5f50b12 0x2d4e18c86d916a6) (w 0x13ba619c4a90cf9 0x14c1274c358862 0x30e61118362986f 0x1b542fa858904c9)))) (q (q (q (w 0x1b542fa86ea9877 0x30fe3388402987b 0x24f4082810f0ead 0x16ba620c7f308aa) (w 0x30ba621c4ef13fa 0x1c2a622c62f13e2 0x27f42d94c478d52 0x312e3238c329893)) (q (w 0x2b664ec8a2f15b1 0x28ca626c7e508a1 0x1a45704a338a72 0x25e60f48978989f) (w 0x31462c385cb0b21 0x67e0cf81a10319 0x21d20d0c11109e5 0x12a4262844d00d2))) (q (q (w 0xb0a629c40d081e 0x1d8442242c386fe 0x315e2c486b098ab 0x1a413e82ff10e9) (w 0xc745e44c5980b2 0x4fa62dc3490686 0x316c2744c5d81ca 0x317e07d83cb18b7)) (q (w 0xe1c0a1806d1211 0x25cc5c4890898c3 0x12c44bb85f90c0a 0x103420785c90896) (w 0x318e41487eb0826 0x25fa632c50b112d 0x1ca44b54c678e3e 0x1ad42f2858e98d3))))) (q (q (q (q (w 0x1034310862f12de 0x13142c14c6b8826 0x31be05681ac98db 0x31c6359853912fd) (w 0x31ce1d183cb02e1 0x1c4a5edcbdb0dc9 0x103c5c44c7587a6 0xf4c3874b898826)) (q (w 0x84c1bf834898ef 0x14e46098b2298f3 0x31be2b48c6e98f7 0x1c4263ec43b17f9) (w 0x18bc5914c7f8a8e 0x29be53788229903 0x4fa641c7631045 0x13f44b34c858f22))) (q (q (w 0x39464284f6990f 0x225c49181110386 0x1044207838f0706 0x32161c1834289ef) (w 0x279a5cec30f1739 0x17745c44c898f9e 0x72c4a84b898da2 0x32363f5844e9917)) (q (w 0x160a5cec3ef1739 0x1aec34d4c8f83c6 0x1b342098411061e 0x1e2c3e6469b8dde) (w 0x324e3a289509923 0x10442078c631619 0xe0c6454b0d8da6 0xccc4bb4c6198c2)))) (q (q (q (w 0x2a4c2a383d312de 0x13dc48488b914c2 0x25fc1f28951071a 0x248c187869b06a6) (w 0x1e0440e87eb18c2 0x201440386eb0f9e 0x44458688091006 0x25ac44b85551496)) (q (w 0x104420785070a16 0x1b543698413081a 0xe3464944f792ce 0x22e619d85a28d37) (w 0x682530c0690285 0x2a4e3698411081e 0xc0c33f4b0d98ca 0x12c4323887512ee))) (q (q (w 0x112c2d784a90966 0x1036209840d081e 0x21d618786bb065d 0x318637c851b02e1) (w 0x2d92632c5f10dc9 0x25da645c1d50702 0x32441a94c938e4e 0x17ac4bb4c91832e)) (q (w 0x314e2548c531822 0x160a64ac30f065d 0xf2c0c74c978a76 0xc043404c9983c6) (w 0x17c44bb890918d6 0x314c37285c90bd6 0x276440e87eb108a 0x259c0d08803100a)))))) (q (q (q (q (q (w 0x1b1c208840f09f6 0x319c39589511276 0xf341998c9298a7 0x31c44bf896f1246) (w 0x314c35986b50d6e 0x225a629c72b12a2 0x1b92629cc530a12 0x18bc0af4c678bce)) (q (w 0x319e3638c6682bf 0xd4a635c2b10c85 0x25440888c7187ca 0x324e1c8838d112e) (w 0x2e4a321c2af0c85 0x103c36a89730baa 0x141c4bd44138826 0x12c46084b9398a6))) (q (q (w 0x1fac2e48b9312d6 0x13f4586896698a7 0x314e62988051276 0x104c44b83910dd5) (w 0x314c4ec8a2f1526 0x1baa1c8c93b0da6 0x17544b986d50d36 0x12c41c887e51822)) (q (w 0xe466298b9312d6 0x30443f289d91619 0xe4448484b10bde 0x321c5c9896b1276) (w 0x1a8c37383428723 0x169427283448827 0x25bc373c2130d37 0x1b544b9840d0b9e)))) (q (q (q (w 0x28ac1c3869f0d46 0x10240d889d0881b 0x1cc44a8830118b2 0x104455c82230aaa) (w 0x318c2068923081e 0x2a4c40287eb1052 0x2e4c4b5839112ee 0x225c49d81110da6)) (q (w 0x22c06143918a16 0xe42608c4c3161b 0x1034491830f1926 0x20a43f588090f9e) (w 0x1b4c549880518c6 0x2e4c4b5850b112e 0x13dc4b943919276 0x20a41c889091712))) (q (q (w 0x24ec2758a93100a 0x1baa1c8c50b112e 0xe44643440d8706 0x1a0424b86788723) (w 0x25ec5c98c6889ef 0x195433c43918722 0x24ee128860a912f 0xda2549c6df06d9)) (q (w 0x1ab41b44b898482 0x314e07a8bb69727 0x292262cc797046d 0x1692524c3710426) (w 0x1cec4e34c6389ca 0x27ba634c9c312c6 0xd524f7c9390222 0xb342c54c8793ca))))) (q (q (q (q (w 0x84c18d83409927 0x27e617589f89937 0x294c32982ed0cf1 0xbb413e4c9d8e26) (w 0x1b741b24c9f847a 0x170436d8ac89943 0xfb45054ca38b7e 0xbc10e4a0b87d6)) (q (w 0x329e2d082a7194b 0x1c2c3528ca98b46 0x2982655c62f0666 0x32b60e489390222) (w 0x16bc2d982c10465 0x32be2c4885c8583 0x32c6344868306a5 0x1c005800d0ff9))) (q (q (w 0x3c43ac47fd914a 0x17ac4d84cb389ae 0x1adc3724cb58bb2 0x32e64f28352996f) (w 0x27643b081110da6 0x3942a388c69977 0x26e40038bf8997b 0x34419b832497f3)) (q (w 0xcde0d98c5c81a3 0x32ba41ec83d065d 0x2e441054caf8bee 0x1eac3aa87930236) (w 0x114279420b8f5a 0x21143e789d906aa 0x23d23c9c11b109e 0x33063988cbf8a0e)))) (q (q (q (w 0x1b92661c6d91399 0x13ba662c13f1776 0x27f62188aab13fa 0xdd40a181011985) (w 0xd0c06687d09987 0xd9411c8a431542 0xc6447d865b16a6 0x23e2663c3750db2)) (q (w 0x33260f885fd13fa 0x1f42665c4fd11e5 0x1cbc4774ccd81e2 0x334607e87d0999f) (w 0xdd432d8b53019a 0x334c5db8cce99a7 0xdd436c8c2f11fa 0x2eb455b8cc2999f))) (q (q (w 0x172466388e900da 0x156c4fe4ab787aa 0x48c46688f511e6 0x4040f8811f0a1a) (w 0x2ade0e08ab68247 0x22bc47c8123111a 0x1ef451388ef048e 0xd945a9865b176e)) (q (w 0x23ec66788f70632 0x48e1ba86d9198e 0xf344578ab711dd 0x1f444468aa114be) (w 0x2d4c09180cd028e 0x1f42091c3750cb6 0x2334457812b01ee 0x51e06681b90382))))))))) (q (q (q (q (q (q (q (q (w 0x2afa3dec2e50b61 0x32fa513c06d0862 0x48c4808a5f8e46 0x2a86285888c8247) (w 0x7c436784310b65 0x188c2c84ab783ea 0x23e42fa88f70d72 0x7c43f14cbf956e)) (q (w 0x3f42394cc383de 0x331e38f88fe88e7 0x9ac2014ccf8246 0x333c48083cd1516) (w 0x1ca447f4cd386e2 0xb9c5bb4cd58246 0x23dc2cd8b2296ef 0x79c4464cd78d6a))) (q (q (w 0x97447e80671836 0x21ac0f781f116ee 0x1b925bbc8fb12f2 0x2ddc66cc7a11096) (w 0x1b0466988e919ae 0x23fc1b783cd1516 0x333c48085c90246 0x23fa669ccd511ea)) (q (w 0x336e0918cd78e56 0x334e6698cdd91de 0x23d266fc0f51119 0xc645854ce18e52) (w 0x2eee5dd81449617 0x3c4671c4730fa1 0xdc418c8369047e 0x844010827a99cb)))) (q (q (q (w 0x33a639b890099cf 0x3341b2805319c5 0x338e1b8831919ca 0xc04672c72711f9) (w 0x12413e872b11de 0x3341b08ce70fa2 0x23fc671837119a6 0x284447e43618246)) (q (w 0x48c47f833f0e4e 0x28a442f47d186e2 0xc6447d87d10682 0x23ba1b0c36106e2) (w 0x48c47f83610e56 0xdc418c847286c3 0x338e38f89008fa3 0x339e66d88ef176e))) (q (q (w 0xd8609188ff06c2 0x339e0918ce711fd 0x2c72675c4fb11e9 0x9146684ced8632) (w 0x2734066831906ca 0x1c542d84cd199ce 0x1de44ec8a2f09e2 0x7c4662813f0d0e)) (q (w 0x23f2677c6c303ea 0x23fc47d8727167a 0x6c40a388ef0246 0x339c06d810119de) (w 0x23a467688f90bb6 0x334436f88f306c2 0x337c1b1812311fe 0x3f4666414799ce))))) (q (q (q (q (w 0x51e6738147048a 0x51e0a3836f19b9 0x57c2d182170521 0x334c47d8a430c5e) (w 0x16242f688fd028e 0x176c47c85e711ee 0xd84474812311fe 0x333609188ff19c6)) (q (w 0x217c5218ce911dd 0x51c09188ff11f6 0xc641b98b10828f 0x19c0a24373828e) (w 0x6c4435877f1623 0x2ddc20289790f46 0x335447a872b11de 0xc6447d834301b6))) (q (q (w 0x23a44468147199a 0x2dde09188ff06c2 0x1e94435806704b9 0x23d4427840503d2) (w 0x1cdc39a86e511de 0x7c45bb89010d66 0x1b140a38ccd03de 0xd844748373111a)) (q (w 0x23d2091c12311fe 0x240466a8b770a06 0xdbc09188f3199e 0x30aa091ccdb11de) (w 0x23dc47c82130c5e 0x51e2e485e50bb2 0xd863e588290b61 0xd521b9c5390e15)))) (q (q (q (w 0x7cc0f886e518aa 0x21ae320870c8a07 0x51c47e453d8a7a 0x17c447441478bd6) (w 0xdfc2024147828e 0x233466181db11d2 0x140c42781090f4a 0x48c47686c70dca)) (q (w 0x2c8c3178ce48a07 0x223428186b511ee 0x1cac47783cd0a12 0x141c47f4147828e) (w 0x4441aa4147828e 0x23e42aa89fc8a07 0x33225bbc1f10daa 0x31565bb86eb0aaa))) (q (q (w 0x1bac34f86a30d35 0x315447b86030426 0xe1c09188ed0222 0x2a84665814711ea) (w 0x31560888aa08d37 0x2adc415880709de 0x23e42aa85dd0862 0x1bac36b86d511e6)) (q (w 0x1f343bf8b9a9993 0x332c369811106aa 0xe0c44688ef0396 0x7cc0f88cc90712) (w 0x51c47a812311da 0x1f8a0e5c69b11d2 0x4441aa87cb0f42 0x23a40f781f303e2)))))) (q (q (q (q (q (w 0x1b4c0e585c90d36 0xe26550812311da 0x28bc36886490b61 0x17fc3cd88f911fa) (w 0x1b40768bad0bea 0x7d40f88505111a 0x51c47a812311da 0x72c2e4869b11d2)) (q (w 0x13c20e5c38911e6 0x51c67043898d0e 0x23ba0a3c1cb11fe 0x1b4c66541cb8e7a) (w 0x1baa282c12311da 0x79c204469b8c0a 0x20744148cbe975b 0x7d40f787c70f96))) (q (q (w 0x31541aa4cbf8b92 0x23b40f981f10a0a 0x141627e88f30246 0x23cc0a38901197e) (w 0x1f3c2824c5589fa 0x17e447c8ab7105a 0x13f44798c5511fa 0x7c428145058b92)) (q (w 0x1b9c47b450383e6 0x13f4479811116ee 0x23a437586a30d3e 0x141c47a83831992) (w 0x2a8409188ed0a0a 0x240428388f50396 0x79c2024123828e 0x23fc0a38ce28397)))) (q (q (q (w 0x8f442d41238246 0x141608084f8828f 0x1b9e2e084931945 0x216e1bf83bd1935) (w 0x1b92550c1bf0289 0x12745644b778d8e 0x78c2024c558b7e 0x32fe4c085929937)) (q (w 0x101a52fca5f198d 0x1b643754cc78362 0x28b61d68a2c9993 0x333624282b10c81) (w 0x32ac667c547115d 0x50447e88f701ca 0x330c03685ef0bd2 0x1f2c3e687a10efe))) (q (q (w 0x223447485030222 0xdec1c7838d11da 0x297c480812311d6 0x334e218830899a3) (w 0x23e44468cd58aaa 0x1b6436a850b11da 0x48c47581f10dd6 0x23d6668850711ea)) (q (w 0x23d647a8cc111dd 0x13a2660c4e11861 0x151c63f8cd18d4e 0xeb4310841d115e) (w 0x2e642c980db01ca 0x1d8c40e8331065a 0x1af4555882d104e 0x180c2fe88f711f2))))) (q (q (q (q (w 0x7d40f781f303e2 0x297c480812311d6 0x1c4a0f8c8f50b92 0x188407283ad199e) (w 0x1af42c88331065a 0x2adc47c85f511ee 0x1e6c50f881d145e 0x7c44748cc30f3a)) (q (w 0x23ac0fa81ef03e6 0x172452f89010246 0x7c6285888d11ea 0x7c447f850919c1) (w 0x7c466b41f5911a 0x306c1bb88e8911b 0x140c37288ed0be2 0x1ee450f8761108e))) (q (q (w 0x1adc52f890111f6 0x23fc0fa812311d6 0x2e7c274450383e2 0xccc2a481930d4e) (w 0x3941d688af0e1e 0x140c198832d01b6 0x76c39388fd0a07 0x23fc35b81ef03e6)) (q (w 0x7d409188eb03e2 0x23a652f89010a72 0x1adc0f781f30a05 0x48c47581f111fe) (w 0x297c480853903ea 0x140e0f888ff19ca 0x22bc0728ad3066d 0x2334085850303c6)))) (q (q (q (w 0x1adc0f781f311d2 0x23fc0fa812311d6 0x22344778ce103e2 0x48e36581f111fe) (w 0x125c32e41ef9996 0x33aa0f8c6790d02 0x23fc09188f30e52 0x12fc340412383de)) (q (w 0xf4c2a441ef8c6a 0x58c37e86b083e7 0x31aa0fac67b074e 0x199423743a7890a) (w 0x140e1ba8b5288df 0x992446c5cd17a1 0x1ad463342658daa 0x233636a8c56915f))) (q (q (w 0x51a474c5fb193d 0x175c5b941478bf6 0x172e2e58b9491d7 0x20ba429c6d310a5) (w 0x17345d8482f8d7a 0x68636981a091db 0x2b62477c36f1679 0x1b4c3c948f38d9e)) (q (w 0x205e35e88168f27 0x327247ac6d3190d 0xc03c48f78bf6 0x1a7c2e2407780ee) (w 0x17445f540798b82 0x171636485ca8b83 0x164a2e5c5ff1955 0x23e62c382010d7a))))))) (q (q (q (q (q (q (w 0x23ee09180e31719 0x1c4c5e186a71825 0x3ec1ec85470e1e 0x13a40178bca91fb) (w 0x286c5e187130d4e 0x23fe2a380fb07b2 0x28f23b3c5f10ecd 0x33340c9490180da)) (q (w 0x32da51ec7131437 0x1f0a45dc6b71176 0xae41cd80c50086 0xd5412c8331065a) (w 0x1f3c3d2876314a2 0x48c11586d1061e 0x96414b832c8f87 0xc3c3d287630f86))) (q (q (w 0x1d4412c47c38456 0x1b442e88775058a 0x1d52162c5c10456 0xd5400c8043018a) (w 0x20743b083310b26 0x1af43ce879b143e 0x161c1a58391061e 0x8ac2e882010da2)) (q (w 0x4c19840438246 0xe4418787630f86 0x111c2c947518696 0x974223c7511046) (w 0x16cc35e87ad0086 0x161c368822b0ba2 0x1854100830f058a 0x111a3a8c1230b82)))) (q (q (q (w 0x9742e086150d7a 0x1b4411585d10b66 0x82419844478b0e 0x8b402d825c8c2b) (w 0x1b641be86ea8eeb 0x297e32882648f87 0x151c1ec833311fd 0x11fe23f871287b3)) (q (w 0x24e255bc4fd12a9 0x274408081110cb6 0x141c4ab8ab10aaa 0x256c55b843107b2) (w 0x1814483806d0bf2 0x2e3a32dc50b112a 0x290c3bb85430a62 0x88c03c86530ca2))) (q (q (w 0x1b543b089d911ea 0x50c4ad842d0ef2 0x257c036875f13a2 0x255c2aa83d91562) (w 0x13f44aa81110a0e 0xf6632d83d51272 0x2ade3b089d911e9 0xf6644a83d9120d)) (q (w 0x88c1098aab12b1 0x2a0a56cc27d04fe 0x310c2288a838c8e 0x23c44ac85870b9e) (w 0x2b6402c8c0f01e2 0x20a465688730606 0x202440287810fd6 0x1b544ad843109de))))) (q (q (q (q (w 0x4441ec83871456 0x255c4aa85550da6 0xf5449c850709fa 0x6821ecc8950cb6) (w 0x142c1ec465b8f22 0x133c08284f287b3 0x1f0a3c8c6cf0862 0x320c2c94ad98c0a)) (q (w 0xd425a9c6bd0662 0x16c25b9c39b073a 0x2a5615d82b9152a 0x26ca5c6c59d0855) (w 0x16ba5cac6c50d9e 0x17044874b998862 0x2e625d8c941132a 0x4440a04bd18b0e))) (q (q (w 0x303e38f89c497d7 0x26943ef4c138e4e 0x18dc1eb87128fbf 0x319e01c823287af) (w 0x13ca635c10509e1 0x163a63fc6cf0862 0x1a54343841f0c4a 0x2aac58083548c4b)) (q (w 0xc5c1aa4c838da6 0x2adc4224c87822a 0x27f264ec111115e 0x10ac2744c9f8202) (w 0x156c2aa88d89957 0x17ac2f289a6995b 0x2cf64e08b3c9987 0x332e36286c7127d)))) (q (q (q (w 0x263a0a7c14f0811 0x333e665894d0da6 0x142c66bc71f1339 0x8e40a4836299b7) (w 0x337e38f899e99bb 0x2c003800d1019 0x14fc2c1480d9102 0x207440b4ce1897e)) (q (w 0xfbc08c834e99c7 0x42c2af84f099cb 0x33a635584e899cf 0x33ae08581b90285) (w 0x2c12572c12315c9 0x48c41f4b058246 0x28760918a1c907f 0x2485c1231215))) (q (q (w 0x48c3a640018246 0x1d5e09187568e9b 0x1d523a7c1230e9d 0x48c3d647558246) (w 0x1eae09187aa8f5b 0x24f2141c1230505 0x48c08e493d8246 0x1d6e091875a823b)) (q (w 0x18b2075c12301d5 0x48c5b7462d8246 0x302e0918c0a96df 0x282a620c1231881) (w 0x48c41e4a0b8246 0x48e091820a907b 0x82e45484ff131d 0x33b627e850b1135)))))) (q (q (q (q (q (w 0x1b544a2420b8416 0x33c628588a699df 0x33ce2858ad91125 0x33d63aa87990469) (w 0x1eb2512c5fb1449 0x1e641194cf78eaa 0x31c0cb4cf98eaa 0x17dc2df40c5818a)) (q (w 0x2432063c5890482 0x266a67dc9850402 0x1ffa67ec72f0e62 0x266400680070016) (w 0x34063ab845499ff 0x101a57ecaf715f9 0x1a5c2d84d0383be 0x21143e78a2f06aa))) (q (q (w 0x11f423f4d05909e 0x11fe100833088fb 0x341e13e802304ed 0x64a684c6c11175) (w 0x1e2685c2b1055e 0x2a7c2c74d0d951e 0x35e06b8af2953f 0x2bce142828b07b9)) (q (w 0x2972687c2bb0c9d 0x1b641b183670472 0xac404b4a5d86fa 0x1d043998964812f) (w 0x2e2636e8b889a23 0xeaa689c0fd09d1 0xd4a68ac6a50d5a 0x345e18786d30222)))) (q (q (q (w 0x1b2c2b1810b09e1 0x26e418089169a33 0x186430f870c9a37 0x17c42f58d1a9a3b) (w 0x31e36e80c69a3f 0x348644083051371 0x982691c04d1591 0x15c2de4d258402)) (q (w 0x349e30e861b0b7e 0x97a694c6a31429 0x2942695c6e516f6 0xc1453d4d2d8456) (w 0x1864231845d0c36 0x174c2ed8d1a94f7 0x2abe1158aae8ba7 0x2f9a68dc0671a41))) (q (q (w 0x141c53d4d2f89fa 0x7dc57c4a7b8bfe 0x29cc130845315f3 0x3194427884d0f4a) (w 0x1ac259861d0c32 0xf343864d31937a 0x1acc35b89c11262 0x50a359c6190c3e)) (q (w 0x33641304d33836e 0xb5c2d381f700d6 0xc14406861d0c32 0x1acc22e846708c6) (w 0x13ec5f34d35937a 0x2134539844f0862 0x119c231845d0dca 0x34c44cc806b0d86))))) (q (q (q (q (w 0xb5c3598d35083a 0x118c182880d122e 0x174c361845d08ce 0x26f22e9ca7b137a) (w 0x26e2361c9b90e4e 0x29ee4d285d30e42 0x34c630f861906e5 0x117469ac72d19fd)) (q (w 0x34c469bc46708c6 0x26e453d89c11a73 0x32722e9c9a50ba6 0x93c1b24a7b8456) (w 0x34f6115825e9a77 0x220418287271371 0x350648b80671a7f 0x266438f83731381))) (q (q (w 0xdce30c861f0e52 0x350e100836f1261 0x1eb26a2c72919fd 0x10c162829d0762) (w 0x2074517832d0b22 0x9643ce879b143e 0xc3c4e086bd0402 0x252468e89310456)) (q (w 0xb5c1bd83fb0706 0x174c2e885870c22 0xa743a84043922e 0xc3c696832d07d6) (w 0x28bc3b08a1f0d92 0x1e7440e85910f36 0xb162e885870402 0x351e1b28c3706cd)))) (q (q (q (w 0x117423184671a5d 0x16421b9c373137a 0xc6469d4a6f94de 0x2292697c6d90a06) (w 0x2bd468e4d3b8a16 0x2d226a4c28d1382 0x28bc55b834f0e36 0x19c12f879b0ec2)) (q (w 0x8ac36485d10222 0xc144068d3b1693 0x25246a487211372 0x117414682d71a5e) (w 0x245c2d5846708c6 0x2aaa697c3730ba6 0x8ac4578845145e 0x34a438f8af49a97))) (q (q (w 0xc644128b0b043e 0xa341448d4b1292 0x245c2e9858d0b56 0x209669789bd06e6) (w 0x23b413086231a35 0x1b9442787a505ae 0x174c2e886c90d6a 0x30dc1b24b0b922e)) (q (w 0x27025cbc319172e 0x30de0fb871f1516 0x2bd45458d29043d 0x2e5c61b8b0b1382) (w 0x16342d5828d0512 0x118c23388250ffa 0x34bc4de85d308ba 0x30de38d834e972f)))))))) (q (q (q (q (q (q (q (w 0x8ac53d81110b82 0x1f3c5178b971292 0x1ff4372884f108a 0x119c231845d104a) (w 0xdcc36489170ba2 0x174c69789bd0d6a 0x47c56b88e0904b 0xd8c0808d41114a)) (q (w 0x276412c82610446 0x1b9442788450f4a 0xdcc36485d105ae 0x245c2e982010d7a) (w 0x288a08fc8251262 0x288e2b181bb0862 0x288c56bc5071331 0x2e5e3bf83369447))) (q (q (w 0x4ac3fe8a2311c1 0x119c231845d0242 0x1b40a041218202 0x23143e080e50efe) (w 0x34741d683d3065a 0x346e03682609447 0x2312694c7bf0f42 0xeb41dd840503a2)) (q (w 0x288c4e08d29065a 0x48428587fd0266 0x119c231845d0202 0x80435e84eb0ba2) (w 0x20b4035825a8243 0x26e41828aab101a 0x119c231845d05ae 0xdcc48b85d30ba2)))) (q (q (q (w 0x4cc32f86088267 0x4841b182230dd6 0x1b646a3830d0642 0xa3416b811f137a) (w 0x8041b9858d0b56 0x174c48b88251262 0x4861628258823f 0x80408f89490456)) (q (w 0xb5c41289310d7a 0x47e48b85d30ba2 0x1ad436485d119b1 0x1ff45858b2a8267) (w 0x964115894906f2 0x117416b82010266 0x245c2e8846708c6 0x47c02189bd07f6))) (q (q (w 0x1c8469040438ba6 0x1ff44a489c11692 0x24c41c0836f1a3a 0xdcc08f83fb0086) (w 0x117416b89170ba6 0x2662021c46708c6 0x14e469b411f8a72 0x186438583011372)) (q (w 0x1c8402189c10c3e 0x10e02183011372 0x88c100879f1941 0xcaa099c25f04c2) (w 0xf4c10088c501ca 0x352468e8931075a 0x1e7450f87211382 0x26e42e482d70266))))) (q (q (q (q (w 0x117423385f50fbe 0x245c03685f908c6 0x1ba402189af0bfa 0x98451b832c84b7) (w 0xdce35e8201061e 0x352468e8931075a 0x96c4a487211382 0x26e43ef891700da)) (q (w 0x17242fc85f50bfa 0x119c231845d05ae 0x266212dc043135e 0x349c1328ac90a02) (w 0x118c30d825b0b7a 0x10c4d786d50c3a 0xbfc0578a4e84b7 0x174e231828d049a))) (q (q (w 0x174c02780530359 0x174e2a688e103b6 0x1e7e111842d00f1 0x1554412c111156d) (w 0x16f411186db1316 0x288e30e861b00f2 0x245c03482ff1101 0x26f468f8bc708a2)) (q (w 0x11746a24a3784b6 0x96c4de846708c6 0x2c2e08884ee949f 0x2cae48b806d1a55) (w 0x1b742df82230482 0x3aa5a4c61d0c36 0x2fac04c84cf02ea 0x262c05d82010342)))) (q (q (q (w 0x10fc02680510fbe 0x107465185a90006 0x88c11481f70036 0x1b45678261089e) (w 0x220417f81e9122e 0x12a433b89b9096a 0x1e944ec8a73146e 0x213c422884d0f02)) (q (w 0x293c5a489490dca 0x118c22e828905ae 0x25d430e861908ce 0x10c4d786c10d66) (w 0x10b412d89bd0c36 0x6e12d89bd1a3e 0x2adc67285d31331 0x213c42287cf1446))) (q (q (w 0x25244c581110dca 0x16f411186dd0db6 0x187468f801b00f2 0x10c4d786c10d66) (w 0x1ff412d89bd0c36 0x6e22e846308ce 0x14c02781db0359 0x2adc12688e10a9a)) (q (w 0xa341118267156a 0xd122e9c9490222 0x288e351834707f6 0x7e406f83eb0245) (w 0x24c41878d170402 0x7dc06d80171446 0x894036826117d6 0x184416b82ff122e)))))) (q (q (q (q (q (w 0x1e943c087cf12ea 0x1b0435986e5109e 0x5e12d89bd0b92 0x12bc11a806d1665) (w 0x14ec22a879909d2 0x39c1f687570eaa 0x25d43088d1701be 0x1a45f5412381b6)) (q (w 0x213c3c087cf0246 0x1b04372884d14e6 0x445c641238b92 0x24c407584e91446) (w 0x6fc46281230a76 0x1a45f5814301b6 0x1e04021897508ba 0x2adc02286a1109e))) (q (q (w 0x10bc27884cf099a 0x21144ec811109de 0x26f42e486c10dca 0x26f43598d3f04b6) (w 0x5c4a4412384b6 0x118c23387fd0036 0x19d4264401788ba 0x6fc462853b0b06)) (q (w 0x1ff440680690286 0x184622e846308ce 0x5c33acacb122d 0x23840ed861105fe) (w 0x171c091854d0ac6 0x187416b81110ba6 0x1e943c087cf108a 0x1acc4a486e5109e)))) (q (q (q (w 0x186c02189af0d82 0x96c4de801b0b92 0x117423184670ffa 0x88c1338674802f) (w 0x5c5f386db0b8e 0x213c3d2861d05ae 0x26bc36086b30dca 0x6c2e4861b0086)) (q (w 0x119c3fe825b137a 0x26f46a2845d08c6 0x118c23387fd04b6 0x12cc690401788ba) (w 0x6fc07541238962 0x6845f58143099e 0x80427d898b0222 0x2f3c12f82610452))) (q (q (w 0x203448b87df00d2 0xb5c18283010be6 0x25d4233846308ba 0x174e2e48043135e) (w 0x1b41308af9089d 0x220417f89170c1e 0x26642e989b9096a 0x5c2168a370246)) (q (w 0x1e0430e861905ae 0x21144ec884f0f4a 0x2524372884d14e6 0x6c2e486c10d66) (w 0x119c3fe825b137a 0x203200bc45d08c6 0x6c40f4814300d2 0x48e233846308ba))))) (q (q (q (q (w 0x171c1b6842d1575 0x99c59545d38dba 0x1b0435982d70446 0x99e2e4825b137a) (w 0x4ca308c25b0d85 0x1f7c48082611a86 0x245c30883050be6 0x1ff402189af05ae)) (q (w 0x172422e846308ce 0x28da099c0170036 0xc0440689b9096a 0x2134539813305fe) (w 0x26f436086b30dca 0x171c21685c904b6 0x119c3fe801b04ce 0x187430d845d08c6))) (q (q (w 0x10c4d780170dba 0x6c2e486e516f6 0x96c4de86b30d82 0x117423184670ffa) (w 0xd5434c81a0802f 0x14341328cfe8037 0x347c35986e48267 0x1cb4286899884b7)) (q (w 0x1b0412d42679372 0x4cc2fc826684b7 0x186c12d89bd0267 0x1874233846308ba) (w 0x96e00b8043135e 0x118c22e861b0265 0x3492099c61d08ce 0x17242f987df00d6)))) (q (q (q (w 0x99e233846308ba 0x1ac12f879f08a1 0x99c33b84a91a3e 0x203448b8d491262) (w 0x1c9c4dc83050602 0xb5c09989bd0e3e 0x119c231845d0c36 0x5c02189af0c32)) (q (w 0x2134539884f0f4a 0x32942d0401784b6 0x186414480438b46 0x10a42d341338c3a) (w 0x99e08a84f084b7 0x44422ecb7f0341 0x21144ec884f0f9e 0x119e04c80ba88c7))) (q (q (w 0x1642286c72b1379 0x266214dc29b053a 0x1cdc3a189c11a62 0x26f214ec01712be) (w 0x266214ec29d0a0e 0x48214ec29d0e62 0x174411582010d7a 0xc441898a1c8243)) (q (w 0x19d62188b068c23 0x26e2361c1190ebd 0x1a8c1a0479f8e5e 0x5c14e895e901b) (w 0x27645178674802f 0x5c33c879e853b 0xdec4af86190c36 0x16fc693824c8ceb))))))) (q (q (q (q (q (q (w 0x23ac4d7879f8daa 0x80419587b9145e 0x229446289a501ca 0xf4c4988133122e) (w 0xa346a4838d071e 0x5c33c89b90c3a 0x19d44a486190c36 0x23864e08d1d075a)) (q (w 0x2384511c72f12bd 0x186c00b86791372 0x186c3cf48e18c32 0x1702146c61d051a) (w 0x29bc331881b145e 0x804311858718a2 0x8ac2eb8133134a 0x245c35d828d135e))) (q (q (w 0x25241c1838d1262 0x4cc39d895e8267 0x5c33c89b911c2 0x4ce33a86190c36) (w 0x1de409f81c3023d 0x10c4324811111e6 0x1b5c07285d51316 0x30a437588c5135e)) (q (w 0x347438583d31262 0x26e430f89c11a92 0x186430d80170cf2 0x142c45287230266) (w 0x19e44dc8a2315ae 0xa3630c861b002e 0x4cc1468cc91291 0xa364ec8c7e8267)))) (q (q (q (w 0x170616087550f31 0x2b5a311c0e51a75 0x229403681450386 0xcac3e0877f0a16) (w 0x245c4d282010c46 0x231409985fd0bea 0x1b408885c08cc7 0x51409f805d00ca)) (q (w 0x2764517877f0f22 0xc3419787b90f82 0x262c35886cf0862 0x187c0e184fd09ba) (w 0x4cc2e489750c3a 0x142c45288c50c46 0x198c4d785870d7a 0xf3449883ad15ae))) (q (q (w 0x18643858d1d07a6 0x7dc19545c18c3e 0x1dec51d85a68ceb 0x18640e1814509c2) (w 0x1b456b88c50c3a 0x17044d28603122e 0x4cc311850b114a 0x187c30c870b075a)) (q (w 0xf3449883d3118a 0x1cb44dc45c19a3a 0x1ee2311c1330c0a 0x804115832d053a) (w 0x17242aa8623122e 0x47c35e830f0266 0x17fc69c89b8823f 0x47c4d241338266))))) (q (q (q (q (w 0x1b5c4a4898b0266 0x26bc2e086bf0db2 0xf341d689310cc6 0x187c68e870b07a6) (w 0x1c8c4e0411f8c32 0x2bbc201411f823e 0x4ce00b828f0512 0x257a08fc11f15ad)) (q (w 0x47e56b811f0e62 0xcb2144c1f704c1 0x16d2147c2010d7a 0x44421883551602) (w 0x187e5ed84508b83 0x188e08f87291379 0x13ec4c546639332 0x4ca39dc1110daf))) (q (q (w 0x14ec5d48c75072a 0x48c0a181bf118a 0x213c3c0834b0e76 0x26f435986c10dca) (w 0x245c452806d023e 0x131444086790b92 0x5c30c861b0cfa 0x4ce38f8d488247)) (q (w 0x171c11184411262 0x198c09189490dba 0x1e945398bc7085a 0x1b4372884f109a) (w 0x17cc2fd89a5122e 0x1acc45286c10c3a 0x17244af811f137a 0x186c33e84a90cf2)))) (q (q (q (w 0x48e00b86191372 0x1eaa30ec4310dad 0x187422846b396de 0x26f230ec84d14e6) (w 0x872099c11f0266 0x187465b46d7805a 0x220403481331262 0x48c4d78663098a)) (q (w 0x19e433e85c90952 0x1b0400b86190c36 0x26f445289b912be 0x15545854017823e) (w 0x4ce188832c8247 0x16ca08ec3130239 0xb741304619943a 0x1dc425b461b83fa))) (q (q (w 0xc8409288008c3b 0x47c286466389ae 0x1b42294017802e 0x1eac114874e8a1b) (w 0x26f439380168e77 0x43c3ab4017823e 0x154564411f820a 0x1e461bb84088ee3)) (q (w 0x6a3cfc41f0895 0x6e088803b0072 0xf9e1f383e10f59 0x31d200bc509002d) (w 0x5c4cc48018a82 0x2206262867c802f 0x9e200bc623002d 0x43c0a046238442)))))) (q (q (q (q (q (w 0xadc11b48a580b6 0x982462c25d04c2 0x11412e48e180ce 0x24c61e68b6c922f) (w 0xd8a4a4c69d0b85 0x236a4afc94f06de 0xdb24bac1d103c6 0x101c34e82a514fa)) (q (w 0x1eb24c5c0170e1e 0xf342054999862a 0x26be62c87aa934b 0x16524dcc24b0b85) (w 0x16563898bc30c42 0x2d924dec7951189 0x25044e0c38103ce 0xcaa511cbb71126))) (q (q (w 0x171a51bc1f9052e 0x2f044c54a3b8ca6 0xc3c0fc8748949f 0x1c7c4b247498402) (w 0xf4c49c4a6f8e56 0xb6c3d54abb916a 0xec409942db85c2 0x12de3d984b68267)) (q (w 0xccc1d6867516c5 0xec48b47b38c5e 0x10401b825c8077 0xcaa01dc03b09e6) (w 0x24a248bc1f9076e 0x267c4a089571516 0x2b5e35285a09597 0x2932577c5f30b41)))) (q (q (q (w 0x18ec10e4a4d822a 0x2bbe2c48aee95f3 0x28a148c0170521 0x5c23440a3802e) (w 0x29fe00b8a7e88d3 0x217a529c01714a5 0x5c57b485f802e 0x23be00b88ee95ef)) (q (w 0x290a583c01716ad 0x5c56d4a43802e 0x1e00b800695b7 0xbea152c0170549) (w 0x5c00542fb802e 0x3600b800c8017 0x28fa3bbc0170eed 0x5c5594a3f802e))) (q (q (w 0x2c2e00b8b789567 0x306a595c0171709 0x5c5844b33802e 0x25e600b89789613) (w 0x23da4fcc01713f1 0x5c52e48f7802e 0x2bf600b8afc94bb 0x2a3a5a4c0171a19)) (q (w 0xe044494017802e 0x76c4454a8f86de 0x202a5abc9fb113a 0x288c494480b800e) (w 0xf4c51e4a23933e 0x1c00687f896f3 0x2dee3298b148ff3 0x1fc25bfc24705e6))))) (q (q (w 0x7444634b85801a 0x5540654b8d92c2 0x1e4e18787928197 0x1f125d4c30116a1) (w 0x76c45647c5885a 0x202a5e0c975117e 0x213a405c00d0016 0xf044fc4bc39912)) (q (w 0x1c00687d2979f 0x2f6e4fc84088fa7 0x284260dc4050782 0x1be429e4c51879a) (w 0x2b744fc82a510b6 0xf344d282c305d6 0x587 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,1040433780048076967),(13,846844682976043686593323671559),(14,124521868339641412000743429),(15,515044718053547161499015979150),(29,6937316980619277223369842771656711),(33,71335183677961894102401192),(59,92369178460297),(60,1071984270166769830),(63,15385147562957692182545),(65,2150158270771006118234128973406212),(75,1067465272343003277),(81,4422080338314117699579800034803847),(94,544759509646406076895413289100),(98,86441664369572614550757395),(99,1071983720276615337),(101,1072080858845255452864521863187),(104,837771247731761301),(107,116010960257179),(117,19949194611137382822494212),(118,8412530502476195242009),(142,1744450650321683476025132579864580),(143,15089828501747556081668),(144,3800484172986658979881),(145,12618009843414642122777),(153,11363757363134139375652),(163,9076883578782177681577),(167,869295894964674697),(173,10404382508832086253586),(175,1139543212245352635),(195,12101532540045589946385),(207,67405731727066671241920652),(208,12617964804669589348377),(211,72845418376549429549342860),(229,1013416031648415897),(247,9335137996365679403184),(248,8892393620598848618670),(249,1139543210634780829),(250,5111776354931606614421562975297691),(261,8053768216),(281,10846928735012546469894),(282,10847144907794660253702),(283,10847144912193109417990),(301,1062975421308764293),(306,9187550532977523703905),(307,103367511432038389123571731),(321,1769972931565568044),(324,10921215642752396894216),(326,1860043276791988246),(327,11363649245956354228265),(328,12483674284),(333,107598678058756990325727277),(334,124825944775242850146902054),(335,126034501461787381667758092),(338,1139531664621707438),(351,11437512780695877312527),(352,59488916131983744046680402108340305926),(353,76472859994754359898742944),(354,89767022214937607485693993),(356,128452426897000134244352014),(365,14610330271413866733609),(370,2941225),(381,106115355779217),(387,11474343210751126437896),(388,28412966809694825110355993),(405,1387141674136010772),(409,1139543212245614780),(410,66499000599473590939918484),(411,10330415389101976133654),(414,9335178522162571419797),(423,1396149973036613654),(427,9187442420738211446838),(429,11437512780696078565398),(432,93998336402091954316001318),(433,101167352037526),(437,2892073),(441,257522055762161382530610438152),(450,833265441161150488),(452,12618104435501102194710),(456,1491011),(464,126035017979635242799349786),(467,138554573168781),(481,10330415389651463372805),(490,136904768413877),(491,1139543211641315501),(492,9335174030108285902912),(495,1135011022027219100),(497,93696104744499372198453273),(499,1819512527936544812),(518,1121531562716307637),(521,1121532109519233172),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,15436906723),(529,1459221259950268420),(533,125358017388676),(540,18740379517029239962648584),(544,10920927384338228887560),(545,126458200121478),(547,886454532439467932373360123940),(554,15053020595190753755202),(556,112709740839044),(558,6937351642939749948146845980237846),(559,113809252466820),(561,113945612322131849819643929),(562,120406322233476),(563,4219246329085289787507094672441476),(564,1040432681274671254),(567,1639378441399312433),(569,828761849185247365),(574,139101979844796),(575,93091568209844249846685716),(576,68916889231285583149793437),(583,108203214755541699263078479),(591,26297162157928486757777430),(603,122407871739043814562168848),(616,1801489334743490578),(620,1139531116677685405),(621,9335183041156771053688),(627,8154348193072454975652),(631,1540282755446259734),(634,1860038328989564950),(635,1085497268139319472),(641,136901480063111),(642,9076798001593970114583),(646,12101532530699741241369),(649,126035018123768025208995866),(660,9335178533160573698252),(674,1607802660835196936),(676,1139543210634739869),(677,1044961022799282309),(680,89464348038150891455676424),(684,1085473625686139025),(695,1008928926440472731),(709,131957436039342),(714,59155777806808923694313832570239623236),(732,15237542059880044871702),(736,2393596711475411624789203675824153),(738,1612350795918647366),(741,76473745654667421699965096),(745,6937173413731375961323562964074583),(751,8855464068462723014696),(753,1117018059497611305),(776,2150190453584401461496005454520324),(777,13134604256868827963460),(778,93091568209844249846513669),(779,93696104699460626340372505),(780,32702415023542671729326757736682564768141433520132),(781,89464348029149190027550728),(782,2271892347914856037619194541916176),(783,36574359997418664737947656),(785,4706083583113257583045430704406660),(786,13134590744420476936269),(787,13134644787616005505101),(789,13429734148748914294828),(790,307042983687456031321362907180),(793,8892375604550803300525),(800,1080994217999302828),(801,1135039063399170237),(802,1135037413527748780),(807,13503521126143398363182),(812,131957436235982),(813,10367462027677024051225),(814,131407076245678),(817,100615985537171),(826,1387199398966370324),(829,1108009767241474203),(837,1265563178176659478),(841,2029313002488157380616),(845,1121531563320213673),(857,2150098843603716468584700197396484),(865,3800452665381587591199),(875,810742502202318997),(883,71939646596776409890603142),(894,138555311210682),(925,17613609726801645310645872814238875652),(932,421967748591690496340153399992239440052228),(933,1071984270166614182),(934,1769950938648330244),(935,1787965337157812228),(936,886396201694690895436865437737),(937,126033542186047456325828627),(938,1823994134176776196),(939,1842008532686258180),(940,7748447747163028619411),(941,277330607695589446404865884176),(942,113260906021007),(943,3800452665381587591190),(944,3383607),(945,3547445),(946,10920927384338228887577),(947,126455112474729),(948,14462598659849064669190),(949,3318031),(950,3350799),(951,3514641),(952,117661570228375),(953,14942340130748496445506),(954,89464348038143194538647559),(955,626472017708684324443113701564),(959,3514649),(960,3547417),(962,3416349),(963,3383583),(965,3514655),(966,3547423),(967,3350817),(968,869295345208991904),(969,13909236889828251312135),(971,3252519),(975,12101532542245418934342),(976,3481897),(978,3547433),(979,126035018231867610875183154),(980,3219821),(981,1783483730447679532),(982,1819512527466643500),(983,120960709066900),(984,3252549),(985,762647537650246963435265237012),(986,881448370804924729784841445381),(989,963862685744357416),(990,89767096033440752204529702),(993,136904768413865),(994,12618469245764227489874),(996,3137847),(999,3547447),(1000,100617462030469),(1001,8043708269822064246824),(1002,2629943),(1004,10367592619970448998420),(1006,3547457),(1007,1026940575633997924),(1008,864771401797632064),(1009,10920940888539839889433),(1012,3449161),(1013,3481929),(1014,1932101420115869704),(1016,1134987379439861884),(1017,14610298737421724516418),(1018,1080944183911415920),(1019,963850593599782998),(1020,8043708269823003770934),(1021,869298094457921684),(1022,981897982155882520),(1023,1008886589873487968),(1024,1139540463197888669),(1027,3514711),(1029,981897982156111924),(1030,1112492474403037348),(1034,3514721),(1035,881506399244266231986032812052),(1038,3416421),(1039,3481957),(1040,2924825),(1042,15237433991081509568537),(1044,3481959),(1047,107598382910851808959569961),(1049,107602773289988398068310052),(1052,126034354072493372836585513),(1053,138555109081185),(1054,419247152002633912475140212974032112369668),(1055,419247152002633912475140212974033521770502),(1056,68915560935102388437680265),(1057,1117012568181407864),(1060,131951596675096),(1064,126034796825896133218549796),(1065,11437373174605322534943),(1067,3416445),(1068,8560329705973257527462),(1069,1031430430090764457),(1070,8560329705973257527465),(1071,106115557138606),(1077,76473782543651418662207660),(1082,11363757332347545362452),(1083,138553766912117),(1088,8892402629996791070865),(1094,13208413752811003355174),(1099,8892393620597305114799),(1100,1396163716932083743),(1106,10330568516986596392967),(1111,1693419987123232809),(1116,71335183677961894706487477),(1117,36574359943351278141587476),(1122,6004321182859828938078344638955526),(1126,9224493560170953719986),(1131,711649014467035166),(1136,89464347790445215033270289),(1140,8892371076208741654664),(1141,13208377720165559099433),(1142,544994935452770340),(1143,1085473625350774944),(1144,8449437547607555735699),(1145,124825649627337670324174870),(1146,103374594981762691779313686),(1147,76473450484245343721824413),(1148,107598235332395619655786537),(1149,14942159953224739758086),(1150,139103590326429),(1151,139103523217565),(1152,83572547723273),(1157,3969690553638714945877731433676775144420655140),(1163,11363433064927097757716),(1170,1035926876180766772),(1176,76472970796820940098805928),(1181,1117020816129425449),(1182,983027758704023976657954193412),(1188,9261310487124506099878),(1193,125356406153333),(1199,76169447894176891979923510),(1204,1135032458745421929),(1206,93393799696301145501483044),(1208,139104060145821),(1210,869283249305419806),(1212,1139534413736378513),(1214,1116972980930379896),(1216,120960373129285),(1221,626464157919771213502658904214),(1228,14905446623357811671084),(1239,262474118076966323544475885574),(1244,74357498236005667501957255),(1246,7951437456570546440298380358909958),(1248,1139534413736353945),(1252,1540287703718486098),(1253,1139547059998621724),(1254,1107986675685302422),(1255,10367606130769331109908),(1256,28412966809682178847457288),(1257,8264789916147530276873),(1258,108313439240333),(1259,7121289988699581522068),(1260,3383639),(1261,31133308234813112372609032),(1262,2547993),(1263,292172589650934328110566522900),(1264,10367601645863683375126),(1265,292182262238213470250569220113),(1266,1540282755446104086),(1267,11437373172956055117855),(1268,93091568025196665124397081),(1269,11363568183911840456729),(1270,981885336094474395),(1271,475424894619898524779206213655),(1272,139104798736604),(1273,9297884160865784561694),(1274,108203214782563847118823494),(1275,9150310206077084893214),(1276,106115355779241),(1277,869283249036984350),(1278,3800484194429417340950),(1279,11474397264393022095380),(1280,15385107004170954899476),(1281,8412724170455587283040),(1282,1873515038850056200),(1283,11363739315200122454036),(1284,139104060145843),(1285,262470492037476332793527459884),(1286,103366442524819),(1287,109413554888838),(1288,1085473625686343849),(1289,1139548159443738805),(1290,846777897163571333),(1291,828762948092813447),(1292,107598678058756988312379428),(1293,594282856124500891624589729940),(1294,2150190453584585897409895756611588),(1295,3416373),(1296,139104395829436),(1297,554655473731441513964490883096),(1298,8892402627246200119465),(1299,3800466176179530096665),(1300,828762948495548566),(1301,1121531562716209321),(1302,139102985756733),(1303,3383655),(1304,9335137996364538290345),(1305,139104798646460),(1306,9334921797191997825177),(1307,11363433067126389547028),(1308,84930433299070833855250452),(1309,74357830277398994273820838),(1310,626470203840285489743847989396),(1311,9335178533707510620334),(1312,1121496924677243028),(1313,139100905971886),(1314,115461875466333),(1315,1481701871268839432),(1316,1031424932129874068),(1317,1540284404713799750),(1318,11437512798288868728851),(1319,76472675527315821960626326),(1320,11437512784544503603238),(1321,139100905914525),(1322,2695479),(1323,75566055071195379098968221),(1324,2810167),(1325,1013431976714698785),(1326,1121496924073304214),(1327,75264524646616316440600673),(1328,1261025489527685137),(1329,106114684551229),(1330,136905304703072),(1331,1400671166997774358),(1332,833265998501306502),(1333,138555176222816),(1334,8560320698774472663204),(1335,16913006713),(1336,107598678076773038303895588),(1337,3514697),(1338,869295894964723869),(1339,1950141653927010312),(1340,869298094524981415),(1341,299612623073582792313586130969),(1342,869298093920936096),(1343,76171219038349435975631020),(1344,12101519014403300991001),(1345,1085495065357181009),(1346,10330361346455935041553),(1347,1261090910939324436),(1348,8412562077158187901096),(1349,1139516820879220900),(1350,2531609),(1351,869296445055221784),(1352,4624934140076169162931527503552660),(1353,968374537145335958),(1354,7261870196598804012843447135625254),(1355,12101532525202183102489),(1356,131956697014313),(1357,1085498367650930864),(1358,1391629878721413128),(1359,287234733948715503539032981512),(1360,10330307299411780313096),(1361,828761849185280148),(1362,2695449),(1363,131957435981998),(1364,9150553435095270719608),(1365,1612345298226176038),(1366,9335097462319832473764),(1367,93695551328666361425813529),(1368,864776896871931929),(1369,1026940575633998021),(1370,1396146123605008409),(1371,15237433991081509568534),(1372,26297162157928486959104025),(1373,9334903781686459678748),(1374,7121289990348714795153),(1375,3579060201952221798408),(1376,1126003273486491802),(1377,6715326459403781218327),(1378,1337586683192967176),(1379,34153925476212827893211156),(1380,117661570228358),(1381,67705896988974545163960372),(1382,136903023714438),(1383,10920981424784978264089),(1384,945894392933638166542572634174),(1385,10367592616121956859924),(1386,287218109226154672164566106120),(1387,1130533264413204676),(1388,136905372393641),(1389,869295895300276369),(1390,1139511872942645421),(1391,255041943410096200865001144328),(1392,12101573076290661130248),(1393,62870636662092569238446216),(1394,2150128559605231334346751075393563),(1395,136355548995704),(1396,136905372786872),(1397,1121523316177813670),(1398,963857191877664901),(1399,1085497268072390852),(1400,136354542321750),(1401,864795044384989340),(1402,869298644079460476),(1403,106115557081245),(1404,76473302878739515617616004),(1405,484613600473864605426766289015946265002006),(1406,8301904129064263073949),(1407,257515709270439689015296950280),(1408,2941239),(1409,1540287703248265241),(1410,33551491928950896100589612),(1411,139101174472878),(1412,1085473625417711773),(1413,869295895300268177),(1414,62871706577752443885592712),(1415,1135024764445753439),(1416,10330361346455935025169),(1417,869295894897680544),(1418,8781442908838572581009),(1419,1107986675685277719),(1420,1130506872912519316),(1421,9076843046387409543207),(1422,1040432681274720431),(1423,1013432524658376880),(1424,138548666638360),(1425,139104060448956),(1426,846777897163235461),(1427,66497856896837421320347796),(1428,1139548160853319868),(1429,132504104681649),(1430,1080981565830127687),(1431,9076843046387410083975),(1432,1022420481855627428),(1433,1139543209829400736),(1434,12101573076290526912520),(1435,1022418282630906004),(1436,12101573076292473487368),(1437,12101532530699741241361),(1438,76171218835661061310644348),(1439,1080989263015518249),(1440,8523224525002509566087),(1441,8449437547608159715461),(1442,9076874545743393079471),(1443,1130504673822154902),(1444,71939646596761015184359593),(1445,131954281226304),(1446,66497856797758229383905413),(1447,1080994217999302821),(1448,1013416031379914911),(1449,257522057164172478927826354196),(1450,4990002656452465079380205666230418),(1451,869283245211238424),(1452,138550545686580),(1453,9076870068535266418886),(1454,138554572218433),(1455,8892199939423304261792),(1456,1130533264211607716),(1457,9335115476717939490980),(1458,1139516820946329760),(1459,8486322015906839584791),(1460,125355601207437),(1461,76473671863186975331123381),(1462,76472970796818191319736488),(1463,14647012062339038109700),(1464,9335169515515287289976),(1465,11437512783995016241190),(1466,1337586683192983560),(1467,1693419988130267191),(1468,626470203840285492492627058836),(1469,72846303820273214414905489),(1470,869298094457921700),(1471,8892371075658985758865),(1472,139102986404027),(1473,887303695062114436),(1474,76170370343991457789018236),(1475,131955757424726),(1476,8523224525002509721750),(1477,9150589481488032718968),(1478,8855162322339282550812),(1479,981897982156210240),(1480,93696104699460626541625351),(1481,9076820502547864535190),(1482,136354877857879),(1483,15827545123067422515222),(1484,108203214782563847118798935),(1485,1261030437799796758),(1486,11437512780696078508057),(1487,125358017388685),(1488,7121289990348714778769),(1489,9150553421901131186296),(1490,614076294861681134167680811156),(1491,9298127387684947132540),(1492,8892344059559383736479),(1493,9076798001593969074199),(1494,1013416031379914905),(1495,7121271974300132548756),(1496,886434589627921210525738639456),(1497,1261030437799796756),(1498,869298644079050780),(1499,1139516820879220884),(1500,299617157098853680090240458774),(1501,1697874653382606856),(1502,299617157098853675141968347144),(1503,869298094457921712),(1504,869283245211238428),(1505,13909236878833135034399),(1506,9335043399330074755220),(1507,12101532530699875459097),(1508,108312969494662),(1509,130307430326404),(1510,9076838516396282732694),(1511,1139516821281841321),(1512,108203214782563847118823511),(1513,968380035039142038),(1514,9297974246605583335548),(1515,15680200863405396246536),(1516,257506036793989633953746812936),(1517,869296995013304480),(1518,65893578449967793822720146),(1519,1085473625686343825),(1520,1616858794599284840),(1521,995374690807808016),(1522,74357830281905344559374511),(1523,981902380337037398),(1524,16644571233),(1525,10330568524683177787400),(1526,1265568675265019912),(1527,257520847131386074894451220488),(1528,74357719596934553157623974),(1529,12101532542244747280389),(1530,72542670448852050279006224),(1531,106115154485405),(1532,1080983771162443888),(1533,846779546430898324),(1534,609136625549358428175966994566),(1535,138554572800097),(1536,1616826354777767958),(1537,138555311235258),(1538,2941209),(1539,72845455265533977341075596),(1540,117660629868630),(1541,3456759802610970293228846808983953707041439748),(1542,7895918079571503816727),(1543,138554572218480),(1544,72845344589573134576918664),(1545,16913399929),(1546,101167352037399),(1547,101167350997015),(1548,1139548160853319900),(1549,1139516820946231456),(1550,136900472651816),(1551,107603142224867673034735684),(1552,1049447026616762533),(1553,68915560935102388437680260),(1554,120960977502356),(1555,1080956277666684968),(1556,136904768807096),(1557,1062977070912282788),(1558,15237542081323005001750),(1559,1121531563320582328),(1560,1121526065091354820),(1561,1085498367919128657),(1562,1540287703718486038),(1563,11437481277489053745174),(1564,101167351906343),(1565,1121527164602982497),(1566,136904701681848),(1567,8892398124745748873400),(1568,465525886210949823445525536671426419040260),(1569,2393596711475411674350242536931350),(1570,9335174030110769250488),(1571,139104060407987),(1572,103669742931986839857840166),(1573,1085497264380436561),(1574,1855540226450571272),(1575,12101573076290661195793),(1576,9335137974922451001513),(1577,1139516820879220889),(1578,609136625549358436973200851078),(1579,9224480049372071608498),(1581,66498668558093459783843974),(1582,10330415389651731947542),(1583,66498668580611457920770182),(1584,1139548704904274066),(1585,1044961022799282325),(1586,1693419988264583209),(1587,10846928735012546469897),(1588,1135043461646909560),(1589,103367511432038389123325971),(1590,8892344075504718184593),(1591,8301967174510170071190),(1592,11437512786193771020310),(1593,8043649714781443809426),(1594,1139540462862344349),(1595,1139548159443738781),(1596,8449478083853298245780),(1597,76473007712836431771902100),(1598,4990047236500344320192460119933062),(1599,1540287703248683030),(1600,1139543212245655740),(1601,31133566489222998084861974),(1602,9187347846801680384148),(1603,11437512798288398827539),(1605,1139516820744822937),(1606,1914087020935282696),(1607,8302034753246813757597),(1608,2393557084698662332589892580884502),(1609,131957436039345),(1610,11363716799950899027988),(1611,1013431975908999325),(1612,68010194790009567702106260),(1613,1013416031648415901),(1614,299612018352387025176547868697),(1615,5571380636553549897766),(1616,1040432681274720422),(1618,887308094182588581),(1619,584377824689863841435209760933),(1620,71335183677961894706446504),(1621,8412706204991989383300),(1622,117658348167263),(1623,1040457421293019305),(1624,1396180210076278806),(1625,99516138307731),(1626,131956831363177),(1627,1693419988264484917),(1628,846844682976075229385384714262),(1629,15237433991081979469849),(1630,76473413523137769741950997),(1631,7221082575991346526734764930252836),(1632,1121526065091354845),(1633,131956697145449),(1634,299617157098853675141968347156),(1635,106115489988641),(1637,117659958976631),(1638,131957302001805),(1639,136353804632183),(1640,138003474841748),(1641,31133308234805966352465945),(1642,31133418915270408609775641),(1643,136354475253856),(1645,123155570991200),(1646,6789226074075533942937),(1647,138553498476640),(1648,8892344075503711551645),(1649,1032535084037082625523725967380),(1650,1396163716931960863),(1651,103367511418527590241263641),(1652,124809335308436),(1653,10330568530181138620424),(1654,16710811672),(1655,1121532109115932726),(1656,136905304703000),(1657,1121528809708240920),(1658,252559716987521837668862312452),(1659,262463237744553761983627837444),(1660,163424407381515613988601249796),(1661,8412679160296561352741),(1662,16107962433),(1663,1008926177124515936),(1664,262470492037476332790507159556),(1665,869298093987963025),(1666,933442456991607486040481513494),(1667,8560118009301034123397),(1668,4464580473187864035348),(1669,8744747577974843482260),(1671,13503521126143398363185),(1672,138551350993009),(1673,990907379897245829),(1674,124807187751066),(1675,11437373172956055117849),(1676,1540278906819698713),(1677,10920940892388331913241),(1681,117661570228361),(1682,89464348029142593159110664),(1686,93696104915640006664953897),(1689,10330316306611169271816),(1690,1008926177124515953),(1694,89464348038150891925479432),(1699,74357424237336549335089320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695053,get4 s2695053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1229ec5870b21 0x164a4d2c0070016 0xefc5ed4b858b0e 0x29405c4bdb880a) (w 0xbb417c829098b3 0x328e08583369913 0x33260e981e311a9 0x331266cc1db11a5)) (q (w 0x1b14686c10b0366 0x1e465e787909a3b 0x1c006800b001d 0x2f3e1538712801f) (w 0x32a289c6f10a25 0xf4420140cb8626 0x2c3e942f585ea 0x1f4e00587f88de3))) (q (q (w 0x1fe65c486ad10b9 0x164211ac2bd0469 0x9046504d1f8c42 0x336666c89409a43) (w 0x349e4a08bb7133d 0x284a3c8c7910809 0x290a58cc3cd1632 0x76c3c84d299452)) (q (w 0xf044fc8b508f23 0x9f430082209a57 0x180433c4d2f84ea 0x15942b4880a9a63) (w 0x34de33580789017 0x101269cc4b90b05 0x17ec3fc4d3b87a6 0x2b5e3178ad68ff3)))) (q (q (q (w 0x9da69fcc190c02 0x256a6a0cd070442 0x101a6a1c9610ff2 0x4944be4d459656) (w 0x31542e14d498256 0x1f9c2274c558bfa 0x2f6e0f18bda9a97 0x30a26a6cd2304f9)) (q (w 0x83c5564c298bfa 0x354632985be9a9f 0x354e25d84c11085 0x4fa624cc490341) (w 0x15a44214d558222 0x35662b48d389aaf 0x1c4c37b86351085 0x357632a867c9ab7))) (q (q (w 0x168a6afc04b12f9 0xa426b0c62f0c02 0x8341484d638c76 0x35961a183490636) (w 0x1baa6b3c42d0341 0x8826b4ca130d3a 0x2cbc62a4d6b8006 0x35be0b188429adb)) (q (w 0x3026b8c0791365 0x32c2138c27304e2 0x50a139c8090f9e 0x1fac2284bed97da) (w 0xdc40808d289ae7 0x35de428877a9aeb 0x267c6bcc7211335 0x2036109880c9af7))))) (q (q (q (q (w 0x35f614880171aa1 0x1d2c24e8c891a99 0x9045c487f9063e 0x43c02e81408e97) (w 0x171621885c48ff3 0x1b2c2b084371885 0x2e262198d00886f 0x88c1208aab1365)) (q (w 0x35fe546813e9a9b 0x496092812b0fe1 0x192421888f31899 0x36063e78d16989b) (w 0x26526c1c32112f9 0x10c46464d8595d6 0x361e38c8d80991b 0x4fa5edc37717b5))) (q (q (w 0x180c3e14d898372 0x1b3c36989449b17 0x363e0b1818c9b1b 0x26c26c8c6030dd5) (w 0x31526c9c6050bfa 0x82467b4c558daa 0x10b465789b299ef 0x35be6b781a89b2b)) (q (w 0x31c26cbc1d51835 0x2b242e34c71861e 0x366e17582a49b33 0xf1c5298c89112d) (w 0x57c64484f6878f 0xf1e300862f078e 0x1ab418f8d510521 0x28426cec6dd06da)))) (q (q (q (w 0x12cc2284a1186ee 0x5760ae819a9b3f 0x66e0a38a530eed 0x364e6c987c31289) (w 0x36861c88ad912ed 0x368e56c8d8b134d 0x36226d2c779027d 0x34ac2024d898216)) (q (w 0x28bc2234d2b83b6 0x1d260ff87489b4f 0x36a64ca8c3d1325 0x369a59dc4b31675) (w 0x1644411881b0f4a 0x2a126d3c5870402 0x7245884a858392 0x231c5c68d3a9623))) (q (q (w 0x1e5c16d4b8d91c6 0xcaa6d5c8c504c2 0xf0417d4dad875a 0x36be0eb84050812) (w 0x351e1b28a791a8d 0x247a41fc917107d 0x205a6d8c38306f6 0x2e6240bc32b145a)) (q (w 0x76c2024a2d8d9e 0x36ce3a483309733 0x8826daca8d0281 0x81467b4db787a2) (w 0xf441e68ca499ef 0x219a652c5a10b46 0x6c40e2840905fe 0x168457c85a49b73)))))) (q (q (q (q (q (w 0x14e02985c295f3 0x36ee48785e71325 0x9f22efcb3f0bbd 0x179c4814b3f93f2) (w 0xbec04a4dbd9256 0xdfc18c8d209b7f 0x6942b289ec9a43 0xd841aa49ed835a)) (q (w 0x1e421b0c6890d0a 0x124039479186ee 0x366e6cd84069b83 0x35026e1c3770805) (w 0xcaa6a0c3770472 0xad441f4dc5951a 0x37260af8b2a9b8f 0x19e437b8651171d))) (q (q (w 0xa9c150847d1652 0x16242d180430b42 0x25644b0895b0c5e 0x9442f385ed0bb6) (w 0x4046ce4dcb8b92 0x373e08081ae9b9b 0x297a6e8c6350d01 0x14d43874dd38d4a)) (q (w 0x99432982908a6b 0x375631b86a50df2 0x1c4c6ebc6370521 0x1c3c35286f917ca) (w 0x2b8e1798ae29bb3 0x1e46ce812b1591 0x294c0e982471ab2 0x377616586789bb7)))) (q (q (q (w 0xdb416882cb0cfd 0x174429e4ddf8522 0x37761688ddc8a7b 0x1a7434f8ca91651) (w 0x872654c5ff0c5e 0xa842d14de18006 0xc4430c4de38086 0x88c03c46198626)) (q (w 0x1be45f282909bcb 0x194c6ed4de78d4a 0x27426edca5307b6 0x17cc6154de9885a) (w 0x18844b6832c9857 0x1be46b1496d875a 0x296652c84f09ac7 0x1c4a6f5c05b0285))) (q (q (w 0x358e529870f1ac6 0x2f3e31d8bcf1559 0x2be26f6c2a70b4d 0x32ec3bc4af9883a) (w 0x37c60fc832c9bdf 0x5ca5e6c6dd1799 0xb4c6cc41738a32 0x2e0a6ccc0ad0156)) (q (w 0x121404b4b838056 0x23e62e888f8812f 0x321a312c5e10c49 0x1adc5bb4c878da6) (w 0x29363698a4c96ef 0x35a2628c37f18a1 0x1b346384d698706 0x325635b8c9498e3))))) (q (q (q (q (w 0x18b25f2c6dd17c9 0x1334673462d8532 0x185635e861499cf 0x34f25e8c6cf17a1) (w 0x1adc6324d3d8bb6 0x34b63688d2c98cb 0x2c22161c37f0585 0x3840654df383c6)) (q (w 0x365e1c58d968197 0x375260dc3771835 0x1b3c14e4dd58bf2 0x118e3698462853b) (w 0xd825d4c37f1751 0xb3c6cc43618da2 0x310e3678c42859f 0x6a54ac22f1529))) (q (q (w 0x39468e401b8da6 0x369e2e88da69b33 0x36e23a5c5fb0e95 0x8042234db98386) (w 0x170636785c0888f 0x23fa0cdc5fb0335 0x173c5e848fd91fa 0xb1635e82c491ff)) (q (w 0x32da54ac6d11529 0x1af46d34bd18d82 0x37d60368bea9b4f 0x26c22cdc59b0e25) (w 0x375a6fbc5ef0bba 0x375e38787130df2 0x1bdc3e94a5394a6 0x35822a4c70f0a92)))) (q (q (q (w 0x1a40a247d38426 0x24ca6fdc1c71bf3 0xdb26fec92d15d2 0x355a6ffc69d0d52) (w 0x12743b84d578aca 0x31e0638caf0e96 0x8e41768d071a91 0x1d2e1b88a431a52)) (q (w 0x16ca3b8cbb31235 0x70409f45b39602 0x16e62dc87789603 0x2cca657c1ff0661) (w 0x1a5c24f4d2986f2 0x312608886d31892 0x23ae1158c0111d5 0x33921e2c3c51511))) (q (q (w 0x1b4c2b1811914b2 0xc1e183834e94b3 0x30060e98d570b05 0x3592700c78114c1) (w 0x176c4ca4e039486 0x17c46134e05921e 0x16246538c2a984f 0xfd61fa813e994f)) (q (w 0xa42501ca031329 0x26825c0ca431702 0x2d22703c5e50bb2 0xa2c32988e91a46) (w 0x3826352870e91d3 0x36266c4810b13c1 0x110401d8311135d 0x287c4ec87a10662))))))) (q (q (q (q (q (q (w 0x1de43be82d905ba 0x8040a28bd90ef6 0x264c4cb806d0bd2 0x287c6d642d9921e) (w 0x26a43bd8dd90402 0x141c3b885391236 0x1af416c42dd8dba 0x1b2c2d582dd1326)) (q (w 0x36b6283892885b3 0x376216cc2d9126a 0x2dfc5294ddb9bb6 0x21ec45f8b7f8a8e) (w 0x376c4644e0b91b6 0x382c283853911ca 0x1b740dc81c70382 0x1b41008ad49bb7))) (q (q (w 0x2b5648789931252 0x2b5428382dd1269 0x376c16c86990d0e 0x207440b42d989d6) (w 0x4fa16ec201143e 0x35fc198481793c2 0x205a4f0c313020a 0x4fa6bfc4cf020a)) (q (w 0x287c671468b8d16 0x376e53289c299c7 0x38363178cc10b95 0x17cc3178ca70665) (w 0x23545bf88729c1f 0x6ec4b089391562 0x141c4ab4b7f8392 0x1e8401d8daa9c23)))) (q (q (q (w 0xc443bc877d13b2 0x2b540a2868d0d32 0x265c35e820100da 0x281256ac5071326) (w 0x36bc46d4a0585ba 0x384e0df81b310f6 0x141c7098d3b117d 0x250269dc1b106f6)) (q (w 0x2b5469d8e158a0e 0x1e6269dca651c22 0x151c63a476b8ed6 0x3866329867e9c2f) (w 0x178e4d485e305b9 0x386e20382ef0549 0x2c1c32982cf05a9 0x23941b684070d5a))) (q (q (w 0x404085822305ae 0x1e740a0844104c2 0x1b42f482dd0ef6 0x13ac70789a90402) (w 0x14e436e891b126a 0x114c332882e9c3b 0x1d343df8421103e 0x41418887950662)) (q (w 0x5041308dab118a 0x1dec3ce87e7114a 0x26a42f186bd0402 0x17bc036897b1376) (w 0x19966e38b068bc7 0xf4c52982f1080d 0x371e186836c9b57 0x338a70fc2470521))))) (q (q (q (q (w 0x3e40c94e218bce 0x29c0d64e23810a 0x12540604e258ad2 0x169a713c0a7035a) (w 0x37fa714c639084a 0x101c38782a5048e 0x274e4e98144854b 0x2f3435682cf13d9)) (q (w 0x234415283d3160e 0x1b7427581010216 0x17f43e142a58a72 0x341c155822093db) (w 0x14c45b84e2b84ee 0x38b66ea870e96e3 0x1c2c0f784b909b5 0x367415782f91462))) (q (q (w 0x27b412086dd1bb2 0x367624985c689b7 0x33426b9cd730ef9 0x35045834e2f8056) (w 0x376418080c707a2 0x31e29c86dd06ee 0x16fc42e8b45154d 0x1b743878e090d52)) (q (w 0x1246c1485d8482 0x2cfc51483651a0e 0x21741e08b0707fe 0x90436e8377018e) (w 0x31e4f68c1b0a72 0x3a42ec38d1851 0x152a007c5310a86 0x1eb24f6c589042a)))) (q (q (q (w 0x2862553c3af076e 0x286610486150842 0x24f426686250fe5 0xc44197462589e2) (w 0xfb42678cf49853 0x276465d8ab709e2 0x4441a583910da6 0x360e29c8e1a9a83)) (q (w 0x37d223fc6bd08fd 0x38c648d87cd0efe 0x31c2719c11118e2 0x38d608887790ec2) (w 0x13c434384cf1b65 0xd2c1c8855507d6 0xc3c36983550452 0x113c0018af89b67))) (q (q (w 0x10b424e8ac90bde 0x38345758ddb0b7e 0x1b544c985890bea 0x376e49e87aa95f3) (w 0x1e271bc04509dd 0x19cc33582791a46 0x19ce2fd85831a72 0x2b22664ccc9116d)) (q (w 0x34dc69c86731ad6 0x171a69bc5fb0b06 0x1bdc2b884a10936 0x31b26b5c69d0d4a) (w 0x2acc2744e3983b2 0x31b271dc6a70dee 0x12a452d4e3d83c2 0x2c006841494b7)))))) (q (q (q (q (q (w 0x13a271fc429084a 0x1c559800d0832 0x91c5294ab38016 0x114420f8b889c83) (w 0x10cc4e84b8988a6 0x1d344de4e4380ba 0x342c70d89d4937b 0x391e1e98e458326)) (q (w 0x33426f5c10f1bd5 0x78c400870f1c8e 0x295a723c54707a6 0x39262a386f709aa) (w 0x12a4274841d0899 0x153428785390b06 0x132c0a184ef0362 0x33d43c98039008a))) (q (q (w 0xd2c1c884eb04a2 0x29cc42289d90f02 0x4443658355109a 0x1f3c68b83ed061e) (w 0x1140914039909e 0x4444ec8ab71a82 0xf4c64d444d8aaa 0x2adc71b8d408f27)) (q (w 0x2d4264dc9d90222 0x2b3271bc3c11656 0x33a4249842b0006 0x354431a862f0cfe) (w 0x38b463a4acd85da 0xf4c5e08e449c5b 0x8f45664e45917e 0x17e436a88f70336)))) (q (q (q (w 0x23de2a38a530ca6 0x1ddc33f84931c75 0x7cc1e982f10e1e 0x194c47b83931c1a) (w 0x1b5445f854714a6 0x1dde28385f915d2 0x2b362a383d31c59 0x14320e3c1c714c1)) (q (w 0x1de40a14e2d8bde 0x2b0e0888ac29c77 0x1a942e382690b79 0x133427842698d3a) (w 0x24f2726c55d1c97 0x2e0a08bc74f022e 0x135438584e90c6e 0x30425185710dee))) (q (q (w 0x7a418285830186 0x14e402c8901098a 0x99e26782669c9f 0x39461f6822514a1) (w 0xa425c8c11b1721 0x29c41474e53979a 0x1c2c4c986210402 0x36c4c04a719832)) (q (w 0x164241cc2dd1072 0x188431789930402 0x1c3c37c8d449cab 0x38407487549caf) (w 0x1be472940e1954e 0x1c4c387863b0d52 0x3966187828e9ca7 0x1c3a72dc3ad051d))))) (q (q (q (q (w 0x272e1d683b31396 0x2c1c38483ff1ab9 0x1d46517875087ff 0x270a72ec72d1265) (w 0x4fa72fc7290e5a 0x444187822b0b72 0x1e8441484469cc3 0x287c4f544478f96)) (q (w 0x3946518d890ef6 0x4fc5468c949b13 0x211421884f49cc7 0x1a3c430871c89eb) (w 0x10c42778c43100e 0xe2c2014e658c8e 0xe241974e678602 0x1dec3bc8a1f13b2))) (q (q (w 0x4440e180e5027e 0x12540d64389861e 0x1c2432a80ad0cfa 0x1a1c1974e6996e2) (w 0x287c4ec84f113ca 0xcdc735c77b0ef2 0x22a4736c10b01ca 0xa7460b84ee9cdf)) (q (w 0x39c63f587e5100a 0x2722735ce6b027d 0x287c4ec883f0d0e 0x1b40a2877b0ef2) (w 0x34a2739c1c301ca 0x17cc6534e7583aa 0x14845c44ca78c5e 0x11442bd8421085e)))) (q (q (q (w 0x17a403584b31676 0x39e644281c51cef 0x1d3414180e9122d 0x1c74163864f106a) (w 0x13c4248803f0d22 0x201c431819909de 0x5540ab8a1f0f16 0x32443e387cd0f9e)) (q (w 0xc3c1f7811913ce 0x151c0e88e56807f 0x12460ea84068507 0xdae130836b0af5) (w 0x2dda73dc0e51cd5 0x18bc7154bc39786 0x17ec00b838b0cf2 0x394087883e9cfb))) (q (q (w 0x213c3b180e5198a 0x1f3273fc6b70dca 0x46468b8b97972e 0x1b0e361894c9d03) (w 0x398607281c31cc1 0x3a0e4ec81191869 0x306a61ccc390539 0x30e43f24cdd99ba)) (q (w 0x2214259806b08a2 0x34a41bc81e50292 0x143c21885dd0d86 0x15542b984eb1236) (w 0x46453389e68d87 0xe2c66e4c3987de 0x1084030801c99bb 0x204102809d01d2)))))))) (q (q (q (q (q (q (q (w 0x1154572876d0eae 0x1e7a00ec15902aa 0x34c200ec01d095a 0x192c00e89a90c5e) (w 0x26ec4bd8e6515a2 0x20a43f589d9056a 0x65c4038861100a 0x13bc404878d0332)) (q (w 0x23240da85550862 0x76180838b146a 0x742e4814f167d 0x1f3c1ac82230462) (w 0xfbc08c84ef1012 0x2c1c66e894d061e 0xe2c18085550782 0x143c3618e670862))) (q (q (w 0x76472857309d6 0x34a41bc814908d1 0x39f448d803f129a 0x23245958653036a) (w 0xf4c1e883c1160e 0x26ec4bd865f064e 0xfa030c9b30aaa 0x2f2a01fc555036a)) (q (w 0xccc27481930056 0x151c63a80f303ba 0x13c4265803f1192 0x4644f387cd100e) (w 0x26ec4bd865f07de 0xbf423440818aaa 0x34a41bc81490806 0x1844d98081129a)))) (q (q (q (w 0x246a040c8e5003a 0x239403080811cce 0x13ac28786cb003a 0x389c442401d8ae6) (w 0x13a420e8e3f1676 0x26a460c86a70dee 0xa743dc87e5051e 0x18618785dd0456)) (q (w 0x2062658695197d 0x389c0d2856f0359 0x20541338e79014a 0x1efc3e089d90fd6) (w 0x329c4d4828f0f72 0x53473480611366 0x2cac204814b02a2 0xf4c1e08b071192))) (q (q (w 0x1b2c2b984eb075a 0x7542aa89bb12f6 0xc3c1938d971236 0x18600e8e75129a) (w 0x1ac10085e906d5 0x22144d481c50966 0x124416b83051b92 0xa0c72b88c90a3e)) (q (w 0x7546cb891b00c2 0x1dea00ec01d0aaa 0x74287406185ba 0x15cc2758e5f0e52) (w 0x4645338852803b 0x745f440f3861e 0xc041bf8402803b 0x2e0434e8a3a8293))))) (q (q (q (q (w 0xf3450983d71c12 0x5365ef81ec8297 0x21143e789d91971 0x53e36286e5109e) (w 0x5461b08d050dc9 0x7561bf820d0681 0x87a0eec4e70b4d 0x2212141cadd1b92)) (q (w 0x5645c4435980d2 0x27643f4819704ce 0x203c40980110f1a 0x15ec2f4821f1032) (w 0x12cc03589a90c6e 0x2214594870d0912 0x147c5b883ef0232 0xd244a681e50d52))) (q (q (w 0x314c5b283431632 0x26ec4bd838101ea 0x23f446481b50aae 0x1da21b0c91b079a) (w 0x1d340cc864d0c96 0x19c3c588630e3a 0x1a44267806300b6 0x296434987cd0f9e)) (q (w 0x42c1f7822b155e 0xdbc0a688ee86d7 0x1de45cd414d929a 0x155c248c3ef1976) (w 0x42c47e88c9036a 0x246c1b088a9029a 0xf3447e88e50ae6 0x2dc46ad8a12829b)))) (q (q (q (w 0x13405141b5879a 0xf340a4814c8147 0x24d43658e5f17d2 0x1d7a0a6c01d0e52) (w 0x285414143618222 0xdbc5458319177e 0x52a141c3cd18a2 0x2064111857b0a3e)) (q (w 0x50c3bc8781156e 0x12a425e84931202 0x133c73b414b8222 0x1e044f187eb1032) (w 0x15640a188850efa 0x19f431789a900da 0x139e0e189bb12f6 0x19c42168de5156d))) (q (q (w 0x2a1438689d10ef2 0x2cac44286f900ce 0x19440a584e7060a 0x253408883611366) (w 0x322c45481c30506 0xf340da85551236 0x1b2c72f8be918a2 0x24d447e88c9029a)) (q (w 0xa3a00ec01d0e52 0x145e5414b8f72 0x34419284e9029b 0x18dc151867c81a3) (w 0x22c41c4888e89cf 0x22b41c4888a8adf 0x230c1c488a08ce3 0x19c408c875f0d87)))))) (q (q (q (q (q (w 0x6ec73d47698ade 0x234c44988b50216 0x723b4cd8d0ed2 0x1a344e7476d8a16) (w 0x52a346ce6b027e 0x8ac08888c1156e 0x52e187856f0712 0x30e21c4c6d30711)) (q (w 0x1fa6467879f8862 0x230c4d6803f1225 0x2372407c6bf11be 0x30fc386479f8f3e) (w 0x20562238ce49027 0x19c40a5822b113e 0xeb41e986c30ade 0x3a020a5c4eb195a))) (q (q (w 0x369c3cf467187de 0x151c310880f0fd2 0x197c0a5870f0e1a 0x1afc34e84eb195a) (w 0x52e36c83910daa 0x2aec361c0e50d19 0x208419b479f875a 0x151c31088b50a7a)) (q (w 0x8043cf870f0e1a 0x241408581bb0d7a 0x234c4498943128a 0x1a7436c86d50296) (w 0x52e2758cad07e2 0x203e46089a3007d 0x233c4588671111d 0x8ac40a888a9043)))) (q (q (q (w 0xdae0dd836a902b 0x13ac6568e61115a 0x214e1a583910da6 0x20564298815113d) (w 0x228c445803f1111 0xfe1a583910da6 0xcdc429ca8d08fd 0x6ec248486181ca)) (q (w 0x50a4f3c111139f 0x1b407281c310a6 0x32b44f388ad10a7 0x279e088830f09d6) (w 0xfc4f3880f11b9 0xe443698821102a 0x1fa4489403f8696 0x23741b5889e8fd3))) (q (q (w 0x1b4c2758cad1b4e 0x273a1b5c34b0722 0xdac46f88a116ce 0x2b3463a86210fd2) (w 0x197c1a5803f0a8e 0x244a01fc4eb195a 0x1de457489d91606 0x223c085833706f6)) (q (w 0xdae46788b1120a 0xa3c3f4c6991495 0x208c40d876313b2 0xd9c1118c9e901f) (w 0x12f41ff481586ca 0x311c29885430ffa 0x203c29e8621102a 0x2ccc10086bd075a))))) (q (q (q (q (w 0x7b418284030862 0x227c449837b1666 0x203e2758cad0ae6 0x1de443089d913c9) (w 0x11fa410cca30216 0x1de450f89d90fd2 0x10c403681450ef6 0x22b43f4c0e50386)) (q (w 0x289c46e4861944e 0xfc1b5880f10c2 0xdec574480f8296 0x273e44988a110c3) (w 0x279e46988211169 0x2ba446f88211185 0x26824f3c9e706f6 0x279c51ac94310c2))) (q (q (w 0x32b41b5880f139e 0x351a1b5c03f09d6 0x279e482880f86f6 0x234a51dc80f1125) (w 0x28ec4078945144e 0xf4c38786a913ce 0xfc1b58547159a 0x1a94594403f8296)) (q (w 0x13843b485a1075a 0x30bc2a3837b1c1a 0x172c31785ff1952 0x142c2758cad007e) (w 0xaf4605844c807f 0x1d8455b8cbb0c2a 0x4fc3bd8779143e 0xedc1d781111afe)))) (q (q (q (w 0x223c2b780e50386 0x1eec48a88b11222 0xe4418786d309d6 0x17c3a7414b8696) (w 0xa641f587ab0eb6 0x9746438b911ca2 0x17442238da714a2 0x1b4c11582c50242)) (q (w 0x8041a58391061e 0x207c310883280bf 0x194c3df867904ca 0xeb458383fb065a) (w 0x4862fc8ae90d7a 0x15ec2c288511021 0x19440e284b304ca 0x14c42ac87fd10ce))) (q (q (w 0x375431a870f0a3e 0x1ff20e2c5f90c42 0x14c42a186a514be 0x4840e287130e1a) (w 0x17c45085f90bd2 0x227c2aa86bd0402 0xfc432f88a31112 0x111c46041c5861e)) (q (w 0x1b4c1158e6106aa 0x230a14cc111061e 0x35da162c9a110a6 0x2f8c1328a850b0a) (w 0x1c3c00785590ca2 0x17e437f86211baa 0x374c00742658bd2 0x48413287130e1a))))))) (q (q (q (q (q (q (w 0x1af410088530bd2 0x36cc65d400f8bf2 0x1de450f876113b2 0x70c09f81218ef6) (w 0x268c460855501ca 0x44414c82c5001e 0x3e187814b038a 0x52e2a381d11b55)) (q (w 0x35cc0a2400f801e 0x172403484b30862 0x2ba4375886d1226 0x70c36c837b1b5e) (w 0x22c4482888f01ca 0x204c3b18e5a838b 0x114418686a90fde 0x24042598431102a))) (q (q (w 0xdec6d786eb10ce 0x224c2aa85d10db2 0x43c7394265913e 0xeb4583879f056a) (w 0x15544a3839107e2 0x2c4443842998386 0x1884671877b0ab2 0x22d407282990e1a)) (q (w 0xa662e8869d0db2 0xcac3e0877f1765 0x1fbc3b1828e858b 0x12cc4098451075a) (w 0x1bac434830d0d52 0x36bc218806d102a 0x1fa445a855506f6 0xa660e285d10532)))) (q (q (q (w 0x12cc58884311ae5 0x1bac43e806d0b92 0x39436c837b1b5e 0x99414c88c11286) (w 0x33ba132c00f038a 0xadc3ad42998db2 0x28dc12e8e770622 0x1e843f5881908fe)) (q (w 0x1dec3be8781143e 0x1b40a28bd906d7 0xe444a385550bd2 0x1af40e180e513c2) (w 0x206473b444d8402 0x15543be87810fd6 0x21fc4b989ad028a 0xdec6d78ae900da))) (q (q (w 0x3940e189e1089a 0x1af44e783f10cbe 0x2184461444d8402 0x113451a456f916a) (w 0x3c0e282650ade 0x125c003400f8296 0xfec10e86810cf2 0x16a43528b2907a2)) (q (w 0x14c42a184e10b42 0x18bc2ff8ca9185e 0x3c01f41c58b96 0x1242007c1c50a16) (w 0x564680403f8216 0x4f40cb80c501d6 0x107c21087810f1a 0x202411687170c96))))) (q (q (q (q (w 0x2c0c4fe8c4313b6 0x24942c385d100da 0xfc6d88ae91bfa 0x197c00e810b0376) (w 0xfe2aa8923125e 0x21bc3298b070ab1 0x99c1118e7700f2 0x276455b87eb1032)) (q (w 0x10b43bc877d0f02 0x1b40e189d10286 0x24b42fc8acd1166 0x248c497811106c2) (w 0x12cc7388bc6818b 0x36bc49285d110de 0x36c448f8ae91bfa 0x224401f88d1018a))) (q (q (w 0x24ac36585550eda 0x740e2800f1206 0x1cc4483400f8cbe 0x3163988958807f) (w 0x24e2132c73112b5 0x334c44a444d8e62 0x99411587310aaa 0x741a5839315d2)) (q (w 0x12463b6800f007e 0xc34623896d0e1d 0x15be35e836d1bfe 0xb9655582e50881) (w 0x1da650f881d1431 0x514553877b0eaa 0x2ac40728e731afe 0x174435e86cf116e)))) (q (q (q (w 0x89c116895112ba 0x2f1a113c06d05ca 0x15e4402879f8fd6 0x15bc08089d109de) (w 0xb9411182270a8e 0x155444a843100da 0x80400e86d90e62 0x1b0a113c5d10b0e)) (q (w 0x155444a88b71562 0x93c1b681010e62 0x2bcc153821d0006 0x1a943568b29075a) (w 0x151c27085a10b52 0x3142e5862f0bfe 0x1b6401f85ab044e 0x1db400e8491089a))) (q (q (w 0x37140a24227801e 0x1b0e1d980e50adf 0x5145ec89e106d5 0x17a410086bd01ca) (w 0x37a403c436b80da 0x390414286531b9a 0xdac45b854714a6 0x254444a8b7f00da)) (q (w 0x314398855512ba 0x89c13285f91c1a 0x743b68491089a 0xfe007803f0cbe) (w 0xfc113c7311241 0x36dc386400f801e 0xfe71582771a0e 0xfb41f58cf70659)))))) (q (q (q (q (q (w 0x1f3c2018a51075a 0x20b43dc811b022a 0x173c555829d13fa 0xc3c2aa86bd1146) (w 0x12462a38c76822b 0x197c6d0811519e5 0x2b6442e8d8d0602 0x27f208ac38d0a16)) (q (w 0x1a4438476d8222 0x1de4561814503ae 0x173c14e89fd01ca 0x155408a876d116a) (w 0x1a6c34e849115b2 0xe3420481b10446 0x335444f41158602 0xfc11181151286))) (q (q (w 0x142c302830115b2 0x4561c6869b0d3a 0x18bc62284e10b41 0x39455b8da4853b) (w 0x228446181110aaa 0x217432f81151b26 0x6c411184910a16 0x1a7c14e803f0812)) (q (w 0xe34302869b0d3a 0x15543b641158602 0x24ac48f8dfd1122 0xa7401f8223022a) (w 0x1a6c285869d0d3e 0x181432f838d0602 0x291c228411595b2 0x202438b8d808edb)))) (q (q (q (w 0x173c21881231886 0x1eee08885550b0e 0x11340628731112a 0x3c2858ad9022a) (w 0x1a1c32d47e9803a 0x22dc5588c5c8cb7 0x34fc37b8e3e901f 0x151c1e388119832)) (q (w 0x48c4048781101e 0x1cc444a81110862 0x2b6408a844d0fd2 0x1fa600e800f0a16) (w 0x105c110804d04f1 0x3bc14282ed047a 0x23dc529819b01f2 0x1bdc60c419b8a8e))) (q (q (w 0x19442708e3f1027 0x20ce3178c3b1862 0x1de46a08a1f0c29 0x203c0728e430ef6) (w 0x155418788b71562 0x1cc444a89ef0336 0x2ba436a8833018a 0x94437187e904ca)) (q (w 0x2b6408a844d0c0a 0x89c00e800f0a16 0x3e00e800f022a 0x127c1aa86950b65) (w 0x1860308df4818b 0x77c20e8bef1105 0x36c50d84e90362 0x1a9c54c806d00c2))))) (q (q (q (q (w 0x151c1e98e170922 0xc3c4d38853118e 0x4846fa41158222 0x2fe2090c1110aaa) (w 0x18e432b819b8dee 0x231c0218d630922 0x48465e80e5179e 0x26c42fa8c3b0b12)) (q (w 0x1554678811506c2 0x45648c8961136e 0x2e22113c1c306d5 0x12cc06f80e719ce) (w 0x220c67189d90fd6 0x77c3bd87790efa 0x10143108143085e 0x385c08581bb157e))) (q (q (w 0x89c4638b8d07a6 0x1b44b089b712ee 0x12cc3cf877c844f 0x3940e18883028a) (w 0x289c4718b8d1b5e 0x269c2fa89b1165a 0x229c2e4806d044e 0x1b641bd850b0dd6)) (q (w 0x258448c81151296 0x13ac36585550e5a 0x15cc0078cfd003a 0x40417a8a5c822b) (w 0x36e462e4227871a 0x1e0434e8491118e 0x48c4d388091b22 0xe3459687bb0222)))) (q (q (q (w 0x4dc42e89b109d6 0x15cc67e896119e2 0x3c72e81150e5a 0x37c67c4265803a) (w 0x390c4e8868b00ca 0x238c26780ca85eb 0x220c3ca8daf0e9a 0x174032806918ce)) (q (w 0x1e044bb80e5027a 0x220c0348d9e8197 0x1fac06588c703be 0x310c40488050c9a) (w 0x161c11384ef13fa 0x1f0c6d181b10b92 0x33c4132894b1836 0xe3442e89b1165a))) (q (q (w 0x9442aa872d12c2 0x3c67e8e5d022a 0x3e00e857309d6 0x1b43af85750ed9) (w 0x2f5a065c1110862 0x50c21c877d07e6 0x312434c80c4822b 0x9965a7870c844f)) (q (w 0x100a1b0c4e30b35 0xe0c1e2836b9656 0x1a7c14e43c5879a 0xe0c1e285ff185e) (w 0x1aa4132429d87b2 0x150c2718c850692 0x9961e6838316da 0x252c18c86d91a8d))))))))) (q (q (q (q (q (q (q (q (w 0x30f44d88df70196 0xe0c1e681c304ca 0x21244b08919118e 0x142c398872d053a) (w 0x32e00788fd003a 0xf346b484e31909 0xfcc39883d887e7 0xe1c302869b0d46)) (q (w 0x113600e80cb001e 0x284c37c89f90805 0x166e1e683870aeb 0x31e430184e31ad1) (w 0xa14354886a8b67 0x150c2718e03190a 0x166e1e683870b36 0x1cb44b083cd0b66))) (q (q (w 0x3c065844d0e62 0x229441f400f803a 0x213c3c08763003b 0x20e43538a708197) (w 0x211c40e884f0ec6 0x13a420e882e889b 0x1c4c2d9c6a70c42 0x36c22683ad0e1e)) (q (w 0x1b94423881d05ba 0x1adc365800f089b 0x25041bc889c8f3f 0xcb4195830f01ca) (w 0x157426689c88f77 0x281c5c880e08f87 0x386365830f1ca2 0x3844a083790a1d)))) (q (q (q (w 0x213c3e787630f76 0x25ac36584eb0dca 0x267435b8dbb132e 0x243c49489930402) (w 0x36ec3cf8547117e 0x24a44ce890f1326 0x1fe441e40e1801e 0xcac15a82050f3f)) (q (w 0x76c72b83ad160e 0x366407288cf1432 0x1fa62f289151212 0x1fa445881e31b55) (w 0x211c3c08763103a 0x223c2f286e5109e 0x254c48d85390a12 0x1c2a3f4c91b1222))) (q (q (w 0xa3c35386971a3e 0x80440e85391072 0x2c8c2d9870e8ff3 0xb7406d87f9075a) (w 0x722d9c81d0a72 0x2c1c46082b501ca 0x25bc4d183ad07a6 0x51407288c0803b)) (q (w 0x2cac20381b103c6 0x1b400e870f0df2 0x1e043b185b3113e 0x17c4372884f108e) (w 0x76284853912a6 0x207c2c8846f178d 0x1efc2c3843104c2 0xcac4d9879d0fce))))) (q (q (q (q (w 0x23240728e1d05ba 0x1bfc1d683d307fa 0x17a403682010d7a 0x23242b1882088df) (w 0x2cac20381e313ee 0x1ea4237870f0df2 0x1d1c4d488a910ca 0x197c00786ff003a)) (q (w 0x14241ca853907e2 0x7636580e10fd2 0x249447f8a83178d 0x24ac481860b125a) (w 0x21ba237c9351b7a 0x6cc0df88d1162a 0x194c12382a50286 0xfec58388b308de))) (q (q (w 0x1b41ca83d307fa 0xa9628488911206 0x91c0a181011bfd 0x2cac203846f0362) (w 0x1c3c31b86f90522 0x14e403682a51646 0x14244488903072a 0x21343c08a2f14e6)) (q (w 0x254c372884f108a 0x38400e89351b7a 0x2cac204401d8d96 0x1b2c22640e18782) (w 0x3c6dd8993121e 0x213c3d28440854b 0x21ec632822300d6 0xffc24c84bd05aa)))) (q (q (q (w 0x2c1c0708b2b0caa 0x100a070c6cb0782 0x804035826105ae 0x21ec6dd884f0f4a) (w 0x264c4ce840503ca 0x1b2c3728929121e 0x7964ce89531b76 0x213c6d7878113a5)) (q (w 0x3946cc86e511b6 0x10140d881e5113a 0x150c45f8cff01c2 0x254c15285470a62) (w 0x267448789931b76 0x74365800f1252 0x7962b18e6c81c3 0xf045958b51119e))) (q (q (w 0xdaa152c6cb075a 0xa941b5c70f0df2 0x14e444787931162 0x1d8c2d942a58a12) (w 0xff6372884f108e 0x2302226c6cb0bce 0x227c46e85631cda 0x1b2c5958b51089a)) (q (w 0xf041e983ad0a12 0x113629c895306d6 0x1dfc47281b30ee1 0xcac59587c116a2) (w 0xdac07283ad0782 0x22a43c982011192 0x14e4152844d1352 0x36c72742a58a12)))))) (q (q (q (q (q (w 0x42c0d98cc50286 0x1e0445984eb11a2 0x142444886e5109e 0x38dc202436b8d96) (w 0x254c3c9836b03b6 0xa9449a89031b7a 0x112a00ec01d01c2 0x33fc20e86551866)) (q (w 0x1eec0fb8e290b4e 0x213c426876314e6 0x1a9437b84310dca 0x18bc70b88bf1832) (w 0xfec1d689290d6e 0x329c7028995160e 0x10c4035861e81c3 0x19f425484bd10f6))) (q (q (w 0x14c42a18cff0caa 0x265470280e100d7 0x18bc65383fb160e 0x38649486b7121e) (w 0x250444c89fb080d 0x512152c7cf06f2 0x2274072806d198e 0x1b944278781054a)) (q (w 0x1b2c0708dc90be2 0x18bc70b88bf121e 0x386494899d0d6e 0x3a0c2778b171281) (w 0xa964ec84310ac6 0x10240d88e7f16ad 0x1a743728845054a 0x18bc3658c19188e)))) (q (q (q (w 0x1adc487899712d6 0xf0459583ad1252 0xad46538e05132a 0x2654702806b160e) (w 0xf046538b071656 0x385c45f890f0d96 0x1ae49486b70c5e 0x3840358dc90805)) (q (w 0x36c3d9406b933a 0x128433e40e189d2 0xdae25c8d39054b 0x112e2d386d709d1) (w 0xf045838b2b1ab9 0x112c71f84b9089b 0xf4435286a70dee 0x1ac29c8b230e16))) (q (q (w 0x76007801d0c5e 0x2674035c72b12ad 0xe62237c01d001e 0x372c1fe461f8a12) (w 0x1cac1fec90712b2 0x254c362846f003a 0x1b5c39589208daf 0x1b0c46446d7803a)) (q (w 0x23941fb8d571c92 0x22a40368ceb04c2 0x20e4284877b0f3a 0x17a426a82010a72) (w 0x258c48d83ad08de 0xfde31a8935003a 0x16ce35e8a1f0b65 0x38cc4a68a8708d1))))) (q (q (q (q (w 0x1efc40f853d1366 0x232407281c10656 0x80435e8963075a 0x33aa3d4c91b126a) (w 0x22140f080c100b2 0x66416b82e30136 0xfa40dc810b07f2 0x1ea460088e50ac6)) (q (w 0x1e2428483991152 0x14e42d987d70ef6 0x258c49a891b075a 0xfdc42185e90972) (w 0x7431086350c6e 0x182a0f0c91b08de 0xb5c33e86810ca6 0xe6648d806d04c2))) (q (q (w 0x1c2c37b8843097e 0x12e41cc43f78a72 0x1be4100829107ee 0x22a43ce85390e16) (w 0x24d44d485b30a12 0x7043b843f79236 0xf6c464878981ca 0x1dec28488a907ee)) (q (w 0x26a449a891b0b66 0x26a40f085e912c6 0x11bc00e86d71236 0x1cac1fe892083c3) (w 0x1b467543f792a6 0x232460088e507fb 0x1dec28488a90f12 0x1b5e25c891b0a72)))) (q (q (q (w 0x210c36b85e90b65 0x246c49a89a912c6 0x1b2c31a86f707ee 0x740f08b230e1e) (w 0x22520f0c46f0a72 0x113c03683f78a12 0x1d8c53980e1083a 0x10c4372884f109a)) (q (w 0x2484483895b0d6e 0x1a9c70787670e56 0x34b2070c5391832 0x6f44a683f90faa) (w 0x2394442836507d2 0x300416b82cb05e6 0x109432a84b90cfa 0xf7422582911c7e))) (q (q (w 0x258c49a891b075a 0x113c5528770837b 0x1424454806d01ca 0x210c20e836b0362) (w 0xa8c4648e2916c6 0x10c40de83db054e 0x246c49a89b30bba 0x1be437b861f01c2)) (q (w 0x1b2c34e86a50d4e 0x30641998e0f188e 0x11bc29c81e10c5e 0x1c5453d401d803a) (w 0x250448789951762 0x2db41c0850e81c3 0x1cac4ab83cd09d6 0x6f600e800f133a))))))) (q (q (q (q (q (q (w 0x4640f0c3ef029d 0x288c46d81198ac6 0x1bfc09b80f51916 0x264c35a8dbb064e) (w 0xdbc50a821e8547 0xa9e1e683191516 0x6fc46d855910f5 0x4445cd836b8366)) (q (w 0x22fc48782a71282 0x213c3c083cd11fa 0x255c151889d0dca 0x36ec4c986b50e56) (w 0x50a237c6c5001e 0x12f4036887b037e 0x38408886510cfa 0xbf431b82831282))) (q (q (w 0x21143c08a2f08de 0xa8c44e86e5109e 0x6f4298854319fe 0x1b1447e88bf121e) (w 0x255c4c986b51b76 0x3c4ce801d0e56 0x3d607a89d681c3 0x12a44ca84310ed9)) (q (w 0x19e433e81110be6 0xa445df86551282 0x1b40ee821706d6 0x150c67f80f5113a) (w 0x17c435286a90dee 0x2ca46e4815f0666 0x18bc47e88bf079a 0x267448780e100d6)))) (q (q (q (w 0x782070c01d001e 0x76c6ac40f58ac6 0x172407a88cf037b 0x1ad425c86550cfe) (w 0x24145c08b2b0222 0xf5c1c289110de2 0x1bdc37c893107e2 0x2d5c6ac40f59426)) (q (w 0x1ff408c81e19116 0x1bdc4e08931151e 0x3d42f386b51426 0xa9c1e68b230c6a) (w 0x395a141c53907ae 0x1c00688d703b6 0x308427442a38016 0xdae50986a7178a))) (q (q (w 0x1a9c1e689810b29 0x1e046fa43859426 0x395a237c6e5109e 0x11bc45a8d0d19b2) (w 0x211c40e838501b6 0x1ad42f382830dca 0x18d407a86cb11fa 0xf5c15383cd1646)) (q (w 0x6cc40b42838a72 0x6f446e45958ac6 0x36c23786870b2a 0x195433f85c906d6) (w 0x2e0459581110972 0x230444f89430fbe 0x23f400780f50506 0x1b2c1eb82a71382))))) (q (q (q (q (w 0x14e450986f70df2 0x741e68b230c6a 0x37bc3b840f581c2 0x6f62b181b307de) (w 0xa0e1f889f71cad 0x19fc1b580db037a 0x2e0459584b90caa 0x23240da88a9129a)) (q (w 0x284c15386f901ea 0x23f400783cd1382 0x74070853907ae 0x38439583f681eb) (w 0x15a40d741b581ea 0x301c43942a7815a 0x50c25481b1037e 0x10745c1806d0a1a))) (q (q (w 0x1e0445b853909d2 0x1b944268a73109e 0x7dc38c8afa86d7 0x1c2c1a284f10c42) (w 0xdac35386af0996 0x14e41eb8b8111fa 0x211c40e884f0f9e 0x1b14372884513b2)) (q (w 0x179c08c88d50222 0x37d21b5c72b0d6a 0x24e41cb836b01b6 0x213c3c08137003a) (w 0x1cac48385e70dca 0xdae35a86c501c2 0x1a942c28c1f0e15 0x91c32986dd0b8e)))) (q (q (q (w 0x2a04218842d12b6 0xfde29c84e9083a 0x10b425380ad11a9 0x13c4279854d0ac6) (w 0x42c15388d488df 0x12e432a846f0202 0x35c3858635171e 0x14e435384cb09aa)) (q (w 0xcf41b1446f8516 0x914095833d9bfe 0x3f468687e111aa 0x11bc1fb80db01e2) (w 0x20744ec8a7306d6 0x1b944238845109a 0x22dc2f38b810d6a 0x6d4395890712b2))) (q (q (w 0x14e41eb88fd0d8a 0x6d607a801d01c2 0x1a5c18a82531215 0x32c42b0855d07f2) (w 0x1d8465d87db06a6 0x1dec3bc877f103a 0x17a403681430872 0xeb41f2811112f6)) (q (w 0x246c1cb894d16da 0xf5c5c082b51352 0x232445481c10a72 0x258c28486cb11fa) (w 0x186c0ab87aa86d7 0x27643d08197127a 0xff43bc877d0f0e 0x25ec2b183e90216)))))) (q (q (q (q (q (w 0x1b42f481c11376 0x1c641f08dda82af 0x186c44282e307f2 0x27643d087db03b2) (w 0x1de43be877f0b06 0x25ec5f681430952 0xf8603685e91376 0x272412986870101)) (q (w 0x23fc1f3871507f2 0x2764517861b1556 0x1f943ee87a5103a 0x10c454087ef0fce) (w 0x43c5e687551366 0x355c1f08101020a 0x2e941d6815711ca 0x25ec2158011005e))) (q (q (w 0x258c0e082b51376 0x26a42f4841d0632 0x206454891b00da 0x1df410187a10731) (w 0x17a415a83fd02ae 0x377a129c9a91236 0x23946a48bcd0c16 0x109c385869d04a6)) (q (w 0x13a40408635097e 0x2e0414588fd1192 0x1b2c454853907ae 0xdac18c89630a12) (w 0x7407080f5036a 0x1654071815684a7 0x258c45488e50216 0xcec58e43999192)))) (q (q (q (w 0x25c03b84430062 0x129c0408d490256 0x356405682a703b2 0x246c27583991aae) (w 0x1b2c15a88c91352 0x3d41b583190a12 0xa2c47e80d70996 0x210c32a84b90e1e)) (q (w 0x1354353870b0c6a 0xf5c0da8b8104a6 0xc600e80e10a72 0x17a410184210b25) (w 0x1a1c34a815700ef 0xcf2040c10b0b2a 0x207404040979a92 0x70448d87710ef6))) (q (q (w 0x25f4122809711ca 0xc406d80f101fa 0x142445486cb06d6 0x258c4648b81056a) (w 0x23f407a81b51352 0x74070853907ae 0x37fc53b87ee8063 0x2062188397089e)) (q (w 0x6fc0404097868a 0x3084439895b068a 0x19dc16582f30be6 0x38fc25c86550cfa) (w 0x241c03684e9083a 0x2063538509112a 0x20419f84e516c5 0x241c45b85f11702))))) (q (q (q (q (w 0x311c1eb88fd0e56 0xccc1e686f70c5e 0x14e400e80311832 0x25c4d9408181c2) (w 0xb2c2e485f31842 0x12e432a867d0cee 0x1b4274841d1c7e 0x1a9c28488a91236)) (q (w 0x10742e48c8c812f 0x2d8c2d1877d1366 0x36c19f87711856 0x2e040e0806d012e) (w 0x246c4b188c91152 0x1bdc1e685090102 0x30641998c470d4a 0x14e41eb80310c5e))) (q (q (w 0x7600e88fd01c2 0x17944a083ef1785 0x264c6cb88db19ba 0x2c1c6eb40319252) (w 0x792018c0310103 0x13ac28740978d8a 0xc6628899d0062 0x399c16a849907fd)) (q (w 0x19541808c1b0472 0x38408c894081c3 0xa2c32a8e7d1406 0xc044c986b5050a) (w 0x236c2a1853119fe 0x17944c940e19b2e 0x3845838e6681eb 0x55e38b8d1681c3)))) (q (q (q (w 0x8e44ca8941111a 0x2b416a8223047a 0x33120dac3010caa 0x7963628111198e) (w 0x2c1c0f28dc31281 0x236c3e78a2f036a 0x32dc6cc884f108a 0x24a4070889d01ca)) (q (w 0x22fc4c986b50d8a 0x14c467f80f50a8e 0x314400783010a86 0x3c4ce801d0062) (w 0xc6007899d00d6 0x386298854319fd 0x225c14840f59022 0x1a9437c8d4f1912))) (q (q (w 0x2c1a0dac6010c5e 0x1ac0f2c301112e 0x180407a81b51652 0x3c4ce80310c5e) (w 0x2f8447f4031803a 0x17ec11e807884a7 0xc9456486b10dc2 0x163c00280030b0a)) (q (w 0x36c274841d0856 0x1c3c31083ad065e 0x116c37b84d50e16 0x3fa179c28b0a72) (w 0x1c00682a307a6 0xa8e28485391566 0xa8c31a84bf0cf9 0x38aa179c30105e6)))))))) (q (q (q (q (q (q (w 0x1c2c358866901a2 0x34629c86f709aa 0xe219ec8ff1141 0x345c06f83eb1816) (w 0x13a420e8613067a 0xcb406d8209040a 0x1c2c1d686a7065e 0x34415186351646)) (q (w 0x194c168841b0dc2 0x207451782f30c8e 0x211c42287cf0ec6 0x4641878b77109e) (w 0xa2c284830109d6 0x254c29c8081056a 0x298201cc34b0722 0x7bc4054209837e))) (q (q (w 0x131463680a504e2 0x36ac459820910de 0x23443c08d2b03b6 0x4443728119109e) (w 0x1b1428483011122 0x3252138c5390102 0x23041d682a381ca 0x1d8c0ed8dab1cae)) (q (w 0xe4427889f11ba 0x1424138811916ee 0x152201cc9530a72 0x1e7a179c8b51576) (w 0xeb419582051432 0x3946cc8cd91cae 0x1e043b1881d05e6 0x251c65b884f108e)))) (q (q (q (w 0x14241f883911126 0x14e404082b50d8a 0x2bb46e08d2e85e7 0x1e444bc82391452) (w 0xcf6142830106ee 0xe448f82f31285 0x14e4040833d12a6 0xb5201cc4eb0a12)) (q (w 0x1e4564805180a2 0xc047038653047a 0x3c01c84eb0b92 0x7401885390102) (w 0x237a01cc01d18a2 0x13c40568695145a 0x1c6438b822305aa 0x27645178d1706aa))) (q (q (w 0x213c42281110f9e 0x4645bb830f03c2 0x1b14284800f04e2 0x12e433f85fb0b92) (w 0x14e404086550602 0x234c66c8d5883c3 0x32dc42289d91606 0x78448f8893128a)) (q (w 0x3c2758953067a 0x19fc2fd85c90d8a 0x14e404086550972 0xe462885090602) (w 0x30e201cc031003a 0x1dfc10441e18ac6 0x29419788850f82 0xeb446482d501ca))))) (q (q (q (q (w 0x27dc47282831b56 0x320c218822303c2 0x44435e808107e2 0xc3114271861e) (w 0x8f403c8ac91a46 0x13ac13889b30bf6 0x20414289a90602 0x27dc2c14283926a)) (q (w 0x7842a684bf05e7 0x161c2188c431086 0x106c4d986e101a2 0xa0c323865305a2) (w 0xa2c4d4830107e2 0x20419e894d0222 0x142445484eb0a72 0x19c446440d1926a))) (q (q (w 0xe5e335858286d7 0x27dc4728d570506 0x124438588c90ce2 0x17240f788430dee) (w 0x22a418083f101a2 0x14e4040833d129a 0x34649a84eb0a12 0x19fc2fd82711365)) (q (w 0x253406884b90caa 0xc04275833d126a 0x20428488a91352 0x3c01c8c510a72) (w 0x32aa01cc031003a 0x3460b6800501e2 0x1a5c2c38cf506a9 0x6c274841d0b1e)))) (q (q (q (w 0x50c06d80e301ba 0x1e043e78111198a 0x2764423881d109e 0x1ad436286e5108a) (w 0x159472488b68037 0x46464a88d501ca 0x1b1465b884f0ec6 0x51e36e814684e3)) (q (w 0x22dc4ad842d14a6 0x25c581828389de 0x15342b288d50216 0xe6637b870f075a) (w 0x34dc46a8b0312b5 0xf7411c81630306 0xe6428e83a30522 0x18dc1d682711272))) (q (q (w 0x1bdc26a870b0e1e 0x276435a853909d6 0x17944908cb7108a 0x256a0c1c6c512b2) (w 0x19f42fd864711fe 0x1c2c37c8c8903de 0x60c5c78635097e 0x225465b8845145e)) (q (w 0x1b1429c85e50a12 0x350a0c1c92112b2 0x13402c804915be 0x3c419f87e104ea) (w 0x8e421584e901b6 0x46449c87d106e2 0x179435a810b0366 0x31b4439427192b2)))))) (q (q (w 0x1f821ccc1b1037e 0x24e43e88371142e 0x14740b483990036 0x188413888d50aca) (w 0x1bdc26a870b0e1e 0x2544128865f08b6 0xbb415a88fd116e 0x179429c83d71702)) (q (w 0x94c4ad401b92b2 0x7bc33e85fb0c8e 0x6c5c78635097e 0x1b1428488950bca) (w 0x2e0417689590d6a 0x1cac29c818307ae 0x37 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,16979337303),(11,1040433780048076967),(13,5132046385739881851265275906695255),(14,1139547061341192279),(15,515044718053547161499015979150),(24,1139547061341651031),(28,9335169526511074549847),(29,6937316980619277223369842771656711),(31,42041906543571971519595340261521432742),(33,71335183677961894102401192),(40,8781546492180361953415),(41,74357498236005667501695111),(47,2271892350030882077328316981223465),(48,42041297754332824606361729187105153044),(53,123158188204128),(59,13134604253569889935365),(60,1071984270166769830),(63,15385147562957692182545),(64,1139543211641413806),(65,2150158270771006118234128973406212),(75,36573216047056474777821209),(81,4422080338314966267830386014953607),(94,544759509646406076895413289100),(98,2393581855892118372950695221706774),(99,42041541457722319791396022831302385784),(101,4203848378555309454838403940040867106215108628),(104,4624934146725999063100081174708379),(107,116010960257179),(112,1139533865859792992),(117,19949194611137382822494212),(118,8412530502476195242009),(121,28412966809700322802835487),(122,76473450452716297100009568),(138,2109531547609123647395826059362312),(139,8052963399303364416781961356525572),(140,4464634540574930034719),(142,1744450650321683476025132579864580),(143,15089828501747556081668),(144,262472607989607468980878123028),(145,12618009843414642122777),(146,9297983259302731743356),(153,11363757363134139375652),(163,8892371083905859969193),(164,1085473625686319273),(165,1139543209829195933),(166,130307430326419),(167,299616552193177004301131112470),(168,299617156877492785292129910806),(171,11437481273091007356953),(173,10404382508832086253586),(174,389329884951174371177438964367626783047694),(175,1139543212245352635),(185,1004404982089474194),(195,12101532540045589946385),(205,9335183036758724542576),(207,67405731727066671241920652),(208,12617964804669589348377),(211,72845418376549429549342860),(218,9335183037310023884969),(222,5030453565829798722534009009807380),(226,76473745654667419888025768),(227,1261043631469543441),(229,1013416031648415897),(234,7121289988699581685929),(238,584376917884796147473245946020),(240,391851654179627039),(242,626470506366942352223598256297),(247,9335137996365679403184),(248,8892393620598848618670),(249,1139543210634780829),(250,5111776354931606614421562975297691),(260,1261023840260243473),(261,8053768216),(275,2393581855892118372950694416293910),(281,10846928735012546469894),(282,10847144917140509089798),(283,10847144912193109417990),(301,1062975421308764293),(306,76473745650163270504849576),(307,12618104422856248451091),(308,9261337508720391168169),(313,1544798997779505174),(321,31242418870284423376775712569248624295061060026390),(324,10921215642752396894216),(326,1860043276791988246),(327,11363649245956354228265),(328,12483674284),(332,136905774383158),(333,107598678058756990325727277),(334,9335174030107547598912),(335,126034501461787381667758092),(337,93091752492638501932867609),(338,8892393615649570152624),(339,8301967174510102921366),(351,11437512780695877312527),(352,59488916131983744046680402108340305926),(353,9335065917328211648672),(354,18135842833758628912242708),(356,128452426897000134244352014),(359,74357461319992923332534415),(364,1551065846160662847167981155030440282270755844323778174996),(365,14610330271413866733609),(366,1032518465439133596883513319444),(370,31133566489221897969254408),(377,5030594721826793179081673957441566),(378,1048253454226711510102863118545735276824829974),(381,106115355779217),(387,257510268550889640517135679496),(388,28412966809694825110355993),(405,1387141674136010772),(409,1139543212245614780),(410,66499000599473590939918484),(411,10330415389101976133654),(414,42041723984550146864193046085866168472),(423,1396149973036613654),(427,9187442420738211446838),(428,1116971880478351369),(429,11437512780696078565398),(432,9335101965916909641877),(433,101167352037526),(437,614065412020124007985779564569),(441,257522055762161382530610438152),(450,7221164283057914410594281110437989),(452,240188780588128432159266676761),(456,1491011),(459,72846599242925462586622112),(464,126035017979635242799349786),(467,138554573168781),(481,10330415389651463372805),(482,76473745654666870132220072),(483,9335137994715203707037),(490,136904768413877),(491,1139543211641315501),(492,9335174030108285902912),(495,1135011022027219100),(497,93696104744499372198453273),(505,9335174025160550686898),(506,10330469448789910536212),(518,1121531562716307637),(521,1121532109519233172),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,15436906723),(529,1459221259950268420),(533,125358017388676),(539,33249297426094277419196438),(540,18740379517029239962648584),(544,10920927384338228887560),(545,126458200121478),(547,11474338740137988890665),(549,4787215711312213245700121644335272),(550,76473450484232698465886397),(554,15053020595190753755202),(556,112709740839044),(558,6937351642939749948146845980237846),(559,113809252466820),(561,13909236883231651323929),(562,120406322233476),(563,4219246329085289787507094672441476),(564,1040432681274671254),(569,828761849185247365),(574,139101979844796),(575,11363649242107862130708),(576,68916889231285583149793437),(583,108203214755541699263078479),(584,139104999710877),(591,26297162157928486757777430),(603,122407871739043814562168848),(616,1801489334743490578),(620,1139531116677685405),(621,42041724001886446529679987660935053432),(627,9335137999663073304749),(631,1540282755446259734),(634,1697913690676453398),(635,1085497268139319472),(641,136901480063111),(642,9076798001593970114583),(646,12101532530699741241369),(649,126035128804232467466305562),(660,9335178533160573698252),(666,1139548159376588957),(670,107598678076772488547999780),(674,1607802660835196936),(677,1044961022799282309),(680,89464348038150891455676424),(684,1085473625686139025),(695,18135842811238431282331656),(698,76472675527315822027907241),(709,131957436039342),(714,292180146433332018682154631188),(717,76473745650163270504849577),(732,10367601624420723245078),(736,272378244514514763428024074265),(738,1612350795918647383),(741,76473745654667421699965096),(745,6937173413731375961323562964074583),(751,1080989266169765993),(753,23112760243073595027314238429391853998252954427412),(776,2150190453584401461496005454520324),(778,11363649242107861958661),(779,93696104699460626340372505),(780,32702415023542671729326757736682542253991788879876),(781,89464348029149190027550728),(782,2271892347914856037619194541916176),(786,3969998171224803875597914686909064761143640068),(787,13134644787616005505101),(789,13429734148748914294828),(790,37480832969660160073408558),(793,8892375604550803300525),(800,1080994217999302828),(801,1135039063399170237),(802,1135037413527748780),(807,13503521126143398363182),(812,131957436235982),(813,10367597138414624235545),(814,131407076245678),(817,100615985537171),(818,28136727825616887926635226990784628964939868045318),(824,3209981195944106106905),(825,328071584776953565476142705771496544174240),(826,1387199398966370324),(829,1108009767241474203),(837,28412966809682178847457300),(838,232759023736076107084845989908),(841,2029313002488157380616),(845,1121531563320213673),(857,2150098843603716468584700197396484),(865,19647000085756718019190792),(883,71939646596776409890603142),(894,138555311210682),(925,17613609726801645310645872814238875652),(932,51509734935509093791522631834990166022),(933,42041866001036893701632496304359989368),(934,1769950938648330244),(935,1787965337157812228),(936,1022569606016082725675769102377),(937,126033542186047456325828627),(938,1823994134176776196),(939,1842008532686258180),(940,7748447747163028619411),(941,277330607695589446404865884176),(942,113260906021007),(943,3800452665381587591190),(944,3383607),(945,3547445),(946,10920927384338228887577),(948,126034796807880082219761669),(949,2416911),(950,31435023104301719850500104),(951,3514641),(953,14942340130748496445506),(954,89464348038143194538647559),(955,42041886283446194863580072819173359644),(959,3514649),(960,3547417),(962,3416349),(965,3514655),(966,3547423),(967,3350817),(968,9335065917328345866399),(969,1139534413736378525),(971,3252519),(976,3481897),(978,3547433),(979,126035018231867610875183154),(981,1783483730447679532),(982,1819512527466643500),(983,120960709066900),(984,3252549),(985,762647537650246963435265237012),(986,881448370804924729784841445381),(990,89767096033440752204529702),(993,188023401308247),(994,12618469245764227489874),(996,3137847),(999,3547447),(1000,100617462030469),(1001,9335137994716478873769),(1004,10367592619970448998420),(1008,864771401797632064),(1009,10920940888539839889433),(1013,3481929),(1014,1932101420115869704),(1016,1134987379439861884),(1017,14610298737421724516418),(1018,1080944183911415920),(1019,963850593599782998),(1021,869298094457921684),(1023,1008886589873487968),(1024,1139540463197888669),(1027,3514711),(1030,9113723000093628866729),(1032,9335137994716076425385),(1033,1139543212245614811),(1034,609122116668419396535401037911),(1038,3416421),(1042,15237433991081509568537),(1044,3481959),(1047,107598382910851808959569961),(1049,9335174030110903541857),(1052,8458391268881293148950555974344745),(1053,138555109081185),(1055,419247152002633912475140212972383449022470),(1056,68915560935102388437680265),(1057,1117012568181407864),(1067,3416445),(1068,8560329705973257527462),(1069,1031430430090764457),(1070,136904701386921),(1071,106115557138606),(1072,1121528813870129335),(1082,11363757332347545362452),(1083,138553766912117),(1088,8892402629996791070865),(1099,8892393620597305114799),(1111,1693419987123232809),(1116,71335183677961894706487477),(1117,36574359943351278141587476),(1122,6004321182859828938078344638955526),(1126,9224493560170953719986),(1136,89464347790445215033270289),(1140,4888635188481643205669913334481065),(1141,34155954888290109269286934),(1142,544994935452770340),(1143,1085473625350774944),(1144,8449437547607555735699),(1145,124825649627337670324174870),(1146,103374594981762691779313686),(1148,13134545706772720951337),(1149,14942159953224739758086),(1150,16980025501),(1151,1612349146651205719),(1163,11363433064927097757716),(1176,76472970796820940098805928),(1181,1117020816129425449),(1182,983027758704023976657954193412),(1188,9261310487124506099878),(1199,76169447894176891979923510),(1204,1135032458745421929),(1208,139104060145821),(1210,869283249305419806),(1212,1139534413736378513),(1214,1116972980930379896),(1221,626464157919771213502658904214),(1228,14905446623357811671084),(1234,1135026966690889852),(1239,262474118076966323544475885574),(1244,74357498236005667501957255),(1246,402911604467305548626650698080924291088388),(1252,1540287703718486098),(1253,76473782579620832724099125),(1254,1107986675685302422),(1256,28412966809682178847457288),(1258,108313439240333),(1260,3383639),(1261,31133308234813112372609032),(1262,2547993),(1263,292172589650934328110566522900),(1264,287228385206301860954808418323),(1265,292182262238213470250569220113),(1266,1540282755446104086),(1268,93091568025196665124397081),(1269,11363568183911840456729),(1270,1044962122512277637),(1272,139104798736604),(1273,9297884160865784561694),(1274,108203214782563847118823494),(1275,9150310206077084893214),(1276,106115355779241),(1278,3800484194429417340950),(1279,11474397264393022095380),(1280,15385107004170954899476),(1282,42041297754332823351920070234126581768),(1284,139104060145843),(1285,262470492037476332793527459884),(1286,103366442524819),(1287,109413554888838),(1288,1085473625686335657),(1289,1139548159443738805),(1290,846777897163571333),(1292,881506399539414137165385465861),(1294,2150190453584585897409895756611588),(1295,3416373),(1296,139104395829436),(1298,8892402627246200119465),(1300,828762948495548566),(1301,1121531562716209321),(1302,13208364209916567371863),(1303,3383655),(1304,9335137996364538290345),(1305,139104798646460),(1308,84930433299070833855250452),(1310,626470203840285489743847989396),(1311,9335178533707510620334),(1312,1121496924677243028),(1313,139100905971886),(1314,115461875466333),(1316,1031424932129874068),(1318,1396163717401862163),(1319,76472675527315821960626326),(1320,11437512784544503603238),(1321,1139543211641258141),(1322,2695479),(1323,75566055071195379098968221),(1325,1013431976713658401),(1328,1261025489527685137),(1329,106114684551229),(1330,136905304703072),(1332,833265998501306502),(1333,138555176222816),(1334,8560320698774472663204),(1335,16913006713),(1337,3514697),(1338,869295894964723869),(1340,869298094524981415),(1342,869298093920936096),(1343,76171219038349435975631020),(1344,12101519014403300991001),(1346,10330613552982870114321),(1348,8412562077158187901096),(1349,1139516820879220900),(1350,2531609),(1352,4624934140076169162931527503552660),(1353,968374537145335958),(1354,108210298305266000844955695),(1355,12101532525202183102489),(1357,1085498367650930864),(1358,1391629878721413128),(1359,287234733948715503539032981512),(1360,10330307299411780313096),(1361,828761849185280148),(1363,14905446626656480772125),(1364,9150553435095270719608),(1365,1612345298226176038),(1366,9335097462319832473764),(1368,864776896871931929),(1370,1396146123605008409),(1371,15237433991081509568534),(1372,26297162157928486959104025),(1374,7121289990348714795153),(1375,3579060201952221798408),(1376,1126003273486491802),(1378,1337586683192967176),(1379,34153925476212827893211156),(1380,117661570228358),(1381,67705896988974545163960372),(1382,76473745654668519399465057),(1383,10920981424784978264089),(1385,10367592616121956859924),(1386,1526536185001327599602219347782563031227245151942655287316),(1387,9335183037310225391812),(1388,136905372393641),(1389,869295895300276369),(1392,12101573076290661130248),(1393,72845455265533977341075592),(1395,136355548995704),(1396,136905372786872),(1397,1121523316177813670),(1398,963857191877664901),(1399,1085497268072390852),(1400,136354542321750),(1401,864795044384989340),(1402,869298644079460476),(1403,106115557081245),(1404,245461851738200042720670403436917165293730155819507720),(1406,8301904129064263073949),(1407,257515709270439689015296950280),(1408,10330469431197724491796),(1409,1540287703248265241),(1410,33551491928950896100589612),(1411,139101174472878),(1412,1085473625417711773),(1413,869295895300268177),(1414,62871706577752443885592712),(1415,1135024764445753439),(1417,869295894897680544),(1418,8781442908838572581009),(1421,9076843046387409543207),(1422,1040432681274720431),(1423,1013432524658376880),(1424,138548666638360),(1425,139104060448956),(1426,846777897163235461),(1427,66497856896837421320347796),(1428,1139548160853319868),(1429,132504104681649),(1430,1080981565830127687),(1431,9076843046387410083975),(1432,1022420481855627428),(1433,1139543209829400736),(1434,12101573076290526912520),(1435,1022418282630906004),(1436,12101573076292473487368),(1438,76171218835661061310644348),(1440,8523224525002509566087),(1441,8449437547608159715461),(1442,9076874545743393079471),(1443,1130504673822154902),(1444,71939646596761015184359593),(1445,131954281226304),(1446,66497856797758229383905413),(1448,1013416031379914911),(1449,257522057164172478927826354196),(1450,4990002656452465079380205666230418),(1452,138550545686580),(1453,9076870068535266418886),(1454,138554572218433),(1455,8892199939423304261792),(1456,1130533264211607716),(1457,9335115476717939490980),(1460,125355601207437),(1461,76473671863186975331123381),(1462,76472970796818191319736488),(1463,14647012062339038109700),(1464,1139547059999326328),(1465,11437512783995016241190),(1466,1337586683192983560),(1467,1693419987324559413),(1468,626470203840285492492627058836),(1469,72846303820273214414905489),(1470,869298094457921700),(1472,1139531664151920812),(1473,108313439338637),(1474,107598678058758090038738980),(1475,131955757424726),(1477,9150589481488032718968),(1480,93696104843578564000686087),(1481,9076820502547864535190),(1482,136354877857879),(1483,11474113521671968333846),(1484,1013416031648415903),(1485,1261030437799796758),(1486,11437512780696078508057),(1487,125358017388685),(1488,7121289990348714778769),(1489,9150553421901131186296),(1491,9298127387684947132540),(1492,8892344059559182409887),(1493,9076798001593969074199),(1494,1013416031379914905),(1495,7121271974300132548756),(1498,869298644079050780),(1499,1139516820879220884),(1500,299617157098853680090240458774),(1501,1697874653382606856),(1502,299617157098853675141968347144),(1503,869298094457921712),(1504,869283245211238428),(1506,9335043399330074755220),(1507,12101532530699875459097),(1508,108312969494662),(1509,130307430326404),(1510,1040432131183337622),(1511,9335097462319832858797),(1512,206716307046453),(1513,968380035039142038),(1514,9297974246605583335548),(1516,257506036793989633953746812936),(1517,1013416031312748701),(1518,65893578449967793822720146),(1522,8892375605650314944687),(1523,981902380337037398),(1524,16644571233),(1525,10330568524683177787400),(1526,31435023095294520595759112),(1528,74357719596934553157623974),(1529,12101532542244747280389),(1530,72542670448852050279006224),(1531,106115154485405),(1532,1080983771162443888),(1533,846779546430898324),(1534,609136625549358428175966994566),(1535,138554572800097),(1536,614086269680406192556596240504),(1537,138555311235258),(1538,2941209),(1539,72845455265533977341075596),(1540,117660629868630),(1541,3456759802610970293228846808983953707041439748),(1542,7895918079571503816727),(1543,138554572218480),(1544,72845344589573134576918664),(1545,16913399929),(1546,101167352037399),(1547,101167350997015),(1548,1139548160853319900),(1549,1139516820879122592),(1550,136900472651816),(1552,1049447026616762533),(1553,68915560935102388437680260),(1554,120960977502356),(1555,131952670613609),(1556,11363716799951167463444),(1557,1085497268072390820),(1558,15237542081323005001750),(1559,1121531563320582328),(1560,1121526065091354820),(1562,1540287703718486038),(1563,11437481277489053745174),(1565,1121527164602982497),(1566,136904701681848),(1568,465525886210949823445525536671426419040260),(1569,272378244514564324466885181462),(1570,9335174030110769250488),(1573,1085497264380436561),(1574,34155991790799201516044296),(1575,12101573076290661195793),(1576,1139543209829376169),(1578,75264155684703894810968198),(1579,9224480049372071608498),(1580,53199193144132843315757192),(1581,66498668558093459783843974),(1582,10330415389651731947542),(1583,66498668580611457920770182),(1584,1139548704904274066),(1585,1044961022799282325),(1586,1693419988264067113),(1588,1135043461646909560),(1589,103367511432038389123325971),(1590,8892344075504718184593),(1591,8301967174510170071190),(1592,1396151622304178198),(1593,8043649714781443809426),(1594,1139540462862344349),(1597,76473007712836431771902100),(1598,4990047236500344320192460119933062),(1599,1540287703248683030),(1600,1139543212245655740),(1602,9187347846801680384148),(1604,132503634845865),(1607,8302034753246813757597),(1608,2393557084698662332589892580884502),(1609,131957436039345),(1610,11363739317949035880468),(1611,1013431975908999325),(1612,68010194790009567702106260),(1613,1022569303526504009374862876676),(1614,299612018352387025176547868697),(1616,1040432681274720422),(1617,10330568523584068886553),(1618,626468995062080380993931813032),(1620,76473745681695617137934504),(1623,93091567993669817861308421),(1624,1396180210076278806),(1625,99516138307731),(1626,131956831363177),(1627,1693419988264484917),(1629,15237433991081979469849),(1632,1121526065091354845),(1633,131956697145449),(1634,299617157098853675141968347156),(1636,8301899612812734611484),(1637,117659958976631),(1638,131957302001805),(1639,136353804632183),(1640,138003474841748),(1643,136354475253856),(1645,123155570991200),(1647,138553498476640),(1648,8892344075503711551645),(1649,126034501659974902867107860),(1651,12618104421206980812825),(1652,124809335308436),(1653,10330568530181138620424),(1654,16710811672),(1658,252559716987521837668862312452),(1661,8412679160296561352741),(1662,16107962433),(1663,1008926177124515936),(1664,262470492037476332790507159556),(1665,869298093987963025),(1667,8560118009301034123397),(1668,4464580473187864035348),(1669,8744747577974843482260),(1671,13503521126143398363185),(1672,138551350993009),(1673,990907379897245829),(1674,124807187751066),(1675,11437373172956055117849),(1676,1540278906819698713),(1677,10920940892388331913241),(1678,299616552193145448315199102996),(1679,107603142224867673034735652),(1680,1040437629077069993),(1682,89464348029142593159110664),(1683,67706967156864590407270454),(1685,9335065917328412975263),(1686,11437445230550093045801),(1689,10330316306611169271816),(1690,1008926177124515953),(1692,8892344075504718569632),(1693,12706380457591493892155633562024495367106007375488995385614356),(1694,89464975227449398050234376),(1698,1085473625686360224),(1699,609136019684324926777099436200),(1700,9150409306713055330424),(1701,1873554624288948232),(1702,886440028281417914968601043031),(1703,9335097462319832473769),(1704,74357830281905344559308966),(1705,9150598490336890331256),(1706,10330568524683647590420),(1707,9150598493085333971064),(1711,9150337241971252297848),(1712,9335137994716478775460),(1713,1139536614571491485),(1714,6936804533563708219540),(1715,12618469210577439219737),(1716,9335174025162362724533),(1717,76473819396604421326815390),(1718,5050929127934815293999836757803145),(1719,5030587289350263676379811615522936),(1720,74962182511230070920511590),(1722,9334903782244068171799),(1724,131956428742752),(1725,138554573062240),(1726,609139345669368582630597296297),(1729,9335065917328681336977),(1730,75264081888711604423147616),(1731,15975308257629519126553),(1732,292182262238136920602178723865),(1733,136904567087273),(1735,66499000473372251483439244),(1738,74961850249144416401670215),(1740,299616552193145460409961259033),(1741,9335043399330544558240),(1742,74357719596934552754970790),(1747,3984960646211910934569),(1748,9187487456185803374688),(1750,136901278040116),(1751,1139516820946149521),(1754,1391626030229389320),(1759,61662338081325388810788996),(1763,1107986124788383795),(1764,9335137994714264338609),(1767,999886538786586647),(1768,9335137996364538552496),(1772,626472017708684324443113619639),(1774,1085497268139057319),(1776,810742502202318983),(1777,71335183677961894102442152),(1779,626473529050466816413817823404),(1781,10330568516987066195975),(1782,8707894651363545030829),(1783,10367493555622657843225),(1784,93091568025196665124528169),(1785,1085491218207932573),(1786,10330568524684251570196),(1787,131956831232041),(1788,1261025489527668753),(1789,1261043631469527057),(1791,138000991568022),(1792,1950076232515371025),(1793,9334881263145949929620),(1796,139103456428220),(1797,5132046386646539218852523052072976),(1800,136902083346496),(1801,626465366845572765894836461593),(1802,136901412257846),(1803,139104060186781),(1804,8892375605649106927791),(1805,9335043399330544484497),(1807,1040433780786299047),(1808,126034981293335217824931860),(1809,8117414157133615865989),(1810,8301967166263765680273),(1814,12101573063096387575833),(1815,1130524462682316933),(1816,770073664034969126550227853332),(1818,10367462018330168565785),(1820,8892344075504718176401),(1821,1855500640340590600),(1822,8892344075504718160017),(1823,125908712800453),(1824,76473450461721295787974813),(1826,42041642852437665715288982679286169628),(1827,1139534413736157332),(1828,1139532766213562525),(1829,12618104422856517148694),(1830,1540295949854367766),(1832,11437512780696078639145),(1833,76473081517832622677876886),(1834,484604132219430635699125877775287202521129),(1836,11363649245956488470569),(1839,16644964449),(1841,299599625423736802445373915156),(1847,41209151092733423322472088401212596253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695053 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e25380a30885 0x256a0c1c443094d 0x4645818939144a 0x15a4250849b11aa) (w 0x1b1465b884513b2 0x42c141893884a7 0x158c08c8b031b32 0x1b1465b884513b2)) (q (w 0x3946fc887284e3 0x9c446a8cc903b2 0x1e041298d390362 0x142444a8cb7109e) (w 0x1ad436285391242 0x3402129c9590bca 0x107c01e815902aa 0x163c0cc81970842))) (q (q (w 0x310c3c6881d0e2e 0x6cc404880313fa 0x161c2b18b030216 0x8ec16a41558862) (w 0x15a405684a70886 0x17ec4ad815511aa 0x195433e867f0c42 0x2e0445b889505da)) (q (w 0x94c47e83d70a12 0x122429c84eb0bca 0x1ad44a8895d0972 0x6e00d872b12b2) (w 0x36c2748b9f0319 0x23244e5857f0d1a 0x116c37b84d50a32 0x15c40dc810b1b12)))) (q (q (q (w 0x22a4365853911ca 0x65e2a684eb0a12 0x4040888dff1299 0x161c21882d11886) (w 0x17242fd89b30cba 0x322433e86810c8e 0x18d425f870b0df2 0x14e42a681971aae)) (q (w 0x65e28488a91352 0x32ec4d981471299 0x27443bc842d0862 0x38f4442806919d6) (w 0x42c6c488c914a6 0x51e0dc856307d2 0x1c3c1d1863707b9 0x1bdc26a851d0e16))) (q (q (w 0x17ec32e42538a72 0x1be41488a3109ce 0x12fc591870b15e6 0x14e412988430c6a) (w 0x74c670884284a7 0x51c47282531c92 0x258c29c8935032e 0x65e28488a90d96)) (q (w 0x1e6403488fb0279 0xf8c00f8233110a 0x664344809b007a 0x1f3c3c0878d02aa) (w 0x27f462188090c96 0x26cc2c384311606 0x25ec12885c90bf6 0xfa446481c11376))))) (q (q (q (q (w 0x10c462142338216 0x26cc2c385cf04a7 0x8cc33f86470ca6 0x1c2c2bf857d0c42) (w 0x15c4085845b0dee 0x1b2c4b189a911ca 0x23f427585091152 0xf5c5c082ed056a)) (q (w 0x14e401c801b032e 0x9c62a6801d0062 0x310c0888d751299 0x191c4d985870862) (w 0x2c8c33e85c90bf6 0x355c31a84bf03de 0x22a44d4854d04e2 0xf5c5c082ed0a12))) (q (q (w 0x14e401c801b032e 0x1472138c01d0062 0x210c37b84d501a2 0x26cc2c3825281a3) (w 0x19f42e485fb0c8e 0x34431a84bf03de 0x26a447285630216 0x2e04176828b11fa)) (q (w 0x1db2068c53907ae 0x1d2c034894d0222 0x12a4262866f110a 0x4441f284388507) (w 0x1a41118239129a 0x7640ce888505aa 0x10c45a489b2833b 0xcec3394399885a)))) (q (q (q (w 0x173c11189b311d2 0x4441f282830872 0x1d2c034894d0732 0x160c636866f110a) (w 0xbb414584eb033a 0x20b2141c3d71702 0x28b444281111c02 0x7644a685870b9e)) (q (w 0x194c2c1874b1366 0xa0c323866b0cd2 0x135428e870b0e1e 0x14e41eb8b810dee) (w 0xa0e47e88c90382 0x10742438d130125 0x1a44158a73089e 0x22142c38431145a))) (q (q (w 0x1a9c32381d91366 0x19f42c185c90bf6 0x18d425f81ef0e16 0x9c406882831086) (w 0x23f41eb8b8105da 0x14e428488a9032e 0xc400d89631352 0xbd2068c039003a)) (q (w 0x26cc21889fd01e6 0xad4176867f0bf6 0x6e46c488c914a6 0x239428488a90216) (w 0x9442a685690942 0x258c4d4897b0a72 0x3ce36589350972 0x10c44e4871513e9)))))) (q (q (q (q (q (w 0x1f1403c41978b9e 0x26cc2fd865109b6 0xc3c4a68d4d032e 0x276451789eb065e) (w 0x37ec3bd8779143e 0x232444283b301ca 0x51c47281d303b2 0x3cc69c85091152)) (q (w 0x14e449a86bd0d96 0x6c06889631352 0x3ce00e80310072 0xf404e876b0581) (w 0x20a405983e30332 0x20140f587cf0f1a 0x8cc4fe86891012 0xfa408581551606))) (q (q (w 0x9442a6856911ca 0x122422b89bb12f6 0x258c46481c10972 0x161c5ca85c91152) (w 0xf62fd89b30862 0x118422b80a90145 0x1de438a88f2813b 0xa9a051c14313a2)) (q (w 0x674253844300aa 0x34e404e81eb015a 0x19f42fd8621007a 0xbb432a81c10cfe) (w 0x2e0446488a9056a 0x3cc47e83d70a12 0x258c4d4853909d6 0x12e401c801d0036)))) (q (q (q (w 0x204200dc03101a2 0x14e400d8c19036a 0x28b200dc01d0062 0x89a00ec9c90d2a) (w 0xdfc40640318222 0x1c9c4cd4039879a 0x6c007899d007b 0x2a61158030813b)) (q (w 0x34611584310061 0x39446381e316f1 0x3ce4d382dd01b6 0xdbc06d8df51295) (w 0x3cc4998931070a 0x213c4238781103a 0x269c45386b50dca 0x177c36285391232))) (q (q (w 0x274079c5090e4e 0x1c9c45341478036 0x6763958b4a82ab 0x39435b80cb196d) (w 0x231c4998c27056a 0x124450983ad160e 0x1b1429c86f70e1e 0x32e4db89771232)) (q (w 0xf3435286a70895 0x6e6591870b07a2 0x32c5fc8e3f0c72 0x14243938539114e) (w 0x27400d819d028e 0x6c079819c8197 0x34c0b840f3813a 0x15a405681ad0356))))) (q (q (q (q (w 0x24cc04b88e303b6 0xf341e08b07118e 0x51e23083ad07a6 0x4641ca8b9911c5) (w 0x7ae49986b70696 0x5040d881011315 0x391c46341ef828a 0x252c0f780db01ca)) (q (w 0x32dc427878103d6 0x309c35486c51266 0x246429c870f00da 0x2cb401841eb914e) (w 0x2f120f7c4eb0456 0x14e438786a718f6 0x92421e85c6844f 0xdbc6a342338cae))) (q (q (w 0x8cc4d881ef1296 0x89c07e80f108be 0x1be41488c2703d6 0x382431d869d0d52) (w 0x229c0a38b230e1e 0x14e428486c51232 0x32c079819d0e4e 0x24ca065c09d0036)) (q (w 0x3402079c8c70546 0x1e4447141eb899a 0x24cc4a58d9903df 0xf4c0794271918e) (w 0xa0e0ed8d9b075a 0x1d8c393811911c6 0xc9c35b8cb7109e 0x14240aa86c50a72)))) (q (q (q (w 0xa8e00d809d0196 0xdfc08c8d2b11c5 0x1c9c4d389330d6a 0x6c04e80cb0546) (w 0x252c5ed82708547 0x9c619386b70e4e 0x2d1c5b580f116a9 0x284c18c8bb70f22)) (q (w 0x24cc4a583cd06fe 0x14e415182710e4e 0x32c275850902aa 0x6c661801b013a) (w 0x84c35483408547 0xa9e1e6837f1426 0x213c47187630505 0x1adc65b82710232))) (q (q (w 0x55436287271266 0xa8c153801b0a12 0x46604e85390196 0x2fac38c844909dd) (w 0x1d844ec877f1a2e 0x3cc07287b90f82 0x24cc1d683d3118e 0xa8c15381190e4e)) (q (w 0x14240aa81110a72 0x3ce00d809d0196 0x2c8c38786390335 0x25c0f7419b8a72) (w 0xf4c07988c71296 0x1c9c499819b075a 0x14240aa82a3054e 0x32c04e85390036))))))) (q (q (q (q (q (q (w 0x195c11e85be81e7 0x330c31d8291196a 0x1c3c704869d0df2 0x172439381471646) (w 0x3cc28481550232 0x32c04e85390036 0x9da065c01b033a 0x33407f40f3867e)) (q (w 0x34636980d08233 0x23ac4d9860f0b79 0x22a408889a91236 0x1a9434e89c30a12) (w 0x23941f7849b0942 0x14a437b88430ad2 0x32c04e85390036 0x7543208b22828f))) (q (q (w 0x14e429486a9079a 0x26cc1348b1e82ab 0x1f3c431871d0c92 0x27e40aa89351a2e) (w 0x126c47283ef028e 0x1b2c2a685690942 0x1cbc4b185091152 0x210c37c86ed1386)) (q (w 0x14e400d85290dee 0x23220a3c0cb013a 0xe54030879301ca 0x246c454834b126a) (w 0x160c24b85bc8337 0x6f44be89f7087a 0x2f1406d80fd01e2 0x232459186410556)))) (q (q (q (w 0x26cc0cd88fd079a 0x258c48d860f01a2 0x210c352869d1352 0x22a429c85290dee) (w 0x94c6c3882c837b 0x7562c386490b8a 0x124c17941ef8222 0x195c46485c70ce2)) (q (w 0xf4458383d3002e 0x124c134427192c6 0x9a62058583092e 0xa0e0f1836b13ed) (w 0x7bc4d9827104d2 0x6f44fc8155126a 0x1be437b8843028e 0x3c294869d0d4a))) (q (q (w 0x142445489a90a72 0x2744e1872f12c6 0x16fa0a3c0cb0036 0xa4453e84071926) (w 0x382434e86f90c7e 0xf3450989b31646 0x14e4307819b01a2 0x115c28488a91352)) (q (w 0x5020aac91b03b6 0x1f0464d877f00ca 0x2324072832f0f72 0xc3c08883ad07a6) (w 0x1af40f78d9b037b 0x55412882c3126a 0x14e42a6857103b6 0x258c28488a91352))))) (q (q (q (q (w 0x6c04e89c30e5e 0x116c22b80cb09d6 0x6cc71d4269828e 0x158c1f788c91976) (w 0x66c03688e511fa 0x4444d4853902aa 0x55648d85091152 0x3940cdc9ff1a2d)) (q (w 0xf4c0de88c90e32 0x160a0dec30f075a 0x6f459184790506 0x26a400786bd03de) (w 0x55412885091152 0x258c0a3853904d2 0x27406589c30e5e 0xdfc2ba41bd8036))) (q (q (w 0x5540de8935079a 0x1cbc4b18539028e 0x32c00d809d1386 0x9843338bc6828f) (w 0x20b441587a514e6 0x55603685c50862 0x36c0728e471191 0x14e410081550bc6)) (q (w 0x142445481471352 0x6c4e1872f12c6 0x6f6065891b013a 0x6f449a836f1261) (w 0x1cbc4b1809d0a72 0x51c4a6801b1386 0x108459a41bd8196 0x20744ec87eb0c4a)))) (q (q (q (w 0x1dec3bc877d085e 0x24d4072813d15fe 0x12d462689b31a42 0x22142b1810b00d2) (w 0x6c40f489f71192 0x3c0de8c1b17b6 0x26a436589bb12f6 0x1cbc4b185091152)) (q (w 0x253400d809d1386 0x1d220a3c0cb028e 0x1c641f5832b04ce 0x2e441d68a1f13b2) (w 0x10143bd87791a2e 0x3944fb8df51c62 0xe543c988c90ce2 0x25ec007834b061e))) (q (q (w 0x142445486cb1376 0x6c4e1872f12c6 0x32c49a891b013a 0x1e6c14485a4837b) (w 0x23cc20e85850cce 0x42c4ed8253189a 0x1b42a68d5711ca 0x7be21886491236)) (q (w 0x126458380a50991 0x313408081ad149e 0x27dc47285830952 0x2742129c9631386) (w 0x158c0858c4d14b6 0x10c430681ef04a6 0x51c29c800f0b56 0x1cbc28488a900da)))))) (q (q (q (q (q (w 0x246c00d809d1386 0x387c6b541ef8196 0x2c8c387863b0df2 0x39bc46442538a72) (w 0x239412983ad07a6 0x1b2c275854d1aae 0x91c32b85d284a7 0x1be437b82911086)) (q (w 0x2c8c387863b0d52 0x39bc3bc83ad13b2 0x162445485391946 0x8cc42142698ac6) (w 0x3bc07c86f712fa 0x14e42488e471ac6 0x3672077c6dd0b12 0xd7c264830b059a))) (q (q (w 0x101470d84070c76 0x162429c8b231ca6 0x25e426442718dba 0x5c4358846106ba) (w 0x6b406b80d318c2 0x2c1c1e082cf0356 0x27dc472858304e2 0x94c07788c904d2)) (q (w 0x7bc4d985890dba 0x13ac49a81bd129a 0x51c3658539001e 0x270c39789630a12) (w 0x35e065801b013a 0x26cc06881ef1299 0x18ec42182910466 0x1be437b80fd12fa)))) (q (q (q (w 0x3c45918e090d3a 0x35c1e68a13044e 0x142445481470a72 0x6c4e1872f12c6) (w 0x35e065891b013a 0x35c31c84250371 0x1cbc4b1809d0a72 0x51c065801b1386)) (q (w 0x2c1c32c8b1481af 0x221417f8d830976 0x160c2548c4d00d2 0x88c4fb88e51aae) (w 0x192421885c103c2 0x258c4e185390b56 0x2522077c111061e 0xf4c2488d6314fa))) (q (q (w 0x784464842d03c6 0x6e62c485390ce2 0x2944be806f0171 0x1bdc26a851d02d2) (w 0xb5205cc8430992 0x2e605c80ad092e 0xf4c1fd823d0132 0x34ac2c18d9b160e)) (q (w 0x6e44fb88e51aae 0x16242fb89ed1a9e 0x142445480ef1366 0x14e44b182a7126a) (w 0x2bfc6268d9481df 0x42c0728069096a 0x7a44fb88c9110a 0x258c60d8bdb0362))))) (q (q (q (q (w 0x9bc69588e4837b 0x1a9446485a10ce2 0x1094385880116c6 0x6f44a680ef0c72) (w 0x22a406b82a7126a 0x27429c800f0a12 0x6c4e1872f12c6 0x160a06bc1470196)) (q (w 0x14e404c8d570172 0x18e421285a08173 0xf4c1fd823d0172 0x23946958d9b160e) (w 0x2f3c4a681b913ee 0x16244f680c7126a 0x246c4d989a9054e 0x17bc2ea85e11152))) (q (q (w 0x270c29c84eb0a12 0x1cbc06b85c912c6 0x6c04e80cb1386 0x394502401b801e) (w 0x6c41e9806d117e 0x142c5998403113a 0x243c04082f106f6 0x36c0728776813b)) (q (w 0xe3c44e80610173 0x250402f899515d2 0x243c1e28929013a 0x197c1f88993132e) (w 0xc4111803e80bf 0x1a6c4ca869d0862 0x21746b48941113a 0x181456c850b071a)))) (q (q (q (w 0x6c04082f100be 0x64202fc6cb001e 0xac51e809d97ba 0x22fc21583d3000a) (w 0x1a9c06d80e509d2 0x31e29486f70df2 0x55406380611a75 0x243c13289290402)) (q (w 0x22744cd83f11326 0x3c00d805f0a16 0x345c38c8c42818f 0x8e458340cb8222) (w 0x32c4a0840306ca 0x1714218882d0f9e 0x24a44ca85870c92 0x166c1c6885d13f2))) (q (q (w 0x1be4285889d018e 0x266c294869d0d52 0x3c4c9801b00be 0x124423e8cd0818f) (w 0x36c07288bf07a6 0x142c44e806101af 0x6c48782651252 0x186007899300be)) (q (w 0x1f3c28580cb1139 0x19242e28431105a 0x217449489950b0e 0x266c00d80610b36) (w 0x3c4c980c700be 0x16ac06b8d3a80c3 0x243c13286091252 0x22741bd86eb07e2)))))))) (q (q (q (q (q (q (q (w 0x32e4a086d90a16 0x236c6d78c4f10f5 0x20ac53988071606 0x21744ca85c50862) (w 0x142c44e80cb01af 0x266c030894106f6 0x264c00d80c700be 0x142c00d405f801e)) (q (w 0xc1c115899480c3 0x24a41c9820115d2 0x359a063c90f0696 0x194c1a980790d32) (w 0x26543b089d90bf2 0x50c111822b0ef2 0x2e0445f81c1022a 0x1b406388fd07ae))) (q (q (w 0xf94030889d0222 0x264c00d890f19fa 0x31e369800f12ae 0x10c447f871509dd) (w 0x1f3440387cb1052 0x2e41fa832e8197 0x287c3bf80cb132a 0xc3c68b87c70f9a)) (q (w 0xd2c00d89290d7a 0xf94007889d0222 0x88c07984e88173 0x11cc21880310856) (w 0x1a8c17689950e1e 0x2e04574869d0d42 0x2e41c383d71456 0x255c36989930c0a)))) (q (q (q (w 0x17c063850b113a 0x65a018c00f0036 0x2764517828f0d32 0xeb4411881b0ec6) (w 0x3c385870f1caa 0x31e2c386bd0d96 0x2f1c47f82d71895 0x1e743f3882704c2)) (q (w 0x1b41d687051072 0x32e35384310402 0x65c06d869908fd 0x1d8c4ec8a2f09d2) (w 0x2a7c411881b083a 0x32c38986211caa 0x161c21880c70d4e 0x1af4365806d001e))) (q (q (w 0x20e420e8d4a818f 0x1e43558ce9085a 0x294c720865317ca 0x36c07283ad117e) (w 0x26542fc82d91bb2 0x1b643718929018e 0x243c285889d00da 0x33f4018894115b2)) (q (w 0x6c4c9805f12ae 0x10c405140cb801e 0x27340e089950202 0xf541ba88bf0bf2) (w 0x1b406580a391fa 0x1b64487850b113a 0x33f4018894115b2 0x3c02f89570036))))) (q (q (q (q (w 0x26542fc8d508063 0x70421c82230456 0x23f41eb8b81117e 0x6c1f280b90222) (w 0x3c030889d00da 0x3941718e0a8197 0x17e416c8ceb04c2 0x20e44ca877b0f3a)) (q (w 0x1b8c4948201018e 0x1c4c1d686a70036 0x2504030889d00da 0x1a74352890f0196) (w 0x255c01886350e16 0x28c007899300be 0x243c03680cb1282 0x18444e86a50036))) (q (q (w 0xc431a870b0d3a 0x3c4c9805f12ae 0x250451580b88147 0x1840518ad90c0a) (w 0x6c31a870b0d3a 0x3c02f89571326 0x38d409f40318062 0x28e08881c101ca)) (q (w 0x17c4ab803119f9 0x2b4c6fa4031801e 0x1af4187820101ca 0x243c14e805f9252) (w 0xc3c11180c4818f 0x10c41f98929007e 0x1a6c4ca869d0d46 0xe3442e86050602)))) (q (q (q (w 0x142c44e8111018e 0xfe4ab89930da6 0x8b43bd87690e99 0x3944f082e5028a) (w 0x24a44ca86bd0402 0x2ba40d8889d00da 0x2ccc285890f053a 0xfc4a08ad906f6)) (q (w 0x1bfc4ab874710ca 0x264c4b5801b0dc6 0xd4a01fc65f001e 0x1a64266841f1416) (w 0x1e421681a11502 0x1fac2fc86510c36 0x26543b089d90f42 0x88c11587790efa))) (q (q (w 0x6c03681150286 0x1b4c244899712d6 0x3c030889d0222 0x22740518928818b) (w 0x225a063c00f00c2 0x104c701870905da 0x31c1c38a2b09c6 0x704062890f0c0a)) (q (w 0x38400d8061113a 0x1860078547117e 0x3160e082010d85 0x106c1a187070d61) (w 0xc642fc84e309ba 0x31449483d506ea 0x142c487889d00da 0x1844a08ad90db2)))))) (q (q (q (q (q (w 0x22fc4c9801b007e 0x17a01fc00f0a8e 0x17e4c9890f04ca 0x166c4ca81d51251) (w 0x6c088805f10ba 0x17e007899b1326 0x243c30485ab15a9 0xdec36c86eb1336)) (q (w 0x39406b89291282 0x384c2718bb71252 0x227402f894106f6 0x22fc4c9801b0a16) (w 0xc401f899b0a8e 0x33f44ab405f801e 0x3c018803f00be 0x35a41c685ca8063))) (q (q (w 0x71201fc5ff188a 0x794594405f853a 0xfc070805f036a 0xfe2ff862f12ae) (w 0xccc2e586a51171 0x17fc3178c19188a 0x16a40fb86c280bf 0x227427081c100da)) (q (w 0x17fc31789290a16 0x151c45f890f007e 0x33044ca406180be 0x1b408881150456) (w 0xf5444e89410382 0x151c45f80610a16 0x17fc317890f00be 0x3c00d8031007e)))) (q (q (q (w 0x1f4c34f8a2a80c3 0x227445f80a31252 0x3d42858941078e 0x17fc01f806115b2) (w 0x186018800f0036 0x2652062c50b1139 0xd54111822b15f2 0x1de43be87610fd6)) (q (w 0x1b4c48786e309d6 0x3612063c929061e 0x158c0f0875f085a 0x29f435384e91c8a) (w 0xf4c70b84911ac6 0x36c07281b1117e 0x4440638df50286 0x24a4487806d0b1a))) (q (q (w 0x36bc08588da8197 0x12d4330887b11e6 0x1de43be87eb178e 0x384c0a240d78862) (w 0x1aa41b240ef81ca 0xf4c2488d6314f2 0x36a406b80ef117e 0x32c4a086d906f6)) (q (w 0x266c062890f00da 0x6c018858d00c2 0x37d2065c00f1252 0x243c0368111018e) (w 0x36a406b80ee818f 0x394063894106f6 0x1b40658547117e 0x163400d8929018a))))) (q (q (q (q (w 0x243c030899b0062 0x1b3c05440c7801e 0x2b2c1b083d48153 0x10c405489411a4e) (w 0xf341c1889d1b52 0x243c06383270a16 0xc42c6801b0dfe 0x1022054c00f12ae)) (q (w 0x236c43d81d705fe 0x22fc33887790412 0x1244494864911e6 0x1a7401c84310222) (w 0x1bac6d48941113a 0x180c1c68d8b0a16 0x163400d89570152 0x3c030899b0062))) (q (q (w 0x255a018c06119fa 0x142c1c389410172 0x243c56c8ae9071a 0x173c2f4899b132a) (w 0xc400d800f0bc2 0x18bc660805e8073 0x17742f789951336 0x17546d4405f921e)) (q (w 0x255c01f838d1336 0x3d201fc99300be 0x18602f8cfd078e 0x28ac67e869f1ac1) (w 0x22fc05189290426 0x142c44e803f00c2 0x264c02f8d8b1282 0x172400d800f0072)))) (q (q (q (w 0x1754489400f8062 0x3a018cdf71232 0x31fa007c01b0a0e 0x10b422e401b8d32) (w 0x1de403c876113b2 0x1b4c21c81430446 0xf5c5c040398222 0x17e2ee80d0807f)) (q (w 0x7e05f82ad003d 0x306419986a51949 0x104427640618c5e 0x92c65040a3881e) (w 0x24f408981168153 0x31e031811e8173 0x1022065caa7065d 0x3a450c40d18362))) (q (q (w 0x3a60888c5c81af 0x3be07380df0ead 0x3ce23c84750b41 0x276455b85ad09dd) (w 0x44e2188a9681eb 0x31c208acded0895 0x4ac1b641178222 0x4ae0728cc4823f)) (q (w 0x31aa0a3c06517e5 0xd342da4155899e 0x50a0cbca2f11e6 0x6e608581b58366) (w 0x2af20dec2e711c1 0x92c08f41c585fe 0xfe145803e823f 0x9e20eac21b04b5))))))) (q (q (q (q (q (q (w 0x3f45a141ef859a 0x8b627d8996844f 0x1b92119c507132d 0x1ca411642539776) (w 0x2d6a116c4fd1376 0x8b44c4425b8ca2 0x9961bd8366845b 0x18aa134c2250e75)) (q (w 0x1a54276427188e2 0x2e72141c48f091a 0xef459542898d9a 0x331214ec40516a2) (w 0x333c49f82a38212 0x1b0412942a78dc6 0xb0e00789548583 0x29cc0a18bab08a1))) (q (q (w 0xb36427884d0f02 0x124416cc72b0585 0x28a2171c6f709f6 0x1b448682ed86ee) (w 0x17ac35f82a704a6 0x30642cb898d0d62 0x35406784e91796 0x5b40d9800501a6)) (q (w 0xabc14888bd11b2 0x33e38783a30e16 0xdc032830f0239 0x1adc66282531176) (w 0x263460c8984806f 0x4762f585e501ab 0x6b403681010281 0x21e43c880a5121a)))) (q (q (q (w 0xc3c0df8781127e 0x32dc45d8037109e 0x6540ed86c1023a 0xabc14883dd019e) (w 0x1c2c28e83ad0746 0x135407286b70e1e 0x259c45e889b124e 0x3c171852d0dee)) (q (w 0xdc50982d8806f 0x142427d852d0dee 0x33e02b836c806f 0x5b631b83d10e25) (w 0x47635b811d0581 0x263a153c2e7158d 0x1a408e82c18a0e 0x22f443c889b01ca))) (q (q (w 0x13ec2968a13124e 0x79c0f481b10dee 0x1b2c0858594823b 0xb8e35b8d9885b3) (w 0x199208ec00f0239 0x16c3b1870f075a 0x259c3728253109e 0x284c49386b701ca)) (q (w 0x17b42f380d480b7 0x23640d9805a81ab 0x1b0406a80370aca 0xde41bd889b131e) (w 0x243437b822d0a5a 0x263201bc4fb1836 0xdc599805b8e4e 0x13ec45e82c109f6))))) (q (q (q (q (w 0x1bdc248800f023a 0x314419e8080806f 0x28cc1b240d58a72 0x100c6e4830b14f2) (w 0x2a2c18c83cd042e 0x24c208ec36f12f2 0x4761b7811d0a72 0x1e7409d8c1704b9)) (q (w 0x3940df82dd0ef6 0x1e4c4c788bd0bce 0x33ec29c850700ce 0x226c4868879130a) (w 0x47400784fb124e 0x391c45e422d92f2 0x2f42173c0db01ca 0x179c17382dd108e))) (q (q (w 0x226c4868985131e 0xdec29c84fb124e 0x110415b826085bb 0x8b215bc20100da) (w 0x8b6007811d05ba 0x94c0d88d3900b5 0x243429c85f100da 0x21e41e98e1a85bb)) (q (w 0x94c0d981b7117a 0x1adc29c857f0d82 0x226c173850715e2 0x13ec2b488d9124e) (w 0x17b4030898c85e7 0xb72030c90d0b92 0xb9c35b86c105e6 0x141c5788061124e)))) (q (q (q (w 0x13ec44d890d00da 0x1a9c08a40618a72 0x18e43858b230d4a 0x13ec0308e3f17ce) (w 0xdc08e822d0a72 0x35402d4037801e 0x141c007898f006e 0x127433e403789f6)) (q (w 0x356317898480c3 0x4562c48e1f0b8d 0x261208ec0671a65 0x8b6486898f0bce) (w 0x20ea01bc509006d 0x4a420a42dd801e 0x4c09f42e78262 0x81c2c840138286))) (q (q (w 0xbce0f480c0840f 0x1b542c485f50b79 0xc1e1dc8df085eb 0xc2e10d8b370a95) (w 0x2cba19dc5f50b49 0xc7c595433d9726 0xd363238c42867f 0x31fa0cdc30f0335)) (q (w 0x1de450f89d913d6 0xd760728b010ef6 0xd861bf885f1ac9 0xc044fc885b0c0d) (w 0x9ee1bf827504f6 0x30aa1b3c00f124d 0x10d42da436b8c5e 0x20aa1bcc6d10462)))))) (q (q (q (q (q (w 0x13ba1c2c4b50fda 0xf4c23e4393885e 0xe8e54a8c0a8733 0xece36f812f06d9) (w 0x162a1e2c72712f9 0xb462e185bd05a2 0xf1e18c885f1909 0x34d21e8c50719fd)) (q (w 0x119422c845f0a02 0x1ce41e843c5878a 0x3c3f887331086 0x116422f83c517ce) (w 0x192451643d188ca 0x32cc26b867a87bb 0xf8e00789c687c3 0x8fc13a43e78e4a))) (q (q (w 0x3c63443e986e2 0xfd606f874c87e7 0xe445268d1701d5 0x2dd413040eb8696) (w 0x154c21789d084c3 0xfe621d825a87ef 0xa1415082ab03e1 0x1b641bd8c2e83e3)) (q (w 0x8c42dc814287fb 0x1b42a8423180ba 0x14e0298bfc87ff 0x2d4a207c06d04a5) (w 0x1b40dc44118b0e 0x107e2c488588837 0x10f607283bb0655 0x9a2221c6e70cfd)))) (q (q (q (w 0x14ac61244498762 0x11762f88d1a8897 0x108a230c2a91705 0x804208442388da) (w 0xcee2c4833a8823 0x7aa237c56b1c7d 0x164c3d38203099e 0x180434041eb903a)) (q (w 0x2c6c27742038c62 0x11ce08889d9104a 0xd9a058c2d30161 0x3742169c93709fa) (w 0xc07f44758986 0xd9e1b38b5881ff 0x11e633b82f10cb9 0x101a246c3050811))) (q (q (w 0xc54134448f95ee 0xcfe19f840284d3 0xb4a23cc4790d01 0x29fa169c9350e46) (w 0x125e57b83cf0ca6 0x74420282f115ed 0x15c534449994ea 0x36b202bc5bd0b7e)) (q (w 0x3722169c93505a6 0xfe224dc2f1160e 0x18c457743f98db6 0x1b7c27c44a79c7e) (w 0x129405844c9825e 0x19402e874e8163 0x133e394892880bb 0xbbc0eb80a5003d))))) (q (q (q (q (w 0xbbe1828d02803f 0x2621fcc5f307f1 0x4a41b44099855a 0x220226dc6df0642) (w 0x133c49a44dd860a 0x13962998a56899f 0x363a07fc00901fd 0x72453044e78a66)) (q (w 0x13f427d84ce89db 0x140621487ae899f 0xa0a1fac0e707e9 0x1d740d242838916) (w 0x122e18f816106da 0x14a644d80e51179 0x15944d24549924e 0x154e0078b5c8aa3))) (q (q (w 0x2262138089090d 0xc641a1835f0eb1 0x15c60948ac886bf 0x21642df836d093a) (w 0x1b742c483190012 0x15d4078835e8aeb 0x135c358867b074a 0xd7e18c85890dba)) (q (w 0x168c15780f1068d 0x16241238291042e 0xdb21d2c35f0632 0x1b741d28319019a) (w 0x168c1578346819b 0x15c45e64575842e 0x127406685750522 0xd7c1d288590b7e)))) (q (q (q (w 0xc642c486dd0012 0xd7e02a836c819b 0x1b7418c85bb1592 0x1c7c4be43a58ca2) (w 0x92c10d87f10ae3 0x16942a584148aeb 0x18bc1ea85748afb 0xe942e1824b0afa)) (q (w 0x168436e8589019a 0x170c125857d1792 0x1b740668589074a 0x105c10d857c874b) (w 0x16242df85bd0496 0x1fd22bac6dd019a 0x15f410d83d187a2 0x92c1af88588aff))) (q (q (w 0x33418c85890afe 0xd7e2ba83a50dba 0x379c3f883d50ae1 0x15f42bf821b042e) (w 0xd7c26986b1019a 0x33636e85890632 0x33436e843f1371 0x3282066c58906be)) (q (w 0x25521afc31906de 0x270a1d2c98f0e82 0x3342f985f50aa6 0x16dc1af898d12c2) (w 0xfca2a9c0cd0be6 0x16dc1af85f50e82 0xe942a980cd0be6 0x3342db835f0bea))))))))) (q (q (q (q (q (q (q (q (w 0xb0c68843a58aa6 0xd7c2a983a512c6 0xb0e06685b70bea 0x75428b8483000d) (w 0x4a4549435f8a02 0x283c358835f082e 0xb0c21f843b09a6 0xc642c486dd0b6e)) (q (w 0x150c37e42c3819a 0x146c269842509d2 0xf6c31d897086bf 0x15b408a86fd02de) (w 0x146c1af800d0942 0x4a465983e109f2 0xc6426986b10586 0x1fd2094c6dd0b12))) (q (q (w 0x120c321416f878a 0x7541a3870306bf 0x2a4a1d2c5010436 0xe921e2c1310496) (w 0x3c409443a581fa 0x1ac41e283a502de 0xc642c486dd09a6 0x452094c0cd0be6)) (q (w 0x2a8c1de885f168a 0xc6436e836f0ff6 0xfcc4c741158586 0x4540cec19d02df) (w 0x17d42f980f1022b 0x47a161c129019a 0x3f408a411f8dba 0x4a406685f30bea)))) (q (q (q (w 0x34445ae8960822b 0xc641b780a8874b 0xb0c08a83d1033a 0x3342fa85f30252) (w 0x3361d28c688153 0x168208ac1311681 0x39455041299c7e 0x4c02280ea8263)) (q (w 0x4442318d55069e 0x3ae42787810f9e 0x67629585371085 0x27b2070c53901c1) (w 0x76471242c38bee 0x99e3698266874b 0x992185c0fd0615 0x17cc12d42658db2))) (q (q (w 0xf1626a84e484b7 0x44a183c6bb060d 0x17541ee41138bba 0xf6e325843687a3) (w 0xffa141c6cf0505 0x174420843dd8bba 0xfce051893c87c3 0x5421ffc5d51899)) (q (w 0x1af450c41518da2 0x28e05180b88823 0x65a05cc6b70255 0x1af406b412b8da2) (w 0x65e086823081af 0x2b02118c5d91369 0x59637d8af702ca 0x105e2b98bc10b05))))) (q (q (q (q (w 0x271221bc5db1369 0x17c448e443f8bd6 0x145e1b7836489cb 0x154e002800900e9) (w 0x112c0b88c7317f5 0x1aec1dd89e88897 0xe741cd83528ae3 0x18bc5b08b288737)) (q (w 0x15d61bd8b08873b 0x7122bec00f130d 0x3c46541c586fe 0x163e007891c8aff) (w 0x34922c9c069110d 0x70446545958bd2 0x14ac29b89a48b2f 0x16b627e89908b37))) (q (q (w 0x1472132c10104c9 0x9da0b1c1630a5e 0xdfc109885b13f2 0x21dc10989368a5f) (w 0x1ca44cf45b38d6e 0x24dc300852e8b6f 0x25922dcc6b710ee 0x7a428745bb8e56)) (q (w 0x1b7c17f86e30812 0x271c2dd813706ca 0x2ff22e0c3650db2 0x1a1c61645c59592) (w 0x13c434386e48b8f 0x1e22e8c9d9109a 0x1462f9824900a2 0x2712124c5090b6d)))) (q (q (q (w 0x2cf44e245d38d02 0x142c4e345db8e7e 0x2bd45be42498492 0x1fc402483e88bbf) (w 0x155427842ed85da 0x5121f4c6870d06 0x1912063c13f018e 0xb4a158c2b1090a)) (q (w 0x17c45e342d38dc6 0x178e08584ee8bc3 0xb4c49a84cf06cd 0x80e25f820285a7) (w 0xd9e03481b71779 0x1f3c4228c371049 0xeaa267c111109e 0x2a2459545e78df6))) (q (q (w 0x17b618083cd0936 0x263a303c33316d9 0x17344c3460b8a16 0x183e39189828b9b) (w 0x204a309c85f05a5 0x80c0f28be70a5a 0xf04595862f0c02 0xc9c284854883cb)) (q (w 0x7942f289848407 0x7942f8890c83cb 0x325450f88470dca 0x1adc1d683d30406) (w 0x32040f2c037127e 0x186e66884908a5b 0x2004310882f083a 0x11fc06d82030a82)))))) (q (q (q (q (q (w 0x213c4238763103a 0x14b44c2822d115e 0x24fc18786e3121a 0xc042034203806e) (w 0x35120f2c1e50406 0xb4c1e68539007e 0x25544c1899103ca 0x1b0439587290e3e)) (q (w 0x35f42e641e580b6 0xfc34e8985045a 0x284c1998e0907ae 0xfe2e486e3079a) (w 0xfc1698b970511 0x236408481e3117a 0x7940f3889b03b6 0xfe29c8037127e))) (q (q (w 0xd9a05cc1090171 0xf3419989850d6a 0x22f40d880b905a6 0x332c0f4887903c6) (w 0x226c0ed88d90212 0xdc49f81e503ce 0x260a01fc03f0a72 0xfe02d803f0e52)) (q (w 0x7f416f807d053d 0x16e40e86290536 0x1f601f871f1321 0x2e603e872b12a9) (w 0xbb20f2c3cd05a5 0x29243e885df01e2 0xd3a0f3c85b13f2 0x44411188250e32)))) (q (q (q (w 0x7f642787cf108a 0x7f429786011825 0x1b1437282491156 0x3c447841fd801e) (w 0x14bc13f804b0fe2 0x27e40fe85c90616 0xdfc007821310b6 0xd845068bd483fb)) (q (w 0x2712101c37f10be 0x19842d7422d8e4e 0x20143f5882908a2 0x27144a780590342) (w 0x16cc2dc81e704f6 0x1b8c342868710ee 0x8c412488ab0d8a 0x68600789b50862))) (q (q (w 0x84c0fe81e7129d 0x26c16a41e7801e 0x524180819915ea 0x304c32387170f1a) (w 0x6fc5818c431012 0x49444388e7161e 0x15fc1b185c10202 0x13ac18c87d117ee)) (q (w 0x8c41bf82491156 0x79c4d585870862 0x26e00789b50342 0x2764479871b09dd) (w 0x444372884508c6 0x10c40d0809b129e 0x22ac36289b50462 0x14ba04dc00f0492))))) (q (q (q (q (w 0x2ea460941498bee 0x13ac5878555133e 0x25a437241a1801e 0x52404d41fd90ee) (w 0x90c11e82028293 0x127c21889b504f7 0x1a2434381490446 0x924455811103ce)) (q (w 0x71444341e7801e 0x331468e81bf11ce 0xd8406d80fb1196 0x25a443b86c510be) (w 0x253c088827b0292 0x3c12488ab1a42 0x38c0328bea838b 0x4c0d88401176a))) (q (q (w 0x2094133804519ea 0xdfc128897f09de 0x92445581110b56 0xad417581a113b2) (w 0x213c4228781038a 0x524690894f03fa 0x4e00786c504f6 0x25a40fe84cf02a1)) (q (w 0x44411189b50d8a 0x26c00782491156 0x80a0a4c1e70026 0x5244a78239047e) (w 0x4e00780130136 0x1ca458189f30809 0x1b412e879b13b2 0x22ac48e84e507e2)))) (q (q (q (w 0x88c2ef81f70492 0x28543f8824b136a 0xdbc42f8a0d0632 0x239c092895e8137) (w 0x1a1c68e4149929e 0x26c0a4815185b2 0x217c3fd8a1501b6 0x2fdc465831906de)) (q (w 0x92445584e5129e 0x6fc58588868137 0x5241138877198a 0x2fdc465815111ce) (w 0xdbc12488ab0d8a 0x31fa0a8c94f0632 0x1d5c2388455099a 0x20744ec8775170a))) (q (q (w 0x213c42388450f4a 0x161c47686e507b6 0x25fc4df89ab10ee 0x1b145dc41a18d8a) (w 0x20243c0841a838b 0x6cc0e2868709e2 0x68411381490ac6 0x374071834503ee)) (q (w 0xd8c080815101b6 0x2fdc465831906de 0x92445586c5129e 0x158c4f1888681bb) (w 0x267c0d889f303d2 0x1b141f887290812 0x2d444cf41498d0e 0x52408588e70e52))))))) (q (q (q (q (q (q (w 0x253c1b782491156 0x213c3d287e28293 0xd140fb81490dca 0x92445586c501b6) (w 0x26d406e82cb0446 0x253c1b78319163a 0x52604d891d09ca 0x924455806d1239)) (q (w 0x5140d88b1282a3 0x88c12e87a30efe 0x22ac48e81f702a2 0x546272836f0492) (w 0xd120d0c0f117a9 0xc6412281a102a2 0x26d406e814906de 0x2474272809b163a))) (q (q (w 0x26e4a7831906de 0xff406ec72d1389 0xc641b78aed1846 0x924283899f09d6) (w 0x155440a41498342 0x267c36c831906de 0x49411389ab0a0e 0x273412289b50292)) (q (w 0x1b6418c836f163a 0x140c0d04149938e 0x145c4e38149078e 0xc6404d89c70db2) (w 0x13ec4cf409b929e 0x2e9c113814981da 0x264418c82491156 0xdbc04d899117a6)))) (q (q (q (w 0x1b9204dc91d129e 0x1dfc3b0884d1962 0x16da0a8c6c70ef2 0x2bd417884090b02) (w 0xd2468984830c86 0x21dc10d842903aa 0x17cc1af41c58dca 0xc2c0ea85010692)) (q (w 0x26444da81490436 0xd4c1a881110456 0x5220f3c2491156 0x52612488ab09d6) (w 0x160456d8209110d 0x924455853b1196 0x221c00f88e683fb 0x1b410484a90372))) (q (q (w 0x10745da8af50a1a 0x7f42748c5b18be 0x7f60d082491156 0x7f429b842709d1) (w 0x2644088850f0342 0x213c3c086e30292 0x1fc40e2884d14e6 0x68435686af063a)) (q (w 0x52612488ab0d8e 0xa541f581031815 0x8ac1ee8d3d06aa 0x190c2f989b500da) (w 0x344c57a8483056a 0x10a418581d50692 0x1e940f381490436 0x440e2884f0f9e))))) (q (q (q (q (w 0x1ab4357831d0fe2 0x22ac4bf89bf061a 0x5260d086c70492 0x267c28784eb01d9) (w 0x71637182491156 0xb5c0e285810811 0x1e9412488ab08ba 0x89c4d588af109e)) (q (w 0x6840a4834503ee 0xd4438b85b0838b 0x212c37286890d0a 0x1e6c3d08761145e) (w 0x79e363822b07ba 0xef436d8c0318ad 0x2b6c44341fd8686 0x92445581b1037e))) (q (q (w 0x1c640a84203976a 0x1de44ec84f104f7 0xa565de81430d0e 0x7f44c881110406) (w 0x135c03681e7136a 0x22ac0e287f11846 0xd140fb86c70492 0x26c27281490686)) (q (w 0x174a0e2c1a1123a 0x2fb416b84a90cce 0xbec62c41fd84c2 0x6fc0d9888711ce) (w 0x31f471f42038362 0x264447381690db6 0x40408881091966 0x79c4da820303fa)))) (q (q (q (w 0x167c2ce859908c2 0x135c2748553083a 0x22ac1a582270fe2 0xf2c1de8bb50492) (w 0xd0c57a834503ee 0x247404d84e50292 0x26420f3c1c50342 0x80c3d78bbd0222)) (q (w 0x21046118b69005e 0x92445581e710ee 0xef45da83450d8e 0x13940a4834315ea) (w 0x7140d0891d0136 0x247412488ab00da 0x71627d85b68293 0x2ef43bc89d907d1))) (q (q (w 0x444363806d1736 0x7f64cf81c303cf 0x92445584e5123a 0x27cc14e8c128407) (w 0x9862b983f111ce 0x6e414dc3ef02a1 0x2474101806d04c2 0x7144c8811109ca)) (q (w 0x6e612488ab0136 0x100421282a91b7d 0x78c27481931522 0xc6c35783490a76) (w 0x79a101c0fb0686 0x80c4cf85db0362 0x26440dc8bb51196 0x24740a48003038a)))))) (q (q (q (q (q (w 0x26c27282491156 0x16242f986328293 0x5845958c128373 0x221c1828c128407) (w 0x101c10188e7023a 0x5440f1853b031e 0x13ec4c8811101f6 0x232c2db82491156)) (q (w 0x247404d84e5176a 0x80c1f788e684c3 0x78c0c78261080e 0x232c07d85b70a76) (w 0x1de20c7c09b176a 0x80e0a18bbd0b8e 0x424363856300da 0x42414d8b9a84c3))) (q (q (w 0x92445588e70366 0x247404d84e5031e 0xa7e02f89908537 0x444363806d0529) (w 0x22ac04d84e51322 0x2bd214ac91d0492 0x3274111855916f6 0x304c18284a71356)) (q (w 0x14dc26085830a9a 0xa7c4da8991134a 0x2ea14fc2491156 0x112c09a8b690092) (w 0xd2c1d281ab01a6 0x12ec2b4809b02ea 0x6fc443829b014e 0x924455818f052a)))) (q (q (q (w 0x86c02484668177 0x34c2258135042e 0x15a422b83a50356 0x138405d80a70976) (w 0x15a425d858309c6 0x26c14d81750696 0x63c14a81bf110e 0x304a05dc2491156)) (q (w 0x14ac2b28583098a 0x26c14d80bb053e 0xa540df8887123a 0x2ee12488ab031e) (w 0x1bd418a83eb0741 0x264405d81fc81a7 0x139412488ab123a 0x2ee0e2818f0136))) (q (q (w 0x26440f3826113e5 0x139405d81b1038a 0x22ac48e809b07e2 0x2ba406e40bb8492) (w 0xe0c48e805f136a 0x141c4cf82491156 0x16b404d80bb138e 0xd2204dc0bb138e)) (q (w 0xcd205dcb3118c6 0xc5c13441358a66 0x63e39189b482eb 0x125a0e2c00f129d) (w 0x19b46f141e787f6 0x15c4546813083fb 0x9a634e849084c3 0xb220b1c56502c5))))) (q (q (q (q (w 0xafc326822f152a 0x128c0d2422f87da 0xdbc16941a98352 0xa6e19f8d46852b) (w 0x338a14fc4830c89 0x23bc16942c981ca 0xb665fb82d28597 0x1a02176ca3f05a5)) (q (w 0xc562f9862f0936 0xdbc62883cd0c0d 0x13a40a6809c862f 0x644353851b0752) (w 0x91405082d4813b 0x2cac57b8b26829b 0x5220c8c1d105e2 0x22aa009c9910026))) (q (q (w 0x3c01f41498492 0x9160078982807f 0x263219ac4fd127d 0x142c455433f89fa) (w 0xd7e283898286a3 0x1b545154361801e 0x1c8c4cd43678bfa 0xcfc00789c50a0e)) (q (w 0xdbe0078bfe867f 0xb4a1d0ca9d08fd 0x6ec5cd43a981da 0x333404e43cd91ce) (w 0x151c2488e17147a 0x25544c8854907a6 0x39446543d781b6 0xcfe396833e87b7)))) (q (q (q (w 0x267a1f4c7211321 0x141c6bc43ed801e 0x13f44c143fb867e 0xfec4cf800f0803) (w 0x29aa19fc507067e 0x100400783fb8e4a 0xcfc430841b92ae 0xf5416944279282)) (q (w 0x14fc047819e87ab 0x58c0e9800719c2 0x67e2838426811f 0x71619a81c50e46) (w 0x67c007873106ad 0x25920e9c33f15d2 0x13f40e983358e62 0x71419f8ae906f6))) (q (q (w 0x67e0cf8723033e 0x716328843b00f1 0x74e36a85f90819 0x2eba19fc54f1c95) (w 0x30ec53f44278706 0xa162fc82850ca6 0x3102213c0fb084d 0x10cc27743938726)) (q (w 0xc8c466411b8236 0x7bc2df43238df2 0x15a0f7c0170522 0x31202bc58903fa) (w 0x5d41a740c58a0e 0x5d61a5839106a6 0x7f600784ff1305 0xd2c1c883b90891)))))))) (q (q (q (q (q (w 0x112e39189648893 0x3c45587230189 0xb4a062cced0a16 0x29b419d44619966) (w 0x315c19c871088c7 0xce637b853109aa 0x238a233c1111819 0x11c64cd898d157e)) (q (w 0x2432241c0070831 0x118a24bc98301da 0x106a231c5f50b12 0x1c8404d441b8a0e) (w 0x74c4cd85fd001e 0x1b5420682d30836 0x141c20082d30836 0x31461e80ec8803))) (q (q (w 0x307416983830802 0x1b5420640ed90ba 0x2b6c434440d85a6 0x106e0d881c30392) (w 0x1e0440c85550af5 0x67c08884b309da 0x127e20080c501da 0x1a54256844503d5)) (q (w 0x2794278857b0d22 0x155c21989d91032 0xfdc3bd87790f02 0x2e6c35c88e308e2) (w 0x24644d38bf500da 0x1ce42758573136e 0xe0c1a58391093e 0x67c08886d303a6)))) (q (q (q (w 0x3c04d85f50b92 0x100406280ed081a 0x231a0f5c2d310ba 0x106c0f585270e72) (w 0x3c04d81d30706 0x217420080c501da 0x3084522409b85a6 0x100c0d882a103d6)) (q (w 0x109c64286af080a 0x103404d83cb01f6 0x26e169838310ba 0x26c47e87310895) (w 0xb4a076c2d30802 0x19ec2f341d386ce 0xa8647e82d283d7 0x112a07dc0fb05a5))) (q (q (w 0x2c241436787b2 0x67c2aa8cba87b3 0xd9a1fbc401018a 0x1de416983f707ca) (w 0x26c0768ab11736 0x67c06281110802 0x3b6200809b06de 0x3b4483873d0b1d)) (q (w 0x100460484010136 0x26e0e984fd0136 0xa241aa8dcf11b1 0x2e1a076c6cd061e) (w 0x70c1d041d3801e 0x74c0a58549117a 0xc3c42e890d00da 0xc9c0078985033e))))) (q (q (q (q (w 0x302406281370136 0x3c0cf828911b2 0x3c1af80c50136 0xd9e0078c0883a7) (w 0x11fc2a48acd07ad 0xd9c1f8885d121a 0x74c3e38a1f06c2 0x261437f819f061e)) (q (w 0x4dc04d8327001e 0x378412641d3818a 0x30f4126caeb04c6 0x2f9c31d849d0cae) (w 0x14c42a18c310676 0x30ec0cf834b09c2 0xc9c00785071306 0x9321b0c1d30136))) (q (q (w 0x67c1a5849d0cae 0x1712126c09b064e 0xe2c480030586 0xb0e26a86f718ad) (w 0xb0c094863917cd 0x242c5828b064a 0xc10e826318aa 0x1b5461e8bcf049a)) (q (w 0xc9c007819f0696 0x30ec2fa85890136 0x74c28389831066 0x2432001c361001e) (w 0x1f2c12187eb1c5a 0x19ec19180ed082a 0x195c57582910446 0x1b54250849d094a)))) (q (w 0x26342588c3b033e 0x3c28389831066 0x2ab42a580c50136 0x137c20e85890bea) (w 0x3b60e980030676 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(1,1139547610426294437),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(9,76170222711481080994562169),(11,1040433780048076967),(13,1540287703248429078),(14,108211478923908868997890135),(15,515044718680813029445344657553),(24,131956831748201),(27,139103321989303),(28,4827787959666002072814074915397640),(29,6937316980619277223369842771656711),(30,131956428709984),(31,139102583791737),(33,71335183677961894102401192),(40,72846562322417913339175047),(41,609136625549358428175966994583),(43,40878649505574645288305482536890802344),(45,69288544868722721246115820953237954577),(46,1787965337627672585),(47,463918594066292761),(48,8892393607403165769904),(53,123158188204128),(59,13134604253569889935365),(60,1071984270166769830),(62,117660697174102),(63,15385147562957692182545),(64,1139543211641413806),(65,2150158270771006118234128973406212),(68,8707854109071897665669),(71,41543263486129594965541750688483278981),(75,36573216047056474777821209),(76,918838238302544004),(77,16711999540),(78,41709335863394956913749609676515999884),(81,119998505701174801837842436),(84,127008962437301),(88,131402243891334),(92,14362288214),(93,8560320677882342318244),(94,544759509646406076895413289100),(98,2039832),(99,1012719580152844817852717539348),(101,8194856086002234362810171000070164),(102,138555110064320),(103,9076694401208206672007),(104,106115221553185),(105,1878034033922203674),(106,9335137999113719414870),(107,107605761608481291773386757),(110,138554572243041),(112,139103053660256),(116,84628017354219986402648089),(117,113944468511401040792485913),(118,1139547610426294479),(119,15089733919008555704326),(121,1044961022799651021),(122,124825465155388385798840342),(125,10537312308),(127,810733705035423879),(137,12101528030948404568089),(138,8523364137141049639047),(139,11437373174605322559513),(140,6641530511650326749316),(141,1540282755446136839),(142,10330361345906179227665),(143,1040432131183206535),(144,262472607989607468980878123028),(145,12618009843414642122777),(146,9297983259302731743356),(148,8707908163813708087502),(149,1022571721747150195295640870967),(152,10330415388002196004872),(153,11363757363134139375652),(154,8080520668986331078804),(163,12101532542244747419653),(164,16912449560),(165,1139543209829195933),(166,8781474434586323853447),(167,299616552193177004301131112470),(168,10367615162158445682710),(170,12618104422856248205331),(171,11437481273091007356953),(173,10404382508832086253586),(174,389329884951174371177438964367626783047694),(175,1139543212245352635),(177,9224385467181551575197),(178,8080543201829485658269),(182,1139543211641413805),(183,1117024663346086008),(185,1004404982089474194),(186,6287839163020111044943508718927876),(193,589328980125787105439928926342),(195,12101532540045589946385),(199,138553900974177),(200,72845898068465885511917716),(203,35667111955636214265225223),(205,287228385538451353318900047892),(206,1117016417478754424),(207,16711999542),(208,1135006621899997308),(211,72845418376549429549342860),(212,932333094467485846),(218,10330316308810393894920),(220,1085494519158710445),(222,89464680084040120937947153),(226,8892375605649576943782),(227,1261043631469543441),(229,1013416031648415897),(233,1139547610426409174),(234,1062975421308903557),(238,584376917884796147473245946020),(240,391851654179627039),(242,139101174472756),(243,5111763977345377460464585245401245),(245,74357276821024790694813874),(247,4990047236500344189568828600254600),(248,1085495068981567653),(249,1139543210634780829),(250,5111776354931606614421562975297691),(254,139103254552672),(257,2454463747326663160739470982168584),(259,881448370804924729788666847237),(260,1261023840260243473),(261,8053768216),(275,1031425481885761669),(278,138554572243065),(279,8620910540316193182620555850170415),(280,1135033558257049705),(281,16710983776),(282,10847144917140509089798),(283,10847144912193109417990),(290,139103255052384),(292,16912687228),(297,299617157098853675141968330760),(301,9076883578784258318534),(304,37780887443024900887027720),(306,1121502422369714199),(307,1540282755446136851),(308,139104798384285),(312,13429734148748914237484),(313,1544798997779505174),(317,10367615162160660275222),(321,108211478896886720404004943),(322,76171514199764860965085281),(324,1396146124611641369),(326,1860043276791988246),(327,11363649245956354228265),(328,12483674284),(330,106115288719412),(332,136905774383158),(333,609139345595410448659063955624),(334,72846082535910472374550687),(335,1135037413527888044),(336,16979828788),(337,2454463750953809410349645024141332),(338,8892393615649570152624),(339,34153667208281698072690705),(344,138554371768461),(347,89464348029142593092001817),(351,11437512780695877312527),(352,123709420404822),(353,9335160513814328991922),(354,18135842833758628912242708),(356,1032474637598514404287347662873),(357,1085473625350602804),(358,62644859323837023775130256414750220296),(359,74357461319992923332534415),(360,74357793388417197140459718),(361,1474612),(364,106115154288692),(365,14610330271413866733609),(366,136347495702615),(369,36573843357952170841579545),(370,31133566489221897969254408),(371,968382234062151812),(374,9335178533707510562868),(375,1085473625686122641),(377,68009752068149049088393352),(378,1121527164602982598),(381,106115355779217),(387,11363757328498919055401),(388,28412966809694825110355993),(389,1044961019980849285),(394,9335137995816192049345),(395,9335137989766461972661),(405,1387141674136010772),(409,1139543212245614780),(410,138551351017569),(411,10330415389101976133654),(412,626472017524212379006811938981),(413,1121523316177797284),(414,4990047236498794649552538305634439),(415,12618104424505784590358),(422,591766774650192435390859231254),(423,1396149973036613654),(424,138555176222744),(427,9187442420738211446838),(428,1116971880478351369),(429,11437512780696078565398),(430,31133049881308641494245398),(431,136903559741526),(432,1139547610426351830),(433,101167352037526),(437,1139543212379906212),(441,257522055762161382530610438152),(444,13208364209916567019527),(450,13245271208860653330440),(452,240188780588128432159266676761),(456,1491011),(457,465525886210949823445525527658726854672388),(459,72846599242925462586622112),(460,1139523418888609949),(461,11437512783995016241174),(462,9335137994714465665188),(464,250079908047615781915729231880),(465,267915721892509537641014176775693528544831823258206212),(466,1013423726283374737),(467,138554573168781),(468,8412152194057900466201),(473,968374537145335967),(481,10330415389651463372805),(482,1126021967331451037),(483,9187347844052901281940),(486,693322590156178302556593922070),(488,1612350795918622807),(490,136904768413748),(492,981900731069595794),(493,9297861642864761708565),(494,10920936392636995239961),(495,1135011022027219100),(496,31133566403653505653219348),(497,136347764326487),(499,136347495620673),(500,138552827322454),(502,123153624596567),(505,119998505701174801837768708),(506,14499438108649850052614),(508,1085494519158989007),(509,138555175993409),(510,1121528813735911607),(511,4169428079254102523912),(519,299617157098853680090240458772),(520,107605761608481291773313029),(521,1121532109519233172),(523,68010268698597898301194268),(524,116008275722372),(527,8560329707622524969126),(529,1459221260285812740),(533,125358017388676),(539,9298194909241751183401),(540,18740379517029239962648584),(542,11363757328497979400217),(543,1135039055815188585),(544,10920927384338228887560),(545,596759038582150068909053886598),(547,11474338740137988890665),(548,2535563662182935433296210846433284),(549,138551350796352),(550,76473450484232698465886397),(554,15053020595190753755202),(556,112709740839044),(558,10921017453581997211673),(559,113809252466820),(560,84672462872628),(561,1121523316177871012),(562,120406322233476),(563,963857185367072791),(564,1040432681274671254),(567,8449613206687204286623),(569,8377244302933689243461209767206937),(570,9335137996364336988305),(572,72846488539945770031890625),(574,139101979844796),(575,11363649242107862130708),(576,68916889231285583149793437),(581,4989982850318530796942535959953552),(582,1085473625417711761),(583,869291496784003229),(584,139104999710877),(587,68917036823248722171969561),(588,1085473625417703581),(589,1139543212245393585),(595,8892371100950639263949),(603,122407871739043814562168848),(612,8191322758108935544991),(616,1801489334743490578),(620,1139531116677685405),(621,968375087236694163),(622,8892402629996791210129),(627,8080394567646874599564),(630,1261061223655587857),(631,1540282755446259734),(634,1697913690676453398),(635,1085497268139319472),(642,9076798001593970114583),(646,12101532530699741241369),(649,126035128804232467466305562),(651,9076667379610644005030),(660,7895909108658213396501),(666,1139548159376588957),(670,107598678076772488547999780),(674,1607802660835196936),(677,1044961022799282309),(680,76170628674970787597508732),(684,1085473625686139025),(695,18135842811238431282331656),(696,11363757328498918924313),(698,9187564022332707307677),(702,139103657705574),(709,131957436039342),(713,1134986279256268809),(714,10920927384338698674184),(715,9297861642865567080473),(717,1135030815988236412),(733,138551351017593),(738,4990047236500344315688310736748678),(741,76473745654667421699965096),(744,1059801499683804273550593548310),(752,12101609091893540757529),(753,12617996332615759814681),(758,9335137974922451001521),(773,117658012811350),(775,123159664631894),(776,2150190453584401461496005454520324),(777,106115557081140),(778,11363649242107861958661),(779,93696104699460626340372505),(780,32702415023542671729326757736682542253991788879876),(781,9335043400980147445908),(782,2271892347914856037619194541916176),(787,13134644787616005505101),(790,37480832969660160073408558),(807,13503521126143398363182),(813,10367597138414624235545),(814,131407076245678),(817,100615985537171),(826,1387199398966370324),(837,28412966809682178847457300),(838,232759023736076107084845989908),(841,2029313002488157380616),(845,1121531563320213673),(857,2150098843603716468584700197396484),(932,51509734935509093791522631834990166022),(934,1769950938648330244),(935,1787965337157812228),(936,1022569606016082725675769102377),(937,126033542186047456325828627),(938,1823994134176776196),(939,1842008532686258180),(941,277330607695589446404865884176),(944,3383607),(945,3547445),(946,10920927384338228887577),(950,31435023104301719850500104),(951,3514641),(953,14942340130748496445506),(959,3514649),(960,3547417),(962,3416349),(965,3514655),(967,3350817),(971,3252519),(976,3481897),(978,3547433),(979,126035018231867610875183154),(981,1783483730447679532),(982,1819512527466643500),(983,120960709066900),(984,3252549),(985,762647537650246963435265237012),(986,881448370804924729784841445381),(990,89767096033440752204529702),(993,188023401308247),(996,3137847),(999,3547447),(1004,10367592619970448998420),(1008,864771401797632064),(1013,3481929),(1016,1134987379439861884),(1017,14610298737421724516418),(1019,963850593599782998),(1023,1008886589873487968),(1027,3514711),(1034,609122116668419396535401037911),(1038,3416421),(1042,15237433991081509568537),(1044,3481959),(1049,9335174030110903541857),(1053,138555109081185),(1055,419247152002633912475140212972383449022470),(1057,1117012568181407864),(1067,3416445),(1070,136904701386921),(1082,11363757332347545362452),(1083,138553766912117),(1117,36574359943351278141587476),(1122,6004321182859828938078344638955526),(1145,124825649627337670324174870),(1146,103374594981762691779313686),(1148,13134545706772720951337),(1163,11363433064927097757716),(1181,1117020816129425449),(1204,1135032458745421929),(1210,869283249305419806),(1214,1116972980930379896),(1228,14905446623357811671084),(1234,1135026966690889852),(1239,262474118076966323544475885574),(1246,402911604467305548626650698080924291088388),(1252,1540287703718486098),(1254,1107986675685302422),(1256,28412966809682178847457288),(1258,108313439240333),(1260,3383639),(1261,31133308234813112372609032),(1262,2547993),(1263,292172589650934328110566522900),(1265,292182262238213470250569220113),(1266,1540282755446104086),(1272,139104798736604),(1273,9297884160865784561694),(1274,108203214782563847118823494),(1275,9150310206077084893214),(1278,3800484194429417340950),(1280,15385107004170954899476),(1282,42041297754332823351920070234126581768),(1284,139104060145843),(1285,262470492037476332793527459884),(1286,103366442524819),(1288,1085473625686335657),(1289,1139548159443738805),(1294,2150190453584585897409895756611588),(1295,3416373),(1296,139104395829436),(1303,3383655),(1308,84930433299070833855250452),(1312,1121496924677243028),(1313,139100905971886),(1318,1396163717401862163),(1320,11437512784544503603238),(1321,1139543211641258141),(1322,2695479),(1329,106114684551229),(1330,136905304703072),(1333,138555176222816),(1335,16913006713),(1337,3514697),(1338,869295894964723869),(1343,76171219038349435975631020),(1346,10330613552982870114321),(1350,2531609),(1357,1085498367650930864),(1361,828761849185280148),(1364,9150553435095270719608),(1365,1612345298226176038),(1366,9335097462319832473764),(1370,1396146123605008409),(1372,26297162157928486959104025),(1378,1337586683192967176),(1380,117661570228358),(1383,10920981424784978264089),(1387,9335183037310225391812),(1388,136905372393641),(1389,869295895300276369),(1392,12101573076290661130248),(1393,72845455265533977341075592),(1395,136355548995704),(1396,136905372786872),(1397,1121523316177813670),(1403,106115557081245),(1406,8301904129064263073949),(1409,1540287703248265241),(1410,33551491928950896100589612),(1411,139101174472878),(1413,869295895300268177),(1414,62871706577752443885592712),(1422,1040432681274720431),(1424,138548666638360),(1426,846777897163235461),(1428,1139548160853319868),(1429,132504104681649),(1432,1022420481855627428),(1433,1139543209829400736),(1435,1022418282630906004),(1436,12101573076292473487368),(1442,9076874545743393079471),(1446,66497856797758229383905413),(1448,1013416031379914911),(1455,8892199939423304261792),(1457,9335115476717939490980),(1463,14647012062339038109700),(1464,1139547059999326328),(1465,11437512783995016241190),(1467,1693419987324559413),(1470,869298094457921700),(1475,131955757424726),(1477,9150589481488032718968),(1482,136354877857879),(1485,1261030437799796758),(1488,7121289990348714778769),(1489,9150553421901131186296),(1491,9298127387684947132540),(1494,1013416031379914905),(1498,869298644079050780),(1499,1139516820879220884),(1502,299617157098853675141968347144),(1503,869298094457921712),(1504,869283245211238428),(1507,12101532530699875459097),(1510,1040432131183337622),(1512,206716307046453),(1516,257506036793989633953746812936),(1522,8892375605650314944687),(1523,981902380337037398),(1524,16644571233),(1528,74357719596934553157623974),(1534,609136625549358428175966994566),(1536,614086269680406192556596240504),(1538,2941209),(1539,72845455265533977341075596),(1541,3456759802610970293228846808983953707041439748),(1543,138554572218480),(1544,72845344589573134576918664),(1545,16913399929),(1546,101167352037399),(1548,1139548160853319900),(1550,136900472651816),(1556,11363716799951167463444),(1557,1085497268072390820),(1559,1121531563320582328),(1562,1540287703718486038),(1565,1121527164602982497),(1568,465525886210949823445525536671426419040260),(1569,272378244514564324466885181462),(1570,9335174030110769250488),(1586,1693419988264067113),(1591,8301967174510170071190),(1594,1139540462862344349),(1602,9187347846801680384148),(1607,8302034753246813757597),(1608,2393557084698662332589892580884502),(1610,11363739317949035880468),(1611,1013431975908999325),(1612,68010194790009567702106260),(1613,1022569303526504009374862876676),(1620,76473745681695617137934504),(1623,93091567993669817861308421),(1627,1693419988264484917),(1629,15237433991081979469849),(1639,136353804632183),(1640,138003474841748),(1643,136354475253856),(1645,123155570991200),(1647,138553498476640),(1648,8892344075503711551645),(1649,126034501659974902867107860),(1651,12618104421206980812825),(1652,124809335308436),(1658,252559716987521837668862312452),(1661,8412679160296561352741),(1663,1008926177124515936),(1667,8560118009301034123397),(1668,4464580473187864035348),(1669,8744747577974843482260),(1671,13503521126143398363185),(1673,990907379897245829),(1674,124807187751066),(1675,11437373172956055117849),(1676,1540278906819698713),(1677,10920940892388331913241),(1679,107603142224867673034735652),(1685,9335065917328412975263),(1686,11437445230550093045801),(1698,1085473625686360224),(1700,9150409306713055330424),(1704,74357830281905344559308966),(1705,9150598490336890331256),(1707,9150598493085333971064),(1711,9150337241971252297848),(1713,1139536614571491485),(1716,9335174025162362724533),(1718,5050929127934815293999836757803145),(1719,5030587289350263676379811615522936),(1720,74962182511230070920511590),(1725,138554573062240),(1747,3984960646211910934569),(1751,1139516820946149521),(1754,1391626030229389320),(1763,1107986124788383795),(1774,1085497268139057319),(1781,10330568516987066195975),(1783,10367493555622657843225),(1785,1085491218207932573),(1786,10330568524684251570196),(1789,1261043631469527057),(1796,139103456428220),(1800,136902083346496),(1802,136901412257846),(1803,139104060186781),(1804,8892375605649106927791),(1808,126034981293335217824931860),(1809,8117414157133615865989),(1815,1130524462682316933),(1820,8892344075504718176401),(1822,8892344075504718160017),(1823,125908712800453),(1824,76473450461721295787974813),(1828,1139532766213562525),(1830,1540295949854367766),(1832,11437512780696078639145),(1836,11363649245956488470569),(1839,16644964449),(1841,299599625423736802445373915156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695053 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255419283c10e1d 0x1b542e287450012 0xc9c007819f0696 0x262fa85890136) (w 0x7ba121c28b0b15 0x2412180171ada 0x3b45f386f70586 0xd840018463155a)) (q (w 0x260c61d8833131a 0x74c2c485f50a0e 0x1852001c00f0daa 0x2603283c3151a) (w 0x5e3e6877f0281 0xa076c06d0741 0x39c004400389fa 0x74e6da847e8013))) (q (q (w 0x7be392872312ad 0x90e073806303a5 0x26420e9c06d03a5 0x141c4c180030e46) (w 0x2a3443a424d89fa 0x36d42b84263827e 0x6cc131428b81ca 0x1c843968a6a8587)) (q (w 0x277414443238006 0x2692192c8e7079a 0x11ac03c81350ca2 0x88c1c9842d03ce) (w 0x209419f81230b12 0xd2c1c889d908e6 0x15544df81110da6 0x2bdc2ac433f83a2)))) (q (q (q (w 0x2a144438305050a 0x232c192833f0ef2 0x48406d80e701ca 0x259442e8ae9123a) (w 0x26fc4e285f90e62 0xc04d86d514d6 0x67c062824d0222 0xa1639181218646)) (q (w 0x101c0d582cf15ed 0x162402b84df03ea 0x39640fb89930676 0xc3c193834b065a) (w 0x48435d8003033e 0x13ac36a86eb0136 0xa1442e890f049a 0x95c16b84068357))) (q (q (w 0x1b41d683290892 0x95e07380df121e 0x14c5fe804f0349 0x137c21681f515d6) (w 0x153419d858909de 0x39640d581f71326 0x201c0a08257065a 0x1f3450f87a10efe)) (q (w 0xc9c1a587c70f96 0x22fc36a86bb0006 0x243c036828b1782 0x7bc187811110ba) (w 0x93409082330a0e 0x6540cf80c50136 0x3544247404f850a 0xdca029c58900ae))))) (q (q (q (q (w 0x101c06f844905ae 0x79c2f481d30486 0xd5411180531326 0xa2c45f8bc1009e) (w 0x2174375890f00da 0xc9c1a5850703de 0x1b4c001809b061e 0x3140ca819f0222)) (q (w 0x1b5409082850466 0xa141918a65049a 0xc2fc8a648007 0x264a001c2850646) (w 0x20d417a8d0f0b2a 0x37d438e83f50c8e 0x1e843bf886300da 0x10b4219842f121e))) (q (q (w 0x21743e587cd0f9e 0xa241f7856303c2 0x16ac39188db03de 0x31404d834b0722) (w 0xc8c0cf824d0da6 0x141c00181210dde 0x13e1c382d28007 0xb4a029c3cb05a5)) (q (w 0x12f422640578706 0x10c0f885a28137 0xc61785ff0d3e 0x316391890e8087) (w 0x31448e800f1839 0xf241a040c58a0e 0xc145864121842e 0x39c0a0419f83be)))) (q (q (q (w 0x1b1c15141a580ca 0x139c1e780948357 0x4d622d81d1026a 0x247400784fb1219) (w 0x74e283891b0e3e 0x74e0e98729121d 0x3160e980c51235 0xb4a0e9c31d05a5)) (q (w 0x83416941f58702 0x8ce1a082d2841b 0xb4a121c34505a5 0xd0c169424d939a) (w 0xa161ba82d284af 0xb4a151c3bd05a5 0xd2416942f5868e 0x3de07b82d2863b))) (q (q (w 0xb4a078c0f105a5 0xdfc16940fd81fa 0x84610882d28647 0xb4a192c37105a5) (w 0xc6c16943198632 0x84e10982d28637 0xb4a10bc21705a5 0xc9c1ca421b8436)) (q (w 0x876193821c8653 0xb4a110c3270441 0x2d7c169433b9482 0xd0659282d2867f) (w 0xb4a1a1caa305a5 0x2b6c16943459486 0xd2659882d2868f 0xf7a1b0cb3705a5)))))) (q (q (q (q (q (w 0x2edc1694367864e 0xdc65df82d286df 0xb4a1b9cb7d05a5 0x2ed416943758902) (w 0xe0658582d286ff 0xb4a1c1cc8505a5 0x284c16943879932 0xe5619385ca8727)) (q (w 0xb4a1d0c41305a5 0x35a416943bd9a26 0xf0e1938ca88783 0xb4a0eec1dd05a5) (w 0xc2c16941d583aa 0xa7614e82d28617 0xb4a08cc3270231 0x283416943c7878e))) (q (q (w 0x2a605482d28793 0xb4a07fc32701fd 0x145c1694227844e 0x4e00982d28797) (w 0xb4a05dc0bb05a5 0x17b416941a18342 0xc5e18b82d2879b 0xb4a0dcc1b905a5)) (q (w 0x125c16943398672 0x10e193804287af 0x263a090c12105a5 0x7e419542d38172) (w 0xf7e0348130864f 0x2e1a1fac7391305 0x11fc4c285a90bfe 0xcac0fb8709061e)))) (q (q (q (w 0xfde1d685391306 0x2ce40c3839f0eb5 0x1fac0bf8a5104be 0x1df43c287610f42) (w 0x1b40a2877b0ef2 0x70c1fb841d0bba 0x2c1c15a85391306 0x8ac3688989075a)) (q (w 0x245c28f8003130e 0xd5c09b8529117a 0xe34486805707e2 0xd5472886b2830f) (w 0x5dc3a9439f861e 0xb6c5b7874f0276 0x1a540368acf06f2 0x26342eb86490b62))) (q (q (w 0x26240fb81ff073a 0x8ac368830f12ce 0xe3448683f106ae 0x15c1d78003130e) (w 0x1f2c41487a10f8e 0x261c1ee87cd0efe 0xc3c23f89850006 0x243402b83f106ae)) (q (w 0x4ee3e587a1071a 0x175c32487bd04b9 0x17fc0f8821c82ef 0x1a140bb898d073a) (w 0x440ff80630662 0xc4c3822b0da2 0xd5c187847f130a 0xe34486805707e2))))) (q (q (q (q (w 0x17fc56b8b2885b7 0xebc09d839e86f3 0x8ac36889671312 0xd5c48b8003130e) (w 0xe34486805707e2 0x1cb44c1413b85b6 0x26341cec50705b7 0x26140c384e106f2)) (q (w 0xc3c09b852908fe 0x24341f8835700ae 0x2dcc1cf4187871a 0x7dc37485a487ef) (w 0x20a42d886850662 0x8ac368830f0f96 0x263432485d71c12 0x18846d3898506f2))) (q (q (w 0xe3448680570e26 0xc4c383f106ae 0x31bc16d440187a6 0xd5446c810103a2) (w 0x186a16dc30f0c2e 0x2f9c16d840101b6 0xde46b18639131a 0x188437b8da7130a)) (q (w 0x15c2a387130e1e 0xfc41ab822b0da2 0xc4c3838d121a 0x295459c437987a6) (w 0xc4036898d05b6 0x26144c18d63072a 0x1bdc6d3850717ce 0x385c2a384910c42)))) (q (q (q (w 0x15c09b85290732 0xfc41ab822b0da2 0xc4c3838d121a 0x2ce44c14031883a) (w 0x26342eb850700da 0x24340018987072a 0xe663e587eb083a 0x10061c680570a8e)) (q (w 0x261420081870731 0x15c187803107c2 0xe3448683f106ae 0x287c0018987083a) (w 0x18c1cf43998f8e 0x1e8412c825d05c2 0xfac3a4832b0f7e 0x29444b38989075a))) (q (q (w 0xe641aa810d0206 0x26342eb822b0da2 0xc41f08985072a 0xfc41ab8057061e) (w 0x24340018987083a 0x1e841ee4259871a 0x100619582e18f7e 0x5dc3ce86851401)) (q (w 0xedc1fb806304ba 0x2f9c16d88bd0802 0x18ec37b86f90522 0x1c4c38783eb0e92) (w 0x26342eb825908fa 0x26144b38989072a 0x294420e803107c2 0xe641aa810d0206))))))) (q (q (q (q (q (q (w 0x8ac3688057061e 0xc4c3838d121a 0x61a018c3f106ae 0xfc41ab82e10a8e) (w 0xc4c3838d121a 0xfac3a440318062 0x40c086803100c7 0x26241cc8a5106aa)) (q (w 0x1b4402b830f12ce 0x24341f883570456 0xc60018987071a 0xcbc09dc3ad0275) (w 0x175c32485b10d0a 0x14a40c387b3131a 0x20a44c28379117a 0x1f1c3e58447143e))) (q (q (w 0x1b4402b830f026e 0x24341f883570456 0xc40018987071a 0x14a409d832a82ef) (w 0xc409b8379117a 0x40c52883eb0e92 0xd5408689671312 0x1b4402b830f02ee)) (q (w 0x261c1c6890d0456 0xb841f883570006 0xfac081810d0e92 0x26240bb8a5106aa) (w 0x1b4402b830f12ce 0x24341f883570456 0xc60018987071a 0x261c1c682e11219)))) (q (q (q (w 0x18c1f883570006 0x29441aa8103021a 0x259c4c487b90ec2 0x8ac3688057061e) (w 0xe3448683f106ae 0x1eaa09dc003130e 0xc1c4c482b907d6 0x264409d838d121a)) (q (w 0xd5c02b830f0062 0x15dc1af417787e2 0x1a3c20383ad0e02 0x1a0432386210b62) (w 0x8ac36884a90cfe 0xe3448685dd0d76 0x22f40e88003130e 0xc44c8813b0ae2))) (q (q (w 0xfc41ab8057061e 0x1f1c42b898d0bfe 0x1c020c3c7cb1052 0xeb437980d302b6) (w 0x16c415d84070f56 0x107413885a50b0a 0x1fac414818708a6 0x34b43e387cb10ae)) (q (w 0x2dbc3c1883102ee 0x259c4c481f703fe 0xc1c35d822b0da2 0x1b400189870bba) (w 0x40c084838d121a 0x15c445e846703a2 0xc3c01889910276 0x16341f8835700ae))))) (q (q (q (q (w 0x34e16b898d0bfe 0x39c3b08a2f0745 0x4cc1ee83310f36 0x1aec4b3898901a6) (w 0x2644187813b060e 0x24342ee80570062 0x40c0018987071a 0x2da069c3f106ae)) (q (w 0x260c43c82bf0966 0x4e428385591816 0xcb419883ad01ce 0x1aec4b389890266) (w 0x2644187813b060e 0x40c233898d0062 0x1e6c3b087a30ede 0x1b442ee806d04be))) (q (q (w 0x24341f883570456 0x15c0018987071a 0x1e6c3b08a5100c6 0x259c4c480d304be) (w 0x177402b822b0da2 0x24340368003130e 0xd5c0868103071a 0x1d443cd406387e2)) (q (w 0x261467d87650266 0xc3c18386bb0456 0xad424740b7921a 0x50c27681b10eb6) (w 0xc1c4c485071306 0x97c16b8571117a 0x177403687cb0f42 0xc3c1aa87cd0efe)))) (q (q (q (w 0x2dc031822b0da2 0xd5c01889910276 0x15c001898707e2 0x2f1a069c38d121a) (w 0x1edc0c3874d086a 0x37c0dd82e911b2 0xa040a0814309da 0xb5c28380d31306)) (q (w 0x1dfc1ee825f03fe 0x1f2c3e687a10fd6 0x1b405b806306aa 0x8ac36889670bba) (w 0x4ec1838003130e 0x26441f88357061e 0x15c1c6890d0062 0x5e00b835480c7))) (q (q (w 0x2de4c8850707e9 0x32ba018c0630062 0x1a142d840d381ce 0x14a43cd832f145e) (w 0xb5c1d683d3159e 0xc409b8409080a 0x43600189870bae 0x7e452883eb073d)) (q (w 0x14a4197413983fe 0x14a209dc3ad07a6 0x51416b846714ea 0x1e843bf8acf0286) (w 0x1b409b87cb0f9a 0x14a4153887882b7 0x185c46c81d103ae 0x1b44018813702b6)))))) (q (q (q (q (q (w 0xc4c3822b061e 0x4ec1f4415b8362 0x16c416b86850816 0x1f2c3d08829159e) (w 0x259c4c486490272 0x8ac18786d1026e 0x56c00189870bae 0x1c8c1af41778062)) (q (w 0xf0c12cc991030f 0x33ec0bb898d185e 0x30ba0bbc2510062 0x11fc4c889850786) (w 0x126445e85290ae2 0x1e6c3b0861711b2 0xc409b898d07ba 0x8ac128830f0da2))) (q (q (w 0x5de0bb8003130e 0x1b440ad86490219 0xc4c3822b061e 0x2de0bb80b702ee) (w 0x1d843d0813907b9 0x8ac05b87b90f7e 0x261c36889671312 0xf7c43c40b78006)) (q (w 0x126420488bd03ae 0xc41ce898d0602 0x1f043bf80b7121a 0x1ee43b0828911b2) (w 0x8841d68b28821b 0x1640fb81f10ade 0x56e13e82771a0e 0x2c1c35e80d51bb9)))) (q (q (q (w 0x70c0ad84030276 0x15c44c88d2b1306 0x1a741878003021a 0x243430280310602) (w 0x4dc29488bd016e 0xfbc0d989de81ab 0x14a406a88d908ce 0x261c3688137117a)) (q (w 0x124412c40d58006 0x1cb434e898d01aa 0x7c30940d586be 0x4360078248803f) (w 0x4ee28a84771085 0x26f20adc71f129d 0x1a8c1214107820e 0x7c63ec813e82ef))) (q (q (w 0xc6018838f1135 0x263a110c0b90c15 0x24fc48680b700fa 0x30bc28383d680fb) (w 0xa72018c98d0062 0xc416940b783b6 0x3c4c7403180fa 0x9763948cde84b3)) (q (w 0x9c626b84d507b1 0x337a131c11104c5 0x154067429d848a 0xa9e16e898e819f) (w 0xae6111822b1ae1 0xaee4e387231339 0x70c1dd80e504c5 0x31c6f580ee857f))))) (q (q (q (q (w 0x3be57389c6818f 0xfc28384fb04b1 0x30d44c7403f89f6 0xb6e1c580c485a7) (w 0x13a2170c1110d15 0xfbc4ef42e984e2 0xd5636681bb0212 0xd5e28387311305)) (q (w 0xd7e0368ac507b9 0xe841bcc4e30e1d 0x18c201438b8d3a 0x197c371860b1136) (w 0xd5c4aa808105e2 0x31467d82c4871f 0x1a6c06a893e858b 0x22f40e182c515b2))) (q (q (w 0xeb40f283d30a52 0x25540318c45071e 0x141c4c1865f06ae 0xe3e371860b1136) (w 0x138c06a81e50705 0x2b6434d893f0d46 0x1b8c305889b00c6 0xe3c32f835712aa)) (q (w 0x14a402182c481ab 0x18c1d681e50e12 0xe3c32f835712aa 0x260c45e81c301aa) (w 0x1b8c305889b0a0e 0x35c30887648087 0x20743d080ed076e 0x1df44c282c5143e)))) (q (q (q (w 0x1f40a283fd0ef6 0x1b44b389890a52 0x1774371860b1136 0x22f40018987018a) (w 0xe2c1b7803080c7 0x70c021806309c6 0x197c1ab8955117a 0x182c44d85071306)) (q (w 0x151c06a838f0dc6 0x75c2044031871e 0xfc4c1404385f6 0x2634397872d12aa) (w 0x1ec0c040318062 0x1ee27f822080c7 0x95a03ec27f0189 0x84c06240d583ca))) (q (q (w 0x84e178840a81af 0x1ea110c1d30485 0x335a13fc249001e 0x142c03d810d0e46) (w 0x336a03dc1f50396 0x1ec0f282490e46 0x15ac67f407b8a12 0xbf4159410d8ada)) (q (w 0x284458e829a8397 0x17ac4d941f58102 0x3c3fb42498baa 0xb162a3861a8537) (w 0x1fc401f87290ffd 0x210c27e829a85f7 0x116422f846505f6 0x1d0c4be429b8fe2)))))))) (q (q (q (q (q (q (q (w 0xd5e00787f085f7 0x13ec3ff84fd05f5 0xd5c3fb829b0fc2 0x3141c6869a8537) (w 0xd5e007803085f7 0x4ea16ec72905b9 0x159c086413b892a 0x4ce35d8132821b)) (q (w 0x67a1c1c457094d 0x1b1c1ad419f8986 0xade2f482b686b7 0x1421c5c3190795) (w 0x14c00f40518ca6 0x65e3688196803f 0x16a101c6c50405 0x1b24117405b8d72))) (q (q (w 0x27604e8192845f 0x3121c7c6050189 0xbe406242f785ee 0x83610680c485f3) (w 0x312175c2eb0189 0xc0406242ff85fe 0xe5630180c48603 0x3121ccc6010189)) (q (w 0x17ec062439d8bee 0xdf61be80c4873f 0x3121c6c38d0189 0xc8c062437786ee) (w 0xc0e18180c48647 0x312135c26b0189 0x1bc062407180e2 0x84610880c480df)))) (q (q (q (w 0x312192c3250189 0x8e4062426f84de 0x8ee11d80c48473 0x31211ec23d0189) (w 0x83c06242418482 0x85610a80c4841f 0x312136c26d0189 0x13c062423f847e)) (q (w 0x9de13b80c4809f 0x31213ac2750189 0x9e4062427d84fa 0x93e128824e818b) (w 0x87210fc251043d 0x944306421d84a2 0xe86128860884f3 0xca203ac25100e9))) (q (q (w 0x1cd414d425184a2 0xca427d87fe8653 0xca427e897c8653 0xe8e38f829a8653) (w 0xede36e82410b85 0x10221e1c37706c5 0xf5e18083cb86ee 0xf6628383a312f9)) (q (w 0xf8616b85950601 0x1ffc1f4c7230535 0xaac13b43d987b2 0x191c111867914fe) (w 0xfa428387fe8557 0xac433e43e992fa 0xfde2b4855087eb 0x82433f8305110d))))) (q (q (q (q (w 0x269446584b90ca2 0x259429b852b0a76 0x9ca200c53b0b2e 0x1a1c0888d1907de) (w 0x14342bc81cc84e7 0x1174071801905be 0x1e043d28a730282 0x2ef4372884f109a)) (q (w 0x282c11a81fb0be2 0x17421883e507de 0x13bc65d83f30d0e 0x13c4133811b11ea) (w 0x11543c787f30f2e 0x444726834b0722 0xd4a00cc7610d8a 0x1b1408886990e32))) (q (q (w 0x69a00cc0190ec2 0x221c328830507ea 0x100410489a50be6 0x160c46585370a56) (w 0x139a02ec1b1192e 0x36c0b181351c5e 0x1a410481411196 0x9c44d288870a56)) (q (w 0x17425c84bf098a 0x26d44738965133e 0xc8c009405d8362 0x80c13d814282c7) (w 0x9ec02e41cd8222 0x29ac4e3854d0ac6 0x17420fdc9910222 0x80e36287790efe)))) (q (q (q (w 0x15a42b283831349 0x97439488e700ba 0x1b9443b82730e56 0x271402f89b50d8a) (w 0x17211ac9910e4e 0x176473899f07ee 0x10bc00c846b05ba 0x13bc27883ef07ca)) (q (w 0x8d442289d91976 0x26fc02f8727138a 0x264410186c50dc6 0x69464d88448033) (w 0x13d410186c5196e 0x645378163196e 0x33d200cc9910d8a 0x1160228431034a))) (q (q (w 0x39c0a080150661 0x26fc1f587ac802b 0x1d8c35b80150eaa 0x26443628cb7109e) (w 0x7e4022423592fe 0x53a022c99112fe 0x1adc4f28045046a 0x21144ec84ef02aa)) (q (w 0x264410186c5196e 0x1142188236808b 0x25fc3a6879509de 0x27644f2801502aa) (w 0x213c3b186b7108a 0x264410186c5196e 0x53e2188990808b 0xe6c3d582971a35)))))) (q (q (q (q (q (w 0xcb40a78cf5046e 0x13bc3d287cf137e 0x25fc3a687950e9e 0x27644f2801502aa) (w 0x213c3b186b7108a 0x264410186c5196e 0x107c1184045808a 0xddc537414f92d2)) (q (w 0x8d618085ba8407 0x8de11f824b086d 0x92e17c820f0189 0x92c148831f019d) (w 0x1b742c4804d1aa2 0x25a4118814f0be2 0xda2026c43f046e 0x92c148831f0406))) (q (q (w 0x33e36e85891aa2 0x2e9c10a82350189 0x80c13b40cf819e 0x8c01285a90cda) (w 0x83c13b4203974e 0x83e1bb830108d2 0x8c13684db0651 0x80c1078a6e846b)) (q (w 0x16fc24e8ac9019e 0x53c2f886dd0b12 0x33e21f89690462 0x21c17b80710185) (w 0x25941bb8042829f 0x1adc07282530382 0x141c4e389910d8a 0x8340bb824c8087)))) (q (q (q (w 0x232c02181a1064a 0x27c092829b0cc6 0x76414380bf029e 0x7041e589648087) (w 0x118406d86b704a6 0x10c148816701b2 0xc8426b86631196 0x1b1403881250fe2)) (q (w 0x2944c88507138e 0x30c02c80bf013e 0x1403a404383b2 0x18c411640d9826e) (w 0x32dc4238ce31356 0x49631086c501ca 0x232c09286130b75 0x141c4e3818d0756))) (q (q (w 0x14dc0d18582824b 0x840448cd1024a 0x14dc06c829b004a 0xc7c04f899103b2) (w 0x147206cc0a50522 0x14ac2b2816b0df6 0xa4406c8271134a 0x22206cc0a7014a)) (q (w 0xef417a8271055e 0xec4de41258632 0x1a641898311143a 0x26ac14787650402) (w 0x26fc15985a7075a 0xee149899112fe 0xb244d5863d05d1 0xec3108d0b1196))))) (q (q (q (q (w 0x21143d2876313b2 0x49465b884f108e 0x8c012802119d2 0x2644362834b0022) (w 0x4dc03a80c300b2 0x271c061804301b2 0x2fc053809f0a0e 0x2fc053859b03b2)) (q (w 0x134067401183b2 0x1bdc1e985348043 0xee1918402804b 0x16a2021c64b13e9) (w 0x1a02026c631084a 0x1cdc4ad80758602 0xe0c318857d0462 0x172427d845b097e))) (q (q (w 0x303a04fc5f10bb2 0x17ac04f898d001e 0x10b455c409f89f6 0x47c1688cf5129a) (w 0x2f457b8033056a 0x135c0f1819307d2 0x232435086af0996 0x39407380df09d2)) (q (w 0x13ec4c7845701b6 0x1424454897b0a6e 0x168431c83a70b56 0x16242d280d7042a) (w 0x270c2f785c9084a 0x141c04f845b0706 0xd6417f80c28067 0x4fc0a081b100b2)))) (q (q (q (w 0x44419887c10efe 0x15423440bd861e 0x1561db83771592 0x1544a680330179) (w 0x22a427d898f08ae 0x18f41d380f30a12 0x169406b86bb03ee 0x116c1c189c30bde)) (q (w 0x16242d08639138e 0x27c28384250b92 0x16242d08639019a 0x10942e4845b0706) (w 0xc0c34040338a0e 0x1f043bf8dfb110a 0x22a44b183b50656 0x271c03a80db097e))) (q (q (w 0x4a43528ce90e16 0x13431881f701ae 0x9242ee89c3097e 0x172404f80331366) (w 0x14dc212845b08ae 0x1a02019c5070a12 0x253202ac3010732 0xc3c0c4840b06ee)) (q (w 0xcac19888c9075a 0x1d8c35d80db087a 0x1c2c4e383d1105a 0x161435288a9131e) (w 0x22141ac8ae080eb 0x20ac17f8a73013f 0x161467483d100ea 0xcc22d84570252))))))) (q (q (q (q (q (q (w 0x26cc21885091152 0x14dc21284fb131e 0x121423d80551386 0xd641c240bd8a0e) (w 0x10c417f83d1110a 0xcc67480750b0a 0x13ec4c785091152 0x1544e18537084a)) (q (w 0x1d6283848508f6 0xd6425a81b70ed9 0x3365a888e5110a 0x334067c1e90811) (w 0x9ac5a888e50216 0xcc03a85a704de 0x26cc21885091152 0x270c21284fb131e))) (q (q (w 0x141c242847b00aa 0x1c844e34075817a 0x1d40fb8b63017b 0x121423d80551386) (w 0x1d62838537084a 0x336318863901dd 0x14dc21284c1090e 0x276458140d98a0e)) (q (w 0x88c1e1894c81cf 0xffc2da81010222 0x26cc2188b950c92 0x27c3f28a2f096a) (w 0xd6444289b30862 0x12fc318805481df 0x28403782f280ab 0x3c4175809307d2)))) (q (q (q (w 0x484113861300a6 0x169c356834906c2 0x121c03a80d70646 0x3ba03ac4250a6e) (w 0xcc22d80751aa6 0x13ec4c785091152 0x1d628380551386 0x18e41d380d901dd)) (q (w 0xcc02a89c300ea 0x142445484fb131e 0xa541a340758a0e 0x1424454805f129a) (w 0x2860f485071366 0x6f2066c5070199 0x1fbc2d487a503ee 0x221432f809f04f2))) (q (q (w 0x87416c8092813f 0x34546a240298052 0x24c0f1818b030a 0xa42d38ce9004e) (w 0xf7c60285ae804f 0x169c1b986470b0a 0xaa4156867d1192 0x121c01382fd0122)) (q (w 0x221404f89c3097e 0x25342188b950066 0x1424454807500be 0x109427d898f1366) (w 0x9e06685070a6e 0x3fc1b68367049d 0xc141658119080e 0x9e434f86ad19d2))))) (q (q (q (q (w 0x141c28485a90b4e 0x282014c1e9006e 0x22c0468029043a 0x9c2608089090e) (w 0x1d402f894d019a 0x14dc21284fb131e 0x141c4d985091152 0x13ec1f3898e804f)) (q (w 0x141c01389630053 0x13ec1f8816e804f 0x141c22d80270706 0x30c02380be8067) (w 0x270c01f80bc808f 0x116c013838300eb 0x9e283803312c6 0x26f2019c0f91a91))) (q (q (w 0x50418986110082 0x1e04100847f0822 0x1b4423881d0ec6 0x22642787a50eca) (w 0x23606f83130661 0xe742c482150a95 0x2674275829c8123 0xe7c13e40938a16)) (q (w 0xec4614409f8482 0x18a410285908143 0x2c1c38640bd8d76 0x33fc37b866b0ca6) (w 0x18bc1fc80f30cf2 0x162412e8245062a 0x179418089951326 0x255c2e485f10bb2)))) (q (q (q (w 0x371a061c03d0e56 0x39419b88bb0202 0x1e041d683d3117e 0x35a066ccb7109e) (w 0x6cc0ee814300da 0x2ca445f86a50d52 0x264c150862f0666 0xce409440d98d6a)) (q (w 0xdac2c485f307f2 0x1172077c6db0c5e 0xbd419181f704aa 0x6ac5de80db01aa) (w 0x79415088bf0366 0x1f3c1a9830d0f4a 0x42436386e5109e 0x1b9442787cf156a))) (q (q (w 0xfbc084815101b2 0x6ba06cc1e50d8e 0x14c40708171015a 0xc6c0e9839305da) (w 0x1ac207fc2a10d52 0x26542c287030db6 0xf742c8802f077a 0xbd419181f7043e)) (q (w 0x40406d80ff01aa 0x1a410481bf04a6 0x18dc4c9855910f6 0x134c0f286210c5e) (w 0x1e0415088bf048a 0x211c40e884f0f4a 0x13e207fc6c70dca 0xb3408084a900c2)))))) (q (q (q (q (q (w 0x21ec0d8806d0412 0x134c2ac8d450076 0x213c3c082a1117e 0x2cac38980e10d3a) (w 0x4660f2870d0df2 0x462030c49300c1 0x91436386e501fe 0x4b409383a281ff)) (q (w 0x1a7435284f903aa 0x126c59480e100c2 0x1ad44c9862f0666 0x36446d81e501fe) (w 0x432070c24509a6 0x79412280e11442 0x21ea06cc0d911b6 0x32541d6855907be))) (q (q (w 0x236c0a588bf01ca 0x1f3c3c087630512 0x30c06c8bd1109e 0x10412f40d9807a) (w 0xc443ad883f0282 0xcbc15a806d122e 0x36bc1d68b0706ee 0x1d8c1ef887b0ab2)) (q (w 0x39442787810f4a 0x25ac0a588bf17a2 0x1adc1f8865f132e 0x33420782388083) (w 0x22fc36081b301ca 0x91436f83d3160e 0xa9427c40cd8d6e 0x3fe1bb840281c3)))) (q (q (q (w 0x6cc072840f0602 0x10446d80cd0d6e 0x14f4083410d8d82 0x388408e87b5011a) (w 0xddc43d806d0402 0x1aa44c981f505de 0x151c24886210c5e 0x207408688bf1c2e)) (q (w 0x211c3c087a50ec6 0x1b7c4b58bd1109e 0x236c06686b7048a 0xf406189410082) (w 0xf34201404181b2 0x250402081e5052a 0x227201ec03d01b2 0xe2a01ec03d03fa))) (q (q (w 0x972020c6130472 0x1f201ec06b007a 0x8ec0258291041a 0x236015809c80d7) (w 0xc7411986a906f1 0x13e2061c1e50646 0x4040f840cd892a 0x38603080e081b3)) (q (w 0x41e1cf823d1aa1 0xf2086c1e50e19 0x13ec05c403d8e52 0x48601e800f0233) (w 0x12a4262859308a1 0x49e28488aa824b 0x3102094c12114dd 0x17c4a7407780ee))))) (q (q (q (q (w 0x46c022412d936a 0x345c15e884513b2 0x213c3e7811106b6 0x484609404596ee) (w 0x53e16d8bac8237 0x1ca0b3c1e319c1 0x78c247416f8682 0x1ae035827682e3)) (q (w 0x34005800707b1 0x48438f8230800f 0xeb42ac88868017 0x39468483df11ce) (w 0x22ac4658289061e 0x46c0948121129e 0x1b9442787810f9e 0x1c7c360800b0d6e))) (q (q (w 0x22ac2188124801b 0x13ec05c871f136a 0x29cc006853b191e 0x48401e86e5109a) (w 0x2c360811b0252 0x484590400d8d6e 0x1c7c022894e824b 0x342a684fb0172)) (q (w 0x48401e814f024a 0x4a408d83010016 0x56e090815a829f 0x3601e85090019) (w 0x26d469687170039 0x1f3c4ec8a2f0e3e 0x4845bb884f108a 0xf40a781190016)))) (q (q (q (w 0x36006854d02b6 0xfbc08481510411 0x239c1bf8887003b 0x4a403d81250242) (w 0x10240ed81e90e3e 0xf418083230076 0x4620a7c1290236 0x494090803d025a)) (q (w 0x1c7c094800d00f6 0x2c0ad800d029e 0x484093803c801b 0xf7c06788868233) (w 0xc041bb8df31196 0x78c1ed840e824f 0x4a4090803d0362 0x7fc211414f8d6e))) (q (q (w 0x1ec405a845d0b2a 0x11543f9861d018e 0x44c2f0846d0506 0x13ec05c84310f86) (w 0x28bc539812700da 0x21343c087a513b2 0x46465b884f108a 0x15cc4bf89bf136a)) (q (w 0x197c0948121007a 0x3400586c10236 0x13340698c408017 0x2a05ac9c90d32) (w 0x10401d400b8e3e 0x13ec00940c78602 0xa54090803d0027 0x1c7c094800b001a))))))))) (q (q (q (q (q (q (q (q (w 0xf428481248017 0x3ac0a880e8801b 0x1145bb871903f6 0x4a41f8803d0ae6) (w 0x48400585ab0236 0x11600680b90222 0x5c4329823d00f1 0x25c0f088cb085a)) (q (w 0xe7c090800d007a 0x4a408d83010016 0x8f4028844280f3 0x25e2c4839f0ca6) (w 0x398c3e0877f00b9 0x5c446580e5192a 0x101c1d68079012e 0x2c2d583f10ae6))) (q (q (w 0x3405c81110602 0x13ec022896900aa 0x4a401e811b0242 0xfbc07289de80bb) (w 0x78c4f988cb0212 0xf42b9805d0362 0x1b04006812907e2 0x6cc129405d8242)) (q (w 0x232c5a880e511ce 0x27c6f9802100b2 0x1744a783770482 0x4a401e839f0602) (w 0x3435b800b0236 0x5c2010c1210d82 0x1762f9858917ca 0xc144de82011356)))) (q (q (q (w 0x6940aa88870866 0x158c08e85e31196 0x16ac09482e30216 0x2e4036897f0016) (w 0x276442787a50f02 0x1144a78c65108a 0x46c360800d09f6 0x48401085f1007a)) (q (w 0xdb407c808e80f3 0x1a9435686ab07b2 0xb5416780ad0156 0x198c0b88653048e) (w 0x152c04c408f8dba 0x442f98589009a 0x221c4d581f7098a 0xf7c48b80890656))) (q (q (w 0xeb404788cb01ca 0x13ec4df897f080e 0x253c42787630f02 0x30ac33685be8023) (w 0x7dc11185f30b12 0xf8422e825f1356 0x1e4473801105ae 0x1143d2894f0dba)) (q (w 0x53c63284fb109e 0x1b0401085f100da 0x46c0948121007a 0x3638f800d0016) (w 0x194c083858914fd 0xe7c19f840b0c26 0x25a2008c3230602 0x88c0a8827701ae))))) (q (q (q (q (w 0x4241f786930412 0x4540b7402180d2 0x253c18c8041013e 0x7a446588870042) (w 0x239c00881b103c6 0xf40b180b70db6 0xe7c03d81250242 0xc8c08d83010016)) (q (w 0x4638f800d0252 0x4440e681fb0031 0x46c1f885730172 0x17c401e800b0b56) (w 0x1ec092801100da 0x13ec0908129001a 0xf408d82cb02b6 0x4a005c129001a))) (q (q (w 0x4a4006803d052a 0x740ad40138242 0x27cc46588870026 0x15cc00581e303d2) (w 0x1ec09283f10242 0x17c401e8129001a 0x260a005c71f0022 0x29c003400d8126)) (q (w 0x4e006889c8023 0x6607b8b4d05e9 0x6d200ec531000d 0x4406040218212) (w 0x1a008c1cf1822 0xc0c6088011097a 0xf611c8b068023 0x351400381610351)))) (q (q (q (w 0x7441e984d903e6 0x460e780108083 0x1a9432a80f3000d 0x2fa2022c6810cf2) (w 0x22627e807987e2 0x24e1fc83831085 0x267204bc56d08dd 0x22427e809989f6)) (q (w 0x306431780448113 0x1aa41bd81f4808b 0xc9a053c3d30e1e 0x1b42a240ab8772) (w 0x397c4ce40ad91f2 0x258c1e983330173 0x14145cd40c18a3e 0x19fc3c084950926))) (q (q (w 0x16ac29e893b1046 0x26cc7208bf081d3 0x210c0dd865501d2 0x52c0f98b2b11ca) (w 0x9436f84d30102 0x385c31083d31c12 0x397c4d484910df2 0x3044d486bd0402)) (q (w 0x2244b1899d0a3e 0x184066844c804b 0x1bdc2148e3f05ce 0x18bc24d8c190f66) (w 0x1b7c269851f0666 0x5143bd8a1f1cbe 0x306044896300da 0x33603685e91409)))))) (q (q (q (q (q (w 0x39406080e99352 0x147c01288c90386 0x9627e88a9133a 0x4243e6877f1509) (w 0x77c47288850512 0x3061e9840503a2 0x25c5d1806109f1 0x27c437b84291c7e)) (q (w 0x18bc24d8c190f66 0x287c72f809789a6 0xd540a288e50ef6 0x3a407281c300da) (w 0x30446481c301ca 0x147c012894d04a2 0x22a40448963133a 0xbac07f402589fa))) (q (q (w 0xf4c1998e5e8183 0x7d472f40e992c6 0x1aa434e83d306ee 0xd400040eb8922) (w 0x540cc814309a2 0x1dfc3c585110192 0x1f3464887a7143e 0x4241f785870f8e)) (q (w 0x26cc2ad81bb0512 0x2040a5810711ca 0xf4c28f8e0912f6 0x1af424886ed0d3a) (w 0x253472f86cd061e 0x13ac07489a901d6 0x267404489630a3e 0xe6437b80448003)))) (q (q (q (w 0x5604083011832 0x2244b1851f1cbe 0x5e41974035933a 0xfbc3e38c91143e) (w 0xc3c36682890212 0x13f405c404581ca 0x1dcc50f80ca8193 0x210c09884890ef6)) (q (w 0x1bdc31a888506b2 0x26ec38787130ab2 0x20415a80e512f6 0x6b42618b8a81d3) (w 0x75c075c0a515c6 0xf7c0a2888500b2 0x7c43e081010efe 0x70c07483ad065e))) (q (q (w 0x112074c08101ca 0xc3c07488e50ab6 0x148429289630a3e 0x362022c0890386) (w 0xeb41b28363061a 0x1b7c1bb80c10472 0x26740e18045129a 0x1af400088c901ca)) (q (w 0x22a401280351352 0x258c28f80c90102 0x267441d808909fa 0x79c203400189fa) (w 0x632012c1d10932 0x388c04283bf02e6 0x1607c800503be 0xd602c819f06b1))))) (q (q (q (q (w 0x37ca000c4fb0001 0x13ac105404586ee 0x60008089826e 0xeb45838063180d) (w 0x12cc442855903ae 0x1e1440c857b0952 0x277c3bd87810e32 0xd5447281c3027e)) (q (w 0x13dc5b8406381ca 0xc0400a83990c5e 0x28bc11780ca802b 0x1de43be8a1f0ec2) (w 0x2c1a060c30f0ef6 0x1642ac81d701d6 0x3041ef8145110a 0x18c08081030eaa))) (q (q (w 0x1b444bd89bb0002 0x65c072835511ca 0x242e7830f0386 0x544d486bd061e) (w 0x2641d88c90386 0xf61b1803d0805 0xf2031c377025e 0x26a01ec30106ee)) (q (w 0xbc3d78b710e12 0x2c1c11c8275005a 0x2aa403883770602 0xddc1808403007a) (w 0x2ccc180806303da 0x244a6883b06ee 0x2e4454899d1366 0xb5405284c68013)))) (q (q (q (w 0x194c0e28a9b0cfe 0x5a016c39f047a 0x71427c82230202 0x2dc41ac8b8b0876) (w 0x2c1c04085590a86 0xe7c36d84d3005a 0x18c4a686cd061e 0x22a446480e50602)) (q (w 0x8d200bc0b90012 0x2ccc13b81ed00de 0xc041bb8241013e 0xd544a6402d873e) (w 0x267400b88e5005a 0x2445488c901ca 0x264ce883b0172 0x5e004814b0171))) (q (q (w 0x274215808513a9 0x385c00a82c502da 0xf4c06d85470922 0xd54472401583e6) (w 0x2e40048015002e 0x253200ac8a9133a 0xc041e9801501fe 0x2fa415d80090172)) (q (w 0x2342154009933a 0xccc63a87af0922 0x560f9854707a6 0x2ccc128812f0081) (w 0x4e41af401783a2 0x1324364894d0456 0x24c5c580611366 0x25c298854316e2))))))) (q (q (q (q (q (q (w 0x25ec4dd862f0936 0x1de43b0877b143e 0xb6269806d028a 0xc3c11183b31299) (w 0x26a40768765061a 0x5143be87a1005a 0x564041402d80da 0x15bc0bf818103fe)) (q (w 0x1dec50f89170f0a 0x72a017c0e5028a 0x2aa41488219010e 0x57c5b880e10caa) (w 0x134c317867d0666 0x165201ec3050dbe 0x17a416482b70c5a 0xeb41d7803d1352))) (q (q (w 0x12ac2598885005e 0x15ec4a684a9095a 0xb4472855b06aa 0x197c4bd89bb0002) (w 0x20643be87a10ef6 0x70c03681450f02 0x258c41d86ff01ca 0x267400480b91192)) (q (w 0x64ce80791152 0x36c4d481bb0199 0x542a3833311ca 0x267445483d3002e) (w 0x258c00080b90012 0x267403c899d1076 0x2c426e400189f6 0x18c40458047017e)))) (q (q (q (w 0x2618284c503c6 0x627e80890001 0x5600182fb12b5 0x1df430887a10ec9) (w 0x5140768421052e 0x804056856f17b2 0x4153401780da 0xb403a899c805b)) (q (w 0x6fc09e402f92c6 0x263a01ec88506b2 0x11e000804187c6 0xba031c0271085) (w 0xb0a017c9c30e5e 0x1a64146407181ca 0x412c40758ef2 0x287c531887480f3))) (q (q (w 0x3002040c1410ef6 0xf12041c4570972 0x210c09a84e71c5e 0xa2a042c4bf1aae) (w 0x263c1ac803d00ea 0x502043c0e50002 0xddc036828b00ea 0x3940438305019e)) (q (w 0x22a4000802f131e 0x11442578b0480eb 0x1fac05080ab0f86 0x1df450f89d911e6) (w 0x10c40a0877b0ef2 0x21e2ee806d0d76 0x24ec53f85870699 0x30042a680271352))))) (q (q (q (q (w 0x14ec2188195082e 0x2264d985dd1192 0x64420383cf010a 0x25ec442808701b6) (w 0x26cc4548001131e 0x232429d8083138e 0xf3c0444085805e 0x21418284c50ab2)) (q (w 0x253403a88c9008a 0x1c6407a812a810b 0x15c40cd87b90e2e 0xc3c35d80e50776) (w 0xd46ab8e3c810f 0x55c621403586b2 0x20242c385cf0f9e 0x153402a82d31352))) (q (q (w 0x65401784171802 0x17c16e899d0862 0x2324000898f1152 0x1314015813480ab) (w 0x210c27383c519a2 0x36c02a84bf1aae 0x14ec04180350102 0x17c18080871192)) (q (w 0x267421888a9005e 0x214000898f05ba 0xbc16e899d13ee 0x1e44e3819512c6) (w 0xae000898f1366 0x15600085730a1d 0x1ee403287191935 0xeec2b8828b0336)))) (q (q (q (w 0x202032c30f0d76 0x194464853b006a 0x3c4e385ab0602 0x2534000802f131e) (w 0x126446440359152 0xbc03682510516 0x196454894d061e 0xe7c18080910049)) (q (w 0x38f409a8842804b 0x1e629d808302ce 0x79c34082b10325 0x355c2b28383097e) (w 0x126429d802500f2 0x22a406d80e51192 0xc04000898f001e 0x19401a802f073e))) (q (q (w 0x44c7800f138e 0x16f40ce8396804b 0x17cc2c4825b1856 0x13cc2a689a9085a) (w 0x1a644f281f70402 0xbc4548571087a 0x44c7800f138e 0x1de44ec877b143e)) (q (w 0x20c019848a806b 0x14ec1828b2b0322 0xce36e8001011e 0x232407280350281) (w 0x1b2c1eb806d0066 0x26744fb80250dba 0xbc4c7802b00aa 0x22a4000819512c6)))))) (q (q (q (q (q (w 0x7e45178618804b 0x15bc3bc869703fe 0x1b40df83df04c2 0xae1dd80e50bba) (w 0x24ec1b3865d1535 0x355c01383050ab2 0x22141d2819d1c72 0x26ec4bd88c90056)) (q (w 0xfc4e3802f1152 0x263c4d98431172a 0x59c6b7402b8002 0x28bc02180b4806b) (w 0x208c40d876313b2 0x80423c86210b22 0x9c4d4893b0b0e 0x15346ab846b097e))) (q (q (w 0xac29d8083006a 0x26cc5ca84310bba 0x44c789bb12f6 0x271c35d802f1152) (w 0x28e41ef402b807e 0x22140a9851f037e 0x15a41d281a90b06 0x22a4072802f0972)) (q (w 0x6b40268d56806b 0x2f344d480af0be6 0xc340fb8201023e 0x22140df82610ade) (w 0xeec45480e5005e 0x114c21784b68087 0x231421081470f32 0x1efc3d087eb137a)))) (q (q (q (w 0x26a410085e9087a 0x38e46ab846b004e 0xd40ce80430166 0x16ac01988c90776) (w 0x271c1eb806d0056 0x1544ce89f7007e 0x654017865f12f6 0x2534082810f0202)) (q (w 0x263c45480250222 0x5c2012c9630002 0xeec038402b9c32 0x263c21881e08067) (w 0xd601288e50002 0x39401e80e70ef1 0xddc02280cf1192 0x42c4d98035129a))) (q (q (w 0x44c7802511ca 0xc0402a899d1152 0x57201ac02f12c6 0x20dc3278281058e) (w 0x55438e80a30f06 0x201c43181a519ce 0x1f343e787790f16 0xfbc144842f1976)) (q (w 0x1bbc08581e10066 0x12419e40338ac6 0x33c13b802300e6 0xddc36e8241013e) (w 0xe7c3658033129a 0x263c18080350b56 0x239432f88a90002 0xfc4e3802f004a))))) (q (q (q (q (w 0x8e4b18055133a 0x2534667805f0065 0x263c01288e50cbe 0x271c01788a90002) (w 0x258c02a899d007e 0x5340b840358046 0x135c13884190942 0x38f4002800909d2)) (q (w 0x4cc50e40058a76 0x161c10089fd017a 0x36c06f80051352 0x207444281a50282) (w 0x10740db87810ec6 0x276c4e888091006 0x26ec4bd85631606 0x1774218806d005e))) (q (q (w 0x271c01a80751192 0x8c02a899d007e 0x263c01288e50216 0x26cc4b188a90002) (w 0x39c3bc811c800b 0x26cc0028305110a 0x23940858963005e 0x22a4000898f004a)) (q (w 0x158c34640058046 0x42c07281b30776 0x44c7802511ca 0x1544ce803f138e) (w 0x189a004c8a912c6 0x1a5402e89a90bd2 0x339c27880d31882 0x287c40e89d913ca)))) (q (q (q (w 0x27443bd8779085e 0xbc4dd897b0286 0xfc4e386bb0216 0x1b44b18055133a) (w 0x1401a88a90046 0x158c36580091192 0x44c7802511ca 0xae2f9802a807b)) (q (w 0xadc2198307135d 0x4cc27789e50882 0x1df450f89d90f42 0x804036877b0ef2) (w 0x310434a86268087 0x20744ec8ce709e2 0x10cc4de879d0f36 0x17a4036810b085e))) (q (q (w 0xc1c34b80bc808b 0xadc2ca81330eb6 0x200c3d28763103a 0x37c02285e31012) (w 0x17a402181a50282 0x131401589a90402 0x158c01e81b7110a 0x197c4dd897b0d96)) (q (w 0x94472810b005e 0xfc4e38001131e 0x1b44b18055133a 0xd41a588a90046) (w 0x2446480050b56 0x26a412d80628057 0x158c4e88043085a 0x22140b281b7023a)))))))) (q (q (q (q (q (w 0xac1828b2b05e2 0x16ac36e80091192 0x1b401a834b000a 0x42c01789bb0046) (w 0x44c7802511ca 0x267401f89c71152 0x11a002c96300aa 0xcba002c0050e4a)) (q (w 0x1de450f89d90036 0x2c1a004c1410ef6 0x6e202840905d6 0xb44ce85090009) (w 0x157c0ac8512800b 0x961f389628047 0xd5a015c72301b9 0x35ea016c0050002))) (q (q (w 0x6a015c02d0056 0xafc4da401b871a 0x3c06e402f9142 0xf62838004806b) (w 0xc44c8402b8056 0x10e1ab89648063 0xc2022c02d12c9 0x11e0028001030e)) (q (w 0x15541c484911185 0x26d44ad869d0532 0x140018015132a 0x50200ac0470056) (w 0x44421880090cb6 0x2ccc0d882e08093 0x221c4398555071a 0x11c015800510f6)))) (q (q (q (w 0x1d8c33a80c4809b 0x48c18488090446 0x75c00d40558aaa 0x29ac4ab88db0037) (w 0x1a4026830300aa 0xe3c0f0804900b2 0x5421880050056 0xd5c4a74049808e)) (q (w 0x124026c0050002 0x1b641be86ea8093 0x7242aa89d080ab 0x16643488bf00d2) (w 0x239a02ec38d0931 0xbec02e869d0922 0x140158059008a 0x10c40f0811101ca))) (q (q (w 0x6c4654045808e 0x14000804300ba 0xe345d0401b8056 0x239c45688d507a6) (w 0x78402283030036 0x11c218802b000a 0x9a417d401b81ca 0x6c4a78939116a)) (q (w 0xe3c02a804901ca 0x5600a80050056 0xeb4180838d0805 0x10c002802b002a) (w 0x142838001000a 0x237c02e88c2802b 0xc4ca8033005e 0x4dc015865f000a))))) (w 0x6e02386cb0dfe 0x17c0d104c5 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,2040039),(2,16643981365),(3,14631420108),(4,2353014555968036982126065687363592),(5,121),(6,123159664861280),(7,2072663),(8,72845824128356207287140392),(9,123159664394264),(10,4575332997423182446617),(11,17614380569795090994642071130776739860),(12,66497856856305024539598900),(13,4543737633856497872682549470625817),(14,139103053660364),(15,62871669760841433184608308),(16,10330424396301230874632),(17,1032479775090480891390486372381),(18,136352327729239),(19,125909182554232),(20,136354542321729),(21,16107110453),(22,16979525685),(23,32071357797470843311482880592932184084),(24,136903559970902),(26,131949717626967),(27,139103321989303),(28,4827787959666002072814074915397640),(29,869298093987102760),(30,15100477493),(31,16980385985),(32,136353804157048),(35,8053768245),(38,819723309955858485),(39,136901613223976),(40,8892371100947820437639),(41,106115556941876),(42,136904768413736),(43,136902151184436),(45,8458074321168365905515481684746257),(46,9187564022331096670248),(47,463918594066292761),(48,1085497266461532336),(53,574460400068223070638363279400),(55,79723788034088),(59,2182529575755597087560306168418967103093982491587425673241),(61,12953264180),(62,8560118009300698333224),(63,15385147562957692182545),(76,136353871233120),(83,626472924587557002499610566813),(84,127008962437172),(91,8892344059559383654452),(92,136355549806712),(93,8560320677882342178868),(97,1139516819603095592),(99,9076883557890449113128),(103,1013416031379914897),(106,9334921797192131969076),(107,125905154768936),(110,138554572243041),(119,9335137995816192106548),(120,10000425012),(125,10537312308),(126,10000310324),(134,1139548160517480500),(139,11437373174605322559513),(142,10330361345906179227665),(150,76170812957718852141391897),(157,1117015317967151224),(164,16912449560),(175,1139543212245352635),(186,6287839163020111044943508718927876),(193,589328980125787105439928926342),(195,136903559979094),(199,138553900974177),(206,1117016417478754424),(208,1134989028707237940),(211,72845418376549429549342860),(220,1085494519158644788),(227,1261043631469543441),(233,12013690932),(234,1062975421308510260),(238,584376917884796147473044504628),(240,391851654179627039),(242,139101174472756),(245,74357276821024790694813874),(247,15033958525),(259,881448370804924729788666847237),(260,1261023840260243473),(261,8053768216),(264,90718635196456),(265,8892199941622528860320),(267,125905692565556),(269,125905155432500),(271,1026915284114505769),(272,828752501322965044),(284,100617059360808),(287,100616522227752),(289,828760198978109492),(299,846777896961998900),(306,1121502422369714199),(312,14161658060),(315,8560118009300832780328),(319,1253500),(322,136901614297140),(328,12483674284),(330,106115288719412),(335,1135037413527888044),(336,16979828788),(337,106115557187636),(341,5111763977345266581832408299274279),(348,614090199131996715687700930599),(349,138555109933176),(352,123709420404822),(357,1085473625350602804),(366,16643792983),(370,31133566489221897969254408),(373,106114751782952),(378,846774597487591476),(381,1121531563320287272),(384,132504104607784),(385,132503030603816),(389,1044961019980455988),(395,9335137989766461972532),(396,12282388532),(397,12550823988),(398,846777896022474804),(401,106115287646248),(402,101717106917416),(409,1139543212245614780),(410,138551351017569),(413,1121496923536261172),(417,828760199582089268),(418,139100905914420),(423,1396149973036613654),(424,138555176222744),(427,16980582614),(428,1116971880478351369),(430,31133049881308641494245398),(439,1139516820878950452),(440,869298094457880628),(442,68916889231285581740482612),(448,869295893823758388),(449,1085494519159013581),(451,68010194789996373361197108),(453,1107991623487504436),(454,136902151184424),(455,136905372803112),(456,1491011),(458,136904835899432),(460,132506789388328),(464,1080992019110461481),(468,8412152194057900466201),(480,9335174025162362724404),(483,9187347844052431306804),(484,103366442246196),(490,136904768413748),(492,9798992004),(499,136347495620673),(502,123153624596567),(506,76171219038347235610198157),(509,138555175993409),(510,1121528813735911607),(540,18740379517029239962648584),(549,138551350796352),(554,15053020595190753755202),(570,9335137996364336988305),(582,1085473625417711761),(589,1139543212245393585),(622,8892402629996791210129),(631,1540282755446259734),(677,1044961022799282309),(684,1085473625686139025),(698,9187564022332707307677),(775,123159664631894),(777,106115557081140),(841,2029313002488157380616),(939,1842008532686258180),(944,3383607),(953,14942340130748496445506),(959,3514649),(996,3137847),(1027,3514711),(1034,609122116668419396535401037911),(1038,3416421),(1042,15237433991081509568537),(1057,1117012568181407864),(1145,124825649627337670324174870),(1210,869283249305419806),(1214,1116972980930379896),(1228,14905446623357811671084),(1256,28412966809682178847457288),(1260,3383639),(1265,292182262238213470250569220113),(1278,3800484194429417340950),(1284,139104060145843),(1285,262470492037476332793527459884),(1303,3383655),(1318,1396163717401862163),(1321,1139543211641258141),(1330,136905304703072),(1333,138555176222816),(1365,1612345298226176038),(1395,136355548995704),(1406,8301904129064263073949),(1409,1540287703248265241),(1429,132504104681649),(1433,1139543209829400736),(1442,9076874545743393079471),(1489,9150553421901131186296),(1504,869283245211238428),(1507,12101532530699875459097),(1524,16644571233),(1539,72845455265533977341075596),(1546,101167352037399),(1559,1121531563320582328),(1569,272378244514564324466885181462),(1629,15237433991081979469849),(1679,107603142224867673034735652),(1711,9150337241971252297848),(1783,10367493555622657843225),(1785,1085491218207932573),(1786,10330568524684251570196),(1800,136902083346496),(1802,136901412257846),(1820,8892344075504718176401),(1822,8892344075504718160017),(1828,1139532766213562525),(1839,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695053 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xeec20587231781 0x17445f4033875a 0xbc072872311b6 0x6c21881e10066) (w 0xe340158301008e 0x1c8c4a0401b800a 0xac1c780550036 0x5600a81ef000a)) (q (w 0x5200dc7c90e39 0x60a00ac0050a0e 0x2940378655097a 0x39245298011000e) (w 0x29ac2a3830308ea 0x22fc46d887b0a9a 0x2c0c0e384ef0e4a 0xe3c000843106ba))) (q (q (w 0x26543bf81110056 0x1f3440387310006 0x1400a8047022e 0x250439e804d0023) (w 0x4601e80150022 0x4200ac02d07f5 0x14015838f00aa 0x41ab812c8023)) (q (w 0x11c00880050006 0x17c70a402f8e46 0xf628389948067 0x10e0028003005e) (w 0x1402380330021 0x63a017c02f0086 0xc2838995005a 0x1c8c4d54033800a)))) (q (q (q (w 0x155460a89d08087 0x1b417282230862 0x15d42468868808b 0x1140d881c90386) (w 0x141bd83fd0086 0x11c008802f0056 0xb6019802d0896 0x39445f8547014d)) (q (w 0x2ccc4c981b1002e 0xdec1fe899712d6 0x177401786d9006e 0x384401580050022) (w 0xde0168033000a 0x10e085856313a1 0x39445f857512ea 0x442ee806d002e))) (q (q (w 0x25ac4cb80470862 0x1401783fd1326 0x305400440178056 0x15d41d688bf01ca) (w 0x88c00b81b1080a 0xdec1fe899305ca 0xcc017802b0a0e 0x1aec008806d008e)) (q (w 0x14016803714d6 0x26002802d1c22 0x2439880150009 0x1c8c1ab83508013) (w 0x460008009000a 0x4400ac5070025 0x600280010012 0x72002c383000d))))) (q (q (q (q (w 0x2c00040098a86 0x68411083d88003 0xc2c13b807d0096 0xc8c06b83990602) (w 0x407740118002 0x7600080c2802f 0x271a015c73114d5 0x2fa2016c00b09fa)) (q (w 0x35c00e402f89fa 0x264016802f0002 0x26200ec00b09fa 0xbe27e800b005e) (w 0x1a4c27c8ba311c9 0x253433e822b0276 0x85c14883710caa 0x1840e181d503ba))) (q (q (w 0x24464869d0d4a 0x57c0868a091366 0x5c24d83330542 0x1b40f284d30c5e) (w 0x26000803f133a 0x22a4004803f0171 0xb4017801d04fe 0x102004c4fd0016)) (q (w 0x37200bc0090016 0x29ac01589650022 0xac4b24011802e 0xff4096401d802e) (w 0x4400e80dd0006 0xc413f88ab14d6 0x5c1ab8009002e 0x4639180098012)))) (q (q (q (w 0x1200bc00b1151 0x32002c5690aca 0x2428484eb0e7a 0x36000807b12c6) (w 0x76000821b0a95 0x36005800d0415 0xd3c1a982251331 0x133429180228057)) (q (w 0x3600680168047 0x5e0e980f10485 0x13ec00580111339 0x5a016c00b131e) (w 0x357c13b40178002 0xe64180830b00fa 0x406b8323002e 0xce3928008805f))) (q (q (w 0xcc4b1802f15cd 0x1a017c0090016 0x38f433f85190ca2 0x64c04a8305098a) (w 0x258c02981e3070e 0x6e42f9801d0066 0xb402f89b30b12 0x9c29d802f001a)) (q (w 0x3ec0058011133a 0x2c0048ae70002 0xa445958050800f 0x14740b4816b12fa) (w 0x17cc00e819d1086 0x1a740dc80050b12 0x1562002c0010d42 0x7644284c5003e)))))) (q (q (q (q (q (w 0xfbc2b18def0041 0x209421682b8803f 0x44401c871913a2 0x1418d81ea8043) (w 0x184c14882711086 0x6e42c486530ca2 0x843bc40058002 0x44403681bf0412)) (q (w 0x1400e805f1366 0x7c4728723133a 0x23242f9872512c6 0xb402f89b3000e) (w 0x24006802f00da 0x267401380010016 0x1600580090e46 0xe443b98a0b0055))) (q (q (w 0x1457340078696 0x10a002c00b0012 0x2dc16588e50362 0x2b9c00ec001052a) (w 0x1b40048723133a 0xb4218800d005e 0xcc4b180a91366 0x4002800b129a)) (q (w 0x240c384fd000b 0xbac035400d800a 0x12010c2a30c26 0x255a00ac4eb002a) (w 0xc2c28383d90042 0x13c1ca80170176 0x5e000800501ae 0x5c006805f0029)))) (q (q (q (w 0x4401e80330022 0x3852006c0050006 0x36002800d0022 0x1436c8285185d) (w 0x22006c001001a 0x440068a650e42 0x412b4005800a 0x3600080568013)) (q (w 0xbd2008c0010529 0x418e40158002 0x8600080fa802f 0xc62013c00101f9) (w 0x40f2402b8002 0xbe000833a805b 0xf52019c0010c25 0x416540378002))) (q (q (w 0xf600083428073 0xdba020c0010689 0x41ba40438002 0x11e00083a8808b) (w 0xf1a024c0010781 0x41e4404b8002 0x13e000838a809b 0xe02028c001062d)) (q (w 0x402940558002 0x15e00080b680a7 0xc8a02cc00100f5 0x406a405d8002) (w 0x18e000821080c3 0xea032c0010649 0x4063403b8002 0x6000801880d7))))) (q (q (q (q (w 0x263a00cc05d00ad 0x14c004406f80be 0x1c653589c68013 0x2fa4039c00b1339) (w 0xb4180803a80eb 0x9c0318016805b 0x84004401787b2 0x5e02680168013)) (q (w 0x397a013c00b0575 0x1d4005899d005a 0x138c0284027804e 0x11c013402d8086) (w 0x164005899d1152 0x13f4013c00500ea 0xec30780308077 0xc616e8027804e))) (q (q (w 0x8e411f8041002d 0x3c013401780ca 0x52201dc723066a 0x182020c00f0e46) (w 0x10e006804909c6 0xe3c023c2ab1885 0x161c2e789fd0602 0x26ac4da812d0862)) (q (w 0xc275803506ae 0x14088834b001a 0xc401380410aaa 0x11c4fe40358076) (w 0x1421885870b9e 0xd63918034808f 0x1a8c36c8043129d 0x13a021c2fb071e)))) (q (q (q (w 0x27144a580170db2 0xb44a140178086 0x2052016c0051356 0x26d4096802b0db2) (w 0x1554275802d06ae 0x252a016c00d0006 0x5c01683a1006e 0xc400280410006)) (q (w 0x1c8c01a80270076 0xfb401340178e5a 0xc60f7802d802e 0x2aaa01ac01700e5) (w 0x10c451788f30556 0x13a201bc0050b9e 0x107401e8681053e 0x114422780db0952))) (q (q (w 0xdc3bc87e5027a 0x15443d81bf00d2 0x242b188bf11b6 0xe3c35086a3008e) (w 0x44402f82fb0602 0xb437f84eb0026 0x9c218899b001a 0x264c00189950b9e)) (q (w 0x140188035002e 0x2aac11183648013 0x9c00b8993145e 0x99201bc0050056) (w 0x347c33e403b8056 0xbc1788b4503ee 0xec09e80db0096 0x1f9440d8bc70952))))))) (q (q (q (q (q (w 0x6c403680370ef2 0xac36c803905f6 0x10c42e780091282 0xc00689950b0e) (w 0x4c4cd8031006a 0xb435c802709d6 0x1c8400280171326 0x262838003805a)) (q (w 0x36002800b1352 0x78c029821315f9 0xa009c30100ba 0x446f9401789f6) (w 0x5c00582c0804f 0x142400140178006 0xa015c00b1152 0x174014c9630052))) (q (q (w 0x3c038402d8016 0x1c94007c0030ae6 0xd62017c0170016 0x2394180801f019e) (w 0xc00988c90032 0xd64218801c8027 0x33c03586dd1366 0x258c1808013129a)) (q (w 0xac005802d005e 0x87a009c0170006 0x64c00080150552 0x15a000c0050042) (w 0x2c1f340118022 0x1abc0004015802e 0x78c029853b008a 0x1b400f4001800a)))) (q (q (q (w 0x5c00180011192 0x258c4a6802b0026 0x6600588e5002a 0x13740ba86470035) (w 0x5f438086210c52 0x50c44280e302f6 0x21543bc82091bea 0x4444dd86cb1976)) (q (w 0x271c35c86ef129a 0x232400b800d007e 0x544b1806d0002 0x4c015800b0006) (w 0x1a5c31482068037 0x29341a980070eae 0x207403f876108aa 0x10e43bd87790452))) (q (q (w 0x1ae408881bf0412 0xfd2003c06d0bd2 0x38e40ce81a70ca2 0x1c44284c5060a) (w 0x6c2a685610aba 0x25ec4dd86cb001a 0x4464803f138e 0x640ed806f1366)) (q (w 0x2534001801512c6 0x5c275802b0026 0x282a003c0050016 0x1334217807f00b6) (w 0x278c4e8877b0d2a 0x44436581bf0412 0x1b400685e9002e 0x194c1fa8c068037))))) (q (q (q (w 0x131418285590066 0x6a002c00503b6 0x1c00288850e32 0x403788c91366) (w 0x25ec4dd801309d6 0x271c00b802b129a 0x544b18019007e 0x1da000c0030016)) (q (w 0x13c434a842f00fe 0x1de440e802313b2 0x19c08e801d0ef6 0x23240f486b9110a) (w 0xfc0138039138e 0x23942b1810b004a 0x5c365800d0006 0x2c4bd89bb0026))) (q (q (w 0xa2002c0010056 0x2c00180050022 0x600185070002 0x24000800b1385) (w 0x2c00780168003 0x10e42 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h63 h64 h81 h95 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695053 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,(R Z1653 u95 95),Z2686⟩,⟨⟨Z264,Z3913,Z264,Z264⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,Z1226,(R u108 Z2255 108),Z3183⟩,⟨⟨Z697,Z4100,Z697,Z697⟩,Z1432,(R u108 Z2474 108),Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),(R u36 Z1728 36),Z2753⟩,⟨⟨Z332,Z3933,Z332,Z332⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨⟨Z546,Z4035,Z546,Z546⟩,(R u121 Z1277 121),Z2333,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z763,Z4141,Z763,Z763⟩,Z1470,(R Z2588 u122 122),Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,(R Z1813 u100 100),Z2802⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,(R u21 Z1142 21),Z2052,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4056,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1336 u122 122),Z2371,(R u64 Z3282 64)⟩,⟨⟨Z789,Z4159,Z789,Z789⟩,Z1530,Z2643,Z3569⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3885,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R u64 Z2867 64)⟩,⟨⟨Z465,Z3976,Z465,Z465⟩,Z1195,(R u108 (R u106 Z2154 106) 108),(R Z3050 u127 127)⟩,⟨⟨Z647,Z4075,Z647,Z647⟩,Z1387,(R u63 Z2399 63),Z3337⟩,⟨Z818,(R u63 Z1557 63),(R u36 Z2659 36),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R (R Z1657 u95 95) u128 128),(R Z2696 u100 100)⟩,⟨⟨Z286,Z3918,Z286,Z286⟩,(R u85 Z1064 85),Z1958,(R u57 Z2918 57)⟩,⟨⟨Z518,Z4020,Z518,Z518⟩,Z1230,(R u108 (R u106 Z2262 106) 108),Z3204⟩,⟨⟨Z708,Z4127,Z708,Z708⟩,Z1436,(R u121 Z2516 121),Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R u106 Z1758 106),Z2771⟩,⟨⟨Z336,Z3937,Z336,Z336⟩,(R u85 Z1108 85),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z554,Z4041,Z554,Z554⟩,Z1305,Z2349,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z773 u95 95),Z4145,(R Z773 u95 95),(R Z773 u95 95)⟩,(R u85 Z1493 85),(R Z2593 u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z981,(R u36 Z1828 36),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z424 1),Z3958,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1154,(R Z2060 u100 100),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u108 Z598 108),Z4060,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1340 u122 122),Z2375,Z3317⟩,⟨Z795,Z1537,Z2647,Z3575⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3896,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1024,(R u101 (R Z1904 u69 69) 101),Z2886⟩,⟨⟨Z476,Z3981,Z476,Z476⟩,Z1206,(R (R u106 Z2168 106) u122 122),(R u108 Z3098 108)⟩,⟨⟨Z657,Z4084,Z657,Z657⟩,Z1391,Z2417,Z3384⟩,⟨Z823,(R u63 Z1563 63),(R u36 Z2663 36),Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z923,(R u37 (R u1 Z1677 1) 37),Z2700⟩,⟨⟨Z293,Z3923,Z293,Z293⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨⟨Z522,Z4026,Z522,Z522⟩,(R u57 Z1242 57),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨Z722,Z4131,Z722,Z722⟩,Z1440,Z2563,Z3488⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,Z956,(R u36 Z1773 36),Z2791⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u36 Z2028 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,(R Z1312 u28 28),(R u106 Z2361 106),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,Z1507,Z2616,Z3528⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R (R u36 Z1843 36) u44 44),Z2838⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),(R Z2086 u42 42),(R u57 Z3014 57)⟩,⟨⟨(R u108 Z611 108),Z4065,(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1363 u28 28),(R u63 Z2385 63),Z3322⟩,⟨Z806,Z1541,Z2651,Z3591⟩⟩,⟨⟨⟨Z179,Z3902,Z179,Z179⟩,Z1033,(R u37 Z1911 37),Z2898⟩,⟨⟨(R u106 Z495 106),Z3990,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1217,(R Z2193 u44 44),(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),Z4088,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1422,(R Z2434 u127 127),Z3403⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R u36 Z2667 36),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨Z531,Z4030,Z531,Z531⟩,(R u121 Z1265 121),(R u101 Z2317 101),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,Z1446,Z2577,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1791,Z2796⟩,⟨⟨Z400,Z3947,Z400,Z400⟩,(R u21 Z1131 21),Z2045,(R u57 Z2951 57)⟩,⟨⟨Z566,Z4050,Z566,Z566⟩,Z1319,(R u106 Z2367 106),(R u64 Z3278 64)⟩,⟨⟨Z783,Z4155,Z783,Z783⟩,Z1518,Z2636,Z3563⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R Z2853 u127 127)⟩,⟨⟨Z455,Z3971,Z455,Z455⟩,Z1187,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1367,(R u63 Z2390 63),Z3328⟩,⟨Z812,Z1545,(R u36 Z2655 36),Z3616⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3908,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1038,(R u101 Z1934 101),(R Z2907 u128 128)⟩,⟨⟨(R u106 Z503 106),Z4003,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1221,Z2222,(R u121 Z3138 121)⟩,⟨⟨Z681,Z4096,Z681,Z681⟩,Z1426,(R u64 Z2455 64),Z3432⟩,⟨Z894,(R Z1627 u28 28),Z2678,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R (R Z1654 u95 95) u128 128),Z2688⟩,⟨⟨(R Z270 u5 5),Z3914,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u57 Z2914 57)⟩,⟨⟨Z515,Z4017,Z515,Z515⟩,Z1227,(R u108 Z2256 108),Z3192⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,Z1433,(R Z2485 u128 128),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R Z1737 u42 42),Z2764⟩,⟨⟨Z333,Z3934,Z333,Z333⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨⟨Z548,Z4036,Z548,Z548⟩,(R u121 Z1280 121),Z2339,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,(R u85 Z1481 85),(R Z2589 u122 122),Z3514⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z972,(R Z1815 u100 100),Z2803⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,(R u21 Z1143 21),Z2053,(R u57 Z3001 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4057,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1337 u122 122),(R u106 Z2372 106),(R u64 Z3283 64)⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,Z1532,Z2644,Z3570⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,Z1017,(R u101 Z1896 101),(R u64 Z2868 64)⟩,⟨⟨Z470,Z3977,Z470,Z470⟩,Z1199,(R u108 (R u106 Z2156 106) 108),Z3052⟩,⟨⟨Z648,Z4076,Z648,Z648⟩,(R Z1388 u95 95),(R u63 Z2401 63),Z3339⟩,⟨Z819,Z1559,Z2660,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,(R Z1658 u128 128),(R Z2697 u100 100)⟩,⟨⟨Z288,Z3919,Z288,Z288⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u57 Z2921 57)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,Z1231,(R u108 (R u106 Z2265 106) 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,Z1437,(R Z2537 u81 81),Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R Z1761 u100 100),Z2776⟩,⟨⟨Z343,Z3938,Z343,Z343⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R u121 Z2942 121)⟩,⟨⟨Z555,Z4042,Z555,Z555⟩,(R Z1309 u28 28),(R u106 Z2356 106),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z774 u95 95),Z4146,(R Z774 u95 95),(R Z774 u95 95)⟩,(R Z1496 u95 95),Z2594,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,(R (R u36 Z1839 36) u44 44),(R u63 Z2823 63)⟩,⟨⟨Z429,Z3959,Z429,Z429⟩,(R u85 Z1156 85),Z2064,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u108 Z601 108),Z4061,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1341,Z2379,Z3318⟩,⟨Z796,Z1538,Z2648,Z3577⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3898,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1028,Z1905,Z2888⟩,⟨⟨(R Z484 u42 42),Z3983,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1213,Z2170,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z660,Z4085,Z660,Z660⟩,(R Z1392 u95 95),Z2421,Z3388⟩,⟨Z824,(R u63 Z1566 63),(R u36 Z2664 36),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3924,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z525,Z4027,Z525,Z525⟩,(R u57 Z1245 57),Z2299,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z723,Z4133,Z723,Z723⟩,Z1441,Z2565,Z3491⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,Z957,(R u36 Z1774 36),Z2792⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,Z1128,(R u36 Z2029 36),(R u57 Z2947 57)⟩,⟨⟨Z560,Z4046,Z560,Z560⟩,(R Z1314 u28 28),(R u106 Z2362 106),(R u64 Z3275 64)⟩,⟨⟨Z778,Z4151,Z778,Z778⟩,Z1512,Z2618,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R (R u36 Z1844 36) u44 44),Z2839⟩,⟨⟨(R u65 Z443 65),Z3965,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z3015 57)⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,(R Z1364 u28 28),Z2387,Z3323⟩,⟨Z807,Z1542,Z2652,Z3613⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3903,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1035,Z1931,Z2901⟩,⟨⟨(R u106 Z498 106),Z3997,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1218,(R Z2194 u44 44),(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),Z4089,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1423,Z2435,Z3410⟩,⟨(R u21 (R u1 Z847 1) 21),(R u64 Z1615 64),Z2674,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z2929 57)⟩,⟨⟨Z532,Z4031,Z532,Z532⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R u63 Z3231 63)⟩,⟨⟨Z750,Z4137,Z750,Z750⟩,(R u21 Z1449 21),Z2580,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1808,Z2797⟩,⟨⟨Z401,Z3948,Z401,Z401⟩,(R u21 Z1133 21),Z2046,(R u57 Z2953 57)⟩,⟨⟨(R Z586 u28 28),Z4051,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1325,(R u106 Z2368 106),(R u64 Z3279 64)⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,Z1519,Z2639,Z3564⟩⟩,⟨⟨⟨Z149,Z3880,Z149,Z149⟩,Z1012,(R u101 Z1891 101),(R Z2856 u127 127)⟩,⟨⟨Z459,Z3972,Z459,Z459⟩,Z1189,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R Z640 u5 5),Z4072,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1369,(R u63 Z2392 63),Z3329⟩,⟨Z813,Z1546,Z2656,Z3618⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,Z1039,(R u101 Z1935 101),Z2908⟩,⟨⟨(R u106 Z504 106),Z4006,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1222,(R u108 (R u106 Z2250 106) 108),(R u121 Z3150 121)⟩,⟨⟨Z683,Z4097,Z683,Z683⟩,Z1427,(R Z2457 u44 44),Z3433⟩,⟨Z895,Z1643,Z2680,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R (R Z1655 u95 95) u128 128),Z2691⟩,⟨⟨Z284,Z3915,Z284,Z284⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨⟨Z516,Z4018,Z516,Z516⟩,Z1228,(R u108 Z2259 108),Z3193⟩,⟨⟨Z702,Z4125,Z702,Z702⟩,Z1434,Z2488,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,(R u106 Z1755 106),Z2765⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z550,Z4037,Z550,Z550⟩,(R Z1282 u81 81),Z2344,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z771 u95 95),Z4143,(R Z771 u95 95),(R Z771 u95 95)⟩,(R u85 Z1482 85),(R Z2591 u122 122),Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,(R u36 Z1819 36),Z2804⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),Z2057,(R u57 Z3002 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4058,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1338 u122 122),(R u106 Z2373 106),(R u64 Z3284 64)⟩,⟨⟨Z792,Z4163,Z792,Z792⟩,Z1533,Z2645,Z3572⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3888,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1020,(R u101 Z1898 101),Z2875⟩,⟨⟨Z471,Z3978,Z471,Z471⟩,Z1200,(R u108 (R u106 Z2158 106) 108),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,(R Z1389 u95 95),Z2412,Z3341⟩,⟨Z820,(R u63 Z1560 63),(R u36 Z2661 36),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100)⟩,⟨⟨Z289,Z3920,Z289,Z289⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u57 Z2922 57)⟩,⟨⟨Z520,Z4024,Z520,Z520⟩,Z1235,(R u108 Z2268 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1438,Z2541,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z1765,Z2777⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,(R u85 Z1110 85),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,(R Z1310 u28 28),Z2358,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z775 u95 95),Z4148,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1500,Z2604,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z983 u81 81),(R (R u36 Z1840 36) u44 44),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z434 65),Z3961,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u108 Z607 108),Z4062,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1358,Z2382,Z3319⟩,⟨Z801,Z1539,Z2649,Z3578⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3900,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1029,(R u37 Z1906 37),Z2889⟩,⟨⟨Z491,Z3985,Z491,Z491⟩,Z1215,(R Z2191 u44 44),Z3105⟩,⟨⟨(R Z665 u69 69),Z4086,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1393 u95 95),Z2426,Z3390⟩,⟨Z825,(R u63 Z1571 63),Z2665,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3925,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z528,Z4028,Z528,Z528⟩,(R u57 Z1248 57),(R u101 Z2304 101),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1444,Z2567,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,Z959,(R u36 Z1775 36),Z2793⟩,⟨⟨Z373,Z3945,Z373,Z373⟩,Z1129,(R u36 Z2030 36),(R u57 Z2948 57)⟩,⟨⟨Z562,Z4047,Z562,Z562⟩,Z1315,Z2365,(R u64 Z3276 64)⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,Z1513,Z2619,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R u37 (R Z1888 u5 5) 37),Z2842⟩,⟨⟨(R u65 Z449 65),Z3966,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1180 u95 95),(R u121 (R u106 Z2096 106) 121),(R u121 Z3027 121)⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,(R Z1365 u28 28),(R u63 Z2388 63),Z3325⟩,⟨Z809,Z1543,(R u36 Z2653 36),Z3614⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3904,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1036,(R u101 Z1932 101),Z2904⟩,⟨⟨(R u106 Z501 106),Z3999,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1219,(R Z2195 u44 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,Z1424,(R u64 Z2443 64),Z3417⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 Z1622 64),Z2675,Z3668⟩⟩⟩,⟨⟨⟨⟨Z61,Z3776,Z61,Z61⟩,(R Z930 u81 81),Z1712,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3931,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z538,Z4032,Z538,Z538⟩,(R u121 Z1271 121),Z2325,(R u63 Z3237 63)⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,(R u21 Z1452 21),Z2583,Z3509⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,Z1810,Z2798⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u21 Z1140 21),Z2047,(R u57 Z2955 57)⟩,⟨⟨(R Z587 u44 44),Z4052,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1326,Z2369,(R u64 Z3280 64)⟩,⟨⟨Z785,Z4157,Z785,Z785⟩,Z1527,Z2641,Z3566⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3881,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1013 u28 28),(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨⟨Z460,Z3973,Z460,Z460⟩,Z1193,(R u108 (R u106 Z2144 106) 108),(R u121 Z3040 121)⟩,⟨⟨(R Z643 u5 5),Z4073,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1370,(R u63 Z2394 63),Z3331⟩,⟨Z815,Z1547,(R u36 Z2657 36),Z3619⟩⟩,⟨⟨⟨Z261,Z3910,Z261,Z261⟩,Z1040,(R u101 Z1936 101),(R Z2909 u128 128)⟩,⟨⟨(R u106 Z505 106),Z4009,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1223,(R u108 (R u106 Z2252 106) 108),(R Z3155 u127 127)⟩,⟨⟨Z684,Z4098,Z684,Z684⟩,Z1429,(R u108 Z2466 108),Z3436⟩,⟨Z896,Z1644,Z2682,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,(R (R Z1656 u95 95) u128 128),(R Z2694 u100 100)⟩,⟨⟨Z285,Z3916,Z285,Z285⟩,(R u85 Z1062 85),Z1957,(R u57 Z2917 57)⟩,⟨⟨Z517,Z4019,Z517,Z517⟩,Z1229,(R u108 (R u106 Z2261 106) 108),Z3194⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,Z1435,(R u57 Z2490 57),Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u106 Z1756 106),Z2770⟩,⟨⟨Z335,Z3936,Z335,Z335⟩,(R u85 Z1107 85),Z2009,(R u121 Z2940 121)⟩,⟨⟨Z551,Z4040,Z551,Z551⟩,Z1288,Z2345,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,(R u85 Z1490 85),(R Z2592 u122 122),Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,Z980,(R u36 Z1822 36),Z2806⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1145 21),(R Z2059 u100 100),(R u57 Z3003 57)⟩,⟨⟨(R u108 Z595 108),Z4059,(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1339 u122 122),(R u106 Z2374 106),(R u64 Z3290 64)⟩,⟨⟨Z794,Z4165,Z794,Z794⟩,Z1536,Z2646,Z3574⟩⟩,⟨⟨⟨Z158,Z3895,Z158,Z158⟩,Z1022,(R u101 Z1901 101),(R u64 Z2879 64)⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,Z1201,(R u106 Z2161 106),(R u108 Z3088 108)⟩,⟨⟨Z656,Z4083,Z656,Z656⟩,(R Z1390 u95 95),Z2415,Z3372⟩,⟨Z822,(R u63 Z1562 63),Z2662,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3758,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100)⟩,⟨⟨Z291,Z3922,Z291,Z291⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z521,Z4025,Z521,Z521⟩,(R u57 Z1239 57),(R u108 (R Z2274 u100 100) 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1439,Z2562,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u36 Z1770 36),Z2790⟩,⟨⟨(R Z349 u69 69),Z3941,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R u36 Z2024 36),(R u121 Z2944 121)⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,(R Z1311 u28 28),Z2359,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R Z776 u95 95),Z4149,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1506,Z2615,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),(R (R u36 Z1842 36) u44 44),Z2829⟩,⟨⟨(R u65 Z437 65),Z3963,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨⟨(R u108 Z609 108),Z4063,(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z1362 u28 28),Z2383,Z3321⟩,⟨Z805,Z1540,(R u36 Z2650 36),Z3579⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,Z1030,(R u37 Z1908 37),Z2897⟩,⟨⟨(R u106 Z492 106),Z3987,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1216,(R Z2192 u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z668 u69 69),Z4087,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1421,(R Z2429 u127 127),Z3397⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1572 63),(R u36 Z2666 36),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3926,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨Z530,Z4029,Z530,Z530⟩,(R u57 Z1251 57),(R u101 Z2310 101),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,Z1445,Z2573,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,Z1782,Z2794⟩,⟨⟨Z378,Z3946,Z378,Z378⟩,(R u21 Z1130 21),Z2035,(R u57 Z2950 57)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1317,(R u106 Z2366 106),(R u64 Z3277 64)⟩,⟨⟨Z782,Z4154,Z782,Z782⟩,Z1517,Z2630,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u101 Z1889 101),Z2851⟩,⟨⟨(R u65 Z450 65),Z3968,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R u121 (R u106 Z2100 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,(R Z1366 u28 28),Z2389,Z3327⟩,⟨Z811,Z1544,Z2654,Z3615⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3905,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1037,(R u101 Z1933 101),(R Z2906 u128 128)⟩,⟨⟨Z502,Z4001,Z502,Z502⟩,Z1220,Z2196,(R u121 Z3137 121)⟩,⟨⟨Z674,Z4095,Z674,Z674⟩,Z1425,(R u64 Z2449 64),Z3427⟩,⟨Z883,(R u64 Z1626 64),Z2677,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z932 u81 81),(R u36 Z1724 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,Z1102,(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨Z544,Z4034,Z544,Z544⟩,(R u121 Z1274 121),Z2329,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z757,Z4139,Z757,Z757⟩,(R u21 Z1461 21),Z2586,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1811,Z2799⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,(R u21 Z1141 21),Z2051,Z2999⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4055,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1331,Z2370,(R u64 Z3281 64)⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,Z1529,Z2642,Z3568⟩⟩,⟨⟨⟨Z153,Z3883,Z153,Z153⟩,(R Z1014 u28 28),(R u101 Z1894 101),Z2859⟩,⟨⟨Z462,Z3974,Z462,Z462⟩,Z1194,(R u108 (R u106 Z2145 106) 108),(R u121 Z3041 121)⟩,⟨⟨Z645,Z4074,Z645,Z645⟩,Z1375,Z2395,Z3335⟩,⟨Z817,Z1551,Z2658,Z3620⟩⟩,⟨⟨⟨Z262,Z3911,Z262,Z262⟩,Z1041,(R u101 Z1937 101),(R Z2910 u128 128)⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1225,(R u108 (R u106 Z2253 106) 108),Z3158⟩,⟨⟨Z694,Z4099,Z694,Z694⟩,Z1431,(R u108 Z2468 108),Z3437⟩,⟨Z897,Z1646,Z2684,Z3703⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
