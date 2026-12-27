import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2713732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 106113677910161) (lf 117661166649416) (lf 106113677910161) (lf 106113677910161)) (lf 140200686117051) (lf 53332690034775)) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (lf 8486322024707295297670) (lf 47833655336967) (lf 1612349146650951718)) (node (node (lf 29138736029715) (lf 10603487262) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 15906611405) (lf 1859763)) (node (node (lf 828750302635278472) (lf 11275305000) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297241) (lf 188022327394326) (lf 3416479))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 139652204838996) (lf 1351843) (lf 1351843)) (lf 9371810785588483047582) (lf 123710025195735)) (node (node (lf 7379454317793767399558) (lf 123154966773776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 792726454291169416) (lf 8486466157489772093634) (lf 66527500738601)) (node (node (lf 30238247673863) (lf 10604216350) (lf 30238247673863) (lf 30238247673863)) (lf 12953460909) (lf 13893165199) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 139650057355316) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 119311441764505) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 15301697636) (lf 99517413499013) (lf 99517413499013)) (lf 7121298999747529801888) (lf 9371954918370892693662)) (node (node (lf 96217938927759) (lf 10201096216) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 119310502125705) (lf 1957999)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 101716973740197) (lf 14027432137) (lf 16846119099)) (node (node (lf 990879889489084556) (lf 13087801408) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738221977645) (lf 9150593986187843141784) (lf 3309863))) (node (node (node (lf 22541666164743) (lf 3375481) (lf 22541666164743) (lf 22541666164743)) (node (lf 88859811084653856798556166) (lf 16644014200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 130307497681061)) (node (node (lf 6493974569610265067656) (lf 92369446043676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 1794243) (lf 1958125)) (node (node (lf 13745439023113) (lf 17046683683) (lf 13745439023113) (lf 13745439023113)) (lf 101717107957927) (lf 51132995510293) (lf 2089153)) (node (node (lf 122606218076303) (lf 14362001475) (lf 122606218076303) (lf 122606218076303)) (lf 35738356244535) (lf 53332555767885) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 15772221512) (lf 123705863938201) (lf 123705863938201)) (lf 106115691307167) (lf 69825498701911)) (node (node (lf 110510650499205) (lf 85771570872336) (lf 110510650499205) (lf 110510650499205)) (lf 26940786647049) (lf 98530627489893313900199942) (lf 1108016365720846502)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 5436465223) (lf 991333)) (node (node (lf 7969822190145161576584) (lf 12080144436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 122610110881991) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 123710025162911)) (node (node (lf 112709673787525) (lf 15771762704) (lf 112709673787525) (lf 112709673787525)) (lf 385069) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 47832446984211) (lf 12080021539) (lf 47832446984211) (lf 47832446984211)) (lf 12953460881) (lf 8781650092566125265038) (lf 16577781975)) (node (node (lf 51131384569877) (lf 109963377180726) (lf 51131384569877) (lf 51131384569877)) (lf 12685107379) (lf 119311441666201) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 139653278580836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 193520556818524)) (node (node (lf 113810124955783) (lf 117657945423896) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 936859236700815496) (lf 13503584176538449985582)) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524850) (lf 15101206729) (lf 69826438225983)) (node (node (lf 990895282853224588) (lf 123158187999296) (lf 990895282853224588) (lf 990895282853224588)) (lf 68723839311917) (lf 14967087323) (lf 3424553))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 117111478853765) (lf 129757741858980)) (node (node (lf 7674638256168252850312) (lf 13087506460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243471) (lf 5436448837) (lf 1941713)) (node (node (lf 153933305790472) (lf 105564391079976) (lf 153933305790472) (lf 153933305790472)) (lf 7010591510958326464662) (lf 119311307530437) (lf 1843393)) (node (node (lf 8191075032088930599054) (lf 15301640259) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211743) (lf 53332555702301) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 117661971955796) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 92919001391241) (lf 92368640737296) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929608) (lf 113812943986823) (lf 9076870067985174806694)) (node (node (lf 83418980840616371454885892) (lf 116558836432926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318524493969) (lf 7449731143) (lf 1024085)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 8191327264458147414166) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969221) (lf 139652339056726) (lf 55528088969221) (lf 55528088969221)) (lf 175926223011888) (lf 140202699612319)) (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 57729796874309) (lf 2056427)) (node (node (lf 84023517546408279781031942) (lf 12885426211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 53331750395977) (lf 2039929)) (node (node (lf 103914654638235) (lf 125356540198966) (lf 103914654638235) (lf 103914654638235)) (lf 16845889723) (lf 123709622493337) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 15436054630) (lf 30239724216359) (lf 30239724216359)) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 927837191354310790) (lf 10201423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 12175328519692063703106) (lf 17114718415)) (node (node (lf 118209782145159) (lf 15436374118) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 14430150867) (lf 1720444884026638398)) (node (node (lf 10551960982613777399830) (lf 15772155968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115557187741) (lf 16846151899) (lf 3162411))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360903) (lf 125907840311429) (lf 1892455)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 7315497029) (lf 2056439)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 9076653869361651826838) (lf 120960776315090) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 876611) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956063) (lf 123709890978005) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 8265006124671490523280) (lf 14227955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551768223) (lf 69825364418591)) (node (node (lf 6198790635083801870468) (lf 13087408144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 126454441230366) (lf 47830433718291) (lf 47830433718291)) (lf 11879702673) (lf 16040730831) (lf 696373)) (node (node (lf 102815008776339) (lf 12080472116) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405433594024) (lf 9076798001593970114710) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 136354475212896) (lf 125905692598437) (lf 125905692598437)) (lf 106115557105825) (lf 140202699514015)) (node (node (lf 9961593105864873598982) (lf 92369177608216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532067) (lf 12101532530700077023240) (lf 15906676941)) (node (node (lf 87421443301511) (lf 1597603) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 14027448521) (lf 16711884985)) (node (node (lf 121508719730843) (lf 136351656640566) (lf 121508719730843) (lf 121508719730843)) (lf 1548349) (lf 136904298930377) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 56627600613383) (lf 1015915) (lf 56627600613383) (lf 56627600613383)) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 10035389090457605734408) (lf 139648178307096) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 15906349229) (lf 1925325) (lf 140203773452463)) (node (node (lf 7896026202252887867526) (lf 16643981347) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 170428463505430) (lf 14430134419) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 13422362691) (lf 88521357582479) (lf 88521357582479)) (lf 106115557073053) (lf 1810525) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (lf 6715398561535624495238) (lf 8412670172895966150788) (lf 1612349146718330950)) (node (node (lf 14161207443) (lf 15771861020) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 14027432077) (lf 2056419)) (node (node (lf 101715631349897) (lf 126455112319016) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 1761367) (lf 3260675)) (node (node (lf 123705863954589) (lf 1597564) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672799) (lf 121510330736797) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 123705863954577) (lf 123158724870216) (lf 123705863954577) (lf 123705863954577)) (lf 106115691372719) (lf 69825498701915)) (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (lf 1384489) (lf 56629748359175) (lf 127008828350631)) (node (node (lf 46730922074131) (lf 10940039198) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 14832738445) (lf 1728691)) (node (node (lf 972865490711134344) (lf 139649252048936) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115288703145) (lf 1540282755446259734) (lf 3449251))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 123159664394326) (lf 1368227) (lf 1368227)) (lf 9371806279240076607646) (lf 123710025195679)) (node (node (lf 7379454317793767399556) (lf 125353990062096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 828755251310133384) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 47830433718279) (lf 139648580960286) (lf 47830433718279) (lf 47830433718279)) (lf 11879686289) (lf 16040845519) (lf 17114783975)) (node (node (lf 981886983952621714) (lf 105565330604086) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124059) (lf 123709622509769) (lf 3408153))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 15772450916) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 1843297)) (node (node (lf 113810124972175) (lf 13087473688) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 119311039013061) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 14362001443) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995749) (lf 114912724066449) (lf 1144052309766652090)) (node (node (lf 990895282853224602) (lf 109964048269376) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738221977629) (lf 9150593986187708924056) (lf 3326247))) (node (node (node (lf 40133852209159) (lf 3408249) (lf 40133852209159) (lf 40133852209159)) (node (lf 88859811120685952352403462) (lf 139654620758136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 125909316706469)) (node (node (lf 7674566190327676371080) (lf 98966515908636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719375) (lf 1925339) (lf 16040960177)) (node (node (lf 1261021641035644936) (lf 17046986878) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015777091751) (lf 6241820693) (lf 2040033)) (node (node (lf 122608365592731) (lf 14362894422) (lf 122608365592731) (lf 122608365592731)) (lf 35738356244511) (lf 68725987057749) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893777) (lf 136352864600136) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 53332690001951)) (node (node (lf 92919001325701) (lf 86871082516496) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128457) (lf 98531217821735768159698950) (lf 1071983720075411622)) (node (node (lf 29138736029701) (lf 105563719991326) (lf 29138736029701) (lf 29138736029701)) (lf 11215841098488869093392) (lf 7449747535) (lf 991317)) (node (node (lf 972878685320454280) (lf 13087703092) (lf 972878685320454280) (lf 972878685320454280)) (lf 136901614280873) (lf 135804250415303) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047702576) (lf 123710025097375)) (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318609442) (lf 1646665) (lf 1941739)) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (lf 7084346957107568115856) (lf 1712209) (lf 16577781943)) (node (node (lf 51131384569869) (lf 116560447045686) (lf 51131384569869) (lf 51131384569869)) (lf 12685107355) (lf 136903762043033) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 15435915366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728707) (lf 1585320401457348688)) (node (node (lf 113811198828687) (lf 123155503644696) (lf 113811198828687) (lf 113811198828687)) (lf 7315234829) (lf 972888033719779464) (lf 17114718439)) (node (node (lf 100615985488007) (lf 15301640227) (lf 100615985488007) (lf 100615985488007)) (lf 101167217918116) (lf 14027399313) (lf 210015244632158)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 14832853203) (lf 3457321))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707719) (lf 125907571875973) (lf 125909249589412)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 6241787981) (lf 1941681)) (node (node (lf 153933305774088) (lf 11274838056) (lf 153933305774088) (lf 153933305774088)) (lf 9076653869361651925158) (lf 121510330785989) (lf 139654621561024)) (node (node (lf 8191210140627843104918) (lf 15302418532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 68725987057693) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773784) (lf 123159530176596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015642808479) (lf 69825364451415)) (node (node (lf 110511187435657) (lf 98965710602256) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331913224) (lf 127008023060679) (lf 66527500755045)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 7449862223) (lf 1024053)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 9076798002144061571222) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691421857) (lf 140202699579599)) (node (node (lf 918828892453707908) (lf 86871619387416) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 57729796874249) (lf 1941613)) (node (node (lf 87421443301523) (lf 12886237248) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 53331750395921) (lf 25233924200)) (node (node (lf 121506840682651) (lf 126456051843126) (lf 121506840682651) (lf 121506840682651)) (lf 12550824091) (lf 136903762026697) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 56628003282983) (lf 139653412798566) (lf 56628003282983) (lf 56628003282983)) (lf 55530505183301) (lf 15101304993)) (node (node (lf 1187857) (lf 15771828248) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 1695949) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 876579) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 14698586323) (lf 17114816703)) (node (node (lf 10551960982613777399822) (lf 136352327729216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 103916399665309) (lf 14967070875) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 125908377182341) (lf 61029942616135)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 7315496973) (lf 2023651)) (node (node (lf 101715094462601) (lf 117659019165736) (lf 101715094462601) (lf 101715094462601)) (lf 9076653868811560468630) (lf 118761551708356) (lf 3219847)) (node (node (lf 88521357631641) (lf 16643981379) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 121510733455517) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 15772319828) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 69825364353055)) (node (node (lf 7379382255801213173892) (lf 109960827043856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121808009) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 17044108140551) (lf 10604077086) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766697) (lf 14027448463) (lf 17114800375)) (node (node (lf 120407194820755) (lf 15772057652) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433495704) (lf 123709622509781) (lf 3293461))) (node (node (node (lf 882795696314450053) (lf 3440993) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 99517145063557) (lf 15033401440) (lf 99517145063557) (lf 99517145063557)) (lf 12953559201) (lf 9371954918371161194702)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 12101532530700077006856) (lf 15906676909)) (node (node (lf 100615985504407) (lf 13422362659) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 15101206735) (lf 136905708208312)) (node (node (lf 121508719763613) (lf 12214829110) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026805) (lf 136903761928345) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 1925244) (lf 56628540203047) (lf 56628540203047)) (lf 55531042021381) (lf 1876069)) (node (node (lf 114909770817679) (lf 86871887822876) (lf 114909770817679) (lf 114909770817679)) (lf 15906218125) (lf 1695939) (lf 131407143362735)) (node (node (lf 7896026205551489900678) (lf 16644333688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 170427993604118) (lf 14698569875) (lf 2089209)) (node (node (lf 122606352326799) (lf 13423370312) (lf 122606352326799) (lf 122606352326799)) (lf 103915996946589) (lf 53332555817045) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 92918464454791) (lf 92918464454791)) (lf 8486322024707362447522) (lf 1630279) (lf 1612349146718330918)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 14832738501) (lf 2056403)) (node (node (lf 119307817394313) (lf 11275165736) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297269) (lf 52232641372183) (lf 3293443)) (node (node (lf 88521357598865) (lf 17046683715) (lf 88521357598865) (lf 88521357598865)) (lf 69823216607263) (lf 1008927827197329612) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 125357748158536) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372703) (lf 53332690034719)) (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 15944596496389) (lf 92369580261406) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 15906480269) (lf 1126035161941164210)) (node (node (lf 972878685320454294) (lf 100067638165556) (lf 972878685320454294) (lf 972878685320454294)) (lf 106115288703129) (lf 1540282755446259734) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 125358687682646) (lf 1466531) (lf 1466531)) (lf 1581121) (lf 123710025162959)) (node (node (lf 9887797121270329483268) (lf 126453501706256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828759099802173576) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 11274616867) (lf 47832447000599) (lf 47832447000599)) (lf 12953460905) (lf 14966972559) (lf 17114783959)) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 136904298930391) (lf 3424537))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (lf 581699) (lf 1585320401457348688)) (node (node (lf 113811198713999) (lf 109961363914776) (lf 113811198713999) (lf 113811198713999)) (lf 3288702989) (lf 972891882211819716) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 15101206733) (lf 1711436585126035516)) (node (node (lf 8117414157133615939724) (lf 116561118134336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311925) (lf 1794139) (lf 3375401))) (node (node (node (lf 40134925950983) (lf 3424633) (lf 40134925950983) (lf 40134925950983)) (node (lf 100617059377319) (lf 17046683772) (lf 100617059377319) (lf 100617059377319)) (lf 112713432342661) (lf 130307497435301)) (node (node (lf 7674638247921714299016) (lf 100066027552796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 1053962173398220994) (lf 1958097)) (node (node (lf 153933305790484) (lf 98967321215016) (lf 153933305790484) (lf 153933305790484)) (lf 101717107859607) (lf 1531274456545656852) (lf 2040001)) (node (node (lf 122606218043535) (lf 15033172035) (lf 122606218043535) (lf 122606218043535)) (lf 69823350956091) (lf 53332555767837) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 13422788680) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309471) (lf 69825498701903)) (node (node (lf 110511187370117) (lf 9663963152) (lf 110511187370117) (lf 110511187370117)) (lf 10920688686960707141640) (lf 118211393167559) (lf 1108012517094375590)) (node (node (lf 46730922074117) (lf 13087522846) (lf 46730922074117) (lf 46730922074117)) (lf 11215908654132681342992) (lf 5436465167) (lf 991285)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 119311441649815) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 24741763391493) (lf 136353804124246) (lf 24741763391493) (lf 24741763391493)) (lf 175926223028284) (lf 140202699612375)) (node (node (lf 112710479126669) (lf 9664692240) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 44535120453641) (lf 1958123)) (node (node (lf 47832447049751) (lf 12214255651) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 53331750412361) (lf 16577650871)) (node (node (lf 10478020865789331144716) (lf 117659958689846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16845873339) (lf 123709622493385) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 15772467302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1859779) (lf 193520556818512)) (node (node (lf 783713206245908614) (lf 125354526933016) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686309) (lf 972891882211819656) (lf 16040911055)) (node (node (lf 118208171532423) (lf 15302156388) (lf 118208171532423) (lf 118208171532423)) (lf 103366241173668) (lf 15101206673) (lf 210015244632126)) (node (node (lf 52228882882575) (lf 126456722931776) (lf 52228882882575) (lf 52228882882575)) (lf 95509714816837451367415836) (lf 16846135515) (lf 3506473))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 7315529805) (lf 1712305)) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925142) (lf 121510599237829) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 15435874371) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356146207) (lf 68725718491165) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 125358553464916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 52232909938719)) (node (node (lf 110512261177481) (lf 105562780467216) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824421) (lf 118210990497927) (lf 57731273498697)) (node (node (lf 17044108140563) (lf 123155906297886) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 14027448519) (lf 827477)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 9076770979996205891734) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 126458870415456) (lf 99517413531813) (lf 99517413531813)) (lf 12953575609) (lf 122609976598687)) (node (node (lf 1171471) (lf 10200834072) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 12101532530700077023300) (lf 13429720636300764741676)) (node (node (lf 100615582834835) (lf 548899) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 53331750363153) (lf 16712130777)) (node (node (lf 103914386186381) (lf 12214689846) (lf 103914386186381) (lf 103914386186381)) (lf 16845856923) (lf 119311307448473) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (node (lf 30239321546759) (lf 16643981419) (lf 30239321546759) (lf 30239321546759)) (lf 55531042054213) (lf 8302034753247350751392)) (node (node (lf 10035389073414974177288) (lf 136349643374616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 15906218149) (lf 1679555) (lf 16040714415)) (node (node (lf 7895918115861830975622) (lf 1925155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036613654) (lf 14295916691) (lf 17114718431)) (node (node (lf 10551960982613777367054) (lf 12885917760) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115557138605) (lf 14698569883) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427527) (lf 7822338331541218279556) (lf 61029942616103)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 11745419407) (lf 14027432133) (lf 2023635)) (node (node (lf 119307280507017) (lf 123156577386536) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719541) (lf 120960574963908) (lf 3227907)) (node (node (lf 88521357631633) (lf 16644595832) (lf 88521357631633) (lf 88521357631633)) (lf 69823216705567) (lf 123709890928845) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (lf 9371810785588751548574) (lf 105784551419033653416149022)) (node (node (lf 7379454313395251101828) (lf 116557896908816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 127007486173319) (lf 57731273269289)) (node (node (lf 30238650343447) (lf 15771877406) (lf 30238650343447) (lf 30238650343447)) (lf 11879686313) (lf 14966972615) (lf 16712130791)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405299277976) (lf 119311441764553) (lf 3326229))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 12953526449) (lf 9371954918371161194654)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430754) (lf 119310502125765) (lf 130307497500845)) (node (node (lf 118208171548823) (lf 13423108168) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 123709085573265) (lf 17114816731)) (node (node (lf 121508719730829) (lf 139650191573046) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026781) (lf 9150593986187843240136) (lf 3211559))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 56628540137479) (lf 17046683755) (lf 56628540137479) (lf 56628540137479)) (lf 97926681115941660810297348) (lf 59930162274341)) (node (node (lf 97316510998665) (lf 10469269532) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 1794255) (lf 140203773255855)) (node (node (lf 7896026205551422750854) (lf 1015843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036613654) (lf 8043744303020015894674) (lf 17114800321)) (node (node (lf 122606218076311) (lf 14227767363) (lf 122606218076311) (lf 122606218076311)) (lf 864795044787617948) (lf 68725987057755) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3359103) (lf 110510650499207) (lf 110510650499207)) (lf 8486285992611741450374) (lf 47834058006599) (lf 1612345848116068390)) (node (node (lf 945853788618670227) (lf 10469998620) (lf 945853788618670227) (lf 945853788618670227)) (lf 16040452239) (lf 15906480325) (lf 2056371)) (node (node (lf 119309428072601) (lf 15771959336) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184567) (lf 188022797295686) (lf 3326211)) (node (node (lf 106113677910169) (lf 17047249022) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 1008927827197264028) (lf 3522881))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 53332690001999)) (node (node (lf 92918464454789) (lf 83572547584016) (lf 92918464454789) (lf 92918464454789)) (lf 57727649128487) (lf 56630687883271) (lf 1108016365720846534)) (node (node (lf 29139004497941) (lf 98966650126366) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 1695823) (lf 1024121)) (node (node (lf 972878684850667656) (lf 105565196386356) (lf 972878684850667656) (lf 972878684850667656)) (lf 136902151184565) (lf 119311441748167) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 1859747) (lf 126458199326806) (lf 1859747) (lf 1859747)) (lf 35738356260913) (lf 140202833862871)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 828759099802157192) (lf 8486466154191170060422) (lf 893035)) (node (node (lf 47830836371475) (lf 11275624488) (lf 47830836371475) (lf 47830836371475)) (lf 11879653521) (lf 16040714383) (lf 17114783927)) (node (node (lf 33537051025429) (lf 13087719478) (lf 33537051025429) (lf 33537051025429)) (lf 12819341499) (lf 136903762043081) (lf 3473689))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 15301836900) (lf 125906229436549) (lf 125906229436549)) (lf 1614019) (lf 1585320401457348688)) (node (node (lf 96217938911367) (lf 116558433779736) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 7969930299079227113608) (lf 13503516619794991923246)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 14027432081) (lf 2089087)) (node (node (lf 990895282651873420) (lf 117660629778496) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738221912093) (lf 6376104027) (lf 3408169))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (lf 96218610196615) (lf 125908377215173) (lf 129757741859012)) (node (node (lf 7674638256168252850316) (lf 105563585773596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 1679437) (lf 1958065)) (node (node (lf 1261021641035644936) (lf 100066832859176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642841255) (lf 121510599237843) (lf 16711950529)) (node (node (lf 7010483411371519295630) (lf 15033983072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211759) (lf 68725987057741) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 139651399532616) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 53332689936415)) (node (node (lf 110512261111941) (lf 10939924496) (lf 110512261111941) (lf 110512261111941)) (lf 10920940888539839889416) (lf 127007486189767) (lf 1108016365720617126)) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 6375989319) (lf 1024101)) (node (node (lf 10404369013426366930962) (lf 116560312827956) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288604825) (lf 9076798002144061571270) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 14362312790) (lf 55528894308389) (lf 55528894308389)) (lf 175926223028272) (lf 122610245099679)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 57729259986953) (lf 1925347)) (node (node (lf 47832446984199) (lf 12215148598) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 53331750412305) (lf 9372063017957162926262)) (node (node (lf 10478164998020038606860) (lf 123157516910646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12819325083) (lf 136904298930389) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 193520556802128)) (node (node (lf 927837190414786694) (lf 126454038577176) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685025453) (lf 972891882211803272) (lf 16040911023)) (node (node (lf 118209782210711) (lf 15435874339) (lf 118209782210711) (lf 118209782210711)) (lf 103366442524836) (lf 8265082710607389065360) (lf 210015244501054)) (node (node (lf 10551960965571011592206) (lf 12885778496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115557187765) (lf 14832853147) (lf 3522857))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774343) (lf 117111747289221) (lf 129757741613220)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 6241755205) (lf 130857723101360)) (node (node (lf 101715631349911) (lf 109962437656616) (lf 101715631349911) (lf 101715631349911)) (lf 9076626847213796245654) (lf 990910679573217476) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 15436636262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 126458065109076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 127007083520135) (lf 57731273498665)) (node (node (lf 30238247673875) (lf 125354929586206) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 14966989007) (lf 827445)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 7084382990303170461848) (lf 9076798002144061472918) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 15772418144) (lf 95119098552453) (lf 95119098552453)) (lf 12953559225) (lf 140202699579551)) (node (node (lf 9961593105863934074886) (lf 10939990040) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925295) (lf 12101532526851584983048) (lf 13429788191944845393964)) (node (node (lf 118207768879251) (lf 1597475) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 12396644407632502292496) (lf 16712130745)) (node (node (lf 121506572230797) (lf 15772074038) (lf 121506572230797) (lf 121506572230797)) (lf 9224227824150620029082) (lf 136903762026649) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 56628540153895) (lf 16644923512) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692805) (lf 15504023779)) (node (node (lf 10035389090457605750792) (lf 10201563160) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12684992653) (lf 1794253) (lf 140203773452495)) (node (node (lf 7896026205551489900690) (lf 1925283) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 170428463505446) (lf 14698602707) (lf 17114587327)) (node (node (lf 122606352326811) (lf 139650862661696) (lf 122606352326811) (lf 122606352326811)) (lf 106115557138589) (lf 9224371956933029675162) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298439) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 12013723795) (lf 10469859356) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 14832771277) (lf 2023603)) (node (node (lf 119309428007063) (lf 125355600674856) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974313) (lf 120960776315076) (lf 3252619)) (node (node (lf 106113677910173) (lf 1015875) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 123709890928797) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 319523) (lf 14228095060) (lf 319523) (lf 319523)) (lf 9371810785588751483038) (lf 105785658223678075989245982)) (node (node (lf 7379454317793297612932) (lf 117657408552976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 828759099802173604) (lf 127008023044231) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 136350046027806) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 16040714439) (lf 16712130775)) (node (node (lf 981886983952629915) (lf 12080611380) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 136903762043093) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 126459138850916) (lf 125905424130181) (lf 125905424130181)) (lf 12953526433) (lf 9371954918371161129118)) (node (node (lf 113809185431687) (lf 105563317338136) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 110514274869385) (lf 1067481769849749676)) (node (node (lf 100615582834823) (lf 14227767331) (lf 100615582834823) (lf 100615582834823)) (lf 103916265447603) (lf 14027448465) (lf 17114816699)) (node (node (lf 846764701413228684) (lf 12885450816) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311931) (lf 8265118743802991411352) (lf 3227943))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 88858040197222780681601030) (lf 17047576702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681115943859833552900) (lf 13134568226422339960868)) (node (node (lf 97317584773257) (lf 10940022812) (lf 97317584773257) (lf 97317584773257)) (lf 3288719399) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 1335420) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 1744981) (lf 2089185)) (node (node (lf 105014032031887) (lf 14228676692) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 53332555816989) (lf 3211569))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (lf 8486322021408760414342) (lf 56630687899719) (lf 13208364209916567142438)) (node (node (lf 15944596496403) (lf 139648446742556) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715618958) (lf 13758931085) (lf 1859795)) (node (node (lf 119309428007049) (lf 136350717116456) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297257) (lf 188022797295638) (lf 3350935)) (node (node (lf 123705863954585) (lf 116561655005256) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 1826911) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15f2533c3e90859 0x21400f4a6988fe 0x1bdc1b84a6b80f2 0x219c41d436986d2) (w 0x29b632483718f4a 0xd3a537c32d06d9 0xfe43a74a718476 0x100420582bc94e7)) (q (w 0x1e2c41385828803 0x182c205c1690f42 0x29de305858294eb 0xf5c53cc3850691) (w 0x1c94319858e94f7 0x29fe43f882694fb 0x12dc2c18a819016 0x19f2541c47f0d3a))) (q (q (w 0x2a1641587851092 0x11fc34e82570b06 0x2a2643f87e4950f 0x2a361ac8a8b8f42) (w 0x18445394a8f82ca 0x21d643b887494e7 0x2a4627f84fb038d 0x1a22067c2fd019d)) (q (w 0x592549c6f70e02 0xeac0d14a95824a 0x1e8254bc1c10392 0x2a6e2bf8a9994fe) (w 0x22043a74a9d82d2 0xd6254fc8290f06 0x1c942c94aa1825a 0x1292552c13d1547)))) (q (q (q (w 0x2a9e2c885930e52 0x6fa554c87f10f9 0x4e400f4aab8322 0x2a7c2bf4aad8266) (w 0x2ac60968619155f 0x16462c886f50b2d 0x15ca2cbc625091a 0xccc0d04ab388d2)) (q (w 0x47c53b4ab5866a 0xffc20482bc94ef 0x26342d9898e87ff 0x16cc4e24ab7933a) (w 0x27fa55cc9d31386 0x287255dc5b70b76 0x2aee55d8a0b0b6a 0x235446285b3118d))) (q (q (w 0x1d744ea4abd9576 0x21c440b4abf94ca 0x2b0e43f88369583 0x2b1e3268ac590fa) (w 0x2b261c4838d12fd 0x20aa55fcabf14c1 0xdb2565c84910ba 0x208a566c727082e)) (q (w 0x2b0c413482390ee 0x20f2567c57d1587 0x2b4e3fd8ad1907e 0x164a56ac4930b29) (w 0xe544ce4ad78c52 0xaf2564cac912ca 0x88411a823d1486 0x2b6e24a859095b3))))) (q (q (q (q (w 0x1fca56ec3eb0e9d 0x2a243f94adf90fe 0x2b8e0f981e695c3 0xd22572c2350579) (w 0xc6c15e4ae78dee 0x2ba60f981e88637 0x2bae38d871f1461 0x10ba576c7210e75)) (q (w 0x20d440e4aef95c2 0x2bc615584d10fb2 0x2bce35686d30579 0xd2257ac26b06dd) (w 0x125400f4af78662 0xaac3bf87da95f3 0x2bee38f873a8fb7 0xdb257ec5510ae1))) (q (q (w 0x18dc5524aff8e4e 0x17cc2fc84e4954b 0x2c0e0f989049603 0x2c1626584f50999) (w 0x1f8a166c2cd0579 0x27d400f4b0790ee 0x16ec51649f592b6 0x16ac5004b098b52)) (q (w 0x1652584cb091416 0x17e42bb4b0b892a 0x9941b44b0d88c2 0x103e20782bc961f) (w 0x15d243ecadf10f9 0x112457c4b118e06 0x2196433886495f3 0x21fc4224b138fee)))) (q (q (q (w 0x2c5e393836e962b 0x13923ecc7d90555 0x175a58cc5c909f6 0x15fa58dc55b032e) (w 0x20dc58ec78b104e 0x50409b801e963f 0x2c8e103818a9643 0x4dc481890d003d)) (q (w 0x244a481c13d0282 0x240c4a289e3155a 0x2436396836e9207 0xce2556c3250549) (w 0xe441c38279056a 0x2b842164b258446 0x2ca63878a04964f 0x1c1407b801f08e6))) (q (q (w 0x13ec27285cd141a 0x282411185710ae6 0x15c2595c551154e 0x199c5944b019602) (w 0x139428084fb141a 0x2832596ca090b92 0x2cc65028b2f8e1e 0x15445958b2d0ae1)) (q (w 0x1c7422484a313fe 0x28c2595c68300b2 0xc41a64b2d8eb6 0x15dc27b83dd099e) (w 0x1554272801f08c2 0x1c12599c7030aa6 0x13941988b358b9a 0x15c42348461003e)))))) (q (q (q (q (q (w 0x1392599cb330ae6 0x2cde5808553161a 0x60a59cc6bf0ddd 0x24c0c44b3b8126) (w 0x11bc2e685fc967b 0x2cfe2b985711602 0x2c662b98b190ae1 0x2ce2535c19114d5)) (q (w 0x7c2b9847308de 0x2d062a88449028e 0xd525a1c2b71631 0xfa4533835595c2) (w 0x2d1e38788cc968b 0x51c00f857308e6 0xf2c0898b451166 0x2c045a188b1154e))) (q (q (w 0xadc46b88c70aa2 0x2d163ad8a209687 0x2d262a88b190b25 0x2d2e463838d131d) (w 0x2c862a88b3f1641 0x22f259fc75b11b1 0x26125a6c8bb06f6 0x2d365a68381071a)) (q (w 0xd5a5a7c71311ad 0x1fcc2164b5187d6 0x2d563b289c496a7 0x2d5e17982ed0881) (w 0xd5a553cb19154d 0x2d6e1f58b59964e 0x2d763e488670fed 0x14745afc5d30c75)))) (q (q (q (w 0x20ba5b0c1ef03ce 0x2d8e3f685850f12 0x1c125b2c4670cd5 0x2cdc5994b678e82) (w 0x2cce13c82ad056a 0x2cca5b4c3c316b5 0x88c1c3838b06f6 0x22ea599c5b30e76)) (q (w 0x123c5998b6b969e 0x1a0c02c871d0892 0x17342b84b6d91a6 0x3dc5534b6f8aa2) (w 0x15441b08397164a 0x1d7415a8742964b 0x2dc6111839704f2 0x112425185511601))) (q (q (w 0x20b42be4b7380b2 0xd5c5bac7eb0f0e 0x20a25bbc3eb0c12 0x2dee4408b7990ce) (w 0x2ddc46484991685 0x22fc13c875b11b2 0xe1c1c5837b169a 0x112439d8b6b0676)) (q (w 0x93c111871d08f6 0x2d0e5b6855f00b2 0x15f25bec3f1085d 0x20325bfc78b104e) (w 0x2e0641d880d90ce 0x2e163268b838972 0x219c3f34b8780e6 0x2e2e1ab8b899102))))) (q (q (q (q (w 0x217c3ba4b8d8e9e 0x1f2643387c8971f 0x205c26885dd0c91 0xfbc36388530ee6) (w 0x20ec440874f0e96 0x2e4630488c111a2 0x13440058b8f1031 0x1e0c414857c971f)) (q (w 0x2e562988b911727 0x7bc0f881f51569 0x179c3224b9786da 0x2e4c304883b1722) (w 0x2e4646b860908f6 0x1c141b683b10e85 0x2e545c84b93866a 0x128c28388c508f6))) (q (q (w 0x232430480590892 0xed43a14b9191ae 0x1d945c888be972b 0x2db45a1859f0ce2) (w 0x2b96572834a9687 0x2cfa5b6c32d0695 0x18242be4b439686 0x2e6638888d69723)) (q (w 0xa9a5a1cb43118e 0xcbc15e4b9b810e 0x2e7e1f5842e973b 0x19345d0cac50e9d) (w 0x106a5d1c3f10c22 0x2e960f781e9075e 0x3f23bec77f0ef9 0x1bac153477f8662)))) (q (q (q (w 0x2e9e1c5823d0cd2 0xd2420682d10579 0x2ea61968a6f0696 0x1d325d5c3330e09) (w 0x1f9c3c188810d8e 0x2eb65c683570c1a 0x220c5d7cad10c89 0x2ece53986111763)) (q (w 0x20b25dac2450cd5 0x2ee63f58bb7907e 0x2eee5388af7003d 0x2e325dec3330579) (w 0x1c644634bbf87d6 0x2f0e38888c69783 0x1dce3b988531759 0x2eb630883f91719))) (q (q (w 0x20b43c387eb06ad 0x1924569842c978b 0x2b3e5678648978f 0x19225e4c6b90ccd) (w 0x7d40744bcb9586 0xbb414c8278979b 0x2f3e39f82bc8533 0xd6a5e8c3c516b5)) (q (w 0x4942c18bd39772 0x47c53a4bd58c12 0x2e565ca870494eb 0x2594483807514e9) (w 0x2f6641f881097af 0xa4425c8bdb8f9a 0x1eae3c487aa97bb 0x5a25efc713131d))))))) (q (q (q (q (q (q (w 0x14ac3274be18226 0x1ddc3ba800a97c7 0x29b6536816a8eef 0x7aa5f2c6a3096d) (w 0x1bc0b44be78326 0xe427a847497d3 0x2d9a5f5c6690dde 0xaf42728bed8aae)) (q (w 0x2fbe35586bb0d72 0xdb25f2c07517c9 0x2fc61118273177a 0x9cc5f8836717dd) (w 0x2fbe35586bb0446 0x2e4a5f5cbeb0ccd 0x7c23a84d709b2 0x2fbc33386690072))) (q (q (w 0x2fbe19683469727 0x1fb23e7c7890f9d 0x1fb61ab87898f12 0x261a5f9c2690579) (w 0x1d944b44bf58eca 0x116c22b8a0497ef 0x2fe61218bee88b7 0x19ac01984fd08e9)) (q (w 0x2fee11e8ba70cd2 0x193a5fec37b16d9 0x1d944eb4bff9702 0x300e3ad89a09803) (w 0x12da3eac7d50555 0x20642684c0580ea 0x30261e782bc980f 0x302e1ed83d30579)))) (q (q (q (w 0x297a606c38b1776 0xeb45724c0f8eb6 0x22ba572c6b10dfa 0x1c545234c118a6a) (w 0x30563ad8a649827 0x18c460bc1950bad 0xe2c5dd4c198e7a 0x1f8c43b87a29837)) (q (w 0x307638a89ca90ef 0x27a60fc1f501d5 0xb441a44c218062 0xfac5778b509847) (w 0x309e42e880e984b 0x1f945a84c298f4e 0x20dc616c78b1857 0x29c0e44c2f8c9a))) (q (q (w 0x30ce1bd8bee9863 0x224261ac7f7085d 0x193a61bc07500e2 0x29ba61cc16b06e2) (w 0x4741ae4c3b86f6 0x4842ed8b8e987b 0x5a43248103021a 0x1e2c3d0883702d6)) (q (w 0x30bc298852d1856 0x30be5458168971f 0x30aa61fc8230f45 0x2a615c9bb049e) (w 0x193a3b6c76f0eda 0xa3c0b584b10ac2 0x267c5fd898100ea 0x291c33582290e32))))) (q (q (q (q (w 0x28342af844f08aa 0x24840ca81f08963 0x5a42ff86110226 0x1d417a82f3171e) (w 0x1ae44c0827909ca 0x93c1118beb17f6 0x296c52c8a0d0abe 0x15864dd89f712ba)) (q (w 0x2f943b7cc1b1301 0x42447e8561148e 0x164111847b0892 0x1d43b74561941a) (w 0x88c224856102d6 0x267a2b0ca0d00b2 0x12c42b0876f8e32 0xc041dc824f0892))) (q (q (w 0x202c41b842f085a 0x1e2c3d087c50fe6 0x126434186851856 0x30544dd83eb0926) (w 0x15861bd876e8963 0x2e3e111871d1725 0x43c1148bfd133d 0x1e9c3e6816b051e)) (q (w 0x203c40887850f0e 0x291c22a86a317ca 0x1cec2c68587171e 0x9b44c080750ac2) (w 0x1c7423d84490962 0x157c3418059049e 0x283460a87470932 0x1d944ea44558926)))) (q (q (q (w 0x30f222ac4550963 0x1c4422a456187f2 0x2f4c2c044559686 0x11ec4dd8125101f) (w 0x302c1a44811849e 0x2f4e196837b1727 0x2fae1bd832d0691 0x30ec5fdc0f90e09)) (q (w 0x7c15e83a7075a 0x291c33582470486 0x16fc25e8beb0e2a 0x9cc1bd832d0e76) (w 0x88c321871d0892 0x11542af868300b2 0x28bc5a1881114b6 0x21743e5445588aa))) (q (q (w 0x160260dc7a71023 0x19ac5234c2b9532 0x1dba620c229045e 0x1794324445588aa) (w 0x31165bb8c029887 0x2f3a623c98517ea 0x18c43ac4bcf8d62 0x88c1398bd29893)) (q (w 0x88c606827897a7 0x313609081689897 0x1e9222ac71108a9 0x31463fb8c4f90ce) (w 0xfa41ae4c5382ca 0x18245e58b9098ab 0xa66111829898af 0x209a62cc06b02d5)))))) (q (q (q (q (q (w 0x2e4256fc43115be 0x123c5994c5b904e 0x1a0c02c871d0892 0x31762d9873a9667) (w 0x7a62fc87f18b5 0x1c0c19885750066 0x8d4167834b054e 0x155400f4c619776)) (q (w 0x2e741a587050476 0x137c62585fd18c2 0x16cc25184d309ba 0x2eec39d8ae50b3e) (w 0x1c7413682690716 0x112411180590d06 0x1d6462b8982973b 0x17ac15e83ad074e))) (q (q (w 0x2ff41a488e105a2 0x11ec13c832d17a6 0x1a1402c82230e3a 0x2b745fb4c4b92fa) (w 0x182441487831102 0x11ec3ac89831722 0x24145e6889097ef 0x1fac0b48c5500e2)) (q (w 0x20b43c587870f42 0x25a42c08125104e 0x2fdc3a1875d07ba 0x25f423d834b1842) (w 0x1d764b3812512de 0x24144b4843b03dd 0x1e0c4408a7315ba 0x260c30485831052)))) (q (q (q (w 0x1bf4198875902b2 0x148426e847b0eba 0x1124251851d0a2a 0x1d764b98967024a) (w 0x2f2a3c3c8370c91 0x18242ba85830bb2 0x1d6400f89830072 0xd3c37e87030662)) (q (w 0x259c092875d0692 0xad417982ed04e6 0x128c28e8c4b055a 0x11ec39d859f12e6) (w 0x2d0c342824f0e3a 0x2ccc224822300b2 0x190c5ce898112fa 0x20b63ad89828ebb))) (q (q (w 0x2f3623d897316ee 0x17343ac8b5b1305 0x238427d83cb09ca 0x2c0458c85710ae6) (w 0x93c22484990aa2 0xbcc5e6897d0d0a 0xe1c13c896712d2 0x26043ae873906f6)) (q (w 0x88c02c824f0e3a 0x1d0a3aec643173a 0x128c26e8bcd8eb6 0x19aa5fbc0590892) (w 0x7c59c8c4b88e6 0x2fdc382855518c3 0x1a1438e833f068a 0xad415682230d06))))) (q (q (q (q (w 0x128c28a84d305da 0x16415b8b330892 0x2fde1988c60867f 0x128c28a84d30696) (w 0x91c59c4c618892 0x1554631c01f1673 0x128c28a84d30e0a 0xcfc63083430892)) (q (w 0xab415b82ed1666 0x88c02c86850d06 0x209c2c0433f8e3a 0xad45e6833e98c3) (w 0x2ccc22484a309ba 0xf7219fc059056e 0x1544580873b070e 0x112419f84990b3e))) (q (q (w 0xadc15a82ad0e3a 0x193c2958b40867f 0x1e0c198883b02a6 0x5a42e687a50e0a) (w 0x176427d811309ca 0x15c42b9859300ea 0x167c2a88b191656 0x1a0c342871d0932)) (q (w 0x88c02c84551686 0xbb4156875d0892 0x1e0e15b8b3304e6 0xd241a7833118c5) (w 0x2cae1a08bf68f4b 0x15cc5a0c6650ddd 0x2ce400f824b0aaa 0x1e9439c8b2b069a)))) (q (q (q (w 0x2e7411186830d0a 0xcfc17682ad0c86 0x1e0c251851509a6 0x16415b8b330892) (w 0x1e0e6288168867f 0x2cce03a8b2b8862 0xa3259cca01138e 0x283c218807516ba)) (q (w 0x1d40b44bcd93ae 0x2fdc2188ab897ef 0x316c3c587a10fe6 0x1bbc1808b39179a) (w 0x44c00f82470d7e 0x1d643828c3b0aaa 0xaf41e783ad074e 0x134c26f85150a3a))) (q (q (w 0x167c2d983b90946 0x1cec1a4822905a2 0x9e41bd832d17fa 0x1cc45ce875d067e) (w 0x190c38e847b0892 0x1a1402c824f0446 0xcfe22a8b430d06 0x17ac3ad8c571441)) (q (w 0x2ce63878a148ebb 0x1cec2c68587171e 0x16438e844906f6 0x287c24c84930d06) (w 0x161c5ad89aa8b0f 0x1d74508875b1442 0x287c1e5824f08f6 0x30322c3c455067e)))))))) (q (q (q (q (q (q (q (w 0x1f4a5c7c22304d2 0xf241df82ab0ee6 0x1d6c51083eb16b6 0x286449f824f0ce2) (w 0x9e416e8455143e 0x2f4c4d58b8f0446 0x16450d858711da 0x161e19f84550892)) (q (w 0x2d523b9c5eb0f0d 0xcfe22a833f0b0e 0x5aa2c3c4170eb1 0xcfc5ef47878216) (w 0xa3a22ac455143e 0xd6a117c22f0d46 0x239a5c7c78b0fca 0x12c25cec9d11602))) (q (q (w 0x2dbc5b84bcd8e26 0xe461c88b250e0a 0x23f2592c7131375 0x2d6c52d83c31602) (w 0x11245e68b2517a2 0x12642a8859f049e 0x2f544dd4b0188aa 0x6440e14b71945e)) (q (w 0x128c2d98b3697a3 0x2dc259bc0590892 0x93c23d8b010e26 0x2ac0734b019686) (w 0x124c2cf8b7296e3 0x1c4c60a4b37966e 0x1932580cb0116e7 0x5a25e9c5831586)))) (q (q (q (w 0xc8c0734bd59852 0x1a8c2398a4697bf 0x6cc29a8b870aea 0xcd455a88ad003e) (w 0x2d840f88b970e06 0x190c23d844906da 0x8bc5da8a46956b 0x7c413878b0f8a)) (q (w 0x1c142aa85691722 0xd9c2068743057a 0x11ec224873b156a 0x296c02c824f0446) (w 0x15da1b3ca2f0c12 0x8bc5238ab588e6 0x209c2ec878b0f8a 0x15545c88c57003e))) (q (q (w 0x2e5403a847b0892 0x1ce41b1836103e2 0x2484205811306ce 0x1d6c60a8a750c12) (w 0x123c28e8a0d00ea 0x1c7423d84dd0a42 0x1a0c02c824f0446 0x296c5a1827308aa)) (q (w 0x28bc580826d1302 0x1e2e62f87a086cf 0x119c413c717148d 0x1bc456854b099e) (w 0x30543c5816b00ba 0x128c47e81070b66 0x11245178367166e 0x2d0c22a805908f6))))) (q (q (q (q (w 0x2c04136898114b6 0x31042368a4686cf 0x1f8c3e5833d045e 0x1e9c27287810f0a) (w 0x1c140b58b6f0f46 0x23f41b083c3020e 0x283459b873b00ea 0x124c24c859f0aa2)) (q (w 0x112452d898106ce 0x1154341824f0e3a 0x2d0c5e68b0104da 0x7ba1b3c713045f) (w 0x260a0d9c1f10366 0x1c123c0c9730c12 0x315a3c2c555066a 0x64407e478b8bba))) (q (q (w 0x7c2aa83350f97 0x217c3ba800b0042 0x179c47184d11032 0x48c3c58c570bd6) (w 0x261420581130232 0x1d6c4d08b770c12 0x26344b28bd700ea 0x267c49489891332)) (q (w 0x88c12783671322 0x2d0c02c844908f6 0x12642838455067e 0x2f345fa4775891e) (w 0x1d623bac33f0eea 0x31144c3478b8822 0x2c0462389908fc7 0x11ec127877504da)))) (q (q (q (w 0x2a9a3bac499067e 0x128c2cf855106ca 0x20664cd80590892 0x93c1e58b5b1805) (w 0xe444c34aa7933e 0x238c40c8985154e 0x1cec1b3899b166e 0x112425185510b3e)) (q (w 0x11543ba833f0d06 0x300a1b3c71d00b2 0x20dc32483918c12 0x3184471887f0bd6) (w 0x267c4cd8125166e 0x11ec58089851322 0x124c3ba833f1686 0x1d1240cc45506ce))) (q (q (w 0x224c2a586ef0d66 0x21e421883010612 0x192441e883f0ff6 0x238c2f583cb0722) (w 0x266c4b28987166e 0x1dd419f86851322 0x20641be837f0926 0x1c741b385b30e76)) (q (w 0x267a1b3c71308aa 0x8be19f8367045e 0x1cec19fc38d133d 0xd9e117871d0b6e) (w 0x8ba1becad30c9d 0x2ddc4ea433f867e 0x93c4dd8c150eca 0x4d42ae439188f6)))))) (q (q (q (q (q (w 0xe9c1d68a6f0e0a 0x2ff41a482d1057a 0x28bc1c8832d04e6 0x128c26f84dd133e) (w 0xcfc39d85ab0b76 0x164224871d0446 0xcfe1b3822f0d06 0xcfa1b3c08501c5)) (q (w 0x1cea1c8ca1f0e32 0x16ec39d44558b6e 0x1dd62d5873a8d07 0x1c741c084550721) (w 0x21fc3e24391845e 0x2ac241ec7e51033 0x6540e14aa787f2 0x79c53581829563))) (q (q (w 0x142c3634a6b827a 0x248430887510c9a 0x1f4c438885314d6 0xc141dd88ad0556) (w 0x88c2178b5b0612 0xfac52c895d0892 0x1fcc23d8b77145e 0x22043f2887f106e)) (q (w 0x93c5a887e710ce 0x10bc18488ac8fcf 0x23f43f3820514d7 0xb7417a82f316d2) (w 0x1fcc1ca82791302 0x1f942d5887f0e76 0x2ddc1f58b51145e 0x88c127876513aa)))) (q (q (q (w 0x30544dd805908f6 0xcfc117871d0ce2 0xfa41ab433f8722 0x1f96388833e8723) (w 0x11523f3c713067d 0x15442c94b01872a 0x112424c8b48966f 0xed41d987049687)) (q (w 0x219c4148b908767 0x1c444d543b59102 0x134456088329053 0xd9a30fc61f1067) (w 0x1cfc3c54ac1814e 0x2d2618484308f17 0xd7e1af8bb90b01 0x2d0c58c8b210eb1))) (q (q (w 0xe5413c82b705e6 0x88c22a85510702 0x1a1402c84490e3a 0x126411785ab0c86) (w 0x2c861c6873a9633 0x268409e8bad120d 0x115458c8b43169a 0x2c844cd8711131e)) (q (w 0x57c38e824f0b56 0x2c663f3833f045e 0xe341c987e31321 0x57c23d824f169a) (w 0x1f8e58c87e7045e 0x1f8c22a87e5131d 0x1f9e3f3871d045e 0xf725a1c3d51811))))) (q (q (q (q (w 0x1f945aa4b6985a2 0x8bc38e87e308aa 0x26ac5bb8b448fcb 0x23b25c3c24f04e6) (w 0x88c5c38c0b0eba 0x128c26f833f08f6 0x28443f280590892 0x16ec3f184551632)) (q (w 0x8bc38e87e71642 0x90417687a48ebb 0xcc4196801f04f2 0x88c5dd834f0692) (w 0x1e94388875c8f4b 0x128c26f84d30a2a 0x8bc58c8b210b76 0x16434287e30fce))) (q (q (w 0x8be19f871d0892 0x19a219fc355085d 0x12da1aac66b09fa 0x1d8c51e475d97b6) (w 0x15ca3f1c22f0f4b 0xf2c21847e58aa2 0x1f8e3ad87e28fcf 0x2c6630c83f10e9d)) (q (w 0x2e1e1c0813b06d9 0x1cea5cac39308a9 0x30bc61e4b978b3e 0x2ed61f58bad823a) (w 0xa425dccc1b02d5 0x32c0f64bbb80ea 0x2f6e06080e897af 0x107a5fac8671101)))) (q (q (q (w 0x1a32157c2ad055e 0x552604c71d0cae 0xaf2606c00f001a 0x18942c746d98db2) (w 0x31062cd87e49853 0x1cb40a485590b29 0x311e0a489f4988b 0xaf262dca5b1685)) (q (w 0xdba1e8c3d107b2 0x7221ecc05700b2 0x1b145784c6185a6 0x2a0425b4c638d86) (w 0x319e32b868898cb 0x31a60c580310695 0x21225facbf5108d 0x2064422484990ba))) (q (q (w 0x211623d86909033 0x1cea635c5d90aed 0xe9c5b44c6d8e3a 0xdaa5b4c34b0692) (w 0x64c1db4c6f84e6 0x31ce5bd857e98e3 0x31d6393840706d5 0xd3a63bc59b166d)) (q (w 0x1a6c5034c798062 0x1c2c50f4c7b8d4a 0xb3263fc70718fb 0x13c34642cd85de) (w 0x320e36586909903 0x2ca642c7010695 0x1df40054c878a0a 0x322639186888efb))))))) (q (q (q (q (q (q (w 0x322e32b87290d19 0xdba646c0730975 0x3040f74c8f84ee 0x324e05d80e89923) (w 0x103a20fc3a7083d 0xad41ee440f882a 0x3256123834a882b 0xdba64bc2f706d5)) (q (w 0x32661968a6f05e6 0x29ba64dc72b18dd 0x326420f4c9d8e56 0x308c1a5441f94de) (w 0x3c006815c9847 0x32861d68704993f 0x29ba3fec7ff0ff9 0xd40e44ca3881e))) (q (q (w 0x329e23f867c994b 0x31ce30c8c731631 0xd2464c8ba9083d 0x1c9c6514ca9865a) (w 0x101c3938a6e9947 0x15cc233824a880f 0x540ab4cab8696 0x1c54466415782b6)) (q (w 0x32b602a836a82b7 0x199a423c867108d 0x1a1a433c6b908c6 0xcc2b94caf8cae) (w 0x101620283689963 0x6123dac7ff0f69 0xf2c4724cb38276 0xf2c47a4cb59376)))) (q (q (q (w 0xf2c4754cb794a2 0x4ec5664cb9941a 0x4b44dd4cbb865a 0x4b44d94cbd9242) (w 0xcc40ae4cbf9232 0x18643a74cc1865a 0xd4169824a9987 0x33e29380ce998b)) (q (w 0x9fa662c2211989 0x88c13d427f8446 0xce6112833884f7 0x1b7a3a1c6b10e85) (w 0x112425446df8d5a 0x128622484a08953 0x1962252c4490949 0x11242514659889a))) (q (q (w 0x1576225855c8947 0x11d223cc44708f1 0x111c23b4475888e 0x165e2d1859688ef) (w 0xa0213cc22304f1 0x88c13e42818446 0x129e22484a684fb 0x92a35fc6ab0d7d)) (q (w 0x884124424b8442 0x936110824c8493 0x2e5a61dc7211875 0xdd42034b978e3e) (w 0x32ee1bc8cba880f 0xb32663c5a10fc9 0x1a9c35b42cd8442 0x1ad635386b48d6f))))) (q (q (q (q (w 0x98a12fc21f04bd 0x87c1304263843e 0x1176221845c84c3 0x122222fc44308bd) (w 0x11142454489888a 0x1b2635486c88917 0x8ca363c6a90d8d 0xe145914233843a)) (q (w 0x2e1e3908b869647 0x329a560c2051581 0xdfc5764ca78d2a 0x33260968c5495db) (w 0x318a5f8c72b17e1 0x32645d44c638d52 0x2e764e08b9c9753 0x2a3bdc77b0015))) (q (q (w 0x1de400547718ee2 0x1de63e882aa8017 0xaaa3e8c7d30555 0x205426842ab8fae) (w 0x1f5e40b84d08fa7 0x134240ac81b09a1 0x207c2684817903a 0x1ec643f87b089a3)) (q (w 0x1ea23cac85d0f29 0x20fc3d947a9907e 0x1ebe3ff87ae8f67 0x21423cbc7ff0f2d) (w 0x21bc3bc47ff90de 0x1f4e43787d28ef3 0x1f423b8c8710ee1 0x21c43eb47d190e2)))) (q (q (q (w 0x1efe42f87be8faf 0x2a403c85f100d 0x215c155400b90ae 0x205642b88148557) (w 0x1e6a3c8c8350f21 0x20d4401479b906a 0x1dee41a877a9007 0x1e4a40bc835102d)) (q (w 0x1fc43dd47938fe2 0x1eb63f887ac8f77 0x1e723e1c7f10f85 0x136c00f479d8fe2) (w 0x112e225801e89b7 0x7a223c447003d 0x112400f47f1926e 0x1136226801e8893))) (q (q (w 0x7a26ac4d5003d 0x25b400f44e189c2 0x20764f5801e9037 0x7a40fc9db003d) (w 0x270400f483593be 0x21464fc801e907f 0x7a42bc9fd003d 0x269c00f485d93c6)) (q (w 0x21be4f7801e90bf 0x7a438c8c3003d 0x262c00f487f93ce 0x226644c801e9187) (w 0x139200fc8e9003d 0x24e4272401d803a 0x4e00984e491d3 0x23a200cc01909c9)))))) (q (q (q (q (q (w 0x89c32c44e592ae 0x1fc610d87f08cb3 0x206a226c2270899 0x253440e481b924e) (w 0x207e49e881e903b 0x20fa41ac9411069 0x257c428483f9266 0x215e4b1885690a3)) (q (w 0x217a42ec94510b9 0x2544437485f925e 0x21c645b887090df 0x230a43fc94910fd) (w 0x223c44c48c39256 0x7e46f801e911f 0x281244ccbf106d1 0x133a46fc6a50d42))) (q (q (w 0x24de2a488e988ce 0xd2c61180310495 0x6400e89f49273 0x27d249eca570026) (w 0x2a824b6c13f026a 0x1cac346498b87d2 0xd624e0c26d134f 0x277e44289db8f12)) (q (w 0x19a419786bb07b9 0x8f4642834f0696 0x279e1fc8aa093c7 0x1cfc61183dd0691) (w 0xcc41a549eb8dfa 0x103c57f49ef847a 0x27f6589842c93f3 0x265a57fc5490999)))) (q (q (q (w 0x26f25f8c98d08fe 0xd2a665c3f107d2 0x333e1968ccd8476 0x33461e283cb11c5) (w 0x1c1c669c709148d 0x335e2aa844699ab 0x283266cc5770ae2 0x230a66dca470d3e)) (q (w 0x15ca66ec13f026a 0xbe40704cdf8b3a 0x33140e44ce185de 0x30fc2b24ce3869e) (w 0x17940848c3f82d6 0x2ffe5ff84ba99cb 0x339e18f83150579 0x1d3a674c1170eed))) (q (q (w 0xa141ae4ceb8c06 0x33be082816a99db 0x1922678c2570cf5 0xcbc6384cf38c0a) (w 0x5a41a9829098e3 0x15640a380fc99eb 0x33e60c8833119ef 0x256c52b8ce71155)) (q (w 0x1f3c3d58cf499cf 0x4c4005879e99eb 0x40c090877c8263 0x1e7e0b58169021a) (w 0x33ee08b810302c9 0x33f603480610ef9 0x19223cfccfb0f3e 0x180c6758cfb958a))))) (q (q (q (q (w 0x45c1ac4cff8bb6 0x8c412a877d1a03 0x340467e82930522 0x340e301864899fb) (w 0x176c6794d058bb6 0x40c08a81649a0f 0x342e1ba8bee9a13 0x1fba686c62d1279)) (q (w 0x1e62155c3cd0556 0x177c681400b8016 0x1e6627f80b2879b 0x33f23f7c2570cf9) (w 0x29f267ec7890f9e 0x18bc49e4d03891a 0x3fc3bd4d0f8c6a 0x6400e883e9a23))) (q (q (w 0x17845784d138026 0x4c00c88569a2b 0x2240754d1794be 0x1f46494d19814e) (w 0x346e1ba836c9927 0x33a21fac3f50e9d 0x124c47a4ce98242 0x33b40b44d1d91d6)) (q (w 0x82c0fb888a99db 0x348608e83589a3f 0x1d3a56dc14d15b5 0x16742b84d239552) (w 0x2c2e0a68b0a9a4b 0x1d62693c6350b21 0x324c4fa4d298e4a 0x5344fa4c939a32)))) (q (q (q (w 0x5446234d2b828e 0xb84172874c988f 0xb8417287509a5b 0xd34196839a9a5f) (w 0x1de43ee4d31869e 0x1f4c4104d33861a 0x20861f983568fa7 0x34d639484930b1d)) (q (w 0x34de19683750691 0x34e62a8859d0b25 0x34ee222844317c9 0x34f60a8814910a1) (w 0x19f2005c00b0221 0x4340b54047808e 0x144c33c4d3f80d2 0x3bc3be4d418a1e))) (q (q (w 0xa24118816b02d2 0x350e1eb88fc8513 0x21b2022c045008d 0x18dc49040478f56) (w 0x14b46034d4594ca 0x40c07f85ee9a8f 0x301c40a87771062 0x34962a88d249a93)) (q (w 0x29926a5c6a90e95 0x353e4ea8d4d8ec2 0x354617082e303a9 0x15d2023c0470e65) (w 0xee42164d538aa2 0x355e03a84b89aab 0x1834326850b0e95 0x356e1f2842c9ab3))))))))) (q (q (q (q (q (q (q (q (w 0x34ec4ee8d2513b1 0x346e1968d1a9a77 0x19326aec0ef0015 0xe4223450d8a1a) (w 0x26ac69289a89abf 0xefc1f1842c9a4b 0x358629a84ba87c7 0xa3a626c0611899)) (q (w 0x6440e4d638052 0x1d626b2c013003a 0x167456a4d678d96 0x1cb468d4d698aa2) (w 0x204443487329ad7 0x35b65ec886a90d3 0x357a62dc95f18b5 0x2c4c3994d5f8442))) (q (q (w 0x53c1b94b138862 0x344e4e88d129adf 0x35c62b984fb0bf9 0x39a6b9c4fb0075) (w 0x18d429f81e9036e 0x6de0a680bb0032 0x35d6061853f01cd 0x1ad26bbc01d0891)) (q (w 0x1b1a6bcc817109e 0x4c40e4d7b90b6 0x35fe1b881689afb 0x16542ff81130c92) (w 0xefc6ad4d818b1e 0xc0c18287d89ab7 0x1b3c13986889b07 0x4c00c885c9b0b)))) (q (q (q (w 0x12ea6c3ca2b003a 0x1fca6c4c64d1702 0x7d46494d8b9a46 0x10bc5ae82909927) (w 0x363e37c87589b1b 0x29126c8c3cb11f5 0x365666a8d938e1e 0x2acc1988c231955)) (q (w 0x365e3fe842c9957 0x193a6ccc5510b31 0x362c2164b839706 0x3676127828e9b37) (w 0x33546cacd9514c1 0x36865548adc9b3f 0x1d426d1cc5102d5 0x21f43a84da59552))) (q (q (w 0x17642b84da7885e 0x36ae54483589b53 0x12ea6d6c8190521 0x5a429a87a7184e) (w 0x36c63b08a629b5f 0xa3a6d9c3d71a6d 0x2a340b448199032 0x36de12b828e9b6b)) (q (w 0x36d61fc811d1b69 0x19f2617cc2f06b9 0x1df424482311032 0x206612b81170242) (w 0x2c541ae874919e1 0x95c0b487a11512 0x134440388188e93 0x144433e4819980e))))) (q (q (q (q (w 0x33c612b869719e2 0x34d62ce85511a69 0x33c433e88090911 0x20dc3d58b150f3e) (w 0x392244c2571082 0x15820ecc0eb03b2 0x202608e81691516 0x210424487ab1899)) (q (w 0x36e624984cc99e3 0x36ee29c85411279 0x15846decb8914e5 0x18fc2e485709b7f) (w 0x36fc127868f0d9a 0x11da6e0c7470c86 0x370e2b8857309f6 0x7d40714dc5801e))) (q (q (w 0x1374061853f0bfa 0x10bc14285609b8f 0x1d3a2b0c7fd0f12 0x2a2c6804cfb99f6) (w 0x13443bb879f1b93 0x1d4598479f980e 0x372e1bd8b969663 0x29926e6c70f143d)) (q (w 0x35526e7c9210c22 0x5a46278beb0fee 0x1b3c3474d558226 0x374e3888a469ba3) (w 0x2ea26eacda3085d 0x26aa6ebc37b1436 0x113c25b4dd98e2a 0x1e9c61385731bb7)))) (q (q (q (w 0x163c089847b02d2 0x1c7c2a8859f0b26 0x377e1f88b449bbb 0x377c6aa841f17d5) (w 0x27141bd871f1222 0x375a20fcdcb0eb6 0x1c7c4a0841f029e 0x374c38a841f9b96)) (q (w 0x4c23b441f883e 0x26c438789ba9aab 0x15cc27d8d549b97 0x107c6e54dd78ae2) (w 0x377220fcb311b3e 0x37865078ddf8d46 0x37846f1c3eb06b1 0x44c0b487a11512))) (q (q (w 0x154438f859f0b26 0xd74143842e9bc3 0x28145248ddd07d6 0x1fdc3d08a891bc2) (w 0x164c0898169189e 0x1d6c2a8871f0b3e 0x3786308874e9bbb 0x205a6f2c7891095)) (q (w 0xa3a6f3c60d0c06 0x1f3c67e8c4d0512 0x2a2c1ae42898f56 0x18343018c0699fb) (w 0x114c6748b8d1bd3 0x114e1f58c2f08b2 0x14c425d87ed1025 0x116622983eb0d46)))))) (q (q (q (q (q (w 0x197c35b82c916b5 0x33a414482311086 0x379c6f484d1109e 0x1a8c306860308b2) (w 0x2e3422983eb185e 0x37240b4423187d6 0x2852144cce90eee 0x367c6ee82c99b9a)) (q (w 0x270c6ef89c488a7 0x2cc46cf84531396 0x139c3cf4453883e 0x20ec28681d488b3) (w 0x5a43d08c4f0f62 0x2d74214450d823a 0x14c4086879e8853 0x33fc5ff8c3f0a5a))) (q (q (w 0x297c00e8d168cbf 0x210e3ad8a488d6f 0x35f268bc5e3148d 0x20da6beca430032) (w 0x19342888da59b4a 0x1e7c6f4852d170a 0x33fc22d84510512 0xa2468b865e8513)) (q (w 0x28144f4894b1482 0x1c546e9428987d6 0x15ca229c45308b7 0x345e2a8865f8b3e) (w 0x372651086371221 0x377631786351bad 0x1d6c52f8ddf9246 0xfa46e485510b3e)))) (q (q (q (w 0x18bc6eb4deb87d6 0x297c4918ded8a3a 0x15442cf875b0b2a 0x15c26e4c71f1b92) (w 0x8c26f7c5510b3e 0x27fc49f8a190e1e 0x19242ec8d3b1bde 0x3724616880b106e)) (q (w 0x37ac6178113023a 0x245a118cd9f0bfe 0xfac1f48a490c6e 0x16546f689169a77) (w 0x34ec6178113023a 0x290c50a85510b3e 0x8c66cf871f0462 0x377a6e4c75b141d))) (q (q (w 0x377e52f85510b3e 0xf8c05b87911b05 0x1ec43fb81d5085e 0x4740b487a1189e) (w 0x1d6c52e8c151bbe 0x1a8c6c485350a5a 0x17fc68b844f1bd6 0x210e5a288431b92)) (q (w 0x1d426e4cd231015 0x1eac3638ddf910a 0x201c089885502d2 0x122e23d848b0b2a) (w 0x14b42458dc917c9 0x2cbc22786a31b12 0x1c7c2a8859f1a2e 0x210c6e685ff1b3e))))) (q (q (q (q (w 0x37ac10f825104aa 0x122e6cf823104ae 0x18d42a8859f1bad 0x245c5218a150c5e) (w 0x87c4218db50916 0x367c118825504a2 0x122e3ad89d68463 0x27446da8ddd1215)) (q (w 0x122c4e285510b3e 0x107c5988d9f0462 0xfa45d6423188a6 0x201e56986488917) (w 0x341c18283a31a29 0x744217842d0c92 0x9443d887f71076 0x5a461787a1189e))) (q (q (w 0x18dc48b811d0a1a 0x252c4f48d3b1492 0x9462ff87151482 0xe8e2f085310c8d) (w 0x20dc0b585630c91 0x14362ff8c2d0f42 0x19341d1852d0f3d 0x1fec6278ad11a7e)) (q (w 0xa24143842f0fee 0x1c5452089e9140a 0x33fc286821f04aa 0x9462ff825107d6) (w 0x95631786351a25 0x114c11882511839 0x19f2118cb31083e 0x94634b82571b5a)))) (q (q (q (w 0xa1e1488c1b02d1 0x1d62144c5d90c91 0x178c32443a38a3e 0x1784299864e883f) (w 0x1d2409088190912 0x33c4324860d0c06 0x12262f5864888a7 0xc8619083170579)) (q (w 0x14361128221068d 0x8c66cf87650461 0x158e089847b0b31 0x1d260b583710c99) (w 0x1e7e24684951aed 0x1bbc1a682d50d7d 0x24823d8c1bb01be 0x6fa40cc9170e1e))) (q (q (w 0x39a421c34d198a 0x210c60581bd0632 0x1ec619880f50f62 0x3054421c70f1491) (w 0x367c597c75b10ab 0x1f43d8885e9663 0x133431f85230a4a 0x17e43cf858f0b2a)) (q (w 0x26dc692892f0be6 0x2acc2af84ab11ca 0x21425d6c54b0aa2 0x148c292807d0f62) (w 0x163c2ca84cd0c7e 0x1c3c4af8a5b0f3e 0x15cc6f784610be6 0x2acc38f82830c86))))))) (q (q (q (q (q (q (w 0x1ec62a585510b4e 0x23d468e8dc11a69 0x15442558dbf04ae 0x163c6e08a3e97cb) (w 0x17cc6df879f04ae 0x37bc4a68a4308c2 0x2eb45f287b10ae6 0x2acc38f82830c86)) (q (w 0x22b23d8c5510b4e 0x1ec44a6c8a30e1e 0x26ac38a89b08f63 0x11ec34b87ee975b) (w 0x36e4266884b14a2 0x27546da805d0ac2 0x28525f2c3f90e1e 0x1c5444e4c1b9ba6))) (q (q (w 0x2eb460d8be50a96 0x169c3ad8b310f62 0x367c118881906f6 0x2cc66d587f28f63) (w 0x15840e881a702c5 0x58e1fc811d0f6a 0x299c0b1888515b9 0xfe46d587a10fe6)) (q (w 0x27520b1c611023a 0x372c0b189cb0e1e 0x1ec440c837b165e 0x154455941639b3e) (w 0x150c23284ce834f 0x1ec63ad8d9e8ac3 0x206624686350b1d 0x16542e984610f3d)))) (q (q (q (w 0x51c07e85731a72 0x2cbe0d385510662 0x69c5978b0b10bd 0x2f9649789b70aa2) (w 0x132a60ec07d0999 0x376268acb0508f2 0x169c38f89b117ca 0x58c6cf837b0462)) (q (w 0x1184272844697cb 0x165431781470ae6 0x154440c81a70b1e 0x11242f984e49a3b) (w 0x23e4597401f803e 0x7a47cc01b19f2 0x34742b98def08c2 0x23e42a88819034e))) (q (q (w 0x214247cc71f0b4e 0x36ac3f9842d0796 0x51c41f885707d6 0x347638f85950226) (w 0x349640e870f10a1 0x34e42e984d90bf9 0x51c07e8b2f1bde 0x190c692801b0662)) (q (w 0x2c2c47c81a5034e 0x2cbe38f85a70aa2 0x133269cc3eb1b55 0x9e269dc54b0112) (w 0x35de346868705ee 0x34ee6928d3b1299 0x65418c8c0b037d 0x4c6d6c1f51a32))))) (q (q (q (q (w 0x152c0088a1b11da 0x37063878a5a9b73 0x35f261acc4f1869 0x1c5452188f31b5a) (w 0x133c23280371b72 0x2534008854b0112 0x4c6e08d7c929b 0x12344a68d249b5b)) (q (w 0x1c3c47e494d9a76 0x25364a68cf911e6 0x25322b0c0890ac1 0x2c124a6cb2f0b4e) (w 0x286c44e801900fa 0x37262a584cc9b73 0x1c544514dcd80fa 0x18d46dc8dcd1147))) (q (q (w 0x53458585910aae 0x36e62d3871f092a 0x34ec00785591a39 0x7268ecdb90b4e) (w 0x133c2a585411152 0x5ac2b2805d089e 0x210441c87ab1046 0x164c2ff862f0c92)) (q (w 0x36b2454c559028e 0x17fc2c98d3b8aae 0x20e40b286490226 0x159441288230f56) (w 0x2242b084cf089e 0x22a469288a30a96 0x123416485e50212 0x36e42d3871f1a3a)))) (q (q (q (w 0x2f945978db9129a 0x367c11881630f62 0x367c1bd8dca82c7 0x172429c863e8ac3) (w 0x722b2c58f099a 0x1ec647a8a4d0be6 0x9445248dbf122d 0x2e7418487b104ae)) (q (w 0x11ec249848d003e 0x15cc6f784610aca 0xa0c321815f0132 0x154403780d30e3e) (w 0x37ba00fc5a7034e 0x12542ca804b0aca 0x1c7c321801f0f63 0x1c1200fc5510b4e))) (q (q (w 0x124c2718b6f0cb2 0x37bc23085650bfa 0x26469283310ae6 0x69c2a8871f0c86) (w 0x7c3d881a50b4e 0x1c7c141864302be 0x1d6c2a880d30b4e 0x15963578658803f)) (q (w 0x131232cc0991a29 0x14e43d8c4cd0066 0x16542c885570c7e 0x208e32c800f02a6) (w 0x94448c8db514a5 0x36fa412c06f0612 0x242c4eb89cd04ae 0x209623d8493104a)))))) (q (q (q (q (q (w 0x14e423cc4790989 0x16442ab863f09a6 0x3468a804b0b2a 0x1d6c60d88251046) (w 0x1c7c141864302be 0x158400f80d30b4e 0x58c6cf837b0462 0x7c5978bac803f)) (q (w 0x15866cf823106f6 0xfac69c87f3085d 0x28842f18d809047 0x1654089882314ca) (w 0x95c34b8d8c904b 0x228e5108a1707d6 0x1bc1848d3b1049 0x155c2c74825801e))) (q (q (w 0x150441282551a26 0x57c32c87b10a72 0x285212ac0d30506 0x33c432446599146) (w 0x299452985e30d2e 0x10ba412c9fb12c2 0x22a61f588a39b16 0x196445488251491)) (q (w 0x114a412c06f0612 0x27144e685e30d2e 0x26fc4e789d513ae 0x2094229c9cb1262) (w 0x1bfc02685ff0d1a 0x5345858d150b22 0x1bc2558255001a 0x29241288a5284ab)))) (q (q (q (w 0x27a422c8d7c84a3 0x155c38a8a411296 0x34fc08985930ab2 0x1fdc6278169189a) (w 0xfac3068603085e 0x209432c85ff04a2 0x1234229806f0612 0x1d6c12a847b0926)) (q (w 0x1bc2d384ab0e3e 0x58c00f8b2f0ac2 0xcfa00fcd9f0462 0x95c6c6416384ae) (w 0x1c7c00f873a84a3 0x7e6cf82310b4e 0x112a118c5cd0e85 0x2b143a542558ab2))) (q (q (w 0x14ac32544538c92 0x367c3b2801e88b3 0x154458588f8803f 0x7222b0c5a70e3e) (w 0x1c3c5174659815a 0x7e00f8825944a 0x2892454c41318dd 0x1c46b048f98e1e)) (q (w 0x12d4287864c929b 0xfa41ac49e98a5a 0x11ec2c74a41823a 0x2cbe6a0864c958b) (w 0x2dbe08e83e903a9 0x2e761f3825b06ad 0x2cbc28585090cf1 0x2eb642986c8965f))))) (q (q (q (q (w 0x2f96074802f01cd 0x1932183c3070861 0x9941b54c1b8c1e 0x33c6316858e98df) (w 0x1a2262ac11d18a9 0x1d1c34387e38fc6 0x3d40d14d158e36 0x1d4c1d887429a3b)) (q (w 0x3496568886a8ea7 0x92a69dc84d0d69 0x14d43264d3f88ce 0x3a401780b29a83) (w 0xad4210402f81ce 0x1474254441d883a 0x35862498c448843 0x206a6bec08d0315))) (q (q (w 0x323a6c0c1330272 0x1346404c8f8e56 0x362e35c866e9903 0x2e126d6c5351121) (w 0x1cac6404db588fe 0x1a7c4bc89770cae 0x1340c3469f8d32 0x2c7c3244db986de)) (q (w 0x372e23f8ace963f 0x112a6ecc1430b25 0x14742524ddd8102 0x4e40c44deb8b26) (w 0x37c62ff8ada9bdb 0x62a6f9c5d9163d 0xd3a6fac1850096 0xcc01c818b0876)))) (q (q (q (w 0x34fe2348d3e9bef 0x92a6fccc850cd5 0x3aa6fdc34b1846 0x154c2ba4dfd8156) (w 0x1aec12186689bff 0x1a1c11786889c03 0x3816305864c9c07 0x1342703c6570cd1)) (q (w 0x195c333479d8f3a 0x30417680e09c13 0xbec64b4e0b84f2 0x5140a5881a992f) (w 0x383e2a885949c1b 0x38462d98d3f0aed 0xcb43908cad1875 0x384e02a827c995b))) (q (q (w 0x380a70ac24f06d1 0x1df270bc71d0cae 0x13442bf81190246 0x169c24984c49c33) (w 0x38762d3873a9c37 0x15ba70fc03501c1 0x2bf2710c5ad08ce 0x29fc2c04e238b36)) (q (w 0x389e176827c9c4b 0x2fe2714cbf50e99 0x5447074bf987b6 0x17743008b1e9c57) (w 0x38be09285809c5b 0x2772718c6570e09 0x1c444fb4e338e22 0x1d6c4fd4e3593ba)))))))) (q (q (q (q (q (q (q (w 0xd241988d5e9c6f 0xfac54f4e39869e 0x1c4c4c44e3b8c12 0x38fe3608e169c7b) (w 0x310a720c4451c5d 0xbf40f74c438c12 0x391638389f69c87 0x27ca723c5b10ae1)) (q (w 0x11a42bb4e499c8a 0x359e3918d669c97 0x1b5c726c48f0d0d 0x32c0f74e4f8e46) (w 0x394e11e834e9ca3 0x16845524e558712 0x35b425b4aa58aa2 0x395e39485949adb))) (q (q (w 0x61216ac2d50491 0x25c0c34e5983fa 0x397636b86909cb7 0x1fba56ac72915a9) (w 0xe0c1a74e5f888a 0x11cc2ba4e61847a 0x399623385729cc7 0x35da728c62b1ca1)) (q (w 0x124c2654e678932 0x11e63d884789cd3 0xd22735c4670cdd 0x2a640b24e6d870e) (w 0x164c28e85949533 0x39c610881849cdf 0x39ce38f859f0b25 0xd2259dc1fb1675)))) (q (q (q (w 0x2a642c24e75871a 0x2b5e2d28ad69533 0x39de2b884fb0ae5 0x15c273cc3270549) (w 0x1b3c3774d719ae2 0x397e34e8e5e9cf7 0x10ba73ecb310859 0x124c5824e7f8612)) (q (w 0xf1459383909d03 0x2dd4550439187d2 0x1d8c4f94aa187d2 0x4942c24b279c8a) (w 0x39161fc8d2096eb 0x27da741c5f50aed 0x15c2c94e859c7a 0x126c2c84e878b1e))) (q (q (w 0x3a1a745c14d1d13 0x3a3638f85510b3e 0x7443d9c7b30fd5 0x20dc20f4e8f87d2) (w 0x2c8471e4e91985a 0x3a3c5204e938e3e 0x2e5c7194e8f823a 0x145c2ab80189d2b)) (q (w 0x133458285950b22 0x13402a871f0b4e 0x3a660a685989d2f 0x165274dc4750cd5) (w 0x1af41244e9d80aa 0x3a8656e89be9d3f 0x3a82751c6cb1a29 0x2e445db88830eca))))) (q (q (q (q (w 0x38de71b84450c12 0x1c40b44ea193c2 0x3a9e23386669d4b 0x203a754c25716ed) (w 0x182456e4eab84ae 0x1fc1c782a49d5b 0x119c2a88cde9d5f 0x3ac624d859899bf)) (q (w 0x133a759c3ff0881 0x173c2b84eb58a72 0x21843994eb78baa 0x3aee3148ada9d73) (w 0x3af624f826f1915 0x3f275fc4670aed 0x3b0609b83310ab2 0x3a22761c5550ae1))) (q (q (w 0x15547324e898282 0x3b1e32b866a9d8b 0x1312764c3eb0855 0x2d8c4f34ecb891e) (w 0x155c74349e7825a 0x3b3658a867c96c7 0x1a326efc7891bbd 0x124c38f8d771d2e)) (q (w 0x2b1e56387509d2f 0x3992767c6571d2d 0x27dc00f8e330aa2 0x1cec460838b12d6) (w 0x15e459389e51642 0x3b4674285a70e3e 0x24e2719c5b31c65 0x1bdc7328ed3812e)))) (q (q (q (w 0x2c841c681870dea 0x39042c288c10226 0x2b744ee888116f2 0x1d6c4fd86090e22) (w 0x111438989891c66 0x3b444f08b2713ca 0x26fa719c9f7134a 0x27da719ce330eca)) (q (w 0x27944d28ea11d26 0x16ac7504e41964e 0x2c9c4f289a51c82 0x151c05680ea9c83) (w 0x279471b89a49d27 0xe5c74a4e37964e 0x1d9471b89e11c82 0x1e6c0884e9593ee))) (q (q (w 0x10bc0b583cb1b06 0x1ff43d58d5b085a 0x2400289f1126a 0x1d3471f89ec800b) (w 0x276442588851cbe 0x1d944df83eb1c66 0x3a5400f875b13f6 0x38dc59389e50506)) (q (w 0x264d28e411182 0xcec00487110009 0x27dc4fd83eb1d2a 0xa0c3b2875b137e) (w 0x230471989d900ea 0x3a12002c9a51c82 0x38dc4f08b970716 0x392471a800512d6)))))) (q (q (q (q (q (w 0x2638389f2800b 0x19223cdc4670989 0x12942c749a58c16 0x17f426e85c9137f) (w 0x16d475f49d99cee 0x27b62d08afc93cb 0x164a4f8c3810e75 0xb543334afd8aae)) (q (w 0x36e216ac6ff0cd6 0x1aec3374b27827e 0x38ce39683729b73 0x61a71bc26d06dd) (w 0x135c31f4e3f8066 0x1c841c084549c83 0x2cde3968b369cbf 0x14004872108a9))) (q (q (w 0x241bc8e3c8013 0x2671a89f7000a 0x16ec71ac72113e1 0x3a1637086689c7b) (w 0x61a74ac23d0695 0xb4c1244ea19da6 0x3afe35d866885a7 0xdca2c3c7270b0d)) (q (w 0xd22768c727082e 0x8f45b64ed386ee 0x2242634ed586ee 0x4c00e88349daf) (w 0x31c276cca1b0032 0x2f3c6058c718822 0x3b6e1918319057a 0x16442c9849f04a9)))) (q (q (q (w 0x16ac4f842558e52 0xcbc1a349f18e5a 0xc3c18d4edd847a 0x9a418982a48637) (w 0x3b86395836a9dbf 0x1a1a771c71d0d05 0x1ca46b44ee58e46 0x2eae3958baa9ad3)) (q (w 0x3b9e36587230d1d 0x3ba61f983f715e1 0x97a775c0390491 0x97e33c867d05ce) (w 0x21c2776c5e308a5 0x234c0098019003a 0x3bc62aa877e9ddf 0xd620d0c3af0341))) (q (q (w 0xaf2779ca89024a 0x155c6784ef5874e 0x6840f44cf18e4a 0x25c2da818a8343) (w 0x1af635e866c9def 0x258277cc6090afd 0x86c6544efb8eb6 0x24a277ec72112aa)) (q (w 0x220c58c49298e26 0x1d8c4a34eff976e 0x325411d8925003e 0x250c0a881490fe2) (w 0x3c061bd832d17fa 0x11fc6538acb0b05 0x5a40898efc9597 0xf7c61d4efd86f6))))) (q (q (q (q (w 0x3c16388895c9e07 0x5946ac879d0221 0x2edc3d588371106 0x179c2f5882f14fe) (w 0x1c0018b1f0afe 0x38b43048953126a 0xe782833b12ba 0x10b41e58b9311b9)) (q (w 0xf7c3a788850ffa 0xc0898c3b1932 0xcb44aa821b12ba 0xe304837b0e42) (w 0x3bea003c711127d 0xeb45d540038006 0x9cc3f882bd01f2 0x32b41b582470cae))) (q (q (w 0x1a741ef894b129e 0x1fec147842d0d46 0x5a43d387a91022 0x255410d821f00ea) (w 0xee46118721043a 0xdec5fe832d0692 0x17477e41118226 0xb343fb82a5189e)) (q (w 0xf7c1d3840f085a 0xcb44aa821b06d6 0xee4212837b0e42 0x2b942b28bfa8f3b) (w 0x154132826d0fe2 0x249476a823b0f3a 0xd24390821b0222 0xcb41bd8bfd1846)))) (q (q (q (w 0x169c00189428223 0x251c088893b0e76 0xe1bd87210ec6 0xdec3908c5d000d) (w 0x1c3c4a5411192ba 0x29d249ac95d0f3b 0x251c49fc07508fe 0x240408887671276)) (q (w 0x24d412387f1028a 0x9cc4a780551e02 0xc49889551686 0x1a088cbfd0436) (w 0x4441a447678b3e 0x1e72088c37b065a 0x2d0c15e83470486 0x4441b5840307fa))) (q (q (w 0x1c8419689550436 0xc498895d06f6 0x2d0c2018c6e8223 0x24c4088892517d6) (w 0xcb44aa821b0006 0x2da2001c37b0e42 0x255410d8b431816 0xdec390832d1932)) (q (w 0x3752001c0031876 0x1922088c06f0612 0xc1a4421b8c22 0x24c2001c37b065a) (w 0x16dc2b9479d8eca 0x1c8422a8006926b 0xc45a895d06f6 0x1e0a88af48007))))))) (q (q (q (q (q (q (w 0x69a4a5c70712b1 0xddc66741a78b3a 0x2556383895c92a7 0x2562572c11f18e5) (w 0x1cca001c00312aa 0x16d4559495593fa 0x27f62a584ce92b3 0x59257ac27318cd)) (q (w 0x83c0744bfb808e 0x18243a54c678a9a 0x3266037816a98df 0xd2a41ec83d16a1) (w 0x91c23a4ccf8e06 0x3bee37f8b649bab 0x1d423d8dc91275 0x2234147867d00ba))) (q (q (w 0x1fa418488111092 0x1d6c4b08b51184a 0xe3445a821d043e 0xe2c49283871262) (w 0x87639c8003125a 0x152c67c8d190fe1 0x223446e8adb03ea 0xc0418483cb0bfe)) (q (w 0x30945ad8901171a 0x1d6c4b08dbf07d6 0x87434e893b0b4e 0x2494001892d043e) (w 0x1d8c4a3895d0716 0xe3445a83871262 0xfac5c4874c843b 0xc496821f16a2)))) (q (q (q (w 0x1fa436589608fd3 0x8744a78e170d82 0x22d43b18947003e 0xe1c1c689251262) (w 0x11d210ec5790716 0x1bec2cc47e989fa 0x87457d47f18eb2 0xd2a10ec95d0ece)) (q (w 0x223622a87678dee 0x1d6c4b08609177d 0x250c001892d043e 0x1e743b18947043a) (w 0x8761348dd08007 0x32aa10fc2111ded 0x7f4759479d8aaa 0xe0c1e78edc916b))) (q (q (w 0x2574001894a91bb 0x240628f84a28007 0x119c2ba49258d12 0x24c638e8454925b) (w 0x2e42001c0031251 0xc4ae492988f6 0xc461888bda8007 0x17ba49dc3f10859)) (q (w 0x1824324494389d6 0x252e3958af4928f 0x23024a7c03908e9 0xdec65640098012) (w 0x25762a88e729183 0x3b124b0c5a31d75 0x16b449b4af58b6a 0x1163498044926f))))) (q (q (q (q (w 0x22a257dc71d1c05 0x1c7470e48a98e56 0x32ae2d38e80977f 0x38c256bc71f15ad) (w 0x1cb47154cad8e3a 0x1e39680069a33 0x22326e4c3891d29 0x6c3ce488d871a)) (q (w 0x1a7e352869e8f3b 0x6da6e3c4d31b8d 0x3405141b783ea 0x137432040a18142) (w 0x1bcc34740a38c7a 0xcc46e4463d8d16 0x1a2e2aa8dc48c83 0x712347c3851bed))) (q (q (w 0x13426e2c4fb09fe 0x34426e4c5db0bc2 0xa3a688c003020a 0x16026e8c25900c2) (w 0x380e23f8df78232 0x19ea54dca9b02c9 0x1fc2254e2b85ca 0x88438180311272)) (q (w 0x3a0623f86789ce7 0x35925bfcb7f10c1 0x1c9c3824d659486 0x299465d89209d2b) (w 0x3ace4cf88d71376 0x160275dc1190afd 0x12f42b84edd88fe 0x155c2cc44bd8aea)))) (q (q (q (w 0x4a41ad4efd8e4a 0x3c1616082329e03 0x62a565c1131595 0x2762783c5b10422) (w 0x327c14e8b4304d2 0x35c40fe843909c6 0x440c58571030e 0xcb437b808b001a)) (q (w 0x256411d834f07ae 0x27661c28ccd0e06 0x295a784ccd514c1 0x3c3652d8f0b8e0e) (w 0x27642db8c4b1b3d 0x27661c2823b190a 0x111c787c5fd0ae9 0x15d2788c4d509c2))) (q (q (w 0x182c5184f1388ee 0x18244914f158c22 0x367a78acf151226 0x3c2c62d4d9f8b6e) (w 0xa74187831b1e2f 0x8943818f1100aa 0x367c320823d0696 0x16dc4ec838502ea)) (q (w 0x2d0a6cfc3d7079e 0x10e414e82671e2e 0x1c0c788807f0302 0x190411e834b044a) (w 0xf5c2db89d9070a 0x10ec0c04f179b3e 0xcc4788807f1e33 0xe141a582250e06)))))) (q (q (q (q (q (w 0x3c3278dc3d713b2 0x14d45d94f1d8b6e 0x1b54250805a9e3f 0xe1478c4f2185fa) (w 0x173c7894f199b3e 0x1554778819f09ae 0x8847398f109e27 0x3c3e23b8f0e9ce7)) (q (w 0x1d84377863b1c85 0x134c28084f71c87 0x22242f588ac9e47 0x13f427a8e429e4b) (w 0x3c3c2698f230aea 0x3bc4789819b07fe 0x5ec03f8e730aaa 0x3c745a1831b1e32))) (q (q (w 0x367c78b8f1b0442 0xe141ea83cf07ae 0x367e2d085b513b2 0x289448b812d163d) (w 0x295a48bc7091362 0x367c7308a430e12 0x2441524e438b6e 0x3c263838f088123)) (q (w 0x26e44558f1f14c5 0x245c787c91f1576 0x157c23b85750bb2 0xd243818e610b6a) (w 0x1d8478a85b71a6e 0x2f4a48bc3850b42 0x293c455847f0a6a 0x44c7848abb145a)))) (q (q (q (w 0x135403f8edf0302 0x157c5ab8091122e 0xd24198850d1cc2 0x3c5419285b7070a) (w 0x23ea048c5a10ec2 0x33545308f0f0bd6 0x1d840488207041a 0x34dc73089d90abe)) (q (w 0xd2419782bd0b6e 0x8d41928e43116a 0xe146cf850d069e 0x245e56185828123) (w 0xa7255dc7611479 0x1c1c51d429d84ce 0x2446cfca391587 0x4cc43f40918b6e))) (q (q (w 0x1545564e438272 0x11dc2238097030e 0x1c0c1988e770ae6 0xe1473083490a1a) (w 0x3c2621d818a9cc3 0xe141528eaf1ce5 0x39ce11e83d713b2 0x3abe21c829b0315)) (q (w 0xa9473980970d15 0xe140488eaf047a 0x39cc14b8f089ce7 0x27640488e61070a) (w 0xc6c14e82bc852f 0x35c478884e300fe 0xd2c11287030662 0xf541e783d7052e))))) (q (q (q (q (w 0x2444ec83851cc2 0xa5e3838a2e8123 0x1c8c34886ad0db1 0x1b661968ed2853b) (w 0x10aa4ecc41917ad 0x3bd25ebc3eb1662 0x7040e182f905ae 0x1a2a574c1eb15d2)) (q (w 0x13c2c84e6193de 0x4b41ae4e738096 0x11a476b4eaf87f2 0x47c30a857e9da7) (w 0x3b5e37f85748c2b 0x192277ac11f02d1 0x318a784c64d09d6 0xc3b64c638006))) (q (q (w 0x1dc600187708edb 0x1dda3bec0030ef9 0xc3bd47778006 0x1f6600187d88ef7) (w 0x1f523edc0030fb5 0xc3bc47d58006 0x1f4600187d08ef3 0x2bc2098c0030261)) (q (w 0xc6c14af18006 0x34ce0018d329b07 0x3522155c0030555 0xc0054d498006) (w 0x35760018d5c8017 0x3862674c00319d1 0xc7744e198006 0x3ba62968af08007)))) (q (q (q (w 0x3c3e46a85a11459 0x3c3c2cf85b71191 0x28442d588c69e1f 0x37861f88de09e23) (w 0x20c2789cf0909a1 0x20c64a18815902a 0x15fa4a1c5c90c7d 0x3c3c788412b8256)) (q (w 0x14d44564f118e62 0x365c4424f17941a 0x37861f88de11b2f 0x1de03b876d0f19) (w 0x294a3c6c6090ea1 0x21fa78cc71b0e3a 0x28dc00e80130032 0x3c763be84d09e37))) (q (q (w 0x10b421883e11b05 0x71c0eb81c89e3f 0x75e27b84c6838f 0x3c8e1528031053d) (w 0x3c9e16d82d90391 0x18f45f9c22317e5 0x2cde0a18b369e53 0x3cae12a84a50b21)) (q (w 0x15f2122c2450cdd 0x2a6a796c61708fa 0xddc5f74f2f823e 0x181c3008c0697df) (w 0xb9617286c69e63 0xda41b682651779 0x32525dec37f0e42 0x103c3ac4f3386f2)))))))))) (q (q (q (q (w 0x2c616d80b09e6b 0x3c7279bcae114cd 0x1cac71b4f3988a2 0x11a42da85769c6f) (w 0x1be438083b69e77 0x199c4a786689e7b 0x253e35786ab09b2 0x3a9e35786ab1d4d)) (q (w 0x296a79fc04f0945 0x1c0c2b94f418e0e 0x37d41a48e391e87 0x1a2402c86869e8b) (w 0x3d263858a1a9e8f 0x21b274cc49f1d31 0x1c4450d47ed8fda 0x3d3638c8a1a9e97))) (q (q (w 0x30f27a7c25706ad 0x1d947864c3d84ae 0x3d4e38f8e1c9ea3 0x1c7c7468551137d) (w 0x3d5612b8290937f 0x3d5e1b58e1306d9 0xcb468d8e1306d5 0x3d664ac8dfa9c27)) (q (w 0x1ac42a8872d0e09 0x2427adc32d0d5e 0x1f6c6bd421f843e 0x3a9c3848d649af7) (w 0x137c26c870b1436 0x2bec78d44d989c6 0x19a4775866689bf 0x359635786ab0562)))) (q (q (q (w 0x28da753c1290afd 0x1ab457d8eeb8ec6 0x160a7aecf0d0d5e 0x4944114eff9dfe) (w 0x182471d85829047 0x3d8610281829ebf 0x3d8e19683791bf5 0xadc5218ad90cd1)) (q (w 0x2b6635786ab0576 0x3d9638687091336 0x3d9e4308a7f1c5d 0x296a7b4c76314ad) (w 0x15c2544f6b878a 0x297c31b87589edb 0x3dc6196836a9edf 0xfa41f58f6f1239))) (q (w 0x3dbe35686b107be 0x3dbc1f5872514bd 0x3dce3ad8a569edf 0x3d947b44f759eca) (w 0x1ed3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,7932928714643804070023),(4,548888),(5,207993875794555023565875363844),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,8412530502476195242009),(23,515044718053547161499015979150),(34,13208413748962577801223),(35,18858582120),(59,178283314408939000453610389508),(72,8265100717857529208985),(80,900812294652559497),(81,1144037465621446814),(88,1067465272343003277),(103,131401304367238),(136,2398355975300804935697),(149,1540282755445940231),(152,212945636025492529259076435972),(171,963870386419859607),(173,125354526810136),(177,31132238211059700178690070),(208,4503234731599910820776388678795406),(211,118211795820677),(217,67103537305263849730130062),(219,38884401829038040719894438059518861447),(227,8228238752157246136460),(235,66801121450496542247518344),(236,62870636590030026458628232),(269,1585336894333091871),(270,1108012515215138985),(271,64382716354892530093203609),(279,1121523314164293729),(280,139654822863034),(281,10773348927599370608644),(290,1062975419295572101),(292,810742502202318980),(293,1026915284316102788),(294,1026919682362613892),(296,257522660409570156879196528648),(298,69823657410009289765077124),(303,886453928013460628651850924038),(304,10847144907794660253702),(305,10847144912193109417990),(316,819750800968704134),(317,1035927981531660455),(318,1035923583082487942),(319,1035927981128999046),(320,1035927981531652230),(323,31433842382079911780335624),(324,193528878342238),(331,14362288214),(332,833265998501306502),(334,631419243840446821342454792354),(341,307041168527758110209454997532),(343,1144019871287582878),(356,15302557780),(358,1053947328648847525),(361,810740302977540228),(362,8449559153044570308740),(370,1648378493358686257),(387,1441187618913361937),(392,62870599741582824055120008),(397,8633945523490613698722),(400,1053948428160475298),(412,837769598330101906),(415,2398355982998929981462),(426,125909249663140),(431,3210048754887929675798),(435,62870046267194771252543621),(436,855785096552431766),(440,2892057),(446,176478126571600),(456,4611978782643293831199),(465,77078245480477032680317118),(473,1108009767241474203),(474,1724948482781536326),(486,1585336894333083677),(488,8633945525139679756445),(492,9076694401758298259591),(497,1441220604597854239),(506,1720444882952609823),(511,8633945526239057166495),(512,9408893426020367302818),(514,7121271975399778410646),(515,1148524020133961878),(517,3468379737509561810952),(519,9408893424920318804130),(522,864795044049420444),(526,1144019871287656606),(527,1585335794821480533),(528,1035950524204638342),(532,1337604827618181168),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(553,572017632325910620),(554,1121531561441165465),(556,1585381974309847132),(557,1867861),(558,11953940565910847266820),(559,11953940565911115702276),(570,954875284611965060),(571,1026932878649892996),(572,68916741666351189388239046),(580,1585335794821480477),(581,2398324448454548594696),(592,1035945575865450695),(593,963883583378350214),(594,1035941177416278150),(595,1035945575462789254),(596,1035945575865442438),(600,16711123008),(606,990909030104375495),(616,15053020595190753755202),(618,923326993851793540),(620,15772229753),(621,932334193106534532),(623,616566079173800146065191190732),(624,986377388634980484),(626,119860593524899),(646,103366442524835),(686,981902380739747986),(688,75263565330339594929168412),(689,9076798001593969074199),(690,15436906723),(707,9408965508355497320607),(712,999917878962077846),(715,1013428127551529110),(778,1540281106178498585),(783,2555846082063747991168796903096350),(798,130857387475110),(800,1031423831812808851),(812,8117490733720645378193),(815,1121514519011147972),(833,1121531560635859097),(837,1026939476592099475),(839,7969880755084138324101),(847,55314554970445425257816137),(858,1639370194458083372),(859,1144034165945630846),(862,8449626711987856973988),(863,130307430383788),(867,1648378493358686254),(868,1648386740299874350),(876,103366375415977),(879,1144045712428351662),(929,139654822838458),(932,3579091732646768836616),(937,16846110911),(942,10957834394281592782856),(947,135802035544228),(950,1751936540138848260),(951,12080611413),(952,1769950938648330244),(953,1855551772463710237),(954,1121531561575383193),(955,1787965337157812228),(956,1751958533056086060),(957,1823994134176776196),(958,1842008532686258180),(959,945855437886111891),(960,9371909852130196578344),(961,176473294159880),(962,9224480046622218576019),(963,1261037034399662085),(964,3547447),(965,9408947493956987871391),(966,14093884489946423287870),(968,3318031),(969,3350799),(970,3481873),(971,3547409),(972,887303695062114436),(973,8449581680390435315910),(974,65289853477490068022427795),(975,579421832775745762476176982148),(978,139654687866976),(980,3514649),(981,3547417),(982,3350811),(983,3547421),(984,972891882211819653),(985,2547999),(986,3547423),(989,3350821),(991,3252519),(993,3350823),(996,3449129),(997,7748434239113395355795),(999,3547433),(1000,1769972931565568044),(1001,12433582936723997425730),(1002,1783483730447679532),(1003,14499618272979467206722),(1004,1819512527466643500),(1005,1842030525603495980),(1009,75264709141078651300274302),(1010,118761685950660),(1011,1441220604597764125),(1012,1067469673342738564),(1014,207262103035942),(1015,13208337187766832390185),(1016,631423777755100336306609701014),(1022,3547457),(1023,3187055),(1025,3318085),(1027,176478126587996),(1028,4685720713594532995080),(1030,3449161),(1031,391851654179504150),(1032,3481897),(1034,12876304794493026664514),(1035,14942340130748496445506),(1036,74356907868128919269482655),(1037,756685010740740136),(1038,1026900988382969956),(1039,900800198816596040),(1040,1396185707433091110),(1041,4685864843627626627097),(1042,15302574166),(1043,15301836853),(1044,116560447381558),(1046,136900472979496),(1048,20605184100368234344513846969725632540),(1049,12950091770787864870978),(1050,954843394345042004),(1054,1337638912679927846),(1055,864771401797632064),(1057,139653278580861),(1058,9076870067985174544455),(1059,3449191),(1060,3481959),(1064,80273342496892),(1066,139654688702590),(1067,1143994578694602878),(1070,963850593599782998),(1071,819735405523927094),(1074,3449209),(1075,125909249663177),(1076,19932323944),(1079,1035908187637710950),(1080,684627416702812184),(1082,3416445),(1083,2531609),(1086,3137857),(1087,1008886589873487968),(1094,1121513417351659673),(1095,657604719426961424),(1100,70730683699002957085638806),(1105,572008834085142576),(1108,8523224525002509770911),(1114,4746561748935957752424567479197849),(1120,1121500773102297223),(1121,810728206269186100),(1134,1031430430090764457),(1135,1026930674324283433),(1140,8449581680390435315848),(1148,125358687887446),(1152,1076477972109123718),(1153,689133764974657566),(1158,7932928714643804045462),(1163,1589822351347335190),(1170,609136323133382041686701817990),(1172,1540340482491293783),(1174,1031445275242807497),(1176,1121523315103957145),(1178,1121513419298078873),(1179,1031448024021803144),(1180,8412544059460740776073),(1181,1441221704109490207),(1182,1117012568181407864),(1183,31133418915280303409061913),(1185,9371954918371362455710),(1187,1585336894333091927),(1189,1071983720276615343),(1190,99135754568056224505602065),(1191,129207985930440),(1193,100617462030469),(1194,544992733879058492),(1196,959382182840967301),(1198,1121518367436087446),(1200,1013428127148531847),(1206,9150409303414520447096),(1221,1396163717603188767),(1234,1585320401323089951),(1235,1040455772025577638),(1247,616563660990074482535658275016),(1248,1040455772025577641),(1260,77077212287142677800280218),(1261,238048428613654),(1263,210560637919254),(1265,8449473578054647619740),(1266,1031445275242733721),(1267,4685896380920652816415),(1268,106397573658627413702680644),(1269,9408969986663807099036),(1270,120960709206169),(1271,1031425481885687955),(1272,136903627563161),(1274,1116972980930379896),(1276,631420148985217471730276384918),(1278,972888033585143944),(1312,1396151622303997977),(1331,1441187618913443871),(1332,1540287703718486089),(1333,11806564793694537891881),(1334,3579091739243838603272),(1335,9076653869361651949718),(1336,846777897163497605),(1337,1720444883153903647),(1338,3579060201952221798408),(1339,12618009843414641926169),(1340,869298094323679385),(1341,869294245831483545),(1342,9408812373322977894598),(1343,3383639),(1344,2810185),(1345,255044061059611549399232200712),(1346,1544791853705510950),(1347,31133308234815862091358230),(1348,3383607),(1349,2547993),(1350,154485544902678),(1351,279253415144636436),(1352,923346238124040346),(1353,130857387319462),(1354,1261055728110739476),(1355,66498963579883554308505740),(1356,3468379737509561810964),(1357,423386195406536724),(1358,423386195406536712),(1359,188574767759422),(1360,3468379737512246435871),(1361,9408839395470833500310),(1362,1148536116774953113),(1363,69824827285535),(1364,3383679),(1365,6936696435076882391180),(1366,869295894495019144),(1367,572008835561537558),(1368,8117553784115428581533),(1369,972894631594893445),(1370,1031445275444158597),(1371,8006697641899207491636),(1372,8006751685094735937600),(1373,123158255353952),(1374,977347095474798616),(1375,69277555032128),(1376,7674552683927042113669),(1377,15033376864),(1378,9076798002144061571143),(1379,4685968444013859700798),(1380,833250051756556328),(1381,45640750174646680762785830),(1382,9408668240540568117398),(1383,436900847076171846),(1384,3514721),(1385,2892097),(1386,8523368657784919367830),(1387,9187491976835109216406),(1388,129204764352612),(1389,8191327264457543114887),(1390,1720444882952658999),(1391,188570606731312),(1392,2629943),(1393,57429843203460139597349006),(1394,572004985794191385),(1395,135802304004277),(1396,38884422116383384638206448489983058070),(1397,136905774579798),(1398,136903694672041),(1399,170978420703280),(1400,262470492037476332793191841836),(1401,1148549309102653602),(1402,1031441426146336915),(1403,103366442524819),(1404,7933005284632488460420),(1405,1121527164602957921),(1406,9076798003793396162710),(1407,1013428676904665224),(1408,1121531561441042585),(1409,6198831174628346757150),(1410,972890232944377992),(1411,3416373),(1412,977365239832690760),(1413,74356907868128918866485383),(1414,972894631259349149),(1415,7010591510958125162646),(1416,120960574849203),(1417,544992733879042096),(1418,3383655),(1419,9408668240540568174742),(1420,1720444882482896927),(1421,9224371956933029240979),(1422,227055460081686),(1423,436900847076171798),(1424,1121531561642467481),(1425,7969862734086948462728),(1426,12214255669),(1427,74356907728502485467472007),(1428,125357748363336),(1429,2398346971949840908296),(1430,136903559987286),(1431,13209454081026391023695),(1432,176475777458198),(1433,22065294554938933353062422),(1434,9076816019291618558130),(1435,8191327264458348617881),(1436,125358553669716),(1437,7969898750789071061137),(1438,65289410679057909309161617),(1439,136899399237656),(1440,8781681617762845589669),(1441,8633945525140149616802),(1442,136903425769556),(1443,125354527137816),(1444,1441187618913329169),(1445,9187433413538822389784),(1446,1121498015665127448),(1447,10200981528),(1448,1396185707835744294),(1449,226503757905980),(1450,136903425425472),(1451,7121289990348647751840),(1452,292768064666525734),(1453,571992890830938150),(1454,2629929),(1455,9371954918370892693659),(1456,5152286701149998147341654684778638),(1457,9076798003793396162695),(1458,1031448573777617060),(1459,9076816018191502762162),(1460,7084410013000513503388),(1461,12080840728),(1462,101167352160420),(1463,86441664383096057816621070),(1464,62870636653085369849487502),(1465,16711139381),(1466,12617996332615760011289),(1467,38386973832966430800666662),(1468,3449175),(1469,3137879),(1470,1441221704109391903),(1471,207264250781766),(1472,2892105),(1473,31435650392705809278091272),(1474,31435650401713008532832264),(1475,9187334333253817720985),(1476,3137847),(1477,210560637919270),(1478,572008833883758630),(1479,227052842434582),(1480,1540300898059345990),(1481,70728949664524332602507421),(1482,1121531561441239193),(1483,136903627808952),(1484,10201243672),(1485,6789194545579271790725),(1486,1396172513696210991),(1487,1441221704109449264),(1488,194072325898302),(1489,572010484359241759),(1490,5152281742740121736583994464714894),(1491,9187509997278986576008),(1492,609137228278080628430688477334),(1493,9224412492627606724791),(1494,1765480330611507246),(1495,1932097572764876880),(1496,1724931989905834064),(1497,4685909894468985085983),(1498,38385793097212930845515784),(1499,3514711),(1500,163279154610184),(1501,89464347903039054343880729),(1502,616564868735153834017265303702),(1503,1121523315238314168),(1504,116558433525784),(1505,116558434115608),(1506,188570405363750),(1507,3579091739246523301948),(1508,125909249663172),(1509,188572754493532),(1510,16710631477),(1511,1148555905367113890),(1512,8117414157133750182035),(1513,3579091736498750930966),(1514,180871340670984),(1515,4685765761687045406742),(1516,3514697),(1517,62870636662092569238446216),(1518,257515709381291302889053274120),(1519,7674624745369370738828),(1520,153941761531912),(1521,193528073035868),(1522,7674638256168252850309),(1523,67102393593621030745907350),(1524,1261030437330010129),(1525,136901815623861),(1526,9076816018191838306482),(1527,846777347407683748),(1528,8486403092793753395252),(1529,8634116660276118233255),(1530,3137895),(1531,1261048030589820950),(1532,8449437548707872874653),(1533,544992731194376212),(1534,136901480063140),(1535,31435650392705809278074888),(1536,139654687866944),(1537,136901278285876),(1538,99135754459968184181399577),(1539,14610298737421724516418),(1540,1121523316177813670),(1541,8633927506343123763357),(1542,963857191877664901),(1543,16712032382),(1544,9371594577066536345673),(1545,15301836885),(1546,16711139452),(1547,75566055071195379098968221),(1548,9408830389920510238877),(1549,1585320400517718047),(1550,7969930299079226695815),(1551,62870636590033324993511560),(1552,7379454324941129851014),(1553,101167217918125),(1554,571992890495336486),(1555,3481929),(1556,74357239914028594649227462),(1557,154487222747158),(1558,1860056469454905382),(1559,2287643984011888607240),(1560,8117414157133615865989),(1561,1121499673590669476),(1562,154485746286640),(1563,756683907134595081),(1564,3579082725447514095624),(1565,1121500773102297238),(1566,93695551328666361425813529),(1567,3394583752915957219336),(1568,123709488275652),(1569,12987079838376353505309),(1570,972895730301067411),(1571,9150553435095270719608),(1572,77078245480485829578571935),(1573,1031448573777313925),(1574,1261038134985170951),(1575,3449113),(1576,2629913),(1577,176473294159892),(1578,11437274089914821238809),(1579,572010485164728390),(1580,1261048029516038149),(1581,869298644079460476),(1582,1121531561441304760),(1583,1860056471602651206),(1584,8117414164280978440349),(1585,314470321470415540720478142508),(1586,12654934849062871531528),(1587,8301827550826086908040),(1588,65288783476258500376731781),(1589,118761551593565),(1590,136904701575352),(1591,1720444884026662999),(1592,77078245219249011094184093),(1593,572004985794191382),(1594,9408708773487305965734),(1595,9076811516241478590614),(1596,846777897163235461),(1597,1035937873579024425),(1598,14228095097),(1599,1736825),(1600,1108012517093875847),(1601,9408947490108965699750),(1602,124806919266468),(1603,1067447680156934276),(1604,1148548762367180966),(1605,1040457422433992870),(1606,99135754491495030840434705),(1607,8523224525002509566087),(1608,67102393539577835217404049),(1609,5030552625516973389041000359534712),(1610,1031425481885761669),(1611,9076874545743393079471),(1612,1261030437329993745),(1613,8523251547150365376687),(1614,8523251547150365401238),(1615,963870386419851397),(1616,9076816013242291151026),(1617,631420148985217473379543826582),(1618,8117414159882596360325),(1619,13208332683068834390054),(1620,5152341176556097520720912282042518),(1621,9187518998432538239112),(1622,9224493560170953719986),(1623,1108016365720871110),(1624,972894631594369157),(1625,7969822202790015131801),(1626,819740898450972726),(1627,1035913683047817277),(1628,900805692213436477),(1629,1148518522441425049),(1630,819742001922236439),(1631,8486322015906839584791),(1632,7896021713497137275014),(1633,1720444882482872351),(1634,125355601207437),(1635,118211795779737),(1636,11437373174605322436639),(1637,1144014365272825887),(1638,828761849185247365),(1639,116010826244260),(1640,810733703222796349),(1641,15301836921),(1642,1867897),(1643,7859263343234412232836),(1644,8117540287060575830148),(1645,1026930674525741161),(1646,6752319063033396625460),(1647,125908511531209),(1648,7047444454062500708488),(1649,564567155771016743521914978461),(1650,3579051193653321211912),(1651,9150454357554480742416),(1652,14647012062339038109700),(1653,1720444883154198590),(1654,767607451451952784539962777622),(1655,1261023840260128773),(1656,1148538315999994054),(1657,1585320401323122719),(1658,1072087508416986776079123554312),(1659,968371787091099795),(1660,968373436358566035),(1661,572010485298987070),(1662,1265545583842869270),(1663,572010485097603134),(1664,1396149973036507155),(1665,9408812373322977894601),(1666,1585336894333083733),(1667,1585320401255964703),(1668,1261054626988498963),(1669,869298094457921700),(1670,77078171589914098054824056),(1671,9150589481488032718968),(1672,14942159953224739758086),(1673,981897982156210240),(1674,1148554810150936802),(1675,136903627808964),(1676,7969961830873688367239),(1677,9076667383459068944534),(1678,981886983952621719),(1679,869283249304879120),(1680,1396149973036556313),(1681,227057674731582),(1682,3088737),(1683,7969961827575153287318),(1684,9408965508355497582782),(1685,9150553421901131186296),(1686,210015244132399),(1687,1720444882952527919),(1688,74960485212607560323203224),(1689,32038895664264827462058000),(1690,1040453574143418569),(1691,106115490046133),(1692,1860056469454905366),(1693,1747456585514975276),(1694,968374535333118076),(1695,7859218307238809895077),(1696,1585320401457192977),(1697,869298644079050780),(1698,1004420922860339230),(1699,980480551227314684194674253890),(1700,168797668150216573936684183442075429158916),(1701,210015244607582),(1702,12953043068),(1703,8456732736),(1704,10551960975468025602070),(1705,120960709206212),(1706,70730573144651400432124101),(1707,99135754491495030974652441),(1708,1720568580225638479),(1709,1441221708136063035),(1710,207993875794555024665588318212),(1711,108312969494662),(1712,8523368657784315240595),(1713,89464347758918367367462917),(1714,129207985668264),(1715,1148555359436914878),(1716,1040449725718405270),(1717,7932969250889076744342),(1718,13909313446075121041416),(1719,74356870862035935812698271),(1720,8265123248502197600412),(1721,8154384208672582598789),(1722,7637744768021773295756),(1723,74357461319984127709347974),(1724,269902968788186869195566759980),(1725,33551602663459632861003820),(1726,7969898764533436194949),(1727,194065480204296),(1728,6198822165229935296552),(1729,14905446628855839596585),(1730,1108012517094252719),(1731,981902380337037398),(1732,31435650401713008532815880),(1733,125907840303268),(1734,31434469665959508711882760),(1735,9408947493957323702462),(1736,9150287690829337731133),(1737,136354743689336),(1738,16644866168),(1739,210560839303228),(1740,9076798001594171441302),(1741,572008834085142588),(1742,10921224649951181832200),(1743,16644833376),(1744,1860056471401144375),(1745,176473294143496),(1746,1589840494832894014),(1747,4685968442362645954608),(1748,118761551708253),(1749,227053312335894),(1750,6198754580444501057576),(1751,257520847316015645218132074504),(1752,136352394887288),(1753,106115154485405),(1754,257522661590305910379017478152),(1755,89464348038150891455676424),(1756,125907236135076),(1757,1117012568382709880),(1758,1400689309610598431),(1759,4685909874125201203225),(1760,1925221),(1761,8412688192243150422148),(1762,7564052382712339865754),(1763,67708000291632357177393288),(1764,123314344747336099095494722),(1765,3800466180031243804745),(1766,972888033719361671),(1767,1144001175092994143),(1768,89464348038143194538647559),(1769,15301640277),(1770,69218825511269061470101669),(1771,579424855201029313284707827912),(1772,74357129233564152391721113),(1773,12101951378659562012680),(1774,63778253305456582278062212),(1775,1400689310483333182),(1776,572010483352567839),(1777,1396185707835744278),(1778,2941239),(1779,122408425186410819356295234),(1780,119688342092277903713206338),(1781,4990042280206309504225034221305990),(1782,65288783381672462371586183),(1783,136903963369685),(1784,7969961824274000961631),(1785,995348850271772694),(1786,972878685320454279),(1787,1540278906014343187),(1788,1031432079156879524),(1789,8412544059460740776068),(1790,62870636653085369849487496),(1791,120960977641668),(1792,125909249466541),(1793,12618036865012607426579),(1794,1585320400987488287),(1795,129757876101284),(1796,129757876101316),(1797,3691814546196360548097185681571974),(1798,6752265023136403062824),(1799,9076770979996407218326),(1800,75263749797780331420778661),(1801,4990042273254063587134293620932776),(1802,855785096552300583),(1803,1121527164602982497),(1804,56826646987983072070380302455355416580),(1805,9187518998432739565764),(1806,1121531561575522488),(1807,53198824209243672341971077),(1808,8449622216635707965641),(1809,123709823836373),(1810,227054990180374),(1811,1035925232349929606),(1812,197370860912702),(1813,13208337187765423038502),(1814,563003285842878486),(1815,1540278906014588953),(1816,9224480049372071608498),(1817,7932955736241568268438),(1818,136903694672025),(1819,8523224525002509721750),(1820,887312493034512518),(1821,12655038445049581412407),(1822,136902688039065),(1823,7969880750134456926341),(1824,9371954918370355814558),(1825,8264857501485405077600),(1826,1396185707164459033),(1827,1013430876733325465),(1828,2031683),(1829,990910679573143685),(1830,9076870067985174880457),(1831,1148544913740783817),(1832,68009715161149554038136982),(1833,1031427681110368425),(1834,1031427680908943513),(1835,8523368657784919343254),(1836,7969862735736350122134),(1837,7969898764534040174742),(1838,77078097838972647616594086),(1839,136903493345433),(1840,65289853472986468395065491),(1841,1031445275242807429),(1842,1031443076219551945),(1843,609136323133386549133479051398),(1844,8523368657784315347080),(1845,1062975420436652196),(1846,1121502422705283250),(1847,9076770979996205965462),(1848,8302007716804031619222),(1849,999917878961578119),(1850,1121499673456427161),(1851,118761551708365),(1852,828755251309977736),(1853,1062976519612530863),(1854,292768064666525718),(1855,1441187619047546897),(1856,13208364209916567281737),(1857,1013428677710028996),(1858,131407009300644),(1859,9076798002144061571207),(1860,8191327264457945718919),(1861,8191327264457945768071),(1862,1121518367436087431),(1863,3468280650071825137689),(1864,314474552489441282384319668262),(1865,7563957791726800871560),(1866,9408965501757622247602),(1867,616564870247980526487073112232),(1868,74357461301979076927676551),(1869,69219342056134121580953732),(1870,74356907868128918665224327),(1871,71637304344289428509073540),(1872,564565947324812474809859645590),(1873,140204444541154),(1874,1261048029516054545),(1875,1540282755446136851),(1876,314467903397401868480129982505),(1877,3800421130838347161622),(1878,14093884482798926438455),(1879,11437553330685045162015),(1880,74357129229057803783684231),(1881,4649137982618904805400),(1882,972891332455989384),(1883,120411020501147),(1884,27649843304),(1885,1540282755445891091),(1886,1040457422433755271),(1887,125909249400996),(1888,968373436022988947),(1889,120960776315027),(1890,1031443076219478163),(1891,127008962543780),(1892,11806488200064943972400),(1893,8523368653936427344068),(1894,1860043827621445670),(1895,616564870247994037285955223720),(1896,9408663734191356371094),(1897,65289853509024612403519621),(1898,125906363785385),(1899,124809335447748),(1900,981901280825409620),(1901,631420148874509976893289373841),(1902,1540287703248609302),(1903,1040432680737775752),(1904,8523251547150365376678),(1905,1121523314298650777),(1906,1148548762367180998),(1907,140203236311206),(1908,17614238560735380151456110419145769004),(1909,16712032352),(1910,4686036005155297280085),(1911,981897982155882520),(1912,959366236768223379),(1913,1860034479021023257),(1914,1261055726500126728),(1915,7859218300091782922393),(1916,1540300898059345942),(1917,1031441426817818788),(1918,9408839397120100843670),(1919,38386863152501988543160342),(1920,1396163716931960851),(1921,1121496924677128255),(1922,10773348927599706152964),(1923,8301994206005149507720),(1924,193520556818509),(1925,16644923517),(1926,2031851),(1927,977398225181523992),(1928,1121515609998917656),(1929,1010265461440143036158426333250),(1930,1144031963700273247),(1931,900799098633592913),(1932,136905774579814),(1933,1008926177124515936),(1934,262470492037476332790507159556),(1935,122113314174702019414515753),(1936,4848065412375731341483195644313735),(1937,828759099802173573),(1938,702640713217318928),(1939,1067474069577007261),(1940,71939720383737310022566057),(1941,4503229787095005882048728666259588),(1942,1540300897388191817),(1943,423386195809214484),(1944,119687567288493311217205314),(1945,8449433044008532385925),(1946,5172633493308538258687149508755618),(1947,1400655222267109407),(1948,17614096571487847391846150224063021060),(1949,990909029500002437),(1950,1022421581635739802),(1951,963883583378350217),(1952,1925241),(1953,118761551593651),(1954,65289853418943272866545817),(1955,1108016365720846471),(1956,15772319865),(1957,15772319869),(1958,15772319797),(1959,1396172513494884393),(1960,1925313),(1961,136903627710648),(1962,89464348038150891925479432),(1963,609136019573626447386241253544),(1964,4624916815565338378304592417194137),(1965,1058464124227739829),(1966,1925351),(1967,38386973832966430800666646),(1968,7969700589106730508424),(1969,8412539555860442194052),(1970,15771967609),(1971,1697904892972556313),(1972,15772426409),(1973,129196978839605),(1974,1035945575865442455),(1975,1058464114294644791),(1976,9076653869361651949734),(1977,17114685560),(1978,17114685609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dde50d871114b5 0x3de61dd83c10fb5 0x2b7a7bdc7191335 0x44c4cd85831ed6) (w 0xc041b58369065a 0x29a256fcf5113a2 0x10bc3f98f7d94fe 0xdfc3908adf07be)) (q (w 0x182423f8823136e 0x16cc51588d31412 0x28dc7bb859f0b6e 0x3d444e883011ed2) (w 0x3d9452b8f5d149a 0x28aa7b4cf7514be 0x1cec38f8f7f9046 0x3e067a889d10602))) (q (q (w 0x3dee7c0838b1ef5 0x17fc51b82891bdd 0x24742a8895d15ae 0x49408e8ad11456) (w 0x10ac5eb87fb0226 0xfac180899b1ed6 0xa267a889d1136e 0xa241c58b971efd)) (q (w 0x2bb44db8f7b1436 0x297c7b489d10602 0x3d447b28a571eea 0xd240dd83dc8513) (w 0x22342b8829b0316 0x1bd47a882bb0562 0xa6e1ca84550dee 0xaee4cd871314b5)))) (q (q (q (w 0x234c7a6829b8536 0x3d9452b8f690512 0x266c38a8ad895af 0x234c14d8a1b15ae) (w 0x3d9452b8f690512 0x28dc411801e8513 0xc0446983970ec6 0x25f47a889d106a2)) (q (w 0x2b5e04984cc8537 0x11ec23f88d31412 0x28dc5158b771046 0x1cec3b186ed0e3e) (w 0x29347a889d10602 0xe3414d46ed9eba 0x290c38b899b0dda 0x95c15b82b10656))) (q (q (w 0x25f47a88f5d149a 0x253c24a8dcc8537 0x28ac2ac85510896 0x234c39b87051046) (w 0x1bb401c8341071a 0xa6c33386691aca 0x1aac4ab86b104ae 0x29344e883010d5e)) (q (w 0xac4195897d1eba 0xaea14dc2b71ea2 0xa6c4db82b186f6 0xa6c4db87210e76) (w 0x1c5c52142898512 0xcae03a8d8c8537 0x3d2a376c5b71eed 0x228a4abca2b0b3e))))) (q (q (q (q (w 0x11fc4db8adf07be 0x296c4ab88230c12 0x29341808a090e6a 0x1bb446987391eba) (w 0x1bb67a889d10512 0xa2437685b31eed 0x95c5a842899dd6 0x2bc2376c86d0f12)) (q (w 0x2b7e1df88238792 0x3be2144c2891e19 0x16a456b4b778226 0x121c097858095af) (w 0x297c7a08f7297af 0x47c20542898512 0x266c7ad8a1a9acb 0x1cca786c70d0e16))) (q (q (w 0x16474e486590ca 0x1c1419689b69d3b 0x1ff44cd842f1ede 0x1ccc589886d1ed6) (w 0x1abc35887250aa2 0x1a647a889d10602 0x3d067ae8a4d1412 0x21827a6c2950cd1)) (q (w 0xa2412787331d9a 0x3d327adc47f0d32 0x3d3614486af0d56 0x1a64144824f1d99) (w 0x3ae47ae8a4d08fe 0x282434c8f411456 0x2822766cf5d149a 0x3d067ae8a4d1eb6)))) (q (q (q (w 0xa241278b51136d 0x21b43c48f5113a2 0x282434c87331e1a 0x3b3452f8f5d149a) (w 0x216a766cf411456 0x13647664f0d8fb6 0x3b3602c84a489b3 0xa0226cc4d91e91)) (q (w 0xa547ae82b717fa 0xa5614484d914ae 0x27441808c25181d 0x9ac4db824f1ea2) (w 0x136452b8289052a 0x266c7a6829a852b 0x255c52d4295852a 0x1c142ae85790e76))) (q (q (w 0x1c644cd837b065a 0x1abc27186b10abe 0x9ec390827d002a 0x3d7414482b7052a) (w 0x1f1214dc4d914ae 0x1d430482911efa 0x1cec50489570d3a 0x1c84127830118ba)) (q (w 0x297c52d8763146e 0x397c4698a4d0eb6 0xadc13d829b1436 0x136452b8f5d0512) (w 0x295c158829512fa 0xadc14a827b09b2 0x19a2144cf5d0512 0x1dd214ac6af0d56)))))) (q (q (q (q (q (w 0x277c3a8429b8e3e 0xac6304812507d6 0x15c444185d9175d 0x11544db86f515ba) (w 0x14ac4e885b71cbe 0x1ab414487650dde 0xa6c51586090d56 0x296c7a5875b14be)) (q (w 0xade389899a8537 0x3bac52d829b071a 0x136653f8edc8537 0x97e12f877b0f81) (w 0x2934295869d1b11 0x2bec377860900ea 0x317451b8a2b1412 0x1aac35685af172e))) (q (q (w 0xa6c46982890d5e 0x130c37744e394be 0x25f422784e3129e 0x37045218ad90cce) (w 0xa2435786ab0d5a 0xa2615d873b0eb6 0x18247af86771719 0xaee09283eb0562)) (q (w 0x29344db8a2b1dd6 0xa2438e87210e3e 0x1d944e8875b14be 0x3a42144c29b11a6) (w 0x286c4a78d5f1be2 0x36fc2a88559123a 0x1c1415d82571456 0xe2c1a089b712fa)))) (q (q (q (w 0x1d944e886b106f6 0x1ce439b829b11a6 0x2bec5268a5b0512 0x199c3ad8a5f0d5a) (w 0x290c14a86ab0d5e 0x3bac52d82b71b82 0x22045bc8a688513 0x191214ac60918de)) (q (w 0x201c218429b8c12 0x4944ef8adc856f 0x113c63544c387d6 0x9461f5825089c7) (w 0x1aae2188b5d0525 0x2dd2356c0530949 0x45c0b246af8c12 0x1dd61ba8e128d63))) (q (q (w 0x1d2a144c2891e15 0x3572403c60d0d86 0x11ec6ab48d38056 0x21363bc884c923b) (w 0x1f2a29bc7d30a6d 0x1f4e2aa8335028a 0x14c425d84ef0c9d 0xa261448a5a89df)) (q (w 0x1ac03187710fbd 0xf943a6494f8616 0x25f603a84ba92af 0x266e08c81230ef9) (w 0x29ba4dbc25706b9 0x15c25149d186ee 0x286e2f0864e9413 0x28ae092804106b5))))) (q (q (q (q (w 0x1f6251bc3df0859 0xd72521c3ef07ca 0x14ac3264a4d849e 0x142e2858af094af) (w 0x2bc252dc08b0301 0x61252fc6070c02 0x14443a54a6f840e 0xb7c13145118afa)) (q (w 0x101256cc28f0526 0x10164dd892106ea 0x2d761478f050521 0x338a5bac08110a1) (w 0x2c5a5d7c38507ae 0x81c5d74b1786f2 0x299420389ba975f 0x309613b868c981f))) (q (q (w 0xff420182230579 0x338e144836d06de 0x26ea6b1c0251ac5 0x36726c4c8d706f2) (w 0x2c5a6e0c0250052 0xf0419e4b17865a 0x2ec02d422b8456 0x384e1d0874e9be3)) (q (w 0x3a4636586571dc9 0x2e2772c72706e5 0xe940d740b985d2 0xe961c2834e85d3) (w 0x1a22169c03505a5 0x3bae39186570d96 0x4d4785c13f10a1 0x325461182211946)))) (q (q (q (w 0x29946c4832d16da 0x267c46b8a471376 0x3bac4cb4f418512 0x29427a4c9951342) (w 0x3d2e12782571dd6 0xaf2200c2890801 0xa241ff42bd8512 0x2266144889887ff)) (q (w 0x302a5d4c2891751 0xa245a14c0b8512 0xf4614483d09687 0x103a166c2890599) (w 0xa24654440f8512 0x328e1448ca29953 0x4a4fcc28913f1 0xa2400c40138512))) (q (q (w 0x76144801c8033 0x375a0dbc289036d 0xa246aa4dd78512 0x2e4e1448b929aab) (w 0x1e7a190c2890641 0xa2474b479f8512 0xc6e144831a9d2f 0x3b6a767c2891d9d)) (q (w 0xa245744edb8512 0x22d614488b495d3 0x3cd25dec2891779 0xa247944f358512) (w 0xa261448bf29e53 0xa3a5f9c13310a1 0x4c4614e159c2a 0x3d460a583689e9b))))))) (q (q (q (q (q (q (w 0x21427adc3e70fb1 0x8f46fc4f5d803a 0x3d961328b429bf3 0x3d3600e80191e99) (w 0xd2a75fc2391d7d 0x6127b4c2250442 0x8e46dc4f6b8226 0x4c00e881a8473)) (q (w 0x3dbe20c82bc9b73 0x4e406481a103dd 0x3dce053803a8343 0x3d7600980191eb9) (w 0xeee1dd83c10fb1 0x22227bac3cb11c1 0x222a444c1f303f6 0x222644488db040a))) (q (q (w 0x3b1a46dcb0311c1 0x3040704b03847a 0x17e02f81689eef 0x3dee189831d0579) (w 0x8f45f74f7f8542 0x104c20682bc97df 0x3e06607899e881b 0x36e2785cf0b1375)) (q (w 0xff415e4db98032 0x38dc38089c087fb 0x3e161968e369f07 0x3c244cd850909a1) (w 0x1824086864d1a0a 0x9ac7a84f87888a 0x3dee7bd82a49ea3 0x8f446e831b054d)))) (q (q (q (w 0xff620183fc9f13 0x21fa22bc4571e71 0x1df279cc1450296 0x2c3a7c5c103021a) (w 0xbac3634f8d8826 0x13041998f7a8d8f 0x3dee1368f831c6e 0x2f9e2068be70579)) (q (w 0x25427c1c76913a9 0x6124a8c2251c6e 0x27d27c7c13b03fe 0x1a327c8c14b028a) (w 0x3e1c2be4925924a 0x3e1e5db8ad10afe 0x2a7a651c96d1945 0x338c6544a9f87be))) (q (q (w 0x3c8a7c9c32d1846 0x3cfc1524f958626 0x147c15e831d1ef6 0x2a4c4e0873b05f6) (w 0xdbc199870106d2 0x3b545234f7b8e42 0x1c444cf87110e2a 0x3e6604a8e789f2f)) (q (w 0x3e6e099813913e9 0x31c27cec6cf0d11 0x38ba638c2bd179e 0x182c58f4f9f950a) (w 0xc4c13382a49f43 0x3e960968fa09f47 0x27d27d3c62b1279 0x18c449e4fa980fe))))) (q (q (q (q (w 0x182471d857e9f57 0x3eb602689f49c77 0x315a7d7c2ef03dd 0x1c445304fb188fe) (w 0x4cc42f4fb38e16 0x22c03f88509f6b 0xb643b283dc9f6f 0x32141a58669065e)) (q (w 0x19a27dcc23d1caa 0x302c1a747e98fd2 0xa8c1768fb91f77 0x8f43208fb7054e) (w 0x1c4438a895f148e 0x1d8c2df42a39f66 0x8f43b3873b1f73 0x3ecc2bc855f08b6))) (q (q (w 0x1d9445f4fbd8546 0x3f0638889ba9f7f 0xd3c19782350579 0x3f166058fc38692) (w 0x38ea7e3c7111475 0x1c4460a4fc9824a 0x3f040928e3b1f97 0x3f363b18b991f8e)) (q (w 0x29c457b808310a1 0x257c4ea8d431f12 0x2c7a538c5e30bca 0x3f460928fcf8c12) (w 0x3f1c5388fc11f96 0x3e5c3b18fcd1732 0x116c7d98fbd0546 0x37e44f784468547)))) (q (q (q (w 0x1c444cf49ef9ed2 0x5a2151c2a314e3 0x1c2c5304b99986a 0x1b7636e8758986b) (w 0xa8e151838b1f65 0x30ba632cc651c5d 0xa8c5384df980ba 0x136626c87a08547)) (q (w 0x3e5e35c84630cdd 0x7427d5c6391f55 0x195c75141d1831a 0xaf41448f9c9f7b) (w 0x2fce09c8bf29f9b 0x132c26785150951 0x3f56360863c9fa7 0x24927ebc26d1ef5))) (q (q (w 0x10345de4fd984da 0x3f6e379866a977b 0x215a7dac1391f69 0x10c27eec1390266) (w 0x19ea7efc64f15a6 0xf64224467b9c52 0x3f863048c149c53 0xd6a52dc1f314b5)) (q (w 0x52c4284fe3849e 0x213435a4fe5828a 0x3f663908fd8909b 0x7026d1cda30859) (w 0x13041524fe7832a 0x3c727f4c26d1382 0x3f52242c487090a 0x128c3484f1d88f6)))))) (q (q (q (q (q (w 0x3d6e1f08f5a9fab 0xaf2797c6191e5d 0x1c041998feb9f3a 0x3fb6395840d06e6) (w 0x5927ebc37f1fad 0x7d40704fef823e 0x148c2938ba49fe3 0x14d46464ff38db6)) (q (w 0x24064808d769feb 0x3fde23d824f1811 0x18f222bc44308ad 0x2541884ff98d9a) (w 0x3fee3b189928623 0x247a7fec0c70579 0x91c3354fff825a 0x154346500188d6))) (q (q (w 0x40160928aaea007 0x3fe219ec8770679 0x1b3435b4877891e 0xc645ed46b78d96) (w 0x39363668e4c97b7 0x3dba78ec24f1e39 0x11fc75444118822 0x3fe66c282bc9edf)) (q (w 0x2262803c40d03dd 0xe046595009881a 0x402e3188db89967 0x5a2806c8171485) (w 0x1d43a4500f80c2 0x404e77987a0a023 0x3ee07d85d50ab9 0x17561998bab076e)))) (q (q (q (w 0x3f52032c0650521 0xbf606580c705fa 0x2c23ccc0370f31 0x18b477e40b18a0a) (w 0x2cde2d08b368a0b 0x3e125d5c32d1e65 0x4ec7da4efd86ee 0x276631c89d89e67)) (q (w 0x361210fc385043d 0x1a6c7aa4d858e56 0x3cd63938f349eab 0x3e224dfc59f137d) (w 0x302c6384f858706 0x3e267b48fc498e3 0x2ea2286c50d1f85 0x540d04ba99ed2))) (q (q (w 0x3e0e2128f828343 0x12127dac6d71fe5 0xbd417e4485888a 0x32a67b48ca885fb) (w 0x3c82574c1f315d1 0x96c7154f218d9e 0x3f0e34a8e809c57 0x3c820d0c4dd0341)) (q (w 0x47c7d042f785ee 0x3f165c787a09e43 0x2e1a7eac5150d0d 0x12442644ff3865a) (w 0x1bc437e8372a02b 0x3e9e3118fa68de3 0x1332504c51f1411 0x32445f350178102))))) (q (q (q (q (w 0x379433e4be7881a 0x29a26f2c25706ae 0x1bc5cc4a85950a 0xc1470982aa9733) (w 0x384e217842d0606 0x132280ccd830519 0x1b7280dc16900ba 0x328a36ec6390832)) (q (w 0xde41968bab1846 0x1b5c68a4ca392b6 0x2e241ae46d78cae 0x3cce79981849a2b) (w 0x2e727d7cfaf1749 0x377e1f586c51bbe 0x1d42188c54b0621 0x18245c887ed1e3a))) (q (q (w 0x3c764308aa914fe 0x4076379870106d9 0x1b041b983df0ea1 0x44c346863d0e02) (w 0x2aa45c8857f08f6 0x407e304872b14fe 0x215a2bec6730af9 0x1b2c64450218296)) (q (w 0x3226111822712c6 0x1b3c76f8f3f1e51 0x4c2264f29856a 0x2652811c019003a) (w 0x28ca812c9650d46 0x46454d50278e2e 0x1f2e2aa87caa053 0x47c326837102c9)))) (q (q (q (w 0x11c0b5502b8c16 0x40be03a86a5205b 0x7ba818c70d131d 0x40d631590338186) (w 0x3a281bc65716c9 0x40e606181ef0a2e 0x19c41bf89511ef5 0x15c4e0495184da)) (q (w 0xbbc15e4f7b9fb2 0x195c11f8c4a85df 0x113422489c09fb3 0x40f60da80e0a077) (w 0x40fe1de83c70fb1 0x1824820c1251639 0x3be2822c7a12087 0x41263d0904794fe))) (q (q (w 0x111a494c9291811 0x11b42728019003a 0x112c2ba504b88e6 0x640098d55003a) (w 0x9b480f4d5589ca 0x18c240840aa09b 0x403e091900ea09f 0x2182827c123209d)) (q (w 0x11145c850519a72 0x154c2728448888b 0x125c23484610aaa 0x13342678571091e) (w 0x88c22550538b66 0x1bfc2aa868d1902 0x15c42bb8033097e 0x414e38e85b320a6)))))))) (q (q (q (q (q (q (q (w 0x10c421683e51b05 0x415e1dc8954a0ab 0x1dda82cc6130afd 0xf346a3412b8256) (w 0x38a6a3cf090c9a 0x22c7d4505b8176 0x13d428c80189f53 0x417e1ca8c6ca0bb)) (q (w 0x3d6637a86f71eb1 0x41861c9838d130d 0x2ab2831c5530add 0x202a1c7c38f012e) (w 0x20da556c4b91efa 0x3df43d050659efa 0x79c5af81eea0cf 0x2fa25afc0c12072))) (q (q (w 0x2a244c55039824a 0x22ac0388a0aa0d3 0x3a3e0788e8ea0d7 0x41b609681251165) (w 0xdac1b6824f1595 0x236449f8a0e9597 0xcf40b5506f9246 0x12e219ec3c3020e)) (q (w 0x11fc7554bd597aa 0x2b865708f4e9d57 0x1332838c257194d 0x18644f350738a72) (w 0x30ae615816893cf 0x3e7a83ac2571f3d 0x1a4283bc25708fe 0x1a4636d8275093a)))) (q (q (q (w 0x41e677987a11de9 0x41ee089847f1855 0x1e8283ec47b1c5d 0x1c5c5a6507f9a72) (w 0x1396272844aa103 0x404e1f490131fdd 0x41f283cc3eb20f1 0x93c3d0863d14fe)) (q (w 0x41f60928c2f02d2 0x41da6b2c6191ac9 0x205c6c150838d3a 0xab418c802ea10b) (w 0x422681f8f1ea10f 0x422e29885e90c9d 0xf9c846c303085d 0x30c0175089a112))) (q (q (w 0x2abe0968aaea11f 0x15d280bc5b5202d 0xfbc846509188d2 0x39c16b802ea11b) (w 0x424e0398b82805f 0x7b284ac3190579 0x24c26750978186 0x16d47a150998b6a)) (q (w 0x4ec7c94f4394f2 0x8c0d6509b86f2 0x1ebc3d5810502d6 0x15fc093812a8047) (w 0x4ae40a85ee824f 0x6020d6c3851e89 0x1a44cd45ef80f2 0x33be0348cee902b))))) (q (q (q (q (w 0x35623c3c0690f0d 0x304843509d9552 0x428618c8e7aa13f 0x19346ac85090769) (w 0x2aa428843b58c12 0x18241da883714fe 0xf1c1828430876b 0x14463048f7c8a13)) (q (w 0x4262363c6c70e95 0x1db4400509988ce 0x18042ef8648a147 0x11ec2bd901aa14b) (w 0x429e18c8b5e8af7 0x1d4240fc085103d 0x16d472d43fb87f6 0x1aa47e18a4a9cb7))) (q (q (w 0x1f5c1738baca153 0xb9e8548fc3194e 0x1df23ebcd250e65 0x160a5d6c10b0202) (w 0x422c798864d095a 0x1ccc8208860994f 0x42a623384c89f87 0x42ae3998b1d10c1)) (q (w 0x2182810c1452041 0x11fc60250ada0d2 0x42be4cd8804980b 0x42c6677816908be) (w 0x3062859cd11207d 0x13c2624c198aa6 0x150400950b5899e 0xac25b50b78a72)))) (q (q (q (w 0x11fc701825ea173 0x38941a9867e84bf 0x2fd47404353962a 0x2fd67b387328cff) (w 0x1f043b88d1118b1 0x1c046bb47bd8f7a 0x16425147c18dee 0x3bca740c6870d12)) (q (w 0x31643bd50bb87d6 0x1cac7b84c599a22 0x19b27b8c26d06ee 0xa8285ec24708e6) (w 0xaf46408a9305e2 0xcc419784470512 0x2c5412f42f18dee 0x121c205425f94fe))) (q (q (w 0x2b3a549c12300c2 0x4144cd84d10bbe 0x43060928f5ea17f 0x2bc254ec1131539) (w 0x9c44fa50c387ca 0x260c1f58966a18b 0x43261f9874ea18f 0x432e52a870714b1)) (q (w 0x43362a8859b0b1d 0x32ba867c7111431 0x2e5c86750d18d9a 0x432c514837b14b2) (w 0x26643898a589453 0x3d22514c9b51452 0x265c70b86c10e9a 0x2aa41ab824f04ae)))))) (q (q (q (q (q (w 0x265421687f31512 0xfac6014f498e1e 0x25941c989871e92 0xe340af8b4d072a) (w 0xe341c989870796 0x238c4cf8ffb0727 0x1d8c51d4f49871a 0x1952867c7132197)) (q (w 0x292311c6230be2 0x24dc50640a589e6 0x13ce51d8a1f148e 0x1292869c713143d) (w 0x43562c985950c6a 0x1b342c683d90945 0xf66344868d06de 0x1a24343805904f1))) (q (q (w 0x5a42b184b8a1af 0x21b443587ab17b2 0x436617d841a8ac7 0x436e11282270e09) (w 0x289286ec05906e5 0x12342c750df8e2e 0x362870c6250b46 0x15147a650e38356)) (q (w 0x40c638590308a8b 0x35fa872c00d02a5 0x17cc60c50e780ea 0x5440a484469833) (w 0x5a40128164a1d3 0xc141e486aa804b 0x43ae1f58e7c8d57 0x1045b787b31991)))) (q (q (q (w 0x5a420f800b007e 0x1e8441b8e8f004a 0x49430590692026 0x152c19180ea807f) (w 0x2dbe38e8cae8f67 0x15dc2b985cb0bf9 0x224c049898c995f 0x222c099888e9993)) (q (w 0x207a445c093011a 0x222c487889b0266 0x207e0c581851bea 0x222e74880591dd5) (w 0x223e1238c851895 0x6e4876c3ab07b9 0x43c62ee84d0a1df 0x5a402080430cf9))) (q (q (w 0x52407e4041808a 0xd5a021c559066a 0x112c2c7404585be 0x1c1c42850f38892) (w 0x43de3b18a12a1eb 0x30ec611840f1f25 0x1c844a08a110286 0x2c8287cc32d0702)) (q (w 0x4ec5d450fb8e42 0x4d40108834a1fb 0x301c7c98127027e 0x2de456886490bba) (w 0x2204441852d0a62 0x271450f8b191746 0x2af450c89dd0eca 0x284c304815f0e62))))) (q (q (q (q (w 0x1d6c87c8a210ec6 0x43f4488894121f6 0x602093c7210702 0xf146f04ba3813a) (w 0x3bfe3058efea1f3 0xc2403984290525 0x43ee29a8b848853 0x49e09390d3131d)) (q (w 0x263c87ec37b0e75 0x190c2df87210e2e 0x285409385790956 0x184c53450ffa1ee) (w 0x5a40898ba8a203 0x3c8c18e840ca207 0x41c26c8164a20b 0xe0c5a1850c89b3))) (q (q (w 0x441e35f86ee8a1b 0xd241a583a7059a 0x20dc53f85831322 0x17641578f150c92) (w 0x385c39c8ee10eb6 0x442600f8972855f 0x1454089847b055d 0x11dc2ba822f01ee)) (q (w 0x134c007851f1c2e 0x3e42d980570946 0x1a32157c145084a 0x124c885c223044e) (w 0x3da2886c9450e52 0x257c389892b071a 0x249245bc8b712b6 0x24961138223002e)))) (q (q (q (w 0x1872887c70712bd 0xfac3a6461d9066 0x89c11086689067 0x22de88788b6a223) (w 0x1fc2889ce7708ed 0x7bc39285210a4e 0x89c1108b648a4f 0x2b162ff8ac48fe3)) (q (w 0x26fa88ac5150949 0x17463a184dd0ba2 0xd5288bc3850695 0x1d321aac2270442) (w 0x2bbc1ac511987e6 0x446e2fb857695df 0x445a88ecf691255 0x3b4288bc221044a))) (q (q (w 0x17dc7114ed1829e 0x447e0a78be69c47 0x39f252bc5ff14ad 0x4343bd5121878a) (w 0x2d0c73641038206 0x181c5785123865a 0x15d2892c5e70bba 0xcb474a51278bb2)) (q (w 0x44a638e8d769d2b 0x3182895c5b30add 0x3186793866d05a2 0x682793c5b12235) (w 0x3a1a0d0c62b03fe 0x1884743462b8c4a 0x5a4469816aa237 0x44be38388d6a25b))))))) (q (q (q (q (q (q (w 0xf246c18f5b15dd 0x1ea43fd8f1f077e 0x2172577c12502d2 0x2172898c135027e) (w 0x1d12899c07f0116 0x26f289ac7f510ea 0x1c845758f1920ee 0x44de3598e06a0ef)) (q (w 0x193417083e12249 0x4496218842d0c9e 0x1cea89cc0a30a51 0x16dc1c6913b95ce) (w 0x44fe37a873aa27b 0x37ec01c91418ae6 0x44f41a185b7071a 0x450e2db913ea27b))) (q (q (w 0x44c7ee8f15150d 0x1743ae828ea28b 0x1d8c51e9145030e 0x2bac4de847f04ae) (w 0x1cec5cb8e5f0d3a 0x24d4732844f141e 0x31b41238a532286 0x16dc1c68229227a)) (q (w 0x44fc2b8475d9306 0xad402a8280a27b 0x3f741ee82151f32 0x396c10f86530376) (w 0x24d473b84771dee 0x397c37a8ae70ae2 0x16dc1c68c6d0e76 0x16dc88989348ca7)))) (q (q (q (w 0x8ec11a86529f33 0x2684510875d047a 0x1d7611e88548ca7 0x1e843008b1505cd) (w 0x5a4205852d0a62 0x11fc34a867117aa 0x1ac031825e85cf 0x21562f588fe84bf)) (q (w 0x1d76531875d1341 0x275c55f83d710a9 0xc148928c1490ab 0x297432788551656) (w 0x1fec1dc8a6313f6 0x5a43d588410f52 0x205c78f4855824a 0x30543b28e2d13ae))) (q (q (w 0x1fec42a852d0a62 0x1d409281690f52 0x167c5078a3d1462 0x297463685b30b5e) (w 0x21561dc8a6313f6 0x215255fc71d18b9 0x3b8242ac983068a 0x1e9c20688111b3a)) (q (w 0x340b4857902aa 0x1a8c125801f001e 0xb4411489630cb6 0x260c03a8343068a) (w 0x215a0aac8d90226 0x2da41d688c10f0a 0x325c8918b93057a 0x292412386571c2e))))) (q (q (q (q (w 0x283c1a182d102aa 0x1c744b18f93157e 0x236442a89bd068a 0x55653187a514c6) (w 0x1cec507869d20ed 0x23644c191411a7e 0x28c21a1c2d1068a 0xb9c5244785a0de)) (q (w 0x44c3c29021111e 0x11fc83a89bd1f26 0x283c51880750d3a 0xd0c2d9859f0e6a) (w 0x28f44c189fb12c6 0x55452988d90ec6 0x26f20aaca63068a 0x1a7423f907517d6))) (q (q (w 0x16cc507859f1462 0x1b8470442e79306 0x1ce41a443439c2e 0x215630388168f0b) (w 0x2cae303847d0815 0x2fae29885e70c9d 0x309c42086a309dd 0x1e9c3d588171492)) (q (w 0x5a45958e2d0486 0x1b3c0928aef057a 0x1d9457d89bd13ae 0x1c04197832d14ca) (w 0x29744b187390692 0x28c42d78a3d13f6 0x16cc50780750b3e 0x23641738a531306)))) (q (q (q (w 0x2c3bd908885cf 0x1e847478c4d004a 0x182c77990130fe6 0x258e08e89fb14ba) (w 0x294c4fdc49921a1 0x30bc2e682572096 0x283c33180750e0a 0x37bc2a88cdf0ae6)) (q (w 0x258c5188aeb003e 0x2364510811d1996 0x275c1a089830ca6 0x26841bd89bd070e) (w 0x18d4746885692c7 0x17346b8904b19f2 0x91c2b986630e0a 0x2bac00f8def0aa2))) (q (q (w 0x297632189831462 0x17fc45781f5212d 0x210432786490a6a 0x1d4c82587ab0326) (w 0x17340b487431ae2 0x15ac507870500ea 0x190c4c18d3f0cc6 0x1a7450748af8bb2)) (q (w 0x14a423d849120ea 0x2bec00c8a530192 0x17fc37486e10d72 0x154c58f866710ae) (w 0x22bc2b986ff0aaa 0x22be09289830bb2 0x3b7452986b71c2d 0x1d40b487a114fe)))))) (q (q (q (q (q (w 0x38442a9846d141e 0x91c45785710aee 0x297409289830486 0xdec4de8a651086) (w 0x420c50746b78682 0x248c39b86b6915f 0x194c17388d912c6 0x298a35bca211342)) (q (w 0x1adc17389a12276 0x2684329875d02aa 0x298c3d28a2114c6 0xb9e5b98a6282ab) (w 0xb52329c0390aed 0x9342b886b788ce 0x1adc732424d8ca6 0x1cde3178afc8d6f))) (q (q (w 0x3ed46bb904b1e7e 0x119c32b81791902 0x14d41be8b4882f3 0x1d7685b84ce86fb) (w 0x258e303852d17a5 0x18c12e8fc502d1 0x51c0a6885684bb 0x154401c865e94bb)) (q (w 0x55617381548cbf 0x554575c70714c9 0x172428e904a82ab 0x1ca42a882550b2a) (w 0x1a1c291858e95df 0x1d46db4b2b8e52 0x367603a85629997 0x4a6dbd0031aed)))) (q (q (q (w 0x30a2708c5f90be6 0x3aa614c7290932 0x68a0edc0e503b6 0x15542b941a38b9e) (w 0x125c03e84c89dc3 0x34448444f1f8a96 0x48c02f830a9e7f 0x1f643e8877b0fbe)) (q (w 0x17e218842d05c2 0xc82091cd111b05 0x29ec170c441065e 0x117a3efc38507ae) (w 0x188457e44e989d2 0x3f762d58b209f6b 0xa7a801c62f2095 0x15c2810c383064a))) (q (q (w 0x1bfc335506f8be6 0x41de2d984671cca 0x37c27b9c4731ee5 0x2ec5b08b5f05da) (w 0x3c643f18b6e96c3 0x2f142c247e38cae 0x4b430c898104ae 0x190c8654f1988fe)) (q (w 0x15c40198cd6a12f 0x17dc7938df50316 0x379c3ec4cd78412 0x4dc2ca5113a11a) (w 0x134c26e85fca247 0x1e7c2468012a24b 0x145c27b8f4c8f3f 0x439c326513f8b92))))) (q (q (q (q (w 0x3a0e2368e82a1cf 0x1f9a8a0cb891d5d 0x1c3c4ca5135a26a 0x50409b88c2a287) (w 0x36dc02b88c2a28b 0x3d228a3c6ff0aaa 0x123c8394f498be6 0x370c2b88f491e9a)) (q (w 0x11540b991471cee 0x33742db905f0e3a 0x36dc7328a08a0e7 0x41cc70b8657228e) (w 0x1d8c4c98cdd228a 0x28262db905f0e3a 0xd9c44985352125 0x337623d85210a2a))) (q (q (w 0x224c29a807317fd 0x17644c9815d1b8e 0x25944ca898d0d46 0x1fcc73f889282bb) (w 0x14941f48d3906ce 0x163c48389a1227e 0x33740ae813d14fa 0x3d344ca898d0d46)) (q (w 0x113c239803708d2 0x15cc73b85d91e92 0x44c3b189930ae2 0x34007905f12ca) (w 0x2e544c38e351412 0x5cc0af8b4d0b6e 0x57638e845502de 0x3cec1b3c4f7099d)))) (q (q (q (w 0x147c7a684a308de 0x15442a98db715f6 0x38d40b9815d0dfe 0x1c743b1899308aa) (w 0x282400685b720be 0x192e5d0864a82bb 0x26920ebc4a903ad 0x22ea504cef3106e)) (q (w 0x51c8794a7d8576 0x2d6a5cac255029a 0x14ec2a24bff84ae 0x3376388898e8a8b) (w 0x3bce396814f18ed 0x32327a4c707133d 0x26125c0c6471702 0x3ec1d9505f829e))) (q (q (w 0x41ce2cf8cdc81f7 0x267a849c7651339 0x1c4455b50f38e1e 0x277e4ef874e956f) (w 0xa62802c6092009 0xa66343868900b2 0x3c9a282c47b0a09 0x3dc3824f2788ce)) (q (w 0x15c42b985cd15de 0x3de32b87290aa2 0x38224fdc72913f5 0x45168258aef8d72) (w 0x12928a3c00f01ed 0x16625b1ccf116c6 0x1dda8a4c14f0e5a 0x193a8a5c06b00c6))))))))) (q (q (q (q (q (q (q (q (w 0x11cc3f2514d8fae 0x37663968dd8a29f 0x4546748888b0945 0x264c4cf85f119b9) (w 0x355a2a2c9930a8a 0xfc432551538d3a 0x18246f9464b8c22 0x354013816a9be7)) (q (w 0x4f457e402780ce 0x163a06ac71f0b56 0x455638f859f0aa2 0x1d4807912d12f9) (w 0x26847568984a25b 0x38228abc71b0e42 0x409681291598d76 0x2b643dc865d1e09))) (q (q (w 0x1ef46888cef0e8a 0x44b44be83cb0fce 0x26243389009204a 0x5ac80789851256) (w 0x259403a8ef5120e 0x265c5f891528cbb 0x5ac08980ef0cba 0x1ff44b2807517ee)) (q (w 0x21d442087cf0f56 0x193c41d880d1072 0x97c5c1465d931a 0x113212fc64f106e) (w 0x19bc7a88145047e 0x1ba42068bbd0cce 0x97c34a89950472 0x265c5f88a77120e)))) (q (q (q (w 0x29fc4c2892b1312 0xa0c4c6864f106e 0x16fc2af856d0cba 0x1ce4321815f0af2) (w 0x267c84989870a8a 0x14ac2ec8f49133a 0x97c8268c0284bf 0x16fc2af856d0cba)) (q (w 0x57c4c285790c86 0x14ac2ec864f106e 0x424c4c3899f0a8a 0x97e7a4899d0e72) (w 0x97c32ec4ab156d 0x7c212fcf49133e 0x44c1ef80d7016a 0xc2403785cf120e))) (q (q (w 0x3d3458c8df31cfe 0x152c29c89a11126 0x1e5c3fe913f0eb6 0x259441b8aa91082) (w 0x13dc4c2825f15da 0x151429585d90c9e 0x3d248498987133a 0x146c0d99124816b)) (q (w 0x7c406d81ea8367 0x6cc7a6854f0b9e 0x2684304874f07be 0x3bd408989070eb6) (w 0x13dc89f807517ee 0x2aa442087ab0c86 0x14ac2ec864f106e 0x26347a4899d0a8a))))) (q (q (q (q (w 0x3d24576899c81b7 0x97c05a80db12ca 0x397c66e40b5930a 0x267c4c280b51176) (w 0x3ab205acf49133a 0x300c2ec86091762 0x261c4ce85450a56 0x2d605a8f492126)) (q (w 0x137428a91550bf5 0x417c48340db89ee 0x3344089864b21d6 0x267c2ec85f312ba) (w 0x3d343ad89a119ba 0x2d44c884f701b6 0x14ac89f9093130e 0x190c7a4899d133e))) (q (q (w 0xfa44db40b58a8a 0x18441f887508367 0x18bc31a8f4c84bf 0x804060802e8a37) (w 0x2346ee4545862a 0x17ee2698e408a9f 0x416a325c6c70e9d 0x1f5c32646c780f2)) (q (w 0x1f5e0fa911e8f7b 0x20ee306852d0c89 0xdba4bec49f1cad 0x26de39683350292) (w 0x2ade04184912151 0x33ea56cc5e31e41 0x2bc25d8c61107f2 0x1ed40e84cd18c0a)))) (q (q (q (w 0x37768a1899e83a3 0xfac6f9c61119f5 0x51c4c289071c83 0x3a344ae844921d2) (w 0x424c4c3892b22aa 0xfc46914e578e62 0x146c3248907106e 0x15cc2398e570bfe)) (q (w 0x261c2a885d91cee 0x264c6ee87312126 0x267228dcdef0ec6 0x146e28d899d9e92) (w 0x2552691c19919ed 0x167c4ce4e5787d6 0x17646a9451b8a36 0x3d462f98fe69e93))) (q (q (w 0x1cca7f3c2c3085d 0x37a46a35009a0a2 0x33de0cd8cf6a04b 0x1ccc43687ab02d1) (w 0xf2481f8830a0a3 0x11cc6a9505f902e 0x1ccc4ed886ca23f 0x10c41f6882293b7)) (q (w 0x306a1f6c3e3085e 0x2bcc79a4c1b8a5a 0x44b68a58c0695e7 0xbba89fc3eb1cfd) (w 0x162c3ac5153875e 0x81405945898b12 0x35a22c5c0e501d2 0x11d2874c46921d2)))))) (q (q (q (q (q (w 0x235a8adc03709fe 0xbba8aec981072a 0x2ff2177c3a7059e 0x1a94399515f8476) (w 0x134c28a9106a2c3 0x2e4c189821d1e52 0x2afc5cb8afb0e02 0x38da794c71d0716)) (q (w 0x3c9c46b5107829e 0x28345238a3b11fa 0x3c9e3858709143e 0x3d044dd865b1ec5) (w 0xcec0af83f107d2 0x262c58c8f409ec7 0x1fcc5448aa90e12 0x128c28e83a29317))) (q (q (w 0x45408d87768747 0x1cac24b8c24822b 0x2cd62ad8b34a2c7 0x1dfa5b3c55b16cd) (w 0x4596196834906ca 0x9cc4a582fb06e5 0x219c25142fb8e56 0x269c28f9167803a)) (q (w 0x156c2ac80150cae 0xe9c1b18348a2d3 0x393400e4363865a 0x19ac33484fd08ea) (w 0x1cac2ea8c9d068a 0x155437d800f0cae 0x3e62ad80f90ab2 0x3e41b191690d11)))) (q (q (q (w 0x459a07cc6570e56 0x1a241b9851f0292 0xec43a08015134e 0x195c19680f90e0a) (w 0xecc1d691650e56 0x195c39580f90e0a 0xf2c47640f9865a 0x380415e4363938a)) (q (w 0x3e400d865704e6 0x19a416c834c89fb 0x1c4450e42d98486 0x13f416c8fea8bab) (w 0x195c395801b01f2 0x1c4442840f9865a 0x328264ec83509fb 0x13741a682bd0aba))) (q (q (w 0x400433484a30d76 0x27d2650c00d048e 0x1c4441a4feb8e0e 0x9dc6508448a2cb) (w 0x1a24343894b0446 0x3e419686570e56 0xcb432b82d89297 0x3286370866685b3)) (q (w 0x1c142ae84d708ea 0x269c02b83730762 0x195c395916304ee 0x32744a580f9065a) (w 0x459e16c82bd01f2 0x195c8b382471d09 0x400425151679296 0xbec4d380570892))))) (q (q (q (q (w 0x195c8b382730db6 0xbee4a580f9065a 0x252c17d82211d09 0x1fc449242fb8cae) (w 0x412c5e480188db7 0xdcc1d887050aa6 0xcb434284a300ae 0x195c6c28e01057a)) (q (w 0x1b3439582fb0db6 0x19ac62584468d0b 0x252c6af8ca09297 0x195c342868d04ee) (w 0x1cac17d86db01f2 0x1124123894a8d0b 0x195c344868704ee 0x1cac17d86db01f2))) (q (q (w 0x1a142338ca08db7 0xbee32b82fb0db6 0x112433386e10d0d 0x3e44a582471abe) (w 0x4582342c72b0cae 0x1b6e03a86a51ada 0x88c88886e10d11 0x1a1639586570d0a)) (q (w 0x252e395849f1849 0x111c23886cd0025 0x19ac1238c9c934f 0xb6415e8bed134e) (w 0x1a34343910b04e6 0x1a1407c832d0e56 0x9ce32b82fb1296 0x11c40098bed1ff1)))) (q (q (q (w 0xb6422482470cd6 0x252c07c832d0e56 0xbec13984990cae 0x8841aa8e9a81f3) (w 0x9cc24980f90022 0x195c17d894b0d0a 0x9ce39f829c81f3 0x342a16cc2430d79)) (q (w 0xbee1fe8b430486 0x32a2342c151191d 0x1af61968c2313f2 0x199a3c1c78316f9) (w 0x1c4c51749a7a096 0x323e3898a0c984b 0x15ca64ec71314c1 0x3a7c7634ca18aa6))) (q (q (w 0x32a632b904b134e 0xdcc1b4832d0739 0xb3619982cc873b 0x1b9457d86ff0ae5) (w 0x1f9a685c5b3098a 0x32ec84d4d6d8612 0x3a6e23391589977 0x3a7e26984d70c75)) (q (w 0x3fe6677900f0eed 0x278c34482691815 0x195c11e87671caa 0x2af440f4e558712) (w 0x17be09c85ee903f 0x192432685dd1dd1 0x1147864ee99e12 0x1d2a786c3eb05ca))))))) (q (q (q (q (q (q (w 0x24f2175c74f05d6 0xd7a84dc5f10bea 0xb2c052435f824a 0xb2e38f8fdc814b) (w 0x1f8a7eec1432261 0x18a477947e38ce2 0x35631780d49de7 0x40d219bc3371a45)) (q (w 0x155c88d4d238406 0x1e6e2d9879aa06b 0x35ba88dc5592245 0x100c17d4d6f8e5a) (w 0x149e31c852685f7 0x2caa126c5b30499 0x1ca45ca4b2b8932 0x301634e8c04972b))) (q (q (w 0x9ca06dc51701b5 0x1aa46bd42738df2 0x3e4e7b48f929af7 0x258a5f3c1f517cd) (w 0x1a74665496388fa 0x1af67b486bc9997 0x20c25ccc3091731 0xfdc022483189d6)) (q (w 0xfde1e59134808b 0xbc240fc15f103d 0x1cac1ec4225844a 0x976090825c85e3) (w 0x42c2020c6930081 0x1a6452843d98886 0x1a4c5234f69941a 0x43c4cf469394a2)))) (q (q (q (w 0xa2481050b191ae 0x195c700823d11ba 0x118e2318aee8513 0x26022bec57d0e95) (w 0x3e22810ca470d42 0x448e395821d06ee 0x1be45e782ed0d11 0x8f43f44bcf8e46)) (q (w 0x26023f4c6571606 0x192a898ca0d0d4a 0x216e42d84d10c26 0x19a401986e3054d) (w 0x2c0c11e87e91caa 0xa261c482890cae 0x298220ac2ad0829 0xe2c70e46e39e4e))) (q (q (w 0x21f449d4e1d8e3e 0x4847c54b199632 0x452c72ac16b02d2 0x3c9e3068de909a2) (w 0x59250dc5311435 0x1ac289acce91a92 0x1ac031877d1f16 0x49458f46b19caa)) (q (w 0xdd41fe836a9cab 0x4dc0a0887ea2b3 0xe861d08358a2cf 0x288c51a90831405) (w 0x11cc68b8ec720ee 0x12748685077848e 0x154c22590d18032 0x15dc2b98ee10a02))))) (q (q (q (q (w 0x195c5e490d0a2d3 0x2ac0e250d18e3a 0x71620483ff07a2 0xf4639286271d0d) (w 0x365e1f58d971065 0x59a743c38b18d9 0xaf2086c069021a 0x407458781679d7e)) (q (w 0x1c041998166961f 0xdb41998b0e82cf 0x12e427484b6961f 0x3afe2318f5c89d3) (w 0x181c095501d8e7a 0x16c463e516b8c02 0x45be38c8a1ea2db 0x3caa36bc6d722a1))) (q (q (w 0x2ea44904f2b9ce6 0x45c646b8113023e 0x1af2851d0a309d1 0x1c84858917386f6) (w 0x24846298b7ca163 0x3102629c113029e 0x335450f917588e6 0x45de84b8a610e16)) (q (w 0x1c2c66a8cdf143d 0x154c2f88e20a2f3 0x45ee386899e9c43 0xd6c8beca891d71) (w 0xc6e18d829ea2ff 0x29948c0c6e10eb1 0x15fc1ef85ff0c12 0x21843c48a7f06b2)))) (q (q (q (w 0x3f6c37c873310da 0x260411e8e6b16ca 0x267c233917f04ae 0x287c51d870d19aa) (w 0x237418d4e6b8e16 0x267a18dc383047a 0x23763868cd5047a 0x1c3466a831b133d)) (q (w 0x8f47bf517f92be 0x1c2412b8a471302 0x1e24780824f12be 0x359a7bfc73310da) (w 0x11ec7bf8a5104e6 0xad42c0824f0bfe 0x2c6388f011d4e 0xf041e3899f11fa))) (q (q (w 0x1c2c4af89f7057e 0x21b43c489d5024a 0x9ce399886114fe 0x1dec68881010555) (w 0x27dc52c82730fb2 0x24841f083e707be 0x2832139c9d507d2 0xa141308e031cd6)) (q (w 0x1f543bd87bf1e02 0x10c41f083e70fb2 0x29fc3c48a2b04e6 0x940b4805d10c2) (w 0x2fec8048a650f56 0x29644fb812513b6 0x1ccc43687fd0c86 0x380c506426193aa)))))) (q (q (q (q (q (w 0x31c40fa8a510622 0x23f44cf847b1dce 0x3fc0808581049e 0xa16092895f1e02) (w 0x1dc653870d0015 0x260445682850eee 0x98415f8305060e 0x17451582730862)) (q (w 0x2b444908169004a 0x1ff43c487ab14fe 0x21b4430886b07d2 0x1ccc4ed8bfb14ca) (w 0x27dc52c89d52012 0x5a203bc1250e16 0x31f2130c11300ba 0x45b404b8fb71cc2))) (q (q (w 0x45b40ff818a84e7 0xc1e1238cd4850b 0xb5c0704311933e 0x359c14e81e5059e) (w 0x93c1ef8a510746 0xcbc1ad83591d56 0xd2c50686f70dfa 0x3be450f8a650b6a)) (q (w 0x44c09e8a2f0e16 0x22b40fd818b0302 0x32141a783b91692 0x1ff44c0895f0622) (w 0x218453f886d0f12 0x2d220f2c33b001a 0x21463c88ad0772 0x21b43fe898103ca)))) (q (q (q (w 0x156c099877e83cb 0xaf47ae88510326 0x257c06080c30176 0x3c3214ec0ad0156) (w 0x18bc51786ed1e5a 0x152c29f8a0d1eba 0x29fc436878914b2 0x218455490c9060a)) (q (w 0x29943a88bdb0bfe 0xf7c20c85ff0856 0x6f40568ae315d2 0x21b43fe895f036a) (w 0xee40fd88611552 0x11ec5bf41b58182 0x35144288a2f1be2 0x7bc76481910bfe))) (q (q (w 0x338418082ed03ce 0x302c06081b501c2 0x21b43fe895f0772 0x6d649081fb17e6) (w 0x7240da83450075 0x24840fd84f709ea 0xc4629f8f5c859f 0x6540df82ef15c5)) (q (w 0x6041cc82cf0622 0x10944c0873112be 0x7ec07180e106a2 0x35ca071c7331242) (w 0x65415e8f5d0482 0x6fc0e488510326 0x45ec4af8c0b1556 0x2ec06180c103f6))))) (q (q (q (q (w 0x302c8bd41c99242 0x2144288191037e 0x3040fd895f0392 0x24820e4c9210176) (w 0x9061ef83f1170e 0xb3e1368fe905e1 0x1e843d588412139 0x2ef405587b285e3)) (q (w 0x1c2c4568a6103ea 0x1a40338a0d1302 0x3724603899b2296 0x17942f088fd076a) (w 0x257c4fb8a590bb6 0x44c54a89bb00ba 0x59408f89210232 0x3c0c4cf431194ca))) (q (q (w 0xc4438c8fb319f6 0x44c54a89bb0c12 0x30d2188ca6502ca 0x4947c04399a12e) (w 0x8fc15343b58226 0x10ae60a8fb28783 0x24ec49044f58e8e 0x32543fd83b91fca)) (q (w 0x2a6c7c390b10692 0x1dbc1bd832d22e2 0x38f446b876513aa 0x1a5c34e8a47141a) (w 0x2994304898114b2 0x1c841cc8a3b09ea 0x3e43b7455b9f66 0x26ec2ad8a51148e)))) (q (q (q (w 0x64c6e2455b8e2a 0x310c44488fd1816 0x1ff45688475227e 0x381c44288830072) (w 0x16ec3a882bd1c12 0x1b043678e010dc2 0x257c70b865718da 0x2a9c1f586090abe)) (q (w 0xe341a88e3b197a 0xe6451d8fc911ae 0x222459e45db9f66 0x2b4489f8c43115a) (w 0x16ec44288830ffa 0x1a743398a0d0ea2 0xe342ed8a511d52 0x38ec55388d70226))) (q (q (w 0x18247d98fc907d6 0x1dbc25883991476 0x26047d98715148e 0x13d62ad84f514ca) (w 0x304a2adc4a31aed 0x29943b289d50bb6 0x3ecc3b789810eb6 0x3f244ea45db94a2)) (q (w 0xe6451d8c150eca 0x2345ba46739f66 0x1ece1848d8c8ddb 0x2cec0c388ad00ba) (w 0x299472c89d507d6 0x13d42dd8b210e36 0xe344c085db04ae 0x1dbc7d9867311ae)))))))) (q (q (q (q (q (q (q (w 0x1efe1a88cbd0226 0x1efc506847f1509 0x26042ed825709ea 0x1efe2588fb289eb) (w 0x2994506871b0d05 0x13d43df8e3b150e 0x176c4c083991476 0x3ecc33988d7071a)) (q (w 0x182421544f58ede 0x10ae1cc8a3b09ea 0x24840e081d1105d 0x3c2c0b880350afe) (w 0x2ff4089813b026a 0x17642f288fd0d7a 0x109439083991476 0x10ac4dd837b0f7e))) (q (q (w 0x3e8449041c19f66 0x70435e81130276 0x15e439d85bf0482 0x1efc21287210abe) (w 0x26ec4cf832d06f6 0x3ecc60a86090856 0x5aa0e0c3991476 0x44c3d590b10622)) (q (w 0x3ecc3248b1f1082 0x235c212842b1376 0x7461cc8a3b0f7e 0x1efc21281130d79) (w 0x26ec390899f06f6 0x360a120cfb30856 0x403c21883e50206 0x220c3d583b91c26)))) (q (q (q (w 0x3e1c41783490ff6 0x17941208a9b0afe 0x1cec2dd88d703a2 0x1d6c60a86090382) (w 0x29644cf837b065a 0x26041cc8a3b13ee 0x3ecc21589bb0e42 0x1c6415187190f7e)) (q (w 0x70657289208207 0x254c0e8c1351e15 0x152c19386ee8483 0x44945f986df042a) (w 0x15c47508ef70d7e 0x8d411d8f991cee 0x223420a86f50dee 0x1d6c4f1913b1602))) (q (q (w 0x16dc63690970122 0xa8e0818a1f0712 0x3352120c2411375 0x29841c4831193c6) (w 0x9cc78343998546 0x287c1cc83890122 0xe661518a610206 0x308c1d584150579)) (q (w 0x1554198877f15ee 0x13d68b68e708857 0x32f454386cf14a1 0xda450682ff1376) (w 0x182c02680810092 0x2bd404e45db9242 0x10e421985db10a2 0x24e41a48c9518b6))))) (q (q (q (q (w 0x28ec4c08103143e 0x7f4106818709ea 0x3c5c5c045db830a 0x17640408a0d2262) (w 0x15cc2b88851089e 0x176c38183311962 0x7f445689210c16 0x287c0c28187041a)) (q (w 0x13d451d89810206 0x3fd458e880a8bb7 0x45342ec8575089e 0x287c381832d197a) (w 0x19ce490860b0206 0x9d431e805305fd 0x1dbe23f8aac8dbf 0x1dbc52882f70dbd))) (q (q (w 0xd2462d84390866 0x44c42bc88510ce6 0x22b40398f1702f6 0x16d45068981041a) (w 0x182c0818a1f0bb6 0x13d451d81fd1242 0xec058866c85ef 0x334c23982470cae)) (q (w 0xe642ed820d02f6 0x2bda058c103143e 0x294405882f70876 0x2484039860b0ede) (w 0x8340fe88ad1e2e 0x283427a8a3b1302 0x287c2ed85b52262 0x24e2058c3990206)))) (q (q (q (w 0x35320bdc0f9065a 0x44c478b87bd0c12 0x421c28180e685ef 0x12e4227852b0aea) (w 0xbd47be880b096e 0x1824528836908fe 0x26ec7c0817b05f6 0x44c4506833b12be)) (q (w 0xcc449c855500ba 0x214457b8c5b062a 0x60417b8079010a 0x287c2ed85b50162) (w 0xe6427a8a3b0206 0x30474f81ee82f7 0x2a9c490854507fe 0x257c295876114ca))) (q (q (w 0x449a21ccc5b0af2 0x2b4425d8645089e 0x19b6399886b17b2 0x182c49083ff1921) (w 0x5ec21c866d0bfe 0xcc457b8c2318b6 0x21403c88510aaa 0x2c40c0805d05ee)) (q (w 0x176c2da8a0d2262 0x287c4af84f51476 0x1152058c3990206 0x16dc0c2843b15ce) (w 0x40c50f80b114c2 0x5ee3b28a608163 0x3d0c17bc46719a9 0x10e60818a1f02f6)))))) (q (q (q (q (q (w 0x40c50f8e6519a9 0x32bc1b3857689eb 0x13d4381834b1a7e 0x5ec0b6843907aa) (w 0x287c1cc80b102e2 0x191a1b3c2110206 0x309c41b8c8d09c6 0x3c5c2bf882b14fe)) (q (w 0x5ec1b38a0d2262 0x28ec45689210c16 0x8440b8820d03fa 0xe644c08103143e) (w 0x39ea1b3c0b10226 0x10e618a866d0a56 0x412c29e80c501cd 0x2a0c52844e38be2))) (q (q (w 0x138c51d860b0872 0xc5422787990cca 0x27466c85551dc2 0x24e41a58c6910a2) (w 0x15e44af81cb1982 0x44c405881131302 0x316c6fa8a0d0732 0x40c50f81ad07aa)) (q (w 0x6b61b3818b00ba 0xc56658870318d1 0x6b4490843997e6 0x2c40818a1f0316) (w 0x128c3e041ad86ce 0x29440068579224a 0x26ec50689811d56 0x11cc66944e3865a)))) (q (q (q (w 0x287c38184e30aea 0x3352271c1130206 0xe6427184f5992a 0x6b60d6916d0162) (w 0x29920e8c1d11375 0x7443b084e3954e 0x2c40d68bf31242 0x35f46fa8850835b)) (q (w 0x5ea2edc5b50f3a 0x287c1b385db035a 0x3e920d6c3990206 0x336449083678bb2) (w 0x37d418a8bf303a2 0x16dc51d81850316 0x40c50f895f212e 0x19b61f489548c8f))) (q (q (w 0x2fcc0e883b91242 0x40c50f81851e8a 0xe643238a612262 0x2d24871914c8c8f) (w 0x3c5c3fe87970612 0x1ccc03c886d115a 0x10ac4c0913110a2 0x1744af88fd0732)) (q (w 0x13bc8b5467393aa 0x296478b864d229a 0x2b445ec8a0d13ee 0x1dbe898873310d6) (w 0x6444908f6312a9 0x155457b877f0772 0x44c43b7807910a2 0x6944ea805d0abe))))) (q (q (q (q (w 0x190466a46738ce6 0x2142339c6731f6e 0x5a23dec08500f2 0x49453290430f42) (w 0x26ec5178a3b1d22 0x3e466f85ad0982 0x22442882491d8a 0x3c7c74d903700ba)) (q (w 0x2944898902108ce 0x1aba3dfc9810d36 0x1c8c53286091796 0x17642e683311c62) (w 0x40046ff89bb10a2 0x11ec233865701f2 0x10446b346af8aa6 0x182c304892114ca))) (q (q (w 0xd8471847c192be 0x10347f688990e56 0x49408f89bb1242 0x41c3e08a990226) (w 0x17cc2e685c911fa 0x154c357899f125a 0x11ec2478a2f1eba 0x133c27984c90b3a)) (q (w 0x3a6c2318f1f0f7e 0x40844af855f08ce 0x1a6c52886a10d4a 0x31f44c091310a96) (w 0x124c56b46a191ae 0x40c84c8a1e8f7f 0x152c35087bf145e 0x1a6c52891312042)))) (q (q (q (w 0x154c73246a19302 0x133c29c8f5d0f7f 0x119c2da8af50dda 0x1ba470447c188c6) (w 0x29440818a1f08ce 0x408489889810d36 0x1e2c2c383389133 0x38c4490800f0c62)) (q (w 0x1abc2a98a750492 0x1b2c80e8f5d08f6 0x393c391888b1d22 0x118c74d90370cae) (w 0x235c35088ad00de 0x29440818a1f0f82 0x408489889810d36 0x161e82290388673))) (q (q (w 0xccc3a085531c61 0x361472682bd1eba 0x3a6c32b895f0e56 0x161c532495388c6) (w 0x235c35088ad0672 0x287c4a989bb0f82 0x260434d8a510206 0x3d7219cd0212262)) (q (w 0x28ec71085ad1d96 0x119c23188990672 0x44c48108103143e 0xce64c0869b14a2) (w 0x195c6b489531b6d 0x161e63e87290926 0x29448108339145e 0xce689889810d36))))))) (q (q (q (q (q (w 0x1a6e07c89532061 0x1a865c787c5051d 0x14e412784c900ba 0x410c75c489990ee) (w 0x22647ae8e211476 0x118c11488d7024a 0x287c81b84670f82 0x26ec2c38a2f0206)) (q (w 0x26047488a650d36 0x1abc8bd45878672 0x235c7ae8e211476 0x40c50f87c108c6) (w 0x124c2478497145e 0x4dc42845878b0e 0xce4399469b8282 0x299c1dc913b14c2))) (q (q (w 0xd7454487f310c2 0x1abe0d2839907d2 0x1f0619c90ad0e65 0x2944636889994c2) (w 0x248408986af04ae 0x28bc1cc898117e6 0x1abe0e881a50d36 0xe64357838d1131)) (q (w 0x2fcc490869b145e 0x1bba357c1a503a2 0x2a9c7ae8a650da2 0x3a0c2f8834d0cca) (w 0x1a2c66c83311dc2 0x60c04980790f7a 0x22b4180820f0a9a 0x299c73f842f0772)))) (q (q (q (w 0x287c4af83e91316 0x3624081833b1302 0x22661c289d502be 0x66484f841b1a45) (w 0x15543bf8e831eba 0x1ef4345875f0c46 0xe141bc8b3b0a9a 0x29920ccc1ff0306)) (q (w 0x3b0a20dc3eb0ebe 0x60c3de81990bee 0x7fc1c68a6122da 0x21943fb8e7e8333) (w 0x362420d8199115a 0x26041c289d502be 0xe3453083890672 0x1d7c6f18a648333))) (q (q (w 0x44c399886d0f12 0x36241c289d50332 0x29841c4833902be 0x17c47234199871a) (w 0x3a0c66a441b8aa6 0x188e84b8a610b62 0x248445683e90851 0x684506820f1376)) (q (w 0x260419c8647164e 0x194c6af83b91a7e 0x308c1cc89d50452 0x335c0d6834b0692) (w 0x3d7484b8a6112be 0x15dc761841b0c46 0x391c38186f50b62 0x2262432c9ed145e))))) (q (q (q (w 0x27b451785b10d5e 0x29841c4838513aa 0x21940cc8921212e 0x299478c8a509133) (w 0x1d7c29182990dc6 0x14f405f865518ce 0x262c73f88ad0f7a 0x336444c88fd0412)) (q (w 0x188c7ae833b12be 0x1bd42d88ec30836 0x27b45178e470dfe 0x29841c4898106f2) (w 0x66449083e9212e 0xe144ea815f1b12 0x335205fca3b10ca 0x16c42bb80bf08e6))) (w 0x2fe51d909714c2 0x3624490875f09c5 0xa6651d819902be 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1491011),(3,7932928714643804070023),(4,548888),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,8412530502476195242009),(17,15975150599754777567237),(18,153933305790469),(19,84634842762101855451463685),(23,515044718533180521813973803150),(31,20771155043292381236157373565215408153),(32,108209191577182775023968263),(33,118209782169747),(34,1396185707164606511),(35,18858582120),(47,29233154995240032919045565305617155745198672855044),(50,89464347903039054343880711),(59,475406456250574572596790485017),(72,8265100717857529208985),(80,900812294652559497),(81,1144037465621446814),(82,1207024624592855044),(88,477900472430283059400532787287),(90,121510062096436),(92,9961593115210722435078),(95,8117526758668903612512),(103,131401304367238),(106,1121516718168203417),(109,9187487476534352683215),(113,125726867527682456099976134063543088060514638395531294),(123,4685803661178187157829537433280644),(124,127008962437301),(125,9076816015442857910427),(129,8322211925),(134,10330559509787341668357),(136,2398355975300804935697),(138,14647012049144898576388),(145,17613609744133712665672854680073576454),(147,1121512867729973332),(149,2515281262251981731506388558430236),(152,212945636025492529259076435972),(170,139649050722388),(171,963870386419859607),(173,125354526810136),(174,75264155626138406883614772),(177,31132238211059700178690070),(179,8449433042908752453794),(188,1508154474347375162882410572325642306355855825842958680201),(189,12953026680),(204,68009936499563738883629180),(208,8301967165713808564359),(209,995397782834733202),(211,118211795820677),(214,58337460013462287524266071),(217,93695551342177160307925014),(218,34438739996421184007805638596189837873556480139294),(219,4482952329251437458081546318782599),(224,5829743152620454289433),(226,4462608015390717002396293422858385),(227,8228238752157246136460),(228,388759419098409538980877901854),(232,689133764974968886),(235,38219787826193520468763713548881821830),(236,62870636590030026458628232),(237,67405289081771194986889352),(242,4203940947822267516046905855928767273692045367),(269,1585336894333091871),(270,1108012515215138985),(271,7859218305040390627481),(274,4685796226887568003430141805232260),(277,11363487112520941248532),(279,1121523314164293729),(280,139654822863034),(281,10773348927599370608644),(284,125907236135081),(288,6678482547142657278006),(290,1062975419295572101),(292,810742502202318980),(293,1026915284316102788),(294,75263749797780331957649573),(296,314468205850118613582657953800),(298,69823657410009289765077124),(302,463910897484767239),(303,14093884489946423107615),(304,153941762449433),(305,10847144912193109417990),(313,557128634944605943788360138873),(316,819750800968704134),(317,1035927981531660455),(318,1035923583082487942),(319,1035927981128999046),(320,1035927981531652230),(322,68008866471298478711472249),(323,31433842382079911780335624),(324,571997516975338931219116343449),(330,4685968447312595968073),(331,14362288214),(332,64382126005021929603072087),(333,12987079838376689066064),(334,3671509850649428874323191147823228),(337,75262310753559458184396887),(341,307041168527758110209454997532),(343,2776757234183747877005069140354759433713623092),(344,38387453493357689371549721),(347,3579091739246523285552),(349,38387195238940657437827097),(350,102266259734690),(356,15302557780),(357,136903627546777),(358,860288146155643045),(359,571996610465369604490408624297),(361,98967322140813),(362,8449559153044570308740),(364,8449626711987857039533),(368,477902286077393014560904200352),(370,1648378493358686257),(371,139646433427509),(372,85837127677307999794470924),(373,210015244501039),(375,105016045478050),(376,154489907322959),(379,117111478853753),(381,8449478085502700003490),(382,609136323133382041685091147919),(387,99516876365945),(392,7084378486153048981625),(394,534854479060395816388842823813),(397,8449478080004202217634),(400,106115355779234),(405,257513593465923043311625748505),(411,118210050646163),(412,92367299223657),(414,2398315440155648008200),(415,2398355982998929981462),(417,1121523316177797217),(425,1022571721747150195295640870967),(426,15369609379),(431,3210048754887929675801),(433,7822284264151601283133),(435,995348849801748511),(436,855785096552431766),(440,2892057),(446,29319845655362830996938769),(455,905329639316308121),(456,4611978782643293831199),(457,75262458255437407633965085),(460,6678482548792058937431),(462,5030646706240392600735480630411414),(464,1396149423549374486),(465,631424986976031819071848169606),(466,869298094323564697),(473,1108009767241474203),(474,58335319934406618526195735),(477,14905446628856040955950),(480,8449437544858776567941),(486,1585336894333083677),(488,9408852906269715611783),(492,46525008308859377800759587000132247560),(497,1441220604597854239),(502,53171655395067583412431608611286155295),(506,1720444882952609823),(507,4612172457769041264669),(509,14093884489946221633567),(510,869299743725289634),(511,869299742987010207),(512,1148524020670759074),(514,58337349265440550374785054),(515,1148524020133961878),(517,3468379737509561810952),(518,860288145685758111),(519,1148522920622260386),(520,1148522919883980959),(522,105565801275548),(525,123709756711065),(526,1144019871287656606),(527,1585335794821480533),(528,1035950524204638342),(532,257513593465923049908695498769),(533,527420491964130559035993931923),(540,35893476495054950628234854575708905596),(546,1540300898059345987),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(553,572017632325910620),(554,1121531561441165465),(555,262470492295739760873408970758),(556,1585381974309847132),(557,1867861),(558,11953940565910847266820),(559,11953940565911115702276),(561,127008962617545),(570,954875284611965060),(571,1026932878649892996),(572,68916741666351189388239046),(578,262474421489161483201370275844),(580,1585335794821480477),(581,2398324448454548594696),(592,1035945575865450695),(593,963883583378350214),(594,1035941177416278150),(595,1035945575462789254),(596,1035945575865442438),(600,16711123008),(606,990909030104375495),(609,4685896380920317272089),(616,15053020595190753755202),(618,923326993851793540),(620,31133049917337438513209366),(621,932334193106534532),(623,616566079173800146065191190732),(624,986377388634980484),(626,65894242622850078675615876),(628,6653432566578965862610439078215684),(631,106397573658627413568462856),(633,5018072889384816509000),(634,828761849184952441),(638,80273342496853),(642,1148538315932352583),(644,1441187617906696221),(645,2251609936497483573855380341899308),(646,869294245563146402),(648,15237582618668124790857),(653,968391029953650740),(659,77076954032733892203765910),(667,262472305868950137102397882384),(674,515044718680813029445344657553),(679,7785431311701242953865),(685,4990044759108665712519609887031430),(686,981902380739747986),(688,75263565330339594929168412),(689,62644859323837023775130256417501683720),(690,15436906723),(701,693309293558906790051440025625),(702,115465033918158387467239511),(707,8523427196880674586745),(708,77078245444445487419154622),(709,4219246330294658315468693994274948),(712,999917878962077846),(715,1013428127551529110),(744,628949409239668492462915649722),(746,136353669947512),(749,527423212047224695250440364156),(759,6789122482486937526407),(765,1144037465621373086),(778,1540281106178498585),(782,2150173131189928875084353894891550),(783,2555846082063747991168796903096350),(785,1013427027905290364),(789,74357239914028594649227399),(798,130857387475110),(800,1031423831812808851),(803,294037199451997005058095779522845908590657),(805,14094960859603549274190),(809,990910679572848773),(812,8117490733720645378193),(814,8006792250479482961972),(815,1121514519010779269),(822,4464580475937112907807),(825,19458470882854931871579494165058179671995372544087),(829,4685968447862754230310),(831,14130701413602044862537),(833,1121531560635859097),(834,8523364137141049639047),(837,1026939476592099475),(839,7969880755084138324101),(840,9076838540037728886919),(841,1035953266943271017),(845,968358042658701436),(847,55314554970445425257816137),(848,31434100636496944452255752),(853,37782769078483210838769672),(854,1035941177416278159),(855,534844806510005643401522323485),(856,123622995615123215393153049),(858,1639370194458083372),(859,69218973125754596407705732),(862,9076662876560906690710),(863,130307430383788),(867,62870046294220767264604295),(868,1648386740299874350),(875,9408961000908049268936),(876,103366375415977),(877,4464440867097980248089),(878,9408965512752537133215),(879,8781690615065086386311),(886,905307647540011132),(888,1130507972356915350),(923,9076784491345179041942),(929,139654822838458),(932,3579091732646768836616),(937,16846110911),(942,8043753304170949574789),(947,135802035544228),(950,1751936540138848260),(951,33234107696000522782372935156547944456),(952,1769950938648330244),(953,1855551772463710237),(954,609136019684333933426464112808),(955,1787965337157812228),(956,1751958533056086060),(957,1823994134176776196),(958,1842008532686258180),(959,945855437886111891),(960,9371909852130196578344),(961,38385793065683884760547336),(962,1121515616844816562),(963,1261037035473543173),(964,3547447),(965,9408947493956987871391),(966,14093884489946423287870),(968,3318031),(969,3350799),(970,3481873),(971,3547409),(972,108313439338637),(973,9187509990133973196998),(974,65289853477490068022427795),(975,8043748802220925706402),(978,139654687866976),(980,3514649),(981,3547417),(982,3350811),(983,3547421),(984,972891882211819653),(985,31434469665955660219686920),(986,3547423),(989,3350821),(990,689131017068421244),(991,1031444725688344777),(992,50779459761328093336625183),(993,3350823),(996,3449129),(997,7859114703555652665491),(999,3547433),(1000,1769972931565568044),(1001,959367336615452819),(1002,1783483730447679532),(1003,549710363957796167558068674705),(1004,1819512527466643500),(1005,1842030525603495980),(1007,58337681374394471043801241),(1009,1121527164602982526),(1010,118761685950660),(1011,1441220604597764125),(1012,69823915646403678127333508),(1014,207262103035942),(1015,13208337187766832390185),(1016,125908377215139),(1022,3547457),(1023,3187055),(1025,3318085),(1027,1720444883556900943),(1028,4685720713594532995080),(1030,3449161),(1031,391851654179504150),(1032,3481897),(1034,123615875086324775648419849),(1035,14942340130748496445506),(1036,74356907868128919269482655),(1037,756685010740740136),(1038,1026900988382969956),(1039,455610297135048691024593666064),(1040,1396185707433091110),(1041,20771337592410081520240230993746149422),(1042,15302574166),(1043,15301836853),(1044,116560447381558),(1046,136900472979496),(1048,2515281262251981731508037960089628),(1049,1720444884026400823),(1050,954843394345042004),(1053,12987079838376689000521),(1054,1337638912679927846),(1055,864771401797632064),(1057,139653278580861),(1058,9076870067985174544455),(1059,3449191),(1060,3481959),(1062,32947139744644019507281964),(1064,80273342496892),(1066,1002763471934474052089535889474),(1067,1143994578694602878),(1069,8276168942867201505423600160178242),(1070,963850593599782998),(1071,819735405523927094),(1075,125909249663177),(1076,19932323944),(1079,1035908187637710950),(1080,684627416702812184),(1082,3416445),(1083,127007486189734),(1086,3137857),(1087,1008886589873487968),(1092,725163654659670032),(1093,140203236565127),(1094,1121513417351659673),(1095,1031441425005715589),(1105,572008834085142576),(1108,8523224525002509770911),(1111,628933990896997336276363714585),(1114,477901681466873220910678270105),(1115,1335320),(1120,1121500773102297223),(1121,810728206269186100),(1129,207994783005536658841307095046),(1133,6198831172421740118044),(1134,92919806525561),(1135,1026930674324283433),(1140,8449581680390435315848),(1148,125358687887446),(1152,4990064567660894311008860789604486),(1153,689133764974657566),(1158,7932928714643804045462),(1163,1589822351347335190),(1166,99139259480959275338375193),(1170,1108012516289085603),(1172,846826251026898296333595844695),(1174,1031445275242807497),(1176,1121523315103957145),(1178,1121513419298078873),(1179,1031448024021803144),(1180,8412544059460740776073),(1181,1441221704109490207),(1182,1117012568181407864),(1183,31133418915280303409061913),(1185,9371954918371362455710),(1187,1585336894333091927),(1189,1040455773166428295),(1190,99135754568056224505602065),(1191,12130544221903226470881691335905116169),(1192,9187518997881305768086),(1193,8523427203479959429244),(1194,544992733879058492),(1195,1720444884026400827),(1196,959382182840967301),(1198,1121518367436087446),(1200,1013428127148531847),(1201,436896997912944662),(1206,9150409303414520447096),(1214,8523368657784918950023),(1221,794794986386126104732564185112),(1229,15089828501747556081668),(1230,16644472884),(1234,1585320401323089951),(1235,8707894651365021622478),(1243,968375087236694163),(1247,75264118773201901591314632),(1248,1040455772025577641),(1256,9076653868811761819798),(1260,9408771818932743168154),(1263,572008833883758614),(1265,8449473578054647619740),(1266,1031445275242733721),(1267,572004986129932319),(1268,106397573658627413702680644),(1269,9408969986663807099036),(1270,120960709206169),(1271,8449437547607555620996),(1272,136903627563161),(1274,1116972980930379896),(1276,77075810226508334890238102),(1277,127008962699471),(1278,972888033585143944),(1284,29319845718411576177057817),(1293,1585320400853246025),(1300,7181353014),(1307,175934678769724),(1312,1396151622303997977),(1313,14905541226988472623148),(1318,1396207697866973206),(1323,193529013477473),(1325,55616823417928518548504709),(1326,9371914350785645805694),(1327,2150175607069896720337866884235308),(1331,1441187618913443871),(1332,1540287703718486089),(1333,11806564793694537891881),(1334,3579091739243838603272),(1335,7969862735736215904406),(1336,12080291892),(1337,1720444883153903647),(1338,3579060201952221798408),(1339,12618009843414641926169),(1340,869298094323679385),(1341,869294245831483545),(1342,3651210100816438670854732003074100),(1343,3383639),(1344,2810185),(1345,255044061059611549399232200712),(1348,3383607),(1349,2547993),(1350,154485544902678),(1351,279253415144636436),(1352,923346238124040346),(1353,3800452665380647936007),(1355,66498963579883554308505740),(1356,3468379737509561810964),(1358,680095226618126344),(1359,188579062997086),(1360,3468379737512246435871),(1361,9408839395470833500310),(1362,1148536116774953113),(1363,69824827285535),(1364,3383679),(1367,4685896380920115945503),(1368,8117553784115428581533),(1369,972894631594893445),(1370,1031445275444158597),(1371,69218862422775455957721223),(1372,8006751685094735937600),(1373,123158255353952),(1374,977347095474798616),(1375,1121523315104096440),(1376,7674552683927042113669),(1377,15033376864),(1378,9076770979996205047879),(1379,4685968444013859700798),(1380,833250051756556328),(1381,40877614983828106289944744062851145801),(1382,9408668240540568117398),(1383,436900847076171846),(1384,3514721),(1385,2892097),(1386,8523368657784919367830),(1388,4612122915425703157785),(1389,8191327264457543114887),(1390,1720444882952658999),(1391,2535563670948496279326200072478766),(1392,1445712109395959849),(1393,57429843203460139597349006),(1394,572004985794191385),(1395,135802304004277),(1397,17046683769),(1398,136903694672041),(1399,127008962617540),(1400,262470492037476332793191841836),(1401,77078245372370848803291298),(1402,1031441426146336915),(1403,103366442524819),(1404,7933005284632488460420),(1405,1121527164602957921),(1406,9076798003793396162710),(1407,1013428676904665224),(1408,1121531561441042585),(1409,1040457421158785193),(1410,972890232944377992),(1411,3416373),(1412,977365239832690760),(1413,74356907868128918866485383),(1414,972894631259349149),(1415,609135717342171543728343498902),(1416,120960574849203),(1417,544992733879042096),(1418,3383655),(1419,9408663735840623763606),(1420,572004985794428959),(1421,9224371956933029240979),(1422,227055460081686),(1423,436900847076171798),(1424,1121531561642467481),(1425,7969862734086948462728),(1426,12214255669),(1428,125357748363336),(1429,8523413694331284504783),(1430,136903559987286),(1431,13209454081026391023695),(1432,176475777458198),(1433,22065294554938933353062422),(1434,9076816019291618295955),(1435,999917329071923353),(1436,125358553669716),(1439,136899399237656),(1440,8781681617762845589669),(1441,869298644079460514),(1442,136903425769556),(1443,125354527137816),(1444,1441187618913329169),(1445,9187433413538822389784),(1446,1121498015665127448),(1447,10200981528),(1448,1396185707835744294),(1449,226503757905980),(1450,136903425425472),(1451,7121289990348647751840),(1452,292768064666525734),(1453,571992890830938150),(1454,6004316231099598000573751083728900),(1455,345764107516461582118808967110381446242440),(1456,345764107516461581816024105375965100703879),(1457,5172623584951930333818784113606856),(1458,1031448573777617060),(1459,9076816018189959184531),(1460,7084410013000513503388),(1461,12080840728),(1462,101167352160420),(1463,1121527164602982598),(1464,62870636653085369849487502),(1465,16711139381),(1467,1540314094212227159),(1468,3449175),(1469,3137879),(1470,1441221704109391903),(1473,31435650392705809278091272),(1474,31435650401713008532832264),(1476,3137847),(1477,210560637919270),(1478,572008833883758630),(1480,1540300898059345990),(1481,6789217068525882196125),(1482,69823657410009289765150852),(1483,136903627808952),(1484,2398355975300804952081),(1485,6789194545579271790725),(1486,1396172513696210991),(1487,1441221704109449264),(1488,194072325898302),(1489,4056937533445579175781841553637508),(1490,5152281742740121736583994464714894),(1491,9187509997278986576008),(1492,9076626847213997514902),(1493,1031424932129742981),(1494,15089733919008555704326),(1495,68916889154720540321357977),(1496,572010485164466207),(1497,4685909894468985085983),(1498,38385793097212930845515784),(1499,3514711),(1500,163279154610184),(1501,89464347903039054343880729),(1502,75262384554053699334561942),(1503,1121523315238314168),(1504,116558433525784),(1505,116558434115608),(1506,188570405363750),(1507,3579091739246523301948),(1508,125909249663172),(1509,188572754493532),(1510,16710631477),(1511,77078282337941328869294242),(1512,8117414157133750182035),(1513,3579091736498750930966),(1514,31435023117833409453539336),(1515,1540287703248461831),(1516,3514697),(1517,7674633752569565028488),(1518,257515709381291302889053274120),(1519,7674624745369370738828),(1520,153941761531912),(1521,193528073035868),(1522,7674638256168252850309),(1523,549700692145365843257385468049),(1524,1261030437330010129),(1525,1585335794821341257),(1526,9076816018191838306482),(1527,1031427681043259561),(1528,8486403092793753395252),(1529,716156463525953660),(1530,4464580488032411901977),(1531,1261048030589820950),(1532,8449437548707872874653),(1533,544992731194376212),(1534,136901480063140),(1535,4685936901222000156713),(1536,139654687866944),(1537,136901278285876),(1538,99135717629532080812924953),(1539,14610298737421724516418),(1540,1121523316177813670),(1541,851279847053607069),(1542,963857191877664901),(1543,7121258446456269799478),(1544,9371594577066536345673),(1546,16711139452),(1547,75566055071195379098968221),(1548,1148538315798208669),(1549,1585320400450560031),(1550,7969930299079226695815),(1551,62870636590033324993511560),(1552,7379454324941129851014),(1553,101167217918125),(1554,14362001461),(1556,8523409190731657134287),(1557,391851652166107144),(1558,1860056469454905382),(1559,2287643984011888607240),(1560,8117414157133615865989),(1561,1121499673590669476),(1563,756683907134595081),(1564,3579082725447514095624),(1565,1121500773102297238),(1566,93695551328666361425813529),(1567,3394583752915957219336),(1568,123709488275652),(1570,972895730301067411),(1571,9150553435095270719608),(1572,77078245480485829578571935),(1573,1031448573777313925),(1574,1261038134985170951),(1575,3449113),(1576,2629913),(1577,4361171196481123312258336820502548),(1578,11437274089914821238809),(1579,572010485164728390),(1580,1002816059322052934992117514246),(1581,869298644079460476),(1582,1121531561441304760),(1583,1860056471602651206),(1584,69219342092158518741434525),(1585,314470321470415540720478142508),(1586,257517825001475639486164705288),(1589,118761551593565),(1590,136904701575352),(1591,1720444884026662999),(1592,77075699505508196780597405),(1593,572004985794191382),(1594,9408708773487305965734),(1595,9076811516241478590614),(1597,1035937873579024425),(1598,14228095097),(1599,1736825),(1600,1108012517093875847),(1601,9408947490108965699750),(1602,124806919266468),(1603,1067447680156934276),(1604,15503483006),(1605,1040457422433992870),(1607,13422362677),(1609,5030552625516973389041000359534712),(1610,1031425481885761669),(1611,9076874545743393079471),(1612,1261030437329993745),(1613,8523251547150365376687),(1614,16643981365),(1615,963870386419851397),(1616,120411020501188),(1617,77078171616918101954863224),(1618,8117414159882596360325),(1620,4685803660875844981924644397580420),(1621,9187518998432538239112),(1622,9224493560170953719986),(1623,8265114239653071323292),(1624,972894631594369157),(1625,9187451426842921394329),(1626,819740898450972726),(1627,1035913683047817277),(1628,900805692213436477),(1629,9076622342513583448217),(1631,8486322015906839584791),(1632,7896021713497137275014),(1633,1720444882482872351),(1634,125355601207437),(1635,118211795779737),(1636,6641516992599805034512),(1637,89464311009554755215458329),(1638,828761849185247365),(1639,116010826244260),(1640,17614238573113873849913672600012554271),(1642,1867897),(1644,8117540287060575830148),(1645,1026930674525741161),(1646,116560313163828),(1647,125908511531209),(1648,7047444454062500708488),(1649,74356059178275094828253334),(1650,3579051193653321211912),(1651,9150454357554480742416),(1652,14647012062339038109700),(1653,1720444883154198590),(1654,767607451451952784539962777622),(1655,1261030437598470149),(1656,1148538315999994054),(1657,1585320401323122719),(1658,1072087508416986776079123554312),(1659,986406527840805011),(1660,968373436358566035),(1661,572010485298987070),(1662,1265545583842869270),(1663,572010485097603134),(1664,1396149973036507155),(1665,9408812373322977894601),(1666,1585336894333083733),(1667,1585320401255964703),(1668,1261054626988498963),(1669,75264155626149954775973985),(1670,77078171589914098054824056),(1671,9150589481488032718968),(1672,14942159953224739758086),(1673,981897982156210240),(1674,1724912745834659862),(1675,136903627808964),(1676,7969961830873688367239),(1677,9076667383459068944534),(1678,981886983952621719),(1679,869283249304879120),(1680,1396149973036556313),(1681,8301967182756440096913),(1682,3088737),(1683,7969961827575153287318),(1684,9408965508355497582782),(1685,9150553421901131186296),(1686,210015244132399),(1687,1720444882952527919),(1688,74960485212607560323203224),(1689,32038895664264827462058000),(1690,1040453574143418569),(1691,106115490046133),(1692,1860056469454905366),(1693,1747456585514975276),(1694,968374535333118076),(1695,7859218307238809895077),(1696,1585320401457192977),(1697,869298644079050780),(1698,1004420922860339230),(1699,8032705751221024315005589015511069),(1700,168797668150216573936684183442075429158916),(1701,210015244607582),(1702,12953043068),(1703,8456732736),(1704,10551960975468025602070),(1705,120960709206212),(1706,68916889267328125742186696),(1707,99135754491495030974652441),(1708,1720568580225638479),(1709,1441221708136063035),(1710,207993875794555024665588318212),(1711,108312969494662),(1712,8523368657784315240595),(1713,10920940888539839766533),(1714,4685864846374794895368),(1715,1148555359436914878),(1717,7932969250889076744342),(1718,11806479192864413949969),(1719,7932955736241568268447),(1720,8265123248502197600412),(1722,7637744768021773295756),(1723,74357461319984127709347974),(1724,269902968788186869195566759980),(1725,4095636594410358423596),(1726,7969898764533436194949),(1727,194065480204296),(1728,6198822165229935296552),(1729,14905446628855839596585),(1730,127008761110703),(1731,981902380337037398),(1732,833265445187797016),(1733,125907840303268),(1735,9408947493957323702462),(1736,9150287690829337731133),(1737,136354743689336),(1738,16644866168),(1739,572017630178148407),(1740,9076798001594171441302),(1741,572008834085142588),(1742,62644859323837023775130256417501814809),(1743,16644833376),(1744,1860056471401144375),(1745,2398355985746165399560),(1746,1589840494832894014),(1747,4685968442362645954608),(1748,118761551708253),(1749,227053312335894),(1750,6198754580444501057576),(1751,257520847316015645218132074504),(1752,136352394887288),(1753,106115154485405),(1754,257522661590305910379017478152),(1755,74357461319984127709347991),(1756,981897982156013608),(1757,1117012568382709880),(1758,1400689309610598431),(1759,4685909874125201203225),(1760,10921224649951181709317),(1761,8412688192243150422148),(1763,67708000291632357177393288),(1764,123314344747336099095494722),(1765,3800466180031243804745),(1766,972888033719361671),(1767,1144001175092994143),(1768,89464348038143194538647559),(1769,15301640277),(1770,69218825511269061470101669),(1771,68916815471344631917691080),(1772,8191327264458147291289),(1773,12101951378659562012680),(1774,15302295604),(1775,4685936917165254303791),(1776,572010483352567839),(1778,3837386676580274069545),(1779,122408425186410819356295234),(1780,119688342092277903713206338),(1781,4990042280206309504225034221305990),(1782,65288783381672462371586183),(1783,136903963369685),(1784,59847953106111429574983815),(1785,572010485164523551),(1786,972878685320454279),(1787,1540278906014343187),(1788,5054687129612434219030),(1789,8412544059460740776068),(1790,62870636653085369849487496),(1791,120960977641668),(1792,125909249466541),(1793,12618036865012607426579),(1794,1585320400987488287),(1795,129757876101284),(1796,129757876101316),(1797,3691814546196360548097185681571974),(1798,6752265023136403062824),(1799,9076770979996407218326),(1800,995412629462950021),(1802,6004063715513162776193889242218504),(1803,1121527164602982497),(1804,56826646987983072070380302455355416580),(1805,9187518998432739565764),(1806,1121514518205604009),(1807,53198824209243672341971077),(1809,123709488275613),(1810,227054990180374),(1811,1035925232349929606),(1812,609126650177158998776142250116),(1813,13208337187765825708079),(1814,563003285842878486),(1815,1540278906014588953),(1816,9224480049372071608498),(1817,7932955736241568268438),(1818,136903694672025),(1819,8523224525002509721750),(1820,887312493034512518),(1821,4685909891719199383574),(1823,7969880750134456926341),(1824,4685909894467978453023),(1825,8264857501485405077600),(1826,1396185707164459033),(1827,1013430876733325465),(1828,2031683),(1829,990910679573143685),(1831,1148544913740783817),(1832,68009715161149554038136982),(1833,1031427681110368425),(1834,3579091739247999639577),(1835,4686017987456105152567),(1836,7969862735736350122134),(1837,7859218300091782865046),(1838,77078097838972647616594086),(1839,136903493345433),(1840,65289853472986468395065491),(1841,1031445275242807429),(1842,1031443076219551945),(1843,609136323133386549133479051398),(1844,8523368657784315347080),(1845,4543757440594931886385027797671958),(1846,1121502422705283250),(1847,9076770979996205965462),(1849,999917878961578119),(1850,1121499673456427161),(1851,118761551708365),(1852,828755251309977736),(1854,292768064666525718),(1855,1441187619047546897),(1856,74357719596934553090506952),(1857,1031448024223228109),(1858,131407009300644),(1859,1121523315305259177),(1860,8191327264457945718919),(1861,8191327264457945768071),(1862,1121518367436087431),(1863,28412155085388391460806675),(1864,140203236565190),(1865,7563957791726800871560),(1866,9408965501757622247605),(1867,75264155684704446714396840),(1868,74357461301979076927676551),(1870,9076770979996205637767),(1871,1144037465621446861),(1872,564565947324812474809859645590),(1873,140204444541154),(1874,1261048029516054545),(1877,3800421132487614603286),(1878,14093884482798926438455),(1879,11437553330685045162015),(1880,74357129229057803783684231),(1881,4649137982618904805400),(1882,972891332455989384),(1883,120411020501147),(1884,27649843304),(1885,1540282755445891091),(1886,1040457422433755271),(1887,8523427206229074190460),(1888,968373436022988947),(1889,120960776315027),(1891,127008962543780),(1894,1035941177416278183),(1895,75264155698215245596508328),(1896,9408807852129016660127),(1897,65289853509024612403519621),(1898,125906363785385),(1899,124809335447748),(1900,981901280825409620),(1901,77075699519013497903227025),(1902,1540287703248609302),(1903,1040432680737775752),(1904,118761551593619),(1905,1121523314298650777),(1906,9408695262138332397718),(1907,140203236311206),(1908,58488567378209363114513462012817031212),(1909,140203236565158),(1910,4686036005155297280085),(1911,981897982155882520),(1912,959366236768223379),(1913,1013428127954034847),(1914,1261055726500126728),(1915,7859218300091782922393),(1916,1540300898059345942),(1917,1031441426817818788),(1918,1040432131384615062),(1919,38386973832966430800470038),(1920,1396163716931960851),(1922,10773348927599706152964),(1924,193520556818509),(1927,977398225181523992),(1928,1121515609998917656),(1929,1010265461440143036158426333250),(1930,1144031963700273247),(1931,900799098633592913),(1933,1008926177124515936),(1934,113949781466451338357882935),(1936,436899747228540953),(1937,828759099802173573),(1938,702640713217318928),(1939,25577694894906750154112539950533017660214971932690),(1940,338960786671930494340168389144995450560609),(1941,4503229787095005882048728666284164),(1943,572004983512440852),(1944,119687567288493311217205314),(1945,65288783381672462371553334),(1946,77078245444448234050519202),(1947,1400655222267109407),(1948,8264965591174996852832),(1949,990909029500002437),(1950,1022421581635739802),(1951,53171269930242354252782666467992838150),(1952,4649138007907806642200),(1954,65289853418943272866545817),(1955,1108016365720846471),(1956,118211795779677),(1957,9408870870079951413287),(1958,981897982156111924),(1959,1396172513494884393),(1960,8080633258977015341196),(1961,136903627710648),(1962,89464975227449398050234376),(1963,609136019573626447386241253544),(1964,611611296037914189755713912985),(1965,14905446628856175190060),(1966,119860593524860),(1967,38386973832966430800666646),(1968,7969700589106730508424),(1970,58337644489923968843964578),(1971,1697904892972556313),(1972,1035937873780482153),(1973,972878685320454167),(1974,1035945575865442455),(1975,314467903397401870129397424169),(1976,1040435979809628329),(1977,69218862224589580804358277),(1978,6198808639032118452264),(1979,53199193144132843315757192),(1980,15089914069593136472110),(1981,616563963369094323335022846103),(1982,1860043277261791305),(1985,15101075580),(1986,8449478080004202184840),(1988,828761848916811933),(1989,15089819494548301324294),(1990,6789226074075533926550),(1991,8302007711856162234521),(1992,9150409306713055330424),(1993,9372053976120137523350),(1994,828758550046359685),(1995,125907840344228),(1996,75264044945690460454854788),(1997,9150301217023463555192),(1998,1108012517094187174),(1999,31435871731111196889497625),(2000,436899747228540950),(2001,828758550046113927),(2002,436899747228737567),(2003,9150598493085333971064),(2004,9150346253019401756792),(2005,9408956492908697215096),(2006,9150337241971252297848),(2007,5152281742740121750094793346826382),(2008,4685936918816333946953),(2009,2031701),(2010,9076811514592278274198),(2011,761192459464155260),(2012,9187455947488468992152),(2013,6789217066326187851933),(2014,140204444541157),(2015,136899398729752),(2016,12214509622),(2017,4464580491881843449881),(2018,154485075001366),(2019,15033172053),(2020,4685909891719199383577),(2021,16711139413),(2022,74357461319977529968500898),(2023,572010485164728342),(2024,4685909894469454848025),(2025,69521204585161854402232454),(2026,9076870067985174896847),(2027,75264155630643656852258966),(2028,1040457422299537541),(2029,135805055565988),(2030,824242854582845526),(2031,3579082725450198777904),(2032,1121464483446513751),(2033,170435509936150),(2034,824246153117728892),(2035,1441187619047710765),(2037,1116972980930379901),(2039,1261055726500126740),(2040,53198602834803988945272968),(2041,9187334333254019047577),(2042,99135754568056224505733137),(2043,1121523316176773159),(2044,983009019209995691254937231378),(2045,136901278040116),(2046,6862963503626974257287),(2047,9150296695277598728215),(2048,1031448572972146821),(2049,69219231389185426411004063),(2050,4685909891718998056985),(2051,549700692145365843807275499662),(2052,4686017987456105111574),(2053,77077249176143169047486504),(2054,2576128490155799620174094575067180),(2055,1261055727171215367),(2056,29319919473868719998050324),(2057,3210026233039891406868),(2058,7674777890300112208007),(2059,7859249834636969451655),(2060,8194826372417464354146006098804744),(2061,84632482123891095309066262),(2063,124830114095222515898785879),(2065,124809201172684),(2066,8032705751221024314995693410861085),(2067,125359358738485),(2068,423386195406520339),(2069,3579060207449779937300),(2070,544992731194359816),(2071,544975689837912084),(2073,67103020796430335752716433),(2074,9076811514592278274183),(2075,1040457422299799716),(2076,10330568524684251570193),(2077,69822218352273219801628804),(2078,467994533489602041545992814728),(2079,14905446628856040898589),(2080,1860038328989442073),(2081,15237582615368918556697),(2083,1860056471602651158),(2084,1265581320789745686),(2085,1031444175731146949),(2086,124830114095224165166227543),(2087,423386198627786759),(2088,544992731194376200),(2089,9187519001181854236873),(2090,122113314269300151913250857),(2091,851246857006358590),(2092,1540300897656692758),(2093,62870046294216368882516103),(2094,1076480171736342663),(2095,1182066095518136491166674976204231094898638893),(2096,1121498022309003316),(2097,990912329042010308),(2098,1589827299619561545),(2099,1265568126448885833),(2100,1860034479222349855),(2101,9150485859658302169097),(2102,711652309847171095),(2103,986407079945846941),(2104,108202661339699891323461673),(2105,9187455948036076707892),(2106,31435871731111196889522201),(2107,41376866595266262354723307043678396441),(2108,38386604798997516188327944),(2109,5571380628855558709256),(2110,71939609054679745840750600),(2111,1265581318641999894),(2112,1121498018819260440),(2113,3800421132487614603289),(2114,2150158270771006118245676664365097),(2116,122113314174702019078856733),(2117,1585320400316342301),(2118,1441221704109383721),(2119,4219253766397522424581977686638737),(2120,990909030104375429),(2121,106114952658996),(2122,837766849014022289),(2123,16711950460),(2125,9150598491986426708088),(2126,1860180168674123855),(2127,62871669679760696973426833),(2128,1062976519612522641),(2129,446467747392665424327541270107945043017732),(2130,1585320401255981085),(2131,42207532655818064186526380050776989832),(2132,8449568166842304348296),(2133,544992735825420310),(2135,11990775497364351410180),(2137,2150098845719558013830939430526982),(2138,972891882211803271),(2139,119860794826885),(2140,99135754459968181027012613),(2141,15237582609869884022809),(2142,8707894651364685815941),(2143,1182071540700682063875114361678087732961927189),(2144,38386973832966430800666649),(2145,21103644591356310488466182758950354988),(2146,74960153112659740337406072),(2147,9371765736939972976680),(2148,1720444882952609847),(2149,16711123040),(2150,9076811516241478590662),(2151,16710893621),(2152,9187519006129992007815),(2153,14227767349),(2154,4990042280206309504225031536951430),(2155,74357719596934550942761128),(2156,9372022455321329352886),(2157,137455463973027),(2158,74356280566225577106915463),(2159,125358687567925),(2160,9076811512392852299977),(2162,6715326495144419672197),(2163,29319919473868719998050326),(2164,69823399142073764716929186),(2165,571992890830938134),(2166,864795043847962779),(2167,995401083450130587),(2168,1010196854899879905402200621122),(2169,12080422964),(2170,80273342496889),(2171,136903425523796),(2172,4686035998006323879967),(2173,31435650401709160040374280),(2174,1121531561642483893),(2175,75264044941172009836642377),(2176,12618144960200965808201),(2177,693320777726945331011150618632),(2178,472948712346987068538561486981),(2179,69823399011459478643351711),(2180,68916667739741308687400985),(2181,135255433986211),(2182,127007083225174),(2183,1335417),(2184,15839568035),(2185,435582533303409925842092692381444505698345),(2186,1035942826683719814),(2187,106115020120217),(2188,1720444884026351671),(2189,9076770979995400216723),(2190,12349366324),(2191,1031445275377049733),(2192,4611978786491718869014),(2193,8523287575397494235293),(2194,123160135065756),(2195,117112082825309),(2196,75264155684695099590377606),(2197,9187469457737461080260),(2198,2150158270771006149771421596925961),(2199,10201538584),(2200,900812292773322857),(2201,7895967656007152246870),(2202,36266631649398491095385318849015126654392035491844),(2203,127008962281581),(2204,5152321366493966170438770516803726),(2205,1121515067089027253),(2206,1121517267991568568),(2207,11806488200064608313361),(2208,14130777965446639697951),(2209,125356406186036),(2210,8523427206229543993549),(2211,571997517233665424539738456211),(2212,8191322758108935544991),(2213,14647043593583743614985),(2214,544992736026787920),(2215,1031443076353794181),(2216,9408879935014238273736),(2217,860284847150874779),(2218,1121518367436087494),(2219,945861454759803814366654505012),(2220,609124836751527081486377599138),(2221,116561655931021),(2222,1121498020362649624),(2223,1121496924677283973),(2224,206716306792489),(2225,1040455772226904199),(2226,954843394345042045),(2227,8265109703064537825376),(2228,4990059615900847858966550470213764),(2231,14228095029),(2233,9187586539781088518294),(2234,1031448024156119173),(2235,123709487620220),(2236,118210989883513),(2238,20871848040),(2239,869287647956140153),(2240,9408965512754550784190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec2c891770d35 0x1894271ca511bca 0xa6451785511852 0x260419c892107d2) (w 0xe141c4819913aa 0x29842d8815f1b12 0x106c3118f5d212e 0x1d7c51d41999476)) (q (w 0xa1421c81848533 0x425c53085b103fe 0x2752142c1991476 0x1a6c51781ad0c8e) (w 0x6140c585db062a 0x28ec05f85f70b62 0x138c4dd44398332 0x28bc59b85511852))) (q (q (w 0x22b41f88e7f1316 0x844107865113aa 0xce414c8a650872 0x16c419d815f1302) (w 0x188c7ae909714c2 0x248405f8a3b0836 0x844188420f850a 0x62a142d09714c2)) (q (w 0x664107828504e6 0x16c453080bf0bee 0x3eda05fca3b212e 0xe2477b818b1cc2) (w 0x275453d81ac8333 0x31b453083390cda 0x182c2278a8314a2 0x28bc6608ee11242)))) (q (q (q (w 0x1a6c42881d117e6 0x17418a8a0d0772 0x62c2ed8f450226 0x260405f81851bea) (w 0x44c1d0420f8332 0x18146e78af11546 0x19244f485310bfe 0x15442ec844f0c9e)) (q (w 0xc1418189ed198e 0x19b43e0842f145e 0x27dc52c81cb07d2 0x1ff40af8d890672) (w 0x2b445ec886d0f12 0x6644c0916110d6 0x298405f838513aa 0x320a139c20f071a))) (q (q (w 0x29441ac83df0746 0x1bdc37e87011c16 0x291c1a688ad20e2 0x11cc01c80371fea) (w 0x1e2419c8379089e 0x21ac5ec8b1510da 0x29945f981730272 0x362409e8a2f1df2)) (q (w 0x218453f811302be 0x2fc4c08a0d22c2 0xd32142c38d14c2 0xa142b98703060e) (w 0x2834139892117e6 0x83c1c68a610332 0x6f405485fc850b 0x15cc2bb803b0aa6))))) (q (q (q (q (w 0x3d7423d8e5c8077 0x1c8c37f85530b02 0x302c0dc89d88153 0x359a0dccd711bae) (w 0x6e42e685c9146e 0x41c452880a90ae2 0x11cc01b8a471c16 0x2d24456803b08de)) (q (w 0x299414283b9068a 0x2fcc09e8a2f1df2 0x257c089813902e6 0x57c6c483790c86) (w 0x2c5453f886d0ffa 0x6644c0916110c2 0x298405f838513aa 0x9cc490820f071a))) (q (q (w 0x6446b8403b941a 0x2a62aa877f0336 0x143c2e381ab0255 0x12e432780d909de) (w 0x3c5c1848b490c9a 0x17405487bd115a 0x9cc490803b0306 0x1ff43cb8bd915a2)) (q (w 0x28348b0886d10d6 0x190c2af89f714b2 0x2fc1c289d51302 0x83c1c68a610672) (w 0x2a4376403b8332 0xec05f86430306 0x11ec85b84c68153 0x154c4308a7f0b02)))) (q (q (q (w 0x11a44ac8a2f0e66 0x44c0b98bf3027a 0x29840cc83390152 0x2a601d820f071a) (w 0x3663e09179145d 0x298401d80a91242 0x36241c2838d13aa 0xee0af8199041e)) (q (w 0x61c72d879d0dd9 0xe1406c89d48153 0x36241c4838d14c2 0x373a06cc15f0152) (w 0x176432485ff1546 0x21ac4f6855115a2 0x29843e09161145e 0x2fc1c2838d13aa))) (q (q (w 0x260449080d9141a 0x1ff43de8a6a8257 0x1ccc1dc886d15ee 0xfa44c091310cda) (w 0xee457b87bc8333 0x6ae73f842d115a 0x3b0c57b81bb0855 0x41a45cb8a2e8373)) (q (w 0x66453081ab0fe6 0x260449080d907d2 0x39ca0ccc12b030e 0xcc6b8809d0b92) (w 0x28bc4f68cc70aa2 0x190c10682070162 0x2c60c3803b017e 0x4ac058819913a9)))))) (q (q (q (q (q (w 0x61a095c92101b2 0x6661c48e611f6e 0x2984517869f1b69 0x2746e78a511e2e) (w 0x3e43de87210e5a 0x6e435e803113f2 0xd2c611893900ba 0x362419681870162)) (q (w 0x28340cc812b1376 0x2fc0af895f01b2 0x2c4a058c9210076 0xc044988a610672) (w 0x3d5c06884f701ca 0x2da420a8caf13aa 0x449437a81ad042a 0x331432985730376))) (q (q (w 0x28bc1a58d5f0772 0x4d409f8bab0692 0x9040e88143065a 0x5bc05f86431376) (w 0x34601d80b102da 0x331c0a083b91c71 0x1f045988a2f085a 0x3664ea83e90226)) (q (w 0x35c42e48931137d 0x11a471c81bb224a 0x331c2a881410d36 0x5bc05f864313da) (w 0xcfa095c03b0162 0x81412b88ad0612 0x1abc63688fd14a2 0x364530812b193e)))) (q (q (q (w 0x44c49089d507d2 0xd4401d80b102de 0x1a6a06cc98101a2 0x6b45178cc70d1e) (w 0x5b40b780d91646 0x415a06cc03b0162 0x11a471c847319b6 0x4fe66381410d36)) (q (w 0x19342bb82f71e2d 0x41a47d288370bb2 0x28bc3058399040a 0xec058816f027e) (w 0x36404889d507d2 0x34449080bf0c86 0x3e8c0dd8cd8827f 0x327c1518f892276))) (q (q (w 0x4fc530812b145e 0x5b4068835101b2 0xec4af80b102de 0x35c3c880b88163) (w 0x1ff43cb8e7f2112 0x2f4c32684811082 0x3f8403989630612 0x23f452c8a0d1e2e)) (q (w 0x32ba05cc8ad13aa 0x11a4771912503ae 0x2fc32180b91e76 0x4e408981fb0396) (w 0x26ec5f9816d02de 0x28bc1cc89810276 0x2c40fe81f3027a 0x79439940b98076))))) (q (q (q (q (w 0xe6405c8a610672 0x4f409d8a2f1376 0x7cc05f816f17e6 0xec05881fd13aa) (w 0x45840f286728173 0xe644c081fd13aa 0x61c01d80b103e6 0x2fc05c80a9141a)) (q (w 0x32c40188cce81a3 0x29447b78c1481af 0x28340688a6118da 0x275405c80bf0152) (w 0x7cc1cc898103fa 0x2152068c03b0162 0x453432685c70bd2 0x366399886b15a2))) (q (q (w 0x14bc095d0a515e1 0x42241f380d90a66 0x21ac3fe8ad11cfe 0x1ccc1e383bd10da) (w 0xe3453083391626 0x2fc4fb8a5901a2 0xe644c0830911fa 0x22b40fe89d503e6)) (q (w 0x34601d80b103f6 0x1c8406b867314c1 0x362465d81870152 0x57c4af80d11376) (w 0xec05881fd017e 0x38fc79540d18172 0x2e44af81870152 0x35c42e49125198e)))) (q (q (q (w 0x7cc05f86430aa2 0x28bc4f6803b0162 0xce46f240a981a2 0xfac05483891302) (w 0x1ca44dd847b14a2 0x1cdc5308b370b22 0x35c453280d50b92 0x28bc4f68551154a)) (q (w 0x7f44ea80b901a2 0x190c01d80b103e6 0x14b4095403b817e 0x10bc1de80d90606) (w 0x10b428490892116 0x21ac568886d0ffa 0x72407140a9a2c2 0x3c7439740b18672))) (q (q (w 0xa740f7841114ca 0x23f405880a70156 0x296473f88ad0152 0x5dc1bc895f13ee) (w 0x248419c817d02fe 0x57c6c489d50f82 0x21b43fe85a1145e 0x283405f838522c2)) (q (w 0x29841c489810b6a 0x3d5205cc03b0b6e 0x1dc43e8806d060a 0x3c0428986c910a6) (w 0x95c5eb83531efa 0x1c8c52880d188fe 0xfac1f383e114ca 0x28bc4fb8a590172))))))) (q (q (q (q (q (q (w 0x27540af8d890b42 0x21b43e787890672 0xe148b0886114fe 0xe244c085b5141a) (w 0x2e601d85b714c2 0x21b43e7878901a1 0xfac8b0886114fe 0x435a068c3e107ce)) (q (w 0x1be45288a650d96 0x29941ef8a511ace 0x1be417e89d507d6 0x29940688a511ace) (w 0x29641ef83eb03de 0x1f04490833913ee 0x26045068a2f13aa 0x14546f840d194c2))) (q (q (w 0x3d74428858b05e6 0x6540c89153057a 0xa740f481ef075e 0x2c405680a70156) (w 0x39fc05488ad11fa 0x27dc52c80b901a2 0x5fc0bb837912be 0x1f04490833902fa)) (q (w 0x28bc0af8d8913aa 0x458443687fd0b42 0x16d450680bf070a 0x16dc53083891302) (w 0x14746f840b98076 0x17cc3f68f5d049e 0x78c77881c310a2 0xaf431c8b6081a3)))) (q (q (q (w 0x6440c98f5d10a2 0x6d40688ae30ba6 0x2b405380ab053a 0x2a445688fd0162) (w 0x257c4fb8a591cfe 0x5f40bf81770c86 0x27543e089210672 0x1684517815f1b12)) (q (w 0xe148b0886d0ffa 0x26042da8a0d017e 0xec2db8a610712 0x2b405840d18172) (w 0x14b42ef8af08163 0x422406c85090c92 0x22b4039876e81c7 0x139c07188fd0162))) (q (q (w 0x299431c86311eba 0x3441f583e707c2 0x1ff456880b90bfe 0x1f04436886b1242) (w 0x27544c0833922c2 0xe141c4817702fe 0x57c4fb8a591b12 0x16dc53080bf0abe)) (q (w 0x168451785b5141a 0x19cc0c040b18076 0x7940f98bf30173 0x26043e091611242) (w 0x168451785b5141a 0x298405f84250162 0x2e2068c03b0b6e 0x29842da80bf14b6))))) (q (q (q (q (w 0xec2d08a2f0b6e 0x2c4205cc1f30162 0x2d4a095cccd08de 0x70c83483e90772) (w 0x5c45f98d1d1242 0x20dc6a088ac8277 0x604834860b040a 0x4ec05c86731242)) (q (w 0x3447c482b50256 0x28bc2da8a0d0bf2 0x2fc21280b10b42 0x135c01d85b714c2) (w 0x38c2848a5e8257 0xf9c1f087fd15a2 0x4584054886d10d6 0x23f41cc89810672))) (q (q (w 0x27dc52c84e70256 0x168451785b5141a 0xec2db8a61017e 0x3640fd8f168153) (w 0x1ff433990890302 0x248443681e517e6 0x260419c87c122c2 0x27dc52c88fd0732)) (q (w 0x168451785b5141a 0x298405f84250162 0x3d7206cc03b0b6e 0x1bdc37e8c190dba) (w 0x2fcc77c8ccd14ca 0x41a449080b90226 0x168451780bf14fe 0x3e24054803b084a)))) (q (q (q (w 0x2a605880d901a2 0x3b1c1a5888f0449 0x335446e8f690cae 0xab405488610e66) (w 0x16d406c80d11f12 0x2c401d85b714c2 0x2a43b089d48153 0x2e444228a508173)) (q (w 0x1e347be824f0d82 0x1f7c30483df06ae 0x29fc55480b914ca 0x458443688610f12) (w 0x29ec10386f70e02 0x275404881ad1302 0x2fc321895f0152 0x16dc53085b5141a))) (q (q (w 0x2c401d85a1145e 0x24844c5893a8153 0xcec0af895f1976 0xd241dc85a1145e) (w 0x2c405489bb065a 0xec2db8a6113aa 0x144475c40b994ca 0x2e43958a511ed2)) (q (w 0x28bc2da8a0d14ca 0x2fc05489bb0b42 0x2e601d85b714c2 0x2e43a387091e81) (w 0x298419d815f14f6 0x26ec196803b0b6e 0x182c58e40d18152 0x1ccc759811310c2)))))) (q (q (q (q (q (w 0x2e419c874713f2 0x308c06881ad0732 0x2c405489bb065a 0x16dc2d08a61145e) (w 0x57c4af80bf0076 0x2a663e803b8676 0x2982058c32d1219 0x287c0818a2f0596)) (q (w 0x2a6054803b8076 0x1dec688811717f5 0x1eac67787fd2112 0xc2a05cc73310da) (w 0x34443ee902d00ce 0x11481f87790ef6 0x45c3fe8789173e 0x21b41de83c70242))) (q (q (w 0x2e43998e572012 0xd4400290090242 0x2e603a8a6c80cf 0x263c05fc7110205) (w 0x20540b540d19322 0x182417540d982ca 0x4ae24b8c1c81c7 0x3fea068c55f01a1)) (q (w 0x1d6c4d084c30c12 0x1cc48498985130e 0x4fe1df8e7c8277 0x37720b7cc971ead) (w 0xc8c84a41718cae 0x5fe28d8cdc82ef 0x267a0ccc5ff19f5 0x37ca0bfcc0302fe)))) (q (q (q (w 0x24c7b041ab87e2 0x22143fe913e835b 0x264462b8c02836b 0x6e63b1899302fe) (w 0x2fc438783431329 0x5fc4c8844f0372 0x12ac3b18993133e 0x4647fc8f308373)) (q (w 0x5ac5fb8d5d217e 0x264c4c48999201e 0x6e20e4c0750ec6 0x3444c7844f18d6) (w 0xb548a141b982fe 0x392c227912b0506 0x267c0bf80d1131e 0x7462ec81b9131a))) (q (q (w 0x14542a190631e99 0x133c2658893016a 0x3444c7805d00de 0x93477d41e382fe) (w 0xc45b241e5a256 0x11720f4c6ff05aa 0xac4cd870f100a 0x21043d5816b02d2)) (q (w 0x1d6c4d086090c92 0x6e44c681d103c6 0x264c4cf898901a2 0x113c0bf89910ec6) (w 0x5fc09d89908373 0x6e44b2813b95da 0x423443e80e28373 0x1fec568909c81c7))))) (q (q (q (q (w 0x8b435541d18fe6 0x268462f8990841b 0x1d8c4c9817f0eb6 0x119c05a81e4841f) (w 0x83c23d8bf10f36 0x2aa43a586c11c2e 0x26543ad89a10c12 0x4ec068898f21e6)) (q (w 0x5fc4c887631326 0x265c3668e16816b 0x154c4c68019180a 0x15c4233846d1186) (w 0x17642bb80211d86 0x5ac32484891aba 0x202c41b900f02d2 0x6e44c480b50f42))) (q (q (w 0x26543ad89a10c12 0x2594068898f21e6 0x1d8c4c9899f0276 0x78a05ac17f1322) (w 0x2d403a898d08ce 0x3444c790f3132a 0x2d60bf813b12ca 0x3461e585eb1fbd)) (q (w 0x4ee4cf846719b9 0x4ec4498cc913f9 0x3ab444287fd227e 0x1d8c4c9875b1342) (w 0x5fc4c89093130e 0x22ec564898d169a 0x3ab209dc731016a 0x4ec8a141b5836a)))) (q (q (q (w 0x5740c1413b933e 0x6d44c789971112 0x26843888f6f154e 0x267c3b189930eb6) (w 0x5fc4c89093130e 0x2d3439888bb1592 0x385a0aec13b016a 0x15546e1857302f2)) (q (w 0x1c7404280791186 0x263c4cb89071126 0x1c447b78aa7036a 0x261c4cf87631326) (w 0xe540bf89912126 0x2d341c087311592 0x2d445d81730956 0x4ee09d815d1806))) (q (q (w 0x18241f58da919f5 0x1cec4d089850dea 0x29c44c7875b1c6a 0x261c3b189930276) (w 0x5fc4c887312126 0x269209dc0b51176 0x12220aec60b122e 0x220c4d08ad10c12)) (q (w 0x261c4cf91570e36 0x1d8c4c987312126 0x1cec09d817f1322 0x5e61f5842c82e7) (w 0x22ec09d839302e5 0x267c3b18993016a 0x2d42db8cdc816b 0x98c80c413b933e)))))))) (q (q (q (q (q (q (q (w 0x3640718d5b0052 0x600087c31f92 0x44b28f7b1fad 0x205c6038e192296) (w 0x3aec326852d09a2 0x1eac3e78b7915a2 0x220c2ee85e70ffa 0x31bc22988851102)) (q (w 0x18244c28afb0d82 0x264475189a11f92 0x267c4c489991256 0x1d8c4c988bb131a) (w 0x19c43989093130e 0x5ce35884d081c7 0x2e12071c17f01c5 0x38a0bfc52d08fa))) (q (q (w 0x2b3a071c13b02e2 0xac60241718c02 0x1e8440581c902d6 0x14c42968f7d00ea) (w 0x259403a869d170a 0x1d8c4c986091176 0x230c3e988e28373 0x11cc67d826b0bd6)) (q (w 0x59c11c83df06de 0x24ac7c68bbd161e 0xdfc4cf87631326 0x224c1938b9a8393) (w 0x2f4c4618535047e 0x724089814b028a 0xdfc3b189930c12 0x241c08f8efe8393)))) (q (q (q (w 0xaec4c281b90392 0x16fc2af875b1342 0x263405a857917e2 0x1d8c4c9813b1176) (w 0x265c3989093130e 0x2642071cddd01c6 0x267c05a80e320e6 0x264409d8a7c81c7)) (q (w 0x1c7c4c289a1132e 0x38c390871b0e3a 0x264c3989093130e 0x1cc405a865d0ec6) (w 0x1a946ab40b5933e 0x4ee0558bde81c7 0x193a0dcc6f10eb1 0x46c7c541c98bd6))) (q (q (w 0x301c8a5816b02d2 0x19320f1cd0909a2 0x306c0f141e58a5a 0x37420f1cd071436) (w 0x3c40e7420f8466 0x93c0dc40b7816e 0x1c9c33c867d0d82 0x6e6012848481e3)) (q (w 0x3aec0dc41cf8b06 0x6e63058a77023e 0x2562a580952151 0x399210ac08f0781) (w 0xf9c3bc42258b5a 0x9066808f268467 0x321a05ac0b51339 0xb7486b424d85b6))))) (q (q (q (q (w 0x13414042639af6 0xa1629086ac84e7 0x2ca14ec741076d 0xbe467080e909f2) (w 0xa8e5a183d505de 0x3c2432682c30a15 0x97c6978ceb07ea 0x1ff45548ad11276)) (q (w 0x228c436886110d6 0x195c86b42db87e2 0x2d2175c7230d96 0x95c33d42f79686) (w 0x257c28642fd87d6 0x11fc5288269060f 0x4948bf824f101e 0x27ba188c0a911ae))) (q (q (w 0x33541888a0d042a 0x45fc1c1830f04ce 0x9941834215860e 0x8568bf82151376) (w 0x26ec4908fe50809 0x257c5a18d36860f 0x1864855430f9376 0x44c66a8c95060e)) (q (w 0xdd463a836914ca 0x13ca183c9bb065a 0xa3c77c8edd00ba 0x21b443087cf14fe) (w 0xa3a188c7090e66 0xc440b0834390d2 0x89451d43118452 0x15fc76e860b141a)))) (q (q (q (w 0x2484399886114fe 0xc441da8c0f1fca 0x335464a88510aaa 0xc1c127833b0abe) (w 0xcb41a580a911ae 0x387a112c9bb06ea 0xd4e7f283118402 0x294418382710449)) (q (w 0x100c1ba832d1936 0xc3c4c083391376 0x8042d68b5e844b 0x1bc50688ad0f3a) (w 0x2a446b898100ea 0xd0e12783428727 0xdd44288fe50725 0x22b21c9c05d0806))) (q (q (w 0x17403783930622 0x235c4c082290686 0xbd413883390152 0xd4c203431185da) (w 0x17417682f50622 0x8a41a1806f115a 0xdd419c832d0696 0xc464c080a911ae)) (q (w 0xc444908f2f1a99 0xc3c2018307044a 0x26ec05488d70672 0x28ea112c17b0af2) (w 0xd2c00f80391882 0x2a446b8d3d192a 0x3e4a183ca2f065a 0x28bc3968307080e)))))) (q (q (q (q (q (w 0x26044dd8375044a 0x338401a82a2844b 0x2fa40b488ad00ba 0xf5c1ef895f151a) (w 0x235c08e843318b6 0x308c1ff89210152 0x26044af83490696 0x18a463b42a3844a)) (q (w 0xd3c121801f1476 0x257c20483ff1686 0xc1e2bc80a911ae 0xffc5a18243069d) (w 0xc1c517430f8812 0x348408981251242 0xf7c05488d706b2 0x260415186f722fa))) (q (q (w 0x3352151c2250672 0xc1e1988851111e 0x39ac528431189ea 0x337c51781250b0e) (w 0x2a446b879d0b5a 0x21a466543438672 0x38c43b0823086a7 0xe4e1a483cf0e52)) (q (w 0xe4c517812520a1 0x283403a835314a2 0x21446fd85550686 0x8a405488d70622) (w 0x89419c83070696 0x399c82543119302 0x28bc490819b0e52 0x44c092811d1de2)))) (q (q (q (w 0x198c1a98a5120a2 0x15541a18575141a 0x235c1a88c9510a2 0xc1c1a582290152) (w 0xc444c082250672 0x13d4225434399aa 0x283469f85750aaa 0x235c4af834300ea)) (q (w 0xc1c611834b0152 0x62183c3111302 0x37ea188d0350c56 0x2484404805d126e) (w 0x3405488d712c2 0x166c2a883d114ca 0x1ca452882570dee 0x8a41a543439302))) (q (q (w 0x29441a18a0d06a6 0x235c4c086f70e52 0xc1c19c82250152 0xd0c73b83108687) (w 0xc462a883070b36 0xd0e5328f4b06b5 0xe4e054902f11ad 0x2f6456884ef2049)) (q (w 0x2d721ccc73310d6 0x294440982570f9e 0x166423d849f09d2 0xe645328d450e4a) (w 0x33a43be87b9100a 0x157c1c981051a22 0xf44fb8a590676 0x283403a865b0aa2))))) (q (q (q (q (w 0x15e451d801f19be 0x235c08b811d0226 0x7dc17043a18152 0xe846a188fd0692) (w 0x235c4af811d1242 0x127c64542e18152 0xd4c3508a51049e 0x28ec00f834f0452)) (q (w 0x2a446b80750af2 0x2a241cc83428743 0x3fc08287a10eee 0xe846a18bfb17ee) (w 0x337c506807505c2 0x15e41888a3b003e 0x235c4c089f714b2 0xa8c11283390152))) (q (q (w 0x2992151c307007a 0xd6c77c824f1dd6 0x1e8466a8a8914fe 0x4948418bf714a2) (w 0x28340928e6a85c3 0x3352183ca3b05c2 0x28341838a510b0e 0xce44c08a3b05c2)) (q (w 0x28bc3b480a911ae 0xa8e11282a305c3 0x335454483f90685 0x4745f487a1151a) (w 0x7dc1058921115a 0x11e0238be8860f 0x127c3e78dc11915 0xd4c7fa8a511026)))) (q (q (q (w 0x84014802b10a2 0x337c50683931aba 0x474517892119f2 0xcec2af81250242) (w 0x2a446b88fd13ee 0x2a446b80471476 0x3a2014c8ad19aa 0x1a1c028804d0dca)) (q (w 0x195c3948c8b1aee 0x12dc015902e808f 0x1a419c804708f6 0xc4605488d71302) (w 0x8b41a1cd2f1a65 0xc4452883531eaa 0x34c1a88a5900d2 0x21ac5ec886d0f9e))) (q (q (w 0x41045178aa92192 0x353c19c873310c2 0x8b64c080a911ae 0xd4c7aa82c10685) (w 0xc4603a90c914b2 0x200429687ff0c95 0x11c23d84e901c6 0x8b403a831114a2)) (q (w 0x41045178cdf141a 0x353c06983510abe 0x2184554886d0f9e 0xce4399886b17b2) (w 0x196c05488d71302 0x21441238c4a81c7 0x11e32b8047093e 0x38ac116c8211a65))))))) (q (q (q (q (q (q (w 0x95c1a98f550582 0x283403a804714a2 0x373c5178cf919be 0x2c5466a80e30c12) (w 0x21b443087890f9e 0xca43b08d4f0e66 0x2964212802901a6 0x23f451d830706a2)) (q (w 0x2a446b82250672 0x195c70040299302 0xa67c18028808f 0x38e2bc8cdf003d) (w 0x38c5178aa71a9d 0x21b43d58bf7141a 0x2a446b811d0e66 0xc463b48a3a860f))) (q (q (w 0x26044908425060e 0x892183c2250672 0x38c51d42e185c2 0x2fda071c0a911ae) (w 0x21b408287ab19d2 0x1d41cc9161205e 0x38c5068d4d0687 0x235c4fb8a591476)) (q (w 0x337c14240e38152 0xd4c21a81ee86a7 0x166c63b85910e52 0x45d442843538c52) (w 0x33541a98147029a 0x260418382e101c6 0xa415182250672 0xa60bd82a3087e)))) (q (q (q (w 0x2ac2071c5e5143d 0x1c6405a42e18be6 0xd4e3198d0c860f 0x2d21c9c14112f9) (w 0x5b418a439993d6 0xde41a5416d82ea 0x1c5c05a4315865a 0xed60408dec8743)) (q (w 0xede196843b1cd9 0x28bc1e0c103143d 0xfd63888a2087a3 0xd6e1ad8a8b2071) (w 0xd6a202c5b31cc9 0x1b2c3f1435b824a 0x10ce38c89fe8857 0x284a21ac7191425))) (q (q (w 0xbcc14044399f8e 0x10fe6de8e448877 0x209a22ec7111425 0x2c6c57c447d8e26) (w 0x1312240c73d0c5a 0x38e43f244b98922 0xc6e7b2831a89c7 0x13ce13e8e271eed)) (q (w 0x13d60f5852503cd 0x1afa1bac3750169 0x124c3d844f98a02 0x142e38980b48a03) (w 0x2832286c7071eb9 0x36cc05a450f8e0e 0x9c405e82fe8a27 0xc6e18d8bee817b))))) (q (q (q (q (w 0x28bc1e882150545 0x257c18d8cd4842b 0xa8c1128c7c8547 0x89605a870706a2) (w 0x23b2151c0a911ad 0x284a18dc5e30bd6 0x2c9405a45158e16 0x14be636838b0a37)) (q (w 0x119c80091691c11 0x269a299c6570e3a 0x17644d585710aa6 0x1b8436684531dda) (w 0x26bc3048afb0d82 0x26b43ad8763137a 0x25f229ec9bb0cae 0x3b822a1c49f1b6e))) (q (q (w 0x24bc42f80f72096 0x14bc2a885431656 0x312a297c71d0cae 0x20a432b852f0cbe) (w 0x26aa297c9bb0a7a 0x14bc4d785af1f82 0x19a411e850a8a7b 0x14f457d89bb0dc2)) (q (w 0x167c41445878cae 0x114a2c5c9bb0a5e 0x1b0475189bd0c12 0x26b432b853d15f6) (w 0x4268458b8b16 0x5ac296800b102e 0xcbc73689a30c9a 0x156c60582bd007a)))) (q (q (q (w 0x3aec36686cf1c02 0x1eac3e78b7915a2 0x221444088830ffa 0x3ef44de8c6f0c12) (w 0x22f44d489ad00ea 0x23942db85b30b3e 0x17ac2ee85e71356 0x1c74338858b0bc6)) (q (w 0x14bc4da892f000a 0x14f457d86c11376 0xcec2c389670cae 0x42343ed40018a36) (w 0x1fec42d822b12ae 0xbc42988b071552 0x40443d187a10f52 0x8ae304807502d6))) (q (q (w 0x146e84683bb20a9 0x2aa45688f0910b5 0x146c3f987fb03a2 0x42c080877b0efa) (w 0x28bc304904f0456 0x27dc38c8a1f0b3e 0x169c6b0422b94b2 0x254c8b183d1088e)) (q (w 0x41ba297c95f0cae 0x287c4d3853d8aa6 0x8ac19e871911fa 0x1b34360867100ea) (w 0x28341148ea314ca 0x199c33480390a5e 0x2d432b8afb0dc2 0xf42115c98101f2)))))) (q (q (q (q (q (w 0xcf671a8e5f0b56 0xdfc5768167059d 0x1b9c19e88d70456 0x195c6c28afb12be) (w 0x8ae07c850a82cf 0x231a297cb670039 0x8ac0b34587824e 0x8ae19e88d682cf)) (q (w 0x39a219ecf7b12a1 0x59c000458b8b4e 0x174e38989d482cf 0x1d940b380f9016a) (w 0x154c20241678002 0x11c62388012880b 0x32b22edc71112e1 0x2d22e5c7410b96))) (q (q (w 0x59c00080f9219e 0x27042c6833c8003 0x1c741b583690e02 0x59e576826d06fe) (w 0x160a19ed0ff13fd 0x3aec7fc458d9796 0x18160a6897c8bcb 0x326a311c3c90fb5)) (q (w 0x14ac82944038806 0x18a6324864d0bb2 0x164c23d85ff1709 0x2b145ea462b8b2a) (w 0x1d4315811321ce 0x18c600f80b48c57 0x432a323c6ff15a9 0x1b9c167464b8e1e)))) (q (q (q (w 0x1b62167c26d0d12 0x28ca177cf7105de 0x194e00086518c96 0x2ce219ec33d1421) (w 0x1d8c329465d8e22 0x198e3678f288ca7 0x4336c70f1361 0x1c43a446739376)) (q (w 0x19ee38789768cf3 0x15c234fc70f1395 0x22a460646a19c22 0xcb45c986bd1bf6) (w 0x1b9c79184488d5b 0x194c57d89c11296 0x1abe339837f136e 0x1a7a232c4651c35))) (q (q (w 0x1afe3b289d50002 0xb3a364c9f10ce5 0x457c5768685089a 0x9b44db871d065a) (w 0x1aba167c67306fe 0x142a342d1070e02 0x194c00086d9803e 0x2e5a371c0010cf6)) (q (w 0x1b8c46685872102 0x1b8e38886730002 0x1b8c46486d912e5 0x2da236cc6530002) (w 0x12c81d82af2246 0x251419e82ef054a 0x3dc477e82cf0e76 0x1c7405a832d22be))))) (q (q (q (q (w 0xdfc3b286530002 0x40ea157c67304da 0x5140a58167220a 0xdfc4a28fd71226) (w 0x24420b3c67304da 0x59c5cb89410d0a 0xdfc13682af21f2 0x1c4435f86730ca6)) (q (w 0xe04498812682cf 0x19cc38881670db2 0x291c00f83a082cf 0x28bc36488d70002) (w 0xc0479142af8ca6 0x38dc087903b18a6 0x1c0405a8a1f000e 0x1abc1678b97136e))) (q (q (w 0xabc4c0837f04da 0x257c51786c911ae 0x1e35f867302ce 0x350445682611cf1) (w 0x41347eb87a1106e 0x2494304837f04da 0x15e41158a0d0e3a 0x59e3298673000e)) (q (w 0x18243b28a9d0d79 0x260403a86530e3a 0x19cc003822b02ce 0x452383a1141a) (w 0x59c1bd83a082cf 0x59e3398001148e 0x1c442c342618e26 0x8d4331426d9262)))) (q (q (q (w 0x16fc3568bfd1726 0x1d9432986430002 0xdec39d832d124a 0x9b2157c71d0ce6) (w 0x19cc1bd816702be 0x23ca136c261016a 0x44c61d42cf8e1e 0x17ac67d83df163e)) (q (w 0x2d413682af059e 0x15e4304816704c2 0x19cc3298001000e 0x59e32e83d0800f) (w 0x41bd8bbf157e 0xc1c130c0070ce6 0x1b94232844a84db 0x18d457d894b1db2))) (q (q (w 0x2b5439b85910dfe 0x287c87c8911029e 0x124c8868c4504da 0x1c740b385790b4e) (w 0x1afc33986530002 0x59e13080b5000e 0x124c88690e91a15 0x9b633986530af2)) (q (w 0x98405a800121bd 0x9b6003816704da 0xabe80f88370c51 0x1c0b3867304ee) (w 0x9de329826d0c12 0x19cc00382af02cd 0xabe329826d0c12 0x14e400e8eb701f9))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c49042cf8aaa 0x35c43d587d31dea 0x3f43148eb71082 0x1742aa80b50c86) (w 0x9b430482cf099a 0x342c2348461088e 0x31741b2836104ee 0x98411186730e3a)) (q (w 0x16cc32982af045e 0x2daa003c00702ce 0x19cc0b38e5f04c2 0x44214007800e) (w 0x63ad8007182a 0x19a407d8a911ba9 0x1b8415e8c0b0cce 0x195c38e8e010d9e))) (q (q (w 0x13437284cc800f 0x41a88c092252 0x9a47ce40fb8cae 0x2c0c0198ba681fb) (w 0x1f8a0b3c6570fd2 0xcc41a642238dc2 0x9b6300857e84c3 0x19a213bc68f0169)) (q (w 0x3f2c0aa86570446 0x15ba111cc151086 0x88a157c5510b3e 0x1a846e142cf8eb6) (w 0x1d14163843085df 0x1e8c3d488750ff6 0xf8409f433d8792 0xd8682e84cc827f)))) (q (q (q (w 0x3a121b2c70f0545 0x119632b8e17047a 0x16bc4658365119a 0xd965b588c718da) (w 0xa0c8ae838b0a15 0x231c144865c88d3 0x3a1c55e84ab116e 0xa263988713016a)) (q (w 0x1c741448b0106c9 0x2c0446b428988d2 0xa2450f82890e3a 0x157c1e887110513) (w 0x59c0ad43658512 0xd94165855f1c3a 0x2aa4419415b8512 0xa240ad830686cb))) (q (q (w 0x80610081ee82b7 0x231a144c7631195 0x16dc22e44698e2a 0x2c8428546018512) (w 0xa26144871d0c02 0x98e33886c104c5 0xa263b182892195 0x2752271c4e30169)) (q (w 0x174c83046018e22 0x18a630089c51262 0x18a2329c13d1a4d 0x14ca314cfbf0eca) (w 0x93c49445338b66 0x18244408b79171a 0x3a8c11183eb1d5a 0x232438788cd0cae))))) (q (q (q (q (w 0x19ce31482890002 0x1c4c05a838d1261 0x7ec36346858ce6 0x456c44e89110d1f) (w 0x88c70481b5154e 0x24043ad86e10dca 0x25c450a86571c2e 0x2d41c68ee30d0a)) (q (w 0xd4438e87110e26 0x18a4144815b0002 0x6340d746858ce6 0x385c32b8e84835f) (w 0xeb473a46a18512 0x1b3c15e832f195a 0x9241c684550aba 0x385c45b815b0e3a))) (q (q (w 0x19a423a84d70512 0x115402386e11c12 0x3b8c480800d002a 0xa2470b815b071a) (w 0x1c7400083510cae 0x142c3428a250ce6 0x44c52642498e1e 0x3a5a2aec5950c7a)) (q (w 0x41a885a70c8e 0x924165850a8b2b 0x3bbc8a28bc28a17 0x1b3c15e832f17da) (w 0x385c4fd80b51c02 0x142c46687130cae 0x92414488b70e3a 0x3ef452342498e1e)))) (q (q (q (w 0x92446b450b8492 0x1b3470b8a468c8f 0x291a339c2890492 0x154449a46858492) (w 0x191c1248a1f2096 0xf42356c6850ce6 0x2c8465446af8492 0x3400c86af0b6e)) (q (w 0xd4438e86ad0ab6 0x19cc323815b0002 0x1aba339c6850cae 0xc1a356c6730abe) (w 0x19cc35686470596 0x3ec28f8ebe860f 0x924144815b1c2e 0x92418385bb148e))) (q (q (w 0x10141e843078c8e 0x101634283070492 0x248489f868f1159 0xb4c4428aa70ffa) (w 0x2604350878d0dca 0xfac1248b21145e 0x191c314850b0446 0x156c1448e170d82)) (q (w 0x13743428657080a 0x41a8815b060e 0x16dc1e842d38e3a 0xb4e323824905a6) (w 0xe46af80f708e9 0x150c37086691c12 0xb4c2d58ecf0aae 0x135c34286571c2e)))))) (q (q (q (q (q (w 0xd4438e8647060e 0x22dc144815b0002 0x1cc401d83a08073 0xe632382490072) (w 0x3f240adc7111389 0x30420c81ec8493 0x6fc0558c7083db 0x924167428983da)) (q (w 0x1cec1c380390002 0xaf2169c0b50e3a 0x11c23186cf0a5e 0x217489483310a3e) (w 0x251400083510e3a 0x3ea183c6572002 0x7c70b8307092e 0x3a1c01c82d312e6))) (q (q (w 0x2dba169c0b507a2 0xc1e23c80fb81f6 0xb4c1e8876308b9 0x21fc85b850085a7) (w 0xe860a681470c5e 0x221437287890ab9 0x88c2fd8add060e 0xe8448a83e90bfe)) (q (w 0xd4474b86ff0b1e 0x27242ca871d0926 0x36e2183c75b0002 0x1746818cf11956) (w 0x1eac69c81690446 0x25c420f8841106e 0xe400f89691302 0x3b3c2bc873b070e)))) (q (q (q (w 0x163c2ff85950226 0x41a88e970dfe 0xe8638e84931d0e 0xb4c1d08763060d) (w 0x1c7439d83871d0e 0xf2c6cb42d3816a 0x125c64084ca860f 0x150437284de8743)) (q (w 0x106600984e4880b 0x33c5d28f1508a5 0x57c1a880890432 0xe436080010446) (w 0x20fc7e4885c8113 0x56457d86cf0112 0xe40af800106a2 0xf2c87540898446))) (q (q (w 0x288c4e488f1024a 0x10642fc80892196 0x88c31d8405099e 0xe84894848f0eb6) (w 0x154c2a885550ad6 0xe400083510dfe 0x1c7439d83871d0e 0x430464440898bb2)) (q (w 0x112441f887f10ba 0x3d7c16740cf88f6 0x3a1c88481130002 0x182416741598072) (w 0xe1c0ac89c70b1a 0x566089871d0e76 0x19421d0c70f1465 0x742e78ef102b2))))) (q (q (q (q (w 0x15cc2308467019e 0x11ec2478493092e 0x1cec1c380390002 0x22455985d90e3a) (w 0x3b84233865082b3 0x43241618d7a880b 0xcfc5ad82dd04be 0x1e241278279110a)) (q (w 0x148c2ae82230c7a 0x741f485071a06 0x51c2ff85c9120a 0x25cc2ca8d350226) (w 0xd44338801f12d2 0xe1c74380390002 0x118400a871d0e76 0x260212fcee108ce))) (q (q (w 0x3f3c16742c39eea 0x401c81250bb2 0x224202825f05bb 0xd842c5425f82b2) (w 0x3a7402585c90c7a 0x25cc40d85951a6a 0x3a1c01c80fb003e 0x22416e871d1566)) (q (w 0xb4c3b1825f02b2 0x14e400c4089816a 0x97e43b801881f7 0x22432585331465) (w 0x2d438e81592216 0x15c2044c76305a6 0x118412f41598aa6 0x1c7434686ff0ade)))) (q (q (q (w 0x2c1407d425f82b2 0x56412f804d099a 0x56637f8ab281f7 0xd4407d912910fe) (w 0x125c7618e870002 0x3ee7258ec310fe 0x1e8412fd043059d 0x154c82e868685bb)) (q (w 0xcfe2b885770dfe 0xac416743618e3a 0xe40008973080b 0x114c202801e88a7) (w 0x1b0474380390002 0x271c16e9038880b 0x18f42028969112a 0x1334025804d0b2a))) (q (q (w 0x41b0879b0256 0x1cec1c38e870072 0x44a207dc0fb0e3a 0x392c76180fb089a) (w 0x3ee00083511d0e 0x3ec2498497019d 0x1d8c0448ec31c96 0x1c7439d838705a6)) (q (w 0x22605a80390002 0x15e43709111003d 0x112411789250d12 0x1c7443f881b089a) (w 0x319207dce870072 0x288c51980750d46 0x2bec095c9751406 0x128c22784730a3e))))))) (q (q (q (q (q (q (w 0x15c437f85510aee 0xe4000847b01f6 0x35da07dcec31d0e 0xd4438e85710dfe) (w 0x3ee07d8e870002 0x8be23b87550bf5 0x11dc27f8c8120b5 0x370c2bb833f0dfe)) (q (w 0x365a169c00d03ea 0x23c41e5907d0d82 0x24545cc88a105a6 0x1d6c1118aa707d6) (w 0x272403a81252196 0x44ba8a031446 0xe1c07d8e870072 0x270a169c71d0e76))) (q (q (w 0x410c3d08bf71f92 0x442416782dd824a 0x1cec1c38e870002 0xb3a19fc0390e3a) (w 0x10164b483619f92 0x1c7439d8387067e 0x3a1c00080392212 0x18f2169c2d3067f)) (q (w 0x3a7430282af045e 0x1c74169855122aa 0x4342117c0fb001a 0x154c169c6cd2096) (w 0x3ec1178b6f0ae2 0xe1e8258576845f 0xe1c227833f0255 0x3ec24f849d0aa6)))) (q (q (q (w 0x4743822f08f6 0x3ee2b885770072 0x4ae4778307138d 0x25a2117c49f0c79) (w 0xf2c47742c38586 0x1d8c07d4307938e 0x288a07dc089016a 0xd042e5433fa212)) (q (w 0x444470389a7057a 0x11c32b86cf0dc2 0x93c1e58b5a870f 0x1a2447889c92196) (w 0x1c7432b83871c2e 0x1d6c11191250002 0x25dc387898088a7 0x114c3288fd1003e))) (q (q (w 0x1764636875b0446 0xe407d87650ec6 0x114e00080b51d0e 0x126467d85ff22a9) (w 0x3f4419f801f1b72 0x118e000803907d6 0x118c4b48fd1003d 0x88c0008e870072)) (q (w 0x1d8c2ec86510eb6 0x8c465644638eca 0x21fc15a83310aaa 0x3c6c3668f4721ae) (w 0xd4438e897520ee 0x8c632b80390002 0x8c470b86cd070d 0x1c743ad873b08c6))))) (q (q (q (q (w 0x17cc2fc87631d0e 0x3ee05a80fb08a6 0x8c6519801f12ed 0xe1e12384711d8d) (w 0x3c9c268852d158d 0x33fc1a880050d62 0x10bc182911288a7 0x2aa43fd91190ea2)) (q (w 0xd4400287a10f52 0x45c229446387d6 0x114e1f5846317ee 0x92451987151425) (w 0xcfe05a83d1067e 0x2602231c65d2195 0x11e64b884778e22 0x15e4231848f803e))) (q (q (w 0x1d943b180fb067e 0x1d6c1118e870072 0x114a19fc001016a 0x242c48289111236) (w 0x11d45ca84e7121e 0x38247038221048e 0x385c30886c10dc2 0x474380390eca)) (q (w 0x118e2ff875b0446 0x44c0ec8b991141 0x1ba4375915b0066 0xe1c3348ec715fa) (w 0x27ec32b8b95048e 0xfac4ba89490bfe 0xe43b184631392 0x4743871d0eca)))) (q (q (q (w 0xd920ecc75b0446 0x4fc18287a104c6 0x47430d878302d2 0x272403a81d9122a) (w 0x118c50190cb12ea 0xe438e87650ec6 0x1d6c11183511d0e 0x5a20ecc6570002)) (q (w 0x11748654263823a 0x32040ed43878ec6 0xcdc0e384471e4a 0x44c67641c78c7e) (w 0x2b4432481c704aa 0x220c18487890f56 0xfac3a88da7110a 0x271477689d4838f))) (q (q (w 0x11d427d915b038e 0x25c47768980838f 0xd1415e8bed038e 0x381c11082470682) (w 0x1b3c37286e11c12 0xe1c70b86c10dce 0x1cec3b189fb03b2 0x3a1c01c871d0eca)) (q (w 0x195c000875b0446 0x1c09541c7808e 0x1d941248e170d82 0x1d6c11180010072) (w 0x71c1e8871d124a 0x3ec05a8089067e 0xcfc0e383d108ba 0x2d404480fb0ec6)))))) (q (q (q (q (q (w 0xd747fb8e2e800f 0x2214440878916f2 0xe409283eb1066 0x57c7dc40898002) (w 0xd7a07dc0070072 0x2dbc344847b049e 0x88c1f580890d82 0x16e44e48a231d46)) (q (w 0xe4000871d01f6 0x117207dc657000e 0x3ec86580070b4a 0x71e1278ee681f7) (w 0x3ee87b80fb08b5 0x41f2044c0890741 0x88c1f580890d82 0x280c4ba80750eb6))) (q (q (w 0x167c51189c90b66 0x3ec2d780010072 0xea41a54089800e 0x11c729823d1f9a) (w 0x16bc32841d98cae 0xe2c0ec800701f6 0x1c07d85af1292 0x432c044871d016a)) (q (w 0x2fdc20240898eca 0x97c00040fb8f42 0x1d9407d80890072 0x22401c8001024a) (w 0xab40ec866281f7 0x1c741c58f89124a 0xe40af85790b7e 0x1c25580890c86)))) (q (q (q (w 0xa720ecc0fb016a 0xaf42a9832f0766 0x240436782d31816 0x442432b80471c2e) (w 0xd4438e859f128a 0x1c05a80390002 0x302c3c242498112 0x11c15e8007065e)) (q (w 0x22470b86cf016a 0xd5423a8ec684ab 0x92412a80110442 0x2d424784ab03b2) (w 0x76412480390112 0x59c32e42498956 0x1c4e389d50b3e 0x2d40ec87650956))) (q (q (w 0x1c4449041678492 0x313c131891103b3 0x2bdc1dc842d0fee 0x13c2df844d19f2) (w 0x3b7c7ca8f2900ba 0x9a410e80fd0d9e 0x1c0af82ad0566 0xe2c38e84ab0c86)) (q (w 0x59c1f58039016a 0x9243ad82230002 0x9bc11740fd8112 0x3e220b3cafb089a) (w 0x92405a838b01fa 0x2d4232808881fb 0x3f612480fd043b 0x8ec2df8cf902cd))))) (q (q (q (q (w 0x89c6428c231e52 0xe40af8afb0e02 0xe2c0448643000e 0x3e220b3c21d016a) (w 0x1d6c20e81670d9e 0x3f43b284ab06a2 0x59e00080b50716 0x1e243d584e70481)) (q (w 0xcbc5f688851a26 0x436467f8eed0e9a 0x195c70b89c50d82 0x7c4ea859f13f6) (w 0x1c744e78969138e 0x22400380b5000a 0x88c1a8803907be 0x3f40b3875b0002))) (q (q (w 0x2a445e442278eca 0x154c2ab85be845f 0x92600c84188483 0x90411782558a5e) (w 0x57c38e8657195a 0x12ac0448643000e 0xe9c05a832f0072 0x8be07e83af0762)) (q (w 0x8bc120c70f0461 0x190c05a86cd21b2 0x59c00083510072 0x1d6c044876501fa) (w 0x8bc70b8240845f 0x59c01c8643016a 0x954656422f8112 0xcbc1d88bed09ce)))) (q (q (q (w 0x287c36090d908a6 0x167c4fd86571c2e 0x260452c8a2f003e 0x3f400380b50e3a) (w 0xd443b2803902ce 0x1d6c11182270002 0x88c802822f0112 0x407e83df0eb6)) (q (w 0x28ba07ec0890072 0x1b0436b82230256 0x407d91091c2e 0x12ac04480b50072) (w 0x114a07dc0fd0eca 0xf2c1b1853111ee 0x1ff4568842d0c9e 0xc6c41988851106))) (q (q (w 0x1144229412b87d6 0x23f452c8a1f19ca 0x88a095c0750256 0x3f4000812b0856) (w 0x385c36080390eca 0x7c003859f0112 0x2d401c80fb0af2 0xcbc5f6412b8112)) (q (w 0x1b3c5778d13057a 0x113c76382430d9a 0x24cc47389c519ca 0x7c32b8e170256) (w 0x3f405a871d00ea 0x15e404480390eca 0x7e00380fb0b3e 0x1b041618d970445)))))))) (q (q (q (q (w 0x432b8e171d46 0x1c54118412b92d2 0x1d9432180b50256 0x22407e85790072) (w 0x3ec2cf801f12e2 0x17ac4ea401f800e 0x19342568f5f11ce 0x3f443d0883702d2)) (q (w 0x209409290430c12 0x88c22d82c90b3e 0x1c000821d0eb6 0x22401c876501fa) (w 0x48462c401f803e 0x3f2450040fba07e 0xe400085b30b3e 0x3f600f8089000e))) (q (q (w 0x3874095cfc91421 0x1d6c11180fd13fe 0x22405a80390002 0xd8404440fd803e) (w 0x169c50880390002 0x2ae4003801f13fe 0x1c398801f0eca 0x88c36b8b2882cf)) (q (w 0x25bc50082dd141a 0x40b385b30b3e 0x2ae407e80390112 0x1c398801f0eca) (w 0xf442d38a0c8113 0x7c2af871101fb 0x2802003c089000e 0x284200fc5b30b3e)))) (q (w 0x22600f89ff0b4e 0x28320b3cda50c91 0x242a07ec0fd0b66 0x1c4c003421d8eca) (w 0x275471d82ce8447 0x1d944e142278eca 0x8c611190ca845f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711999542),(1,2576128490155799620174094440783916),(2,1491011),(3,16711999540),(4,548888),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1121515618521759816),(17,15975150599754777567237),(18,153933305790469),(19,84634842762101855451463685),(20,959372835650076796),(23,515044718533180521813973803150),(28,16711999512),(29,99516070985848),(31,20771155043292381236157373565215408153),(32,108209191577182775023968263),(33,118209782169747),(34,1396185707164606511),(35,127008962420909),(47,29233154995240032919045565305617155745198672855044),(50,89464347903039054343880711),(51,314473343895708086082403016729),(59,475406456250574572596790485017),(68,1121515609998917704),(72,8265100717857529208985),(74,8449568162993812086929),(80,900812294652559497),(81,1144037465621446814),(82,1207024624592855044),(84,12147957884),(88,7932928714644005372054),(90,1474612),(91,389327891109150978405987316355696630562822),(92,29319919527911915526496276),(94,71938096854073946101915783),(95,712789),(103,38386002167939151762148302034351611929),(104,4612122911576070422557),(106,1121516718168203417),(107,7969952807730373795973),(108,123622995624126564679229460),(109,9187487476534352683215),(113,954831297233788957),(120,7261734054629727131314445500604486),(123,4685803661178187157829537433280644),(124,127008962437301),(125,3122248619648405979245350634697130091508588562),(126,136903761297480),(129,8322211925),(134,10330559509787341668357),(136,2398355975300804935697),(138,14647012049144898576388),(145,17613609744133712665672854680073576454),(147,1121512867729973332),(149,529902414568492223073016537113),(152,212945636025492529259076435972),(157,7674624745370176069774),(159,562985691509088278),(170,139649050722388),(171,963870386419859607),(172,1022435876964737157),(173,116561118470208),(174,3579082729298824781846),(177,31132238211059700178690070),(179,4685968444013859799102),(182,64382089111533783996244101),(183,609138741132487128346504085672),(184,436899747497435206),(185,46525130010744942251767835077227503641),(187,102266460979345),(188,1441221704109490231),(189,12953026680),(191,31435650401716857226207240),(204,1004372542402297918),(208,8301967165713808564359),(209,995397782834733202),(211,118211795820677),(213,572010485164548127),(214,7969898749689559433361),(215,10478448742390829391884),(217,93695551342177160307925014),(218,38386973832963681350393873),(219,4482952329251437458081546318782599),(220,56830176156968597781785874137180528665),(224,5829743152620454289433),(226,4462608015390717002396293422858385),(227,140203236311079),(228,1585335794821365789),(231,465552803077886752121695516220810607116306),(232,176480139878479),(235,38219787826193520468763713548881821830),(236,10603896862),(237,67405289081771194986889352),(241,7140101458947501073167453675315225),(242,1585320401457242185),(244,567040921078029975302104744073),(246,77077212143019243320066193),(256,67102504287595721525436558),(262,37782769078483210838540293),(263,402942841365862934822927186514377579749380),(266,7896075759442988073081),(269,1585336894333091871),(270,136899801382942),(271,7859218305040390627481),(273,16711999613),(274,106115153993780),(275,75264155225272405885116438),(277,136901479596056),(278,51510160965147787008143367013698682896),(279,136902620020800),(280,16711999584),(281,117571946960034927953240108),(284,125907236135081),(290,1062975419295572101),(292,981900731069595794),(293,1026915284316102788),(294,130302598029444),(296,314468205850118613582657953800),(302,463910897484767239),(304,103366241058963),(310,1540284404982276118),(313,1035927981531652233),(315,7969880755082259111988),(316,819750800968704134),(317,1035927981531660455),(318,1035923583082487942),(319,1035927981128999046),(320,1035927981531652230),(322,126457260597391),(323,31433842382079911780335624),(324,42373645526096368761749254912433406097),(330,4685968447312595968073),(331,14362288214),(332,17113776224),(333,12987079838376689066064),(337,12147720216),(341,307041168527758110209454997532),(343,1121517267924459716),(344,38387453493357689371549721),(347,3579091739246523285552),(349,38387195238940657437827097),(350,102266259734690),(353,864783497901350952),(356,15302557780),(357,136903627546777),(358,860288146155643045),(362,8449559153044570308740),(364,8449626711987857039533),(365,933445176927096136221992689695),(368,8080633274370245255325),(370,1648378493358686257),(371,139646433427509),(372,85837127677307999794470924),(373,9408879935012090527912),(375,68916741670855888661446813),(376,154489907322959),(379,869298643609600052),(381,8449478085502700003490),(382,38387453524891682856165417),(387,7896071240446439505981),(391,69218124476438668184404127),(392,12953026656),(394,100617461989529),(397,954848891298914397),(400,106115355779234),(405,257513593465923043311625748505),(412,92367299223657),(414,1265580220942393389),(417,172883549119465925126365042250046454865945),(425,9408956492909435781240),(429,3209981189347506069521),(433,7822284264151601283133),(434,1860056472474886199),(435,995348849801748511),(436,855785096552431766),(440,2892057),(442,106115288719412),(446,29319845655362830996938769),(455,905329639316308121),(456,4611978782643293831199),(457,8523368657784918974599),(460,9408969986663806894132),(462,5030646706240392600735480630411414),(465,631424986976031819071848169606),(466,869298094323564697),(474,65289410679057909711839367),(475,1121502422369738913),(477,14905446628856040955950),(480,14228095063),(486,1585336894333083677),(488,14363033724),(492,46525008308859377800759587000132247560),(497,1441220604597854239),(502,53171655395067583412431608611286155295),(506,139652204839037),(507,4612172457769041264669),(509,14093884489946221633567),(510,869299743725289634),(511,869299742987010207),(512,1148524020670759074),(513,8523265057949247488175),(515,1148524020133961878),(517,3468379737509561810952),(518,860288145685758111),(519,1148522920622260386),(520,1148522919883980959),(522,105565801275548),(525,123709756711065),(527,1585335794821480533),(528,1035950524204638342),(532,257513593465923049908695498769),(537,116561654906933),(538,123159530176565),(540,15034122336),(541,1035932929870848134),(543,572010482681241625),(546,1540300898059345987),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(554,1121531561441165465),(555,262470492295739760873408970758),(556,1585381974309847132),(558,123159530414176),(559,11953940565911115702276),(564,116558433919000),(568,1031444175261311109),(571,11274985512),(572,14228455464),(574,1867829),(576,5172559208745083154613084496306308),(578,262474421489161483201370275844),(580,1585335794821480477),(581,2398324448454548594696),(592,1035945575865450695),(594,1035941177416278150),(595,1035945575462789254),(596,1035945575865442438),(600,16711123008),(604,7969930302377963323527),(606,990909030104375495),(609,4685896380920317272089),(616,15053020595190753755202),(618,923326993851793540),(620,31133049917337438513209366),(621,932334193106534532),(624,986377388634980484),(625,65289927318511757613383732),(628,6653432566578965862610439078215684),(631,106397573658627413568462856),(633,4665370207171640728446653743300742),(634,7637807818416556556438),(636,130307430523052),(638,80273342496853),(642,1148538315932352583),(644,1441187617906696221),(646,119860593524857),(647,13422764104),(648,15237582618668124790857),(649,106115154288692),(650,123159530381408),(653,122113314269300151913193513),(659,77076954032733892203765910),(667,262472305868950137102397882384),(670,120411020501149),(674,515044718680813029445344657553),(679,7785431311701242953865),(688,75263565330339594929168412),(689,62644859323837023775130256417501683720),(690,15436906723),(701,693309293558906790051440025625),(702,115465033918158387467239511),(707,1121512867729408024),(708,77078245444445487419154622),(710,3579091739247999762454),(712,999917878962077846),(715,1013428127551529110),(744,628949409239668492462915649722),(745,12885426229),(746,136353669947512),(749,116559507857448),(754,8052963448264860111174443603304473),(759,6789122482486937526407),(768,12885598272),(778,1540281106178498585),(782,2150173131189928875084353894891550),(783,2555846082063747991168796903096350),(785,123617277219031559224901678),(789,40878142403238241188206586428999933977),(792,8412152194057900466201),(798,130857387475110),(800,1031423831812808851),(808,136904500314208),(809,7969961827575153287321),(812,8117490733720645378193),(814,15302557821),(815,1121514519010779269),(822,125356540403766),(828,29319919473868718924267537),(829,125355600879656),(831,14130701413602044862537),(833,1121531560635859097),(837,1026939476592099475),(840,9076838540037728886919),(841,1035953266943271017),(845,968358042658701436),(847,125357211492416),(853,37782769078483210838769672),(856,123622995615123215393153049),(858,1639370194458083372),(859,69218973125754596407705732),(862,9076662876560906690710),(877,4464440867097980248089),(878,9408965512752537133215),(879,8781690615065086386311),(923,9076784491345179041942),(929,139654822838458),(937,16846110911),(942,8043753304170949574789),(947,135802035544228),(950,1751936540138848260),(953,1855551772463710237),(954,609136019684333933426464112808),(955,1787965337157812228),(957,1823994134176776196),(958,1842008532686258180),(959,945855437886111891),(960,9371909852130196578344),(963,1261037035473543173),(964,3547447),(965,9408947493956987871391),(969,3350799),(970,3481873),(972,108313439338637),(973,9187509990133973196998),(974,65289853477490068022427795),(975,8043748802220925706402),(978,139654687866976),(980,3514649),(981,3547417),(982,3350811),(983,3547421),(985,31434469665955660219686920),(986,3547423),(989,3350821),(991,1031444725688344777),(996,3449129),(997,7859114703555652665491),(999,3547433),(1001,959367336615452819),(1002,1783483730447679532),(1003,549710363957796167558068674705),(1004,1819512527466643500),(1005,1842030525603495980),(1010,118761685950660),(1011,1441220604597764125),(1015,13208337187766832390185),(1016,125908377215139),(1022,3547457),(1025,3318085),(1027,1720444883556900943),(1030,3449161),(1032,3481897),(1035,14942340130748496445506),(1036,74356907868128919269482655),(1037,756685010740740136),(1038,1026900988382969956),(1039,455610297135048691024593666064),(1041,20771337592410081520240230993746149422),(1042,15302574166),(1043,15301836853),(1044,116560447381558),(1046,136900472979496),(1048,2515281262251981731508037960089628),(1049,1720444884026400823),(1050,954843394345042004),(1053,12987079838376689000521),(1054,1337638912679927846),(1055,864771401797632064),(1059,3449191),(1060,3481959),(1062,32947139744644019507281964),(1064,80273342496892),(1067,1143994578694602878),(1070,963850593599782998),(1071,819735405523927094),(1075,125909249663177),(1079,1035908187637710950),(1080,684627416702812184),(1082,3416445),(1087,1008886589873487968),(1092,725163654659670032),(1093,140203236565127),(1094,1121513417351659673),(1095,1031441425005715589),(1111,628933990896997336276363714585),(1114,477901681466873220910678270105),(1115,1335320),(1120,1121500773102297223),(1129,207994783005536658841307095046),(1133,6198831172421740118044),(1135,1026930674324283433),(1140,8449581680390435315848),(1148,125358687887446),(1153,689133764974657566),(1166,99139259480959275338375193),(1174,1031445275242807497),(1178,1121513419298078873),(1179,1031448024021803144),(1180,8412544059460740776073),(1181,1441221704109490207),(1182,1117012568181407864),(1183,31133418915280303409061913),(1185,9371954918371362455710),(1187,1585336894333091927),(1190,99135754568056224505602065),(1191,12130544221903226470881691335905116169),(1194,544992733879058492),(1198,1121518367436087446),(1200,1013428127148531847),(1201,436896997912944662),(1206,9150409303414520447096),(1229,15089828501747556081668),(1234,1585320401323089951),(1235,8707894651365021622478),(1243,968375087236694163),(1247,75264118773201901591314632),(1256,9076653868811761819798),(1263,572008833883758614),(1265,8449473578054647619740),(1266,1031445275242733721),(1267,572004986129932319),(1270,120960709206169),(1272,136903627563161),(1274,1116972980930379896),(1277,127008962699471),(1284,29319845718411576177057817),(1293,1585320400853246025),(1300,7181353014),(1307,175934678769724),(1312,1396151622303997977),(1313,14905541226988472623148),(1323,193529013477473),(1326,9371914350785645805694),(1331,1441187618913443871),(1332,1540287703718486089),(1335,7969862735736215904406),(1337,1720444883153903647),(1338,3579060201952221798408),(1340,869298094323679385),(1343,3383639),(1344,2810185),(1348,3383607),(1349,2547993),(1350,154485544902678),(1351,279253415144636436),(1353,3800452665380647936007),(1355,66498963579883554308505740),(1356,3468379737509561810964),(1359,188579062997086),(1360,3468379737512246435871),(1361,9408839395470833500310),(1363,69824827285535),(1364,3383679),(1367,4685896380920115945503),(1369,972894631594893445),(1370,1031445275444158597),(1371,69218862422775455957721223),(1372,8006751685094735937600),(1373,123158255353952),(1374,977347095474798616),(1376,7674552683927042113669),(1377,15033376864),(1379,4685968444013859700798),(1380,833250051756556328),(1381,40877614983828106289944744062851145801),(1382,9408668240540568117398),(1383,436900847076171846),(1384,3514721),(1385,2892097),(1388,4612122915425703157785),(1389,8191327264457543114887),(1390,1720444882952658999),(1391,2535563670948496279326200072478766),(1392,1445712109395959849),(1394,572004985794191385),(1395,135802304004277),(1397,17046683769),(1400,262470492037476332793191841836),(1401,77078245372370848803291298),(1402,1031441426146336915),(1403,103366442524819),(1404,7933005284632488460420),(1407,1013428676904665224),(1409,1040457421158785193),(1412,977365239832690760),(1413,74356907868128918866485383),(1414,972894631259349149),(1418,3383655),(1419,9408663735840623763606),(1420,572004985794428959),(1423,436900847076171798),(1424,1121531561642467481),(1426,12214255669),(1430,136903559987286),(1431,13209454081026391023695),(1433,22065294554938933353062422),(1434,9076816019291618295955),(1439,136899399237656),(1440,8781681617762845589669),(1442,136903425769556),(1443,125354527137816),(1444,1441187618913329169),(1445,9187433413538822389784),(1446,1121498015665127448),(1447,10200981528),(1448,1396185707835744294),(1449,226503757905980),(1450,136903425425472),(1451,7121289990348647751840),(1452,292768064666525734),(1453,571992890830938150),(1454,6004316231099598000573751083728900),(1457,5172623584951930333818784113606856),(1458,1031448573777617060),(1460,7084410013000513503388),(1462,101167352160420),(1464,62870636653085369849487502),(1465,16711139381),(1467,1540314094212227159),(1468,3449175),(1469,3137879),(1470,1441221704109391903),(1473,31435650392705809278091272),(1474,31435650401713008532832264),(1476,3137847),(1477,210560637919270),(1480,1540300898059345990),(1481,6789217068525882196125),(1483,136903627808952),(1484,2398355975300804952081),(1486,1396172513696210991),(1487,1441221704109449264),(1488,194072325898302),(1489,4056937533445579175781841553637508),(1490,5152281742740121736583994464714894),(1491,9187509997278986576008),(1492,9076626847213997514902),(1493,1031424932129742981),(1494,15089733919008555704326),(1495,68916889154720540321357977),(1496,572010485164466207),(1497,4685909894468985085983),(1498,38385793097212930845515784),(1499,3514711),(1500,163279154610184),(1501,89464347903039054343880729),(1504,116558433525784),(1505,116558434115608),(1506,188570405363750),(1507,3579091739246523301948),(1510,16710631477),(1511,77078282337941328869294242),(1512,8117414157133750182035),(1513,3579091736498750930966),(1514,31435023117833409453539336),(1516,3514697),(1517,7674633752569565028488),(1518,257515709381291302889053274120),(1520,153941761531912),(1521,193528073035868),(1522,7674638256168252850309),(1523,549700692145365843257385468049),(1524,1261030437330010129),(1525,1585335794821341257),(1526,9076816018191838306482),(1530,4464580488032411901977),(1531,1261048030589820950),(1532,8449437548707872874653),(1534,136901480063140),(1535,4685936901222000156713),(1536,139654687866944),(1538,99135717629532080812924953),(1539,14610298737421724516418),(1541,851279847053607069),(1542,963857191877664901),(1544,9371594577066536345673),(1546,16711139452),(1547,75566055071195379098968221),(1548,1148538315798208669),(1549,1585320400450560031),(1551,62870636590033324993511560),(1552,7379454324941129851014),(1553,101167217918125),(1554,14362001461),(1556,8523409190731657134287),(1557,391851652166107144),(1558,1860056469454905382),(1559,2287643984011888607240),(1560,8117414157133615865989),(1561,1121499673590669476),(1563,756683907134595081),(1564,3579082725447514095624),(1565,1121500773102297238),(1566,93695551328666361425813529),(1567,3394583752915957219336),(1571,9150553435095270719608),(1572,77078245480485829578571935),(1573,1031448573777313925),(1574,1261038134985170951),(1575,3449113),(1576,2629913),(1578,11437274089914821238809),(1579,572010485164728390),(1580,1002816059322052934992117514246),(1582,1121531561441304760),(1584,69219342092158518741434525),(1585,314470321470415540720478142508),(1591,1720444884026662999),(1592,77075699505508196780597405),(1593,572004985794191382),(1595,9076811516241478590614),(1597,1035937873579024425),(1599,1736825),(1602,124806919266468),(1607,13422362677),(1609,5030552625516973389041000359534712),(1610,1031425481885761669),(1612,1261030437329993745),(1614,16643981365),(1616,120411020501188),(1617,77078171616918101954863224),(1618,8117414159882596360325),(1623,8265114239653071323292),(1625,9187451426842921394329),(1626,819740898450972726),(1627,1035913683047817277),(1628,900805692213436477),(1629,9076622342513583448217),(1631,8486322015906839584791),(1632,7896021713497137275014),(1633,1720444882482872351),(1634,125355601207437),(1635,118211795779737),(1637,89464311009554755215458329),(1639,116010826244260),(1640,17614238573113873849913672600012554271),(1642,1867897),(1644,8117540287060575830148),(1647,125908511531209),(1649,74356059178275094828253334),(1651,9150454357554480742416),(1652,14647012062339038109700),(1653,1720444883154198590),(1655,1261030437598470149),(1656,1148538315999994054),(1657,1585320401323122719),(1658,1072087508416986776079123554312),(1659,986406527840805011),(1660,968373436358566035),(1661,572010485298987070),(1662,1265545583842869270),(1663,572010485097603134),(1664,1396149973036507155),(1665,9408812373322977894601),(1666,1585336894333083733),(1671,9150589481488032718968),(1672,14942159953224739758086),(1674,1724912745834659862),(1675,136903627808964),(1676,7969961830873688367239),(1677,9076667383459068944534),(1679,869283249304879120),(1681,8301967182756440096913),(1682,3088737),(1684,9408965508355497582782),(1685,9150553421901131186296),(1686,210015244132399),(1687,1720444882952527919),(1688,74960485212607560323203224),(1690,1040453574143418569),(1691,106115490046133),(1692,1860056469454905366),(1693,1747456585514975276),(1694,968374535333118076),(1695,7859218307238809895077),(1696,1585320401457192977),(1697,869298644079050780),(1699,8032705751221024315005589015511069),(1700,168797668150216573936684183442075429158916),(1701,210015244607582),(1704,10551960975468025602070),(1705,120960709206212),(1706,68916889267328125742186696),(1708,1720568580225638479),(1710,207993875794555024665588318212),(1711,108312969494662),(1713,10920940888539839766533),(1714,4685864846374794895368),(1717,7932969250889076744342),(1718,11806479192864413949969),(1719,7932955736241568268447),(1720,8265123248502197600412),(1722,7637744768021773295756),(1724,269902968788186869195566759980),(1726,7969898764533436194949),(1727,194065480204296),(1728,6198822165229935296552),(1729,14905446628855839596585),(1731,981902380337037398),(1733,125907840303268),(1735,9408947493957323702462),(1736,9150287690829337731133),(1737,136354743689336),(1738,16644866168),(1739,572017630178148407),(1740,9076798001594171441302),(1741,572008834085142588),(1742,62644859323837023775130256417501814809),(1743,16644833376),(1744,1860056471401144375),(1745,2398355985746165399560),(1747,4685968442362645954608),(1748,118761551708253),(1749,227053312335894),(1750,6198754580444501057576),(1751,257520847316015645218132074504),(1752,136352394887288),(1753,106115154485405),(1755,74357461319984127709347991),(1756,981897982156013608),(1757,1117012568382709880),(1759,4685909874125201203225),(1761,8412688192243150422148),(1763,67708000291632357177393288),(1764,123314344747336099095494722),(1765,3800466180031243804745),(1766,972888033719361671),(1767,1144001175092994143),(1768,89464348038143194538647559),(1769,15301640277),(1772,8191327264458147291289),(1773,12101951378659562012680),(1775,4685936917165254303791),(1776,572010483352567839),(1779,122408425186410819356295234),(1780,119688342092277903713206338),(1781,4990042280206309504225034221305990),(1783,136903963369685),(1786,972878685320454279),(1787,1540278906014343187),(1788,5054687129612434219030),(1790,62870636653085369849487496),(1791,120960977641668),(1792,125909249466541),(1793,12618036865012607426579),(1794,1585320400987488287),(1795,129757876101284),(1796,129757876101316),(1798,6752265023136403062824),(1799,9076770979996407218326),(1800,995412629462950021),(1802,6004063715513162776193889242218504),(1803,1121527164602982497),(1809,123709488275613),(1810,227054990180374),(1811,1035925232349929606),(1812,609126650177158998776142250116),(1814,563003285842878486),(1815,1540278906014588953),(1817,7932955736241568268438),(1820,887312493034512518),(1823,7969880750134456926341),(1824,4685909894467978453023),(1825,8264857501485405077600),(1827,1013430876733325465),(1828,2031683),(1829,990910679573143685),(1831,1148544913740783817),(1832,68009715161149554038136982),(1834,3579091739247999639577),(1836,7969862735736350122134),(1839,136903493345433),(1841,1031445275242807429),(1842,1031443076219551945),(1847,9076770979996205965462),(1849,999917878961578119),(1851,118761551708365),(1854,292768064666525718),(1855,1441187619047546897),(1856,74357719596934553090506952),(1857,1031448024223228109),(1860,8191327264457945718919),(1861,8191327264457945768071),(1862,1121518367436087431),(1863,28412155085388391460806675),(1864,140203236565190),(1865,7563957791726800871560),(1866,9408965501757622247605),(1868,74357461301979076927676551),(1871,1144037465621446861),(1872,564565947324812474809859645590),(1874,1261048029516054545),(1877,3800421132487614603286),(1878,14093884482798926438455),(1879,11437553330685045162015),(1880,74357129229057803783684231),(1882,972891332455989384),(1885,1540282755445891091),(1886,1040457422433755271),(1888,968373436022988947),(1889,120960776315027),(1894,1035941177416278183),(1896,9408807852129016660127),(1897,65289853509024612403519621),(1898,125906363785385),(1899,124809335447748),(1901,77075699519013497903227025),(1902,1540287703248609302),(1904,118761551593619),(1906,9408695262138332397718),(1908,58488567378209363114513462012817031212),(1909,140203236565158),(1912,959366236768223379),(1913,1013428127954034847),(1914,1261055726500126728),(1922,10773348927599706152964),(1924,193520556818509),(1927,977398225181523992),(1928,1121515609998917656),(1929,1010265461440143036158426333250),(1930,1144031963700273247),(1931,900799098633592913),(1933,1008926177124515936),(1936,436899747228540953),(1945,65288783381672462371553334),(1946,77078245444448234050519202),(1947,1400655222267109407),(1948,8264965591174996852832),(1950,1022421581635739802),(1951,53171269930242354252782666467992838150),(1954,65289853418943272866545817),(1955,1108016365720846471),(1956,118211795779677),(1959,1396172513494884393),(1960,8080633258977015341196),(1961,136903627710648),(1962,89464975227449398050234376),(1964,611611296037914189755713912985),(1965,14905446628856175190060),(1966,119860593524860),(1971,1697904892972556313),(1972,1035937873780482153),(1973,972878685320454167),(1974,1035945575865442455),(1975,314467903397401870129397424169),(1977,69218862224589580804358277),(1980,15089914069593136472110),(1982,1860043277261791305),(1986,8449478080004202184840),(1991,8302007711856162234521),(1992,9150409306713055330424),(1993,9372053976120137523350),(1995,125907840344228),(1996,75264044945690460454854788),(1997,9150301217023463555192),(1998,1108012517094187174),(1999,31435871731111196889497625),(2000,436899747228540950),(2002,436899747228737567),(2003,9150598493085333971064),(2004,9150346253019401756792),(2005,9408956492908697215096),(2006,9150337241971252297848),(2007,5152281742740121750094793346826382),(2008,4685936918816333946953),(2009,2031701),(2010,9076811514592278274198),(2013,6789217066326187851933),(2015,136899398729752),(2017,4464580491881843449881),(2018,154485075001366),(2020,4685909891719199383577),(2023,572010485164728342),(2024,4685909894469454848025),(2025,69521204585161854402232454),(2026,9076870067985174896847),(2028,1040457422299537541),(2029,135805055565988),(2030,824242854582845526),(2033,170435509936150),(2034,824246153117728892),(2035,1441187619047710765),(2037,1116972980930379901),(2039,1261055726500126740),(2040,53198602834803988945272968),(2041,9187334333254019047577),(2042,99135754568056224505733137),(2044,983009019209995691254937231378),(2046,6862963503626974257287),(2047,9150296695277598728215),(2048,1031448572972146821),(2049,69219231389185426411004063),(2050,4685909891718998056985),(2051,549700692145365843807275499662),(2053,77077249176143169047486504),(2054,2576128490155799620174094575067180),(2055,1261055727171215367),(2057,3210026233039891406868),(2058,7674777890300112208007),(2059,7859249834636969451655),(2061,84632482123891095309066262),(2065,124809201172684),(2066,8032705751221024314995693410861085),(2067,125359358738485),(2068,423386195406520339),(2069,3579060207449779937300),(2070,544992731194359816),(2071,544975689837912084),(2073,67103020796430335752716433),(2075,1040457422299799716),(2078,467994533489602041545992814728),(2079,14905446628856040898589),(2081,15237582615368918556697),(2083,1860056471602651158),(2084,1265581320789745686),(2085,1031444175731146949),(2087,423386198627786759),(2092,1540300897656692758),(2095,1182066095518136491166674976204231094898638893),(2098,1589827299619561545),(2099,1265568126448885833),(2100,1860034479222349855),(2101,9150485859658302169097),(2102,711652309847171095),(2106,31435871731111196889522201),(2108,38386604798997516188327944),(2109,5571380628855558709256),(2110,71939609054679745840750600),(2111,1265581318641999894),(2113,3800421132487614603289),(2114,2150158270771006118245676664365097),(2116,122113314174702019078856733),(2117,1585320400316342301),(2118,1441221704109383721),(2119,4219253766397522424581977686638737),(2120,990909030104375429),(2125,9150598491986426708088),(2127,62871669679760696973426833),(2128,1062976519612522641),(2129,446467747392665424327541270107945043017732),(2131,42207532655818064186526380050776989832),(2135,11990775497364351410180),(2137,2150098845719558013830939430526982),(2138,972891882211803271),(2139,119860794826885),(2140,99135754459968181027012613),(2141,15237582609869884022809),(2142,8707894651364685815941),(2145,21103644591356310488466182758950354988),(2146,74960153112659740337406072),(2147,9371765736939972976680),(2149,16711123040),(2150,9076811516241478590662),(2151,16710893621),(2153,14227767349),(2154,4990042280206309504225031536951430),(2157,137455463973027),(2158,74356280566225577106915463),(2160,9076811512392852299977),(2162,6715326495144419672197),(2165,571992890830938134),(2166,864795043847962779),(2167,995401083450130587),(2168,1010196854899879905402200621122),(2170,80273342496889),(2172,4686035998006323879967),(2173,31435650401709160040374280),(2174,1121531561642483893),(2176,12618144960200965808201),(2177,693320777726945331011150618632),(2183,1335417),(2186,1035942826683719814),(2187,106115020120217),(2188,1720444884026351671),(2189,9076770979995400216723),(2190,12349366324),(2191,1031445275377049733),(2192,4611978786491718869014),(2194,123160135065756),(2195,117112082825309),(2198,2150158270771006149771421596925961),(2199,10201538584),(2201,7895967656007152246870),(2202,36266631649398491095385318849015126654392035491844),(2203,127008962281581),(2204,5152321366493966170438770516803726),(2206,1121517267991568568),(2207,11806488200064608313361),(2208,14130777965446639697951),(2210,8523427206229543993549),(2211,571997517233665424539738456211),(2212,8191322758108935544991),(2213,14647043593583743614985),(2214,544992736026787920),(2215,1031443076353794181),(2216,9408879935014238273736),(2218,1121518367436087494),(2220,609124836751527081486377599138),(2222,1121498020362649624),(2224,206716306792489),(2226,954843394345042045),(2227,8265109703064537825376),(2231,14228095029),(2233,9187586539781088518294),(2240,9408965512754550784190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269a111c223145d 0x3af442886e101ee 0x195c7ec8e1713f6 0xd443b2839712be) (w 0x1cec003833b0002 0xe40af871d0b3e 0x3dc413800681ef 0x3dc8b7800681ef)) (q (w 0x88c11880070e26 0x49411390ca81ef 0x1c4c000803901ee 0xe2c05a4001800e) (w 0x15640a38592800f 0x3de1f591208073 0x88e53f8aa90af9 0x1ada113c3e10465))) (q (q (w 0x153c5908fd3001a 0x16ec00085730dea 0x25c44938af508ce 0x13cc1b542318af2) (w 0x38342068c21014e 0x2ff435e8c230296 0x8ce3908001124e 0x9060fa8db3065a)) (q (w 0x36ba12ac17717c9 0x260212fc891186e 0xf5c05a42638e26 0xa761d6874284df) (w 0x4382159d04b0add 0xd1a167c71f0aa2 0x2d2169c24307aa 0x4f472c42dd9e8a)))) (q (q (q (w 0xcfe31c900a866f 0x15ca1a0c3490169 0x123432943558df6 0x3a45f2809e86bf) (w 0x384027911486c3 0x38614280ab16e2 0xd86142911506c1 0xe1e6188bd11035)) (q (w 0x2da16dc61105b5 0x452c08a81651aa2 0x7ba05bc06b00c6 0x13c02b80e914ae) (w 0x3d446aa41158176 0x29c6a9911f08de 0x10c21c5c1f51c22 0xc2e774830b077e))) (q (q (w 0x4560fa811506c1 0x24141b0c93b1059 0x10c41ef8301022a 0x57c185905f085a) (w 0x4255876512d2 0x22442f588e10bc6 0x14b440b87e10a6a 0x17744bd85e712d6)) (q (w 0x176c2a88e76822b 0xc2c2cf85da8617 0x16cc586430b9302 0x17476d8c1e8743) (w 0xfc4c189050816 0x249c4b581250576 0x25a405a800112f2 0xd821d3c8e10eca))))) (q (q (q (q (w 0x9041a489050772 0xe9c4b3837b065a 0x11fc6a08891015a 0x238429583a112de) (w 0x44bc84890c9a 0x1d944b4815f016a 0x1c848b940ad92e6 0x1d94089812512ce)) (q (w 0x29fc75d81ce86c3 0x2b442088370f56 0x139c1b08e2d12f6 0x25cc0008979016a) (w 0x73e3ad8780815b 0x2b61858981015a 0x16dc73b86f51641 0x2d405683a79172))) (q (q (w 0xe9e1d380b4815b 0x238407f84850b01 0x25e471684e712f6 0xc2c4b989810002) (w 0x258c701912c8753 0x941d483a112de 0xd84716816502d2 0x1fdc53f8c4f074e)) (q (w 0x25ac05a80ad0fe6 0x25cc273898112f6 0x2b600089790616 0x7920b8c5dd02e1) (w 0x1c4c056430b8c0e 0x1c8435e40ad9302 0x3e847d2811312ce 0x2b423c43a18eca)))) (q (q (q (w 0xe9e61d80b4815b 0xea626e862d16c5 0x3dc1d6cb210169 0x25746ec811312ce) (w 0x167c38f876512d2 0x36b45d940f78aa2 0x241440d89671582 0x149409b81410286)) (q (w 0x35c473780db0c6a 0x260407b85c91b72 0x167c056871f0c86 0x11e46f785d90aa2) (w 0x36e4b7875b1306 0x3de2e486351b71 0x371c4bb869504bd 0x206c2398033006e))) (q (q (w 0x3a344df8113028e 0x6ac48280f712ba 0x25e44b780db1172 0x190c3b289690002) (w 0x176468b844f015a 0x1d6c4c184791bde 0x36c66f867a81b7 0x2d206dc98108f2)) (q (w 0x1e6c33d40f78662 0x36e428b851d1302 0x25ba0a3c0ad0b92 0x97e00089791b96) (w 0x36c4b985d9028e 0x16dc89e41478bfe 0x2412198c7311592 0xaec01f89830c72)))))) (q (q (q (q (q (w 0x17ac89e837b12ce 0x15c42a98b1f1b72 0x25e43b2896912d6 0x22e41b085ff0002) (w 0x16a1d7c0b50662 0xe1c08a81dd03c2 0x9ec6058b9d0386 0x7d41208bdb12ce)) (q (w 0x25a40008979124e 0x25bc45c85ff0eca 0x45629585eb11c2 0x45448280b707d9) (w 0x1eac3da88370e72 0x29fc3c987fd0f12 0x14d402e8c37105e 0x102c2c184d1180e))) (q (q (w 0x11fc4b185e717a6 0xebc2d9896f04be 0xcc445c83611c5a 0x25a44bd896b016a) (w 0x17fc00089790eca 0x2b44c081470e26 0x2d3205bc0db12e6 0x45656c83a11f4a)) (q (w 0x2de4c080b70bb5 0x45605a85e30229 0x97c1188f5918b9 0x1cc456483310bb2) (w 0x4544b880b50c16 0xee458c882c822b 0x259c1bd832d0692 0x22e479085eb007e)))) (q (q (q (w 0x25a44b580b5022a 0x45648287130eca 0x8ca0a3cf7d16a5 0x30dc1bd832d03ea) (w 0x1e04261840b12ce 0x11fc3b289691306 0x25cc000897912de 0xd840eec75b1172)) (q (w 0x1c4c05a83311172 0x176406d8973022a 0x178c4b885eb11c2 0x28dc1b941e19302) (w 0xac444289670ffa 0x12c02688b918de 0x14a426690170d82 0x12443ad85391306))) (q (q (w 0x1bd43818db90192 0x15c429e8ec31036 0x25a40f085b31c96 0x2dc08a80ad0eca) (w 0x23842ec80db12e6 0x26042f189710bd6 0x259c15d882c815b 0x25e42d9913d06f6)) (q (w 0xcc445c80b50002 0x17643b28969078a 0xd840ee85e312e2 0xf1405a83311172) (w 0x4543b28969015a 0x23842ec80db12e6 0x26042f189710bd6 0x61406b8d80815b))))) (q (q (q (q (w 0x1c4c05a8ac90316 0x25c40e588db0b6e 0x2c7a05bc1a50e62 0x3261b08973039e) (w 0x2dc45c8263016a 0x36c4b9811508ee 0x25ca05bc0ad1302 0x3fcc86340c98192)) (q (w 0x366c3b2896907be 0x1d944b489830f02 0x2d406488b90eb6 0xb0c3898973022a) (w 0x260406d80ad016e 0x1a645fa40ad8eca 0xe1405a40b788fe 0x2dc40ef81c48193))) (q (q (w 0x2d206bc3ff063e 0x8d405a40db87b6 0x7161c680b4822b 0x2d20e7c3470169) (w 0xdec05a41dd8696 0x7861e780b483bf 0x2d2118c3d50169 0xd3c05a4233869a)) (q (w 0x9061c180b4846b 0x2d212fc3890169 0xddc05a423b8476 0x9ee1bc80b484c7) (w 0x2d2158c32d0169 0xf4c05a42c3865e 0x8f611e80b4863f 0x2d2121c2430169)))) (q (q (q (w 0xcec1cb4247848e 0xcbe1a280b4865b 0x2d2198cc330169 0x2e9c05a43459752) (w 0xd2660580b4868f 0x2d21a5cbfd0169 0x308c05a434d880e 0xd865b480b4869f)) (q (w 0x2d21bbcc850169 0x330405a437999f2 0xe0e4f180b486f7 0x2d21c2c9390169) (w 0x35ac05a43879a36 0xe3669880b48713 0x2d21cbcd370169 0x350c05a43a18f3a))) (q (q (w 0xec65c980b4875f 0x2d21d9c8c10169 0x2fe405a43cf8ac2 0xf5671c80b487a7) (w 0x2d21ebcec10169 0x3a8405a43db992a 0x101e3bf80b4880b 0xb5220ccef10169)) (q (w 0x3b5405a42d58676 0x10ae5b680b4883b 0x2d2228c6410169 0x223405a44539db6) (w 0x24604880b488b7 0x2d210fc21f0169 0x2eac05a44638eea 0x11be4e880b488cb))))))) (q (q (q (q (q (q (w 0x2d223acbaf0169 0x3e4c05a4477962e 0x12167c280b488f3 0x2d2247cb030169) (w 0x2bdc05a449798e2 0x128e57380b4893f 0x2d2261cfbb0169 0x328c05a44cb8ece)) (q (w 0x139680080b489bf 0x2d2273ca790169 0x42f405a44f39eb2 0x140688180b489ff) (w 0x2d2283c88f0169 0xe9405a450ba22e 0xb2e16580b4874b 0x2d228bce950169))) (q (q (w 0xbec05a40f981f2 0x147e35e80b485f7 0x2d2291ccbb0169 0x380405a42d985b2) (w 0x14be8ac80b48a4b 0x2d2058c0b10169 0xec05a40a98152 0x7a619d81e88077)) (q (w 0x2d2299cccf0169 0xedc05a4315862a 0x150e87e80b4876f 0x2d2151c2a30169) (w 0xc3c05a4215842a 0x98613080b4861f 0x1ada0b6c16d0169 0xa405a433b8676)))) (q (q (q (w 0x11e02380b48053 0x2d2144c2890169 0x450b40b585a6 0x51442e42d3943a) (w 0xb0c38245598296 0xc7c119455b8e7e 0x173c0cf455d8586 0x166c2a882b2833f)) (q (w 0x15162a282f68567 0x19aa2b0cb150fdd 0x35d45d1456b86ee 0xf7449e831703fa) (w 0x6440cd82bd0166 0x256c7cd84070756 0x11b42b480b393ea 0x381c70486df048e))) (q (q (w 0x1d2c3598a4f0d82 0x29fc554874514d2 0xa6c41c883710ea 0x1d8418b8a630c12) (w 0x244187823105ee 0x1c3c522895b0192 0x1c4c55e8f0f0c86 0x1c4450e88d50b6a)) (q (w 0x3ab4531419b8772 0xa6e07c89b905d6 0x44c53184771371 0x3b745c887ef049e) (w 0x293c23f869d0cfa 0x2914389897f0536 0x97c1c1429b8e1e 0x29fc58a8aa90536))))) (q (q (q (q (w 0x274c20a864f106e 0x291447d85eb0336 0x2af450e8f0f0e1e 0x66e388871311aa) (w 0x29fc41b84890075 0x1c946cc403b9472 0xbae1df86228537 0x7b614481ed0691)) (q (w 0xa262a8859d1a05 0x326408882f12019 0x17a42ef83c70352 0x29fc62785e48223) (w 0x290a0d4c7f30fee 0x301c0d4842d0a12 0x17a42ef8609102e 0x1ddc68890288353))) (q (q (w 0xf9452187d5201e 0x10b4284908d19de 0x18240d481d105e2 0x74607f90288353) (w 0x1eac420848914c1 0xc3e0e889f31ff2 0x1e3c05282e90fa9 0x14246b68cef0606)) (q (w 0x25fc15b8bc7061e 0x1eac3fe8a5508de 0x21d43a288410f5e 0x15fc08983cb1072) (w 0x1c9c244883714fe 0x1c4c72a89b9082e 0x3c8448f8a61014b 0x15442d1857085d3)))) (q (q (q (w 0xeae3868c9c8707 0xb3c5308cdf1b25 0xe0c2fa85f1003a 0x2bfa167ccdf19aa) (w 0x165c16781530096 0x438439685a3091a 0x2acc26d41538aa2 0x258488783c78aa2)) (q (w 0x256c2d182cf02a6 0x168c0a98961078e 0xf1a0a9c763059e 0x54c0af8e89116e) (w 0x54e16785a30c4a 0x1d8c0a9850d2135 0x54e1c185f10bea 0xb3e2f685c70c39))) (q (q (w 0x1cca128c30904a1 0x3c2460343838d32 0x26ea1e3c10b0eee 0x28ec4908a2f1de6) (w 0x1c340144407943e 0xc4618889d48053 0x19ba237c0f90c61 0x1d945164477847a)) (q (w 0x14363b18a22891b 0xd1a2b4c7631459 0x28b438984512266 0x15ce3888f10868f) (w 0x57c1a386f30e76 0x28bc47c8a2d072a 0x15f63ad8a2c868f 0x2b441d6841f1e21)))))) (q (q (q (q (q (w 0x271c1f8874f1106 0x72c78a815f076e 0x15a4511857d1462 0x28b43908c25145e) (w 0x227c1028306876f 0x12344e3913f16b6 0x95c53988850ffa 0x15f451883b7135a)) (q (w 0x28b40008a27145e 0xd1c4b985691446 0x25143898522876f 0xedc4898a2d0e42) (w 0x289c5ff8b2c883f 0x26b451683070002 0xd1c4b981f3083e 0xedc48981fd138e))) (q (q (w 0x142486143b7945e 0x44e220fc42d211a 0x35d429f80c50daa 0x2742538d8702ee) (w 0xd242fc81bd02da 0x62c6fa875b063e 0xb7429e913d030a 0x57c4a28a111e22)) (q (w 0xedc1a385690002 0x30943888a2d038a 0xeb20b6c4ab145e 0x28b40af87210ae6) (w 0x26b20deca2f184a 0x15f451881bd17fe 0x4513816d060e 0x10941a38973145a)))) (q (q (q (w 0x95c68a416d945e 0x240c4d683f114e6 0x35f451881131fba 0x2804584857d030a) (w 0x288c0008a2702da 0xedc1a389730ad2 0x5b65168c25038a 0x5b60b6848d138d)) (q (w 0x3dc3e541bd852e 0xd1e383816c85bb 0x23a21a1c6a50685 0x2bd43f8854f0b6a) (w 0x123627b85fc876f 0xedc27b85390491 0x39944f28af50aa6 0x1efc2fe43b78b6a))) (q (q (w 0x119c26284f70a92 0x23c0f48e64894f 0x1d8c89241e988ce 0x337c1d580010952) (w 0x24dc2fe43ab894e 0xcec37f808310ce 0xeac0068ca11cca 0xcee233857708ce)) (q (w 0x219c0418eb50031 0x1bfc2a982d50896 0x1fc42b78ab51d86 0x14e455b43ab88ce) (w 0x155412482d50896 0x12e216ac4670fe2 0x199a253c0190a72 0xb5473244b98dd2))))) (q (q (q (q (w 0xcec1d585f90be6 0xb540f4875c85ab 0x119c19d83ab0be6 0x129c27284da83d3) (w 0x399429e86ff0492 0x7a477087f1161a 0x15242fe42d588ce 0x135422584c50ade)) (q (w 0x119c77087f10892 0x150485a42d585aa 0x564272433b894e 0x119c19d82d482b3) (w 0xce20acc1e902b2 0xb568a681e98e0e 0x56219dc7071375 0x112c89341598f7e))) (q (q (w 0x150485b8019003a 0xb542ec8dff0a72 0xb5629584670fe2 0xb5438686e908ed) (w 0x154c12442d588ce 0xb5456143ab8aaa 0x2b0a16ac1590b5a 0x4052224c1590b5a)) (q (w 0x129e26d84778106 0x312221ec43d06d5 0x12c1b944c58dc2 0xaf21b9c4c9009a) (w 0x18e4294878b0196 0x15c86e44d58da2 0x1aec121866e89ef 0x9d613a8f9c8a93)))) (q (q (q (w 0x182438383391f85 0x153e1db8449225e 0x154e0ac859d052d 0x5642ce854f052d) (w 0x275412082148a9f 0x1c342478a510576 0x153c2a9870711ae 0x5642ce83b708ce)) (q (w 0x10448c0448f8892 0xcfe4c18905067e 0x1c1c19c802900ed 0xa622483b7225e) (w 0x154a03bc6f31b1d 0x1c1c49040298052 0x10648778ed68a9f 0x23c26d870d04c2))) (q (q (w 0x10843b081570992 0xedc3f880770c72 0x8e41a881590b3a 0xb5401484770cae) (w 0x332047c6d108ce 0x11dc04a852905f2 0x564260875708ce 0x1fc420886d105aa)) (q (w 0x25623380290472 0x10ec04a86eb0541 0xd4416a8477011e 0x119c33786570052) (w 0x28242ec8ed6811f 0x10442a7912f012b 0xd9c76b40cd87be 0x153c224855308ce)))))))) (q (q (q (q (q (q (q (w 0x19bc0479023098a 0x33437c86f31f2e 0x112401482390aa6 0x23e3f88467076e) (w 0x23c066c70d0479 0x23e2478aeb0052 0x23c01480cd16c9 0x1dac1fe843c8053)) (q (w 0x1bbc37987011c4e 0xa419d408f8cce 0x1ccc6928946819b 0x17643838a2f0672) (w 0x1674066841d15d6 0x55e38681590892 0x1f4c26a84f710a1 0x17f438389211eba))) (q (q (w 0x16b428b84e50b9a 0x103c15881590ace 0x1c9c3f884670a92 0x1ae416a81570e1a) (w 0x17fc0dd81ec8473 0x22b426286490bfa 0x43bc3a28b491242 0x198419f838d0772)) (q (w 0x16b44d282390df2 0x21b43fe87270e8e 0x21ac568886310ea 0x103c2d98225052e) (w 0x55c20e87f10a92 0x167422485d90e1a 0x1acc23383b702b2 0x1c1c4ea41ed8d72)))) (q (q (q (w 0x7b6386822503da 0x17e42f986dd2045 0x3c211cc6f9092e 0x19247f285ff0af6) (w 0xce452889a51242 0x19bc123870711ae 0x2c54568829703da 0x21b4430886b0f56)) (q (w 0x119c2a4840f0bb2 0x10742ce80f90fe2 0x55c224870d076e 0x1cca078c15905aa) (w 0x1c3420e80f103d2 0x1da014c0290676 0xdca078c4210da2 0x3c4254415789ee))) (q (q (w 0x7a678a874e81e3 0x22b447e81110351 0x28bc52c898113aa 0x1b04383816711ae) (w 0x2bc10b8529152e 0x3c54051807d0092 0x103c20684c902aa 0x55c2488e4907be)) (q (w 0x1bd42aa83ab0896 0x10745b2886709ca 0x157c76b892d1bfe 0x16b42d983b70fe2) (w 0x1524014844905aa 0x1c34158822508ce 0xa60ac859d019a 0x103c20681e902a9))))) (q (q (q (q (w 0x2b9448f40a387be 0x10345318ab9015f 0x1fc40ab840f07fa 0x15242af84ab157a) (w 0xa451684671fb6 0x1c040ac85b30b3a 0x25448f40cd96ca 0xf7c7e48a630822)) (q (w 0x298c78a89de812b 0x2544e9840107fe 0x16b451c87f107be 0x26e409284670a92) (w 0x2af42ce85b3145a 0x157c25581590052 0x59e04184848223 0x394074820b0499))) (q (q (w 0xca403e84c900a6 0x25fc12b835b1156 0x12ac55e87f102ce 0x19bc2ce8a2d0abe) (w 0x3481b8a4f08ce 0xa40ac85b31372 0xfe2f5803e80a7 0x131423d891f02ba)) (q (w 0x129c04180190992 0x3f24531856b0736 0x49408880531572 0x5400680cd1372) (w 0x12ac55e83b70fe2 0x16b451c89f30abe 0x16742d98029145a 0x19bc7cb8fdb02b2)))) (q (q (q (w 0x365b286f908ce 0x3c426284d51279 0x2547908a63123e 0x449c37c8a2d1f92) (w 0x269448f40538dfe 0x21e420c8ad11f22 0xee476b874521de 0x1bfc89389f504c2)) (q (w 0x298c26285fc80fb 0x22ac304891f1926 0x19244d283df0602 0x2b4421684311692) (w 0x1d1443d88790ffa 0x3c84882330772 0x26e420e897f00fa 0x2af43f88ab900a6))) (q (q (w 0x1674516855f0956 0x3e5c81b8fdb0a92 0x19bc35987010df2 0xa451c800d224e) (w 0x119c0ac85ad0b66 0x772029cb650dfe 0x1f63808261086e 0x27d428384370465)) (q (w 0xa4006805300fa 0x2d9438081590b66 0x36233866f0dd2 0x3b5c2e78b770831) (w 0x34123846713ea 0x193441b8a7f1b76 0x16b451c86090a56 0xa42d9859d145a)))))) (q (q (q (q (q (w 0x9c4297405382b2 0xa3203ec2b108c6 0x2ae418482930cea 0x28c3a5805300fa) (w 0x210441b87cf1552 0x15243f886090c9a 0x3e4527822908ce 0x28e4295859d145a)) (q (w 0x152c455806f0b5a 0x16cc006823d12fe 0x12ac0ac8029157a 0x3b5a029c6f30abe) (w 0x1b9479a406f8be6 0x2563b089d28107 0x17ac04185ff05d2 0x14c531806f11f6))) (q (q (w 0x12ac55e87f10df2 0x15242d68a390abe 0x36ec2ce8a2d08ce 0x14e0ac85b30052) (w 0xee41e5839713a5 0x1be41c88750e8a 0x14e23380530971 0x298c304806f0911)) (q (w 0x17cc2e688fb0a2e 0x88c149406f8bb2 0x3aec213877b00d2 0x1f3c3048cfb1486) (w 0x1eac807883714fe 0x21d43a283c91082 0x3c8448f40699072 0x1c9c0ab89f50fa6)))) (q (q (q (w 0x2aa4051806914c6 0x29544f9855f106e 0x1a61588229145a 0x1f4c24b90c51dc9) (w 0x247c531840d1f22 0x1a432489a50c12 0x1bc2fe85131572 0x12ac55e85d90ace)) (q (w 0x28b42d68a390abe 0x1a6158859d0b66 0x103c20680af14c5 0x1bd42aa89f502ae) (w 0x157c2558abd125a 0x199c35980690562 0x1674516805310ce 0x8f44bf80f9149e))) (q (q (w 0x152400682470b66 0x1fc423381590052 0x132424f8fac80d3 0x44c23d83b906d2) (w 0x21d458f8c570e8a 0x17ac30484891072 0xbec1ba88fb1b62 0x1acc03489d30a26)) (q (w 0x28e423387f10cce 0x28b400682470b5a 0x5642d9859d0052 0xc5c377406980a6) (w 0xbec1ba846302de 0x1bba037c2b101f2 0x20e0b7836b1c4e 0x3d447d80dd037d))))) (q (q (q (q (w 0xe74174809901be 0x3c471385ff0992 0x1fc404786ef1e6a 0x28e455e83b708ce) (w 0x1bcc2ce8a2d0b5a 0x12ac2af8ab90df2 0xa40ac85b313ea 0xe7407a8f3c811f)) (q (w 0x1d543698af304fa 0x20c197808f0ed6 0xedc0ab912713ea 0x5642d685b30052) (w 0x3e412384670a92 0x1bc37f86f90562 0x14c03486f30cc2 0x20e3f8800d047a))) (q (q (w 0x1bc041840f0ed5 0x14c03486f30cc2 0x119c2a485ad0fe2 0x5642d9800d047a) (w 0xfe01f8fa480a7 0x10042088ab9123e 0x2af41ef900514c6 0x3eac3ac406993e6)) (q (w 0x1b4c43386f50df6 0x23ec24b8ed7125a 0x152403485d90bd6 0x3f2453187f108ce) (w 0x14c4dc803f123e 0x16b451c859d145a 0x157c2558abd13e6 0x1be01481590b66)))) (q (q (q (w 0xbfc294849104fd 0x24f472780cb0dd6 0x1a433388671f56 0x1fc424b86d31832) (w 0x3411e803f123e 0x298c233854913e6 0x28b402989b91f92 0x157c2558abd0b3a)) (q (w 0x5642d985ad1472 0x8e476b40838052 0x15243f880830de6 0x247c7e48a6308ce) (w 0x28b402989b9007e 0x27cc2d68a390b3a 0x16cc2af84ab157a 0x193a041c02902b2))) (q (q (w 0x2104578874509da 0x1eac19e83e710ea 0x23e0b48c2f0f46 0xa2c42587fd0fcd) (w 0x132423d90750d02 0x1b0412b808f00ba 0x27cc32b8077149e 0x494716813f14aa)) (q (w 0x23e1e58fc914c6 0x942bd8df70ef5 0x1eac53f9089189a 0x1d1443d88730ffa) (w 0x181c04786670d66 0x23ec05283cb0bfe 0xfc48f806f0106 0x29544f98fc914c6))))))) (q (q (q (q (q (q (w 0x25fc0348abd024a 0x14c4dc800d047a 0x167451684670a92 0x16cc01485ad1472) (w 0x12ac2af87f102b2 0x28b43048db0807f 0xa42d68a390b3a 0x406a034c1590b66)) (q (w 0x210423d806f8f56 0x1ba041c6490b1a 0x27d4124882f0922 0x37fc2aa88670afe) (w 0x20c2ec892d1dae 0x274c0348247024a 0x14c4dc8467007e 0x28e42ce8a2d001a))) (q (q (w 0x157c2558abd0b5a 0xfe0ac85b30052 0x2fa43d5884117c5 0x25fc01f854b1156) (w 0x26e4092800d047a 0x28e42ce8a2d00a6 0xa455e85ad0b66 0x360ac855f0956)) (q (w 0xeac00685d91259 0x298401f85410a72 0x360ac85b30052 0x327201fc6d50ddd) (w 0x340ac85b30052 0x3fe407f80d8801b 0x14e30a81b88053 0x35d2034c2430465)))) (q (q (q (w 0x1962037c453014e 0x1c1c4c040838bf2 0x2b43b18974811f 0x150a047c08f12fe) (w 0x3f9c4aa40998e42 0x29612382328147 0x4392032c6a500c9 0x188449e400f801e)) (q (w 0x2be28c8fd4815b 0x146a065cda10fe5 0x2332066c7870ef6 0x1c1c46a40d988d2) (w 0x3ba460d8cd081bb 0x3c603987b281bf 0x3d608b81210ed9 0x38e18d80e311f9))) (q (q (w 0x44600984711b15 0x55e03a8bb91995 0x422c0358ce92049 0x1ea4568816b02ca) (w 0x5763b289c682b3 0x111c8b384951c1d 0x13cc1d08ab302a6 0x142c064821f076e)) (q (w 0x59e2a885a1198e 0x15442d082771b85 0x59e0de8167198e 0x9bc0f0819f07ad) (w 0x27b428583d5088e 0x3242d08337198e 0x39cc2e485fc82df 0x37d40c38a6f0422))))) (q (q (q (q (w 0x13ec2d080c90282 0x59a0cfc9ed198e 0x331c0cf816f08e6 0xa9c0474167837a) (w 0x6e638880a882df 0x28e20f4c26f0469 0x59e0b387650a2a 0x23a0f6c7010681)) (q (w 0x8f40474211864a 0x59e3b48166842f 0xe2210fc0f703b9 0x67c271422385f6) (w 0x2a20cfc0c90b42 0x3ea415342258e0e 0x88a11cc451047a 0x67c2ea42238286))) (q (q (w 0x67e11281bd0152 0x8f619b85a10ba9 0x32411e8bb1123d 0x9bc05488fb0bd6) (w 0x291411189b9033e 0x298c4ad8167037a 0x1c3c0544167844a 0x4dc0a089f4833f)) (q (w 0x1d940cf8166826f 0x37f424b41418ec2 0x7ba0b3cbdb08a6 0x151412a8e9f1f36) (w 0x78413781410af2 0x7f44ad82f70182 0xeac28380b2833f 0x17bc0cf853f0a8e)))) (q (q (q (w 0x8e43888a1d076e 0x7f432188ab19ce 0x256c0f083ff0192 0x3dac58f40b394c2) (w 0x57c50585350336 0x66e47d85eb0c12 0xe841da8d7d13e9 0x2874048819b0b6a)) (q (w 0x3240a081fd0c86 0x298c3888a6104de 0x2cc6c9419b94c2 0x2ce1188a610336) (w 0xc8445a82431b25 0xe944ad84e70586 0x2a43838a610192 0x6fc0d184748337))) (q (q (w 0x67e10383a5198a 0x243a0d1c7650335 0x26ca0dfc9a9155e 0x7862c1847f13be) (w 0x6fc0f08a69197d 0x3c543a7888116f2 0x2a9c4d741bf8af2 0x3e740df41e1922a)) (q (w 0xf7c2118b5703c2 0x55416183210882 0x5d42af84e708f2 0x7b425185790b7a) (w 0x68c11080c90ec2 0x3faa0bac141074a 0x2a40ba8df5093e 0x5d61d280310192)))))) (q (q (q (q (q (w 0x11041ef8db7037d 0xdec0f0832100ae 0x139c0aa83970586 0x62c2de855f0122) (w 0x68c3b281750302 0x7b425181410af2 0x1d841d282210192 0x23ec2f58bb080af)) (q (w 0x1c1c0bac9b9123e 0x81c0aa81e10347 0x5043b0805703fa 0x2a47d983a50562) (w 0x298a02bc0c90682 0x1d9402b41bf82ea 0x5040f08a3c80af 0x26ac8a08a7283c3))) (q (q (w 0x24412787111222 0x66c0f08141071e 0x7f63b080570eca 0x81e4888aa71355) (w 0xedc161819f0345 0x6e4103849f09ce 0x66c0f080c903fa 0x5043b080570eca)) (q (w 0x15c3838a6280af 0x2a41cb87610eca 0x34fc29940578ed2 0x28e20cdc5770ae2) (w 0x1d1c0f040b38166 0x67e3b48abb0ed2 0x2a41378765037d 0x1c1c3b0819f00ae)))) (q (q (q (w 0x1d84059419f8152 0x67c02b8769044a 0x161c50e419f8eca 0x8940cf815f0372) (w 0x1f489281d68347 0x66c69f8caf070a 0x282c55e83b709e6 0x9bc0a0857902be)) (q (w 0xff418a80910abe 0x142c17b84030462 0xac406480570346 0x1f63b28225033e) (w 0x2cc78a803b1721 0x1c3c52284df02aa 0xc542af80a90af2 0x293c23f826f11f6))) (q (q (w 0x142c17b84030eca 0xac406480570346 0x50403e8225033e 0x1da411287651472) (w 0x15e03f808e8077 0x26a203ec25717b9 0x1a2203fc9b1076e 0x71a048c1251fc6)) (q (w 0xf7c7b3835d08f6 0x1b2c092809100ee 0x1de43687890e46 0x10c41f283050fb5) (w 0x2468468f79085a 0xd3c114840d1c29 0xa8a059c2b10856 0x2ec0f340c98e0e))))) (q (q (q (q (w 0x257c3b18fea8283 0x1c3c40e419b888e 0x68e223895f033f 0x17420dcc71310a1) (w 0x154438f90db0eb6 0x24ba0dfc0010572 0x24cc88e82bb03be 0x1d6c3b281b910ae)) (q (w 0x21bc45b819b10fe 0x1fc40df885d0002 0x21448b284470346 0x66c88789f48337) (w 0x1d8c43f419b888e 0x6fe6ef83ba8347 0x3a2a0e3c5a906bd 0x53c2ac41d78c6a))) (q (q (w 0x79e00089be83c3 0xea20fec4d32289 0x2b6408142078e4a 0x88e00882548443) (w 0x35e2112c6a71099 0x16a40d642318d4e 0x5fe303817e835b 0x23a037c01100dd)) (q (w 0xc740474239872a 0x8de11b808e847b 0x23a08ac115011d 0x904047424986fe) (w 0x936193808e8483 0x23a12ac313011d 0x22c0474097812e 0x21e043808e8117)))) (q (q (q (w 0x23a03dc07b011d 0x98c047423b8476 0x996132808e84c7 0x23a133c267011d) (w 0x8fc047426984d2 0x9ae135808e847f 0x23a12fc25f011d 0xa7c0474007800e)) (q (w 0x9fe152808e84ef 0x9e2047c2a1011d 0xa0c13e42798506 0x92e141824a84fb) (w 0xe6a050c2830141 0xa0c04e428d8506 0x27e141809e813b 0xe1a141c2830659))) (q (q (w 0x1774679429785f6 0xa8631b829a853f 0x20d2152c2170cd5 0x43d44fa84fd1a2e) (w 0x8e439d42a78336 0x67a11cc71f0b56 0x21443898851042e 0xae61798278833f)) (q (w 0xb56158827b0681 0x4592153c2a710b9 0x22dc0cd844b126a 0x214487a89f502be) (w 0xaec3b2883e8337 0x4437875b10ae 0x66e0d1819b10e2 0xad4198827d033d))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c3a1829d06d6 0x447422584e10e0a 0xac439081df0eb6 0x4226819b10be) (w 0x66e15381b913ea 0x5a20cfc8510e0e 0xf64807902f11a6 0x90410a41a380ea)) (q (w 0xa9e0068826853b 0x2832174c00d19a9 0x9ac0cf42f7801a 0x29540008a4a85f3) (w 0xbfe3b289cc85f7 0x95415e43138002 0x25c266423d847a 0x2b631280ac862b))) (q (q (w 0xc5e35c846d0cdd 0x134c35c8ed7134d 0xc762fa846d09ae 0xc8623f811f1c49) (w 0xa4c12c802d2145 0x2de43e48e031776 0x2034602807508fe 0x3ac02480e68527)) (q (w 0x39e6788f1a8093 0xc960d38ee110fd 0x3c6a193ce111c95 0x1202196cb0d0a7a) (w 0xa241938cf10be6 0x4e4099819e864f 0x17e42368576865f 0xcde6f58e0e8663)))) (q (q (q (w 0xce632b823f1895 0x11842b7848d098d 0xa242a88cf11e36 0x124c2b28b348677) (w 0x2be400680f71ae2 0x2524559833b097a 0x39a19dc5510e4a 0x39e1448461097e)) (q (w 0xc9424a804b1c1d 0x39e392833b01ce 0x116a144c473198d 0x1bac3344325842e) (w 0x34640cd433b82de 0x197c1a5433f9c52 0xd76124873a86b7 0x383a19bc551066d))) (q (q (w 0x42a890d5009e 0xcc3f2404f8e3e 0xd9e13d847886bf 0xbce1b682f304f9) (w 0xdce19a8149136e 0x4d419a82f306dd 0x4040808d10fe 0x28ea09ac3810e42)) (q (w 0xc9432842f38e26 0x9fa19ac43905e6 0x9fe1b4836f059a 0x66a166c2650579) (w 0x7bc0c881931ffa 0x2b8473f419183d6 0xfac0c481fb1142 0x409c2654189922a))))) (q (q (q (q (w 0x4cc7e98d5f08d6 0x24540c48e430272 0x1c8451e89af154e 0x28d42bc86830e36) (w 0xcd43b289c90002 0x3dc20241398b76 0x6262dd865b0e2e 0x62451983b708b9)) (q (w 0x28ec55389151c86 0x26bc0cd875b147a 0x4e40408135011a 0x10e2040c3350e62) (w 0x71438b8a33076e 0x44c63940818102 0x25242918367122a 0x1d6c51e87651392))) (q (q (w 0x944450408d8e42 0x6140c381fb00ba 0x4d40898eaa826b 0x284c2db8aa7122a) (w 0x71404689af017e 0xcd434e87651392 0x451a80811406 0x206179875b147a)) (q (w 0x367a046c2170855 0x3d6c1ab41358102 0x1b143a64139860a 0x16cc1ae418787de) (w 0x170c2c841898e42 0x5ba0cdc4a50536 0x99c02682bd022a 0x412c2fc8d52822b)))) (q (q (q (w 0x1a4c0068f6884a3 0xbce1348f9c84cf 0x1ae4182c2170cdd 0x45413b4335a096) (w 0x64009819e86bb 0x22c0dc4013803a 0x8dc17c401d80ae 0x8ec0ee405784fe)) (q (w 0x9ac0a880b08373 0x4d451140b184c6 0x9ae7bc84d0846f 0x4a13fc0e10821) (w 0x1b8469442f99d26 0xc142a486f90822 0x67a182c637054a 0x9541ae816f0116))) (q (q (w 0x97c10f84c30aba 0x30c009408b842e 0x2694275805286df 0x29fc43687ab1c0a) (w 0xdee4358ad110c2 0x6c0088017033d 0x5e11b88ca8023 0x6e0c581330039)) (q (w 0x19200ec2c3039d 0xbd413e406584b2 0x62e2ad82bc8267 0x1a20e7cca50465) (w 0x6cc45f406981b6 0xb0c5f640db919e 0x37e5f580de8367 0x3d40b087b716b9)))))) (q (q (q (q (q (w 0x14409940f59ac6 0x3bac44582b880a3 0x1bc04282f88267 0x9660a68eb0810b) (w 0xa6a15cd135180d 0xbe623d84ad17c2 0x3221bfc071129d 0x11cc18243818e1a)) (q (w 0x40fc01182b8870b 0x187c40b818d0c92 0x23f42b6908b0bae 0x171439e8c19040e) (w 0x28342a885790e8e 0x8e49087ab14b2 0x1aec130837907b9 0x14fc3c586ef033e))) (q (q (w 0x8c00986d104b2 0x113c4a688ad049a 0x85c1828473062e 0x33545ce825d165e) (w 0x2f645688a411242 0x21844358789162a 0x26ec506873310da 0x1544392826714a2)) (q (w 0xe04386800518fe 0x3b3402a85988047 0x23e10b808e831b 0x126c2cc80550096) (w 0x357417c90b88097 0x157c0b4902d0ac6 0x1eac63f85510e4a 0x1564358bd910da)))) (q (q (q (w 0x8e56187070045 0x1e7a103c23f1ee5 0x442ce8327161a 0x27541748022847f) (w 0x8e383801118fe 0x12f407b8b351ae1 0x163c2b28af9047e 0x1c942ce800d034e)) (q (w 0x8a11fc0110aa2 0x9a40c540238ec2 0x447758657008e 0x8c3868cd504d3) (w 0x8e63f85510e4a 0x147c0ee823b1a79 0x67a15cc2630562 0x2c428f81490372))) (q (q (w 0x1c343b082b104c6 0x8e3af87250046 0x152058c0e12291 0x1a948178c4d1e7e) (w 0x458443687ab0ffa 0x27544dd802300ea 0x1438682a314b2 0x3c146e84055941a)) (q (w 0x20143b687bb00ca 0x1b6c015845f1002 0x1f3c0b482f901de 0x367443685310f56) (w 0x458432d8a51205e 0x27dc318807508de 0x1c942bc86a50546 0x8c63f85510abe))))) (q (q (q (q (w 0x1d843868055141a 0x15469a823e80ab 0x62a02ac70d18fe 0x412c009865705b2) (w 0x7bc29382850182 0x442a887250b32 0x7d4037838a80cb 0x166413f806480df)) (q (w 0x1bc0cf8e99029a 0x1544392845303ea 0x1960088c1906f2 0x156561870700a9) (w 0x1f9422786db0191 0x11ec2cd80230e1a 0x31fc3928055219a 0x31fc02a81530a1e))) (q (q (w 0x1568258d528047 0x4c63f833519a9 0x1c3401186330c5a 0x3061028e9280df) (w 0x3262a885a11ced 0x1c342ec80550c61 0x1ccc4358ad10c92 0x17fc63f85790702)) (q (w 0x1a94011862d0c66 0x8c3138ac300de 0x31ec0fe88de81c3 0x2b447a48648829b) (w 0x412c2ff873310d6 0x1c342bc806f0c62 0x18cc63f862d0702 0x31fc037814d0046)))) (q (q (q (w 0x8c319862d0026 0x1bc2ce8e7680df 0x18b40098c7f0aa2 0x39a037c0230c66) (w 0x280c2ce870d065a 0x189c31980e100de 0x63a011cc7f0046 0x1be0ea81d301e6)) (q (w 0x7d4749836f01d1 0x39e29f801281c3 0x3a61268e9301c2 0x3ce35488331451) (w 0x401a0a6c14f1165 0x14fc061813b0c6a 0x62e00881f5029e 0x180c298809109a1))) (q (q (w 0x318c1fd8af08123 0x6e60c984f4831f 0x1fec6278ad103c5 0xccc16641d38fee) (w 0x7561b68369057e 0x3a20a6c1430299 0x1ed403740e983ea 0x63c6d3888505c6)) (q (w 0x2b1a037c2a90d8a 0x63e306852d0d86 0x8fe420884b165d 0x201a13fccfd02c9) (w 0x183432688371552 0x5643fd42a98a5a 0x32c0bc415982f2 0x75452140cb8786))))))) (q (q (q (q (q (q (w 0xdb20eac01107be 0x4420682bd0666 0x27ec0fe893c859b 0xb66317801283fb) (w 0x332171c6352005 0x2942066c7fd0f56 0xbe600082e98e26 0x32742ec8def143d)) (q (w 0x2d22193c7190e26 0xdca196cc9918a2 0x5638f8001002a 0x155c31780b10fad) (w 0x67a058c01103ea 0x1d7c531407b80f6 0xcd629a86788667 0x43ea1b4c71921a5))) (q (q (w 0xdb650588ab20d6 0xace31086250565 0xdbe2fc85f30025 0x20ec16f853104d5) (w 0x33ac2168b9f0c9e 0x2aa43fd884116a2 0x1e843d487ab1512 0x14c4327426b87d6)) (q (w 0x33a43fd8de915a2 0xfac73e842d178e 0xdce6bf821a85bf 0x332128c2510025) (w 0x86c1b988410236 0xe0639b801286e7 0x38ca1c3c72d0316 0xa148a4870300a2)))) (q (q (q (w 0xaf600882bc80a3 0xd221c4c01107fd 0x4420743498022 0xe3600884da8717) (w 0x1e7a1c7c0110761 0x4422943958022 0xe6e008840c872f 0x2f9a1cec011092d)) (q (w 0x448a343a18022 0xea60088410874b 0x5da1d8c011179d 0x4406b41778022) (w 0xed60088cd881af 0x59a14bc011052d 0x4405941678022 0x64600881908167))) (q (q (w 0xcfa045c0110115 0x4411e433f8022 0xd76008835c847b 0x452182c0110609) (w 0x441c241158022 0xe1602881ee8023 0x3d3c3f58ad10435 0x95c1c8421b87f2)) (q (w 0xe160a783848723 0x94e1298d2d0521 0xe32048cc510121 0xb8c01c838d83ae) (w 0xf5673b80128793 0x189415985f50025 0x49e09389aa8567 0x29921ebc3c302f1))))) (q (q (q (q (w 0xe443843d987ea 0x9dc139816e87cb 0xfbe3b28c9c84e7 0x174a1fac7630869) (w 0x17fc0df43ef87de 0x1ac4ae82df0ef6 0x2a3c0b58113022e 0x299452c83eb04d6)) (q (w 0x412a0dfc71304ba 0x390429e89210792 0x1c4c8a78a6511fa 0x1c7c0df81071a2e) (w 0xba40028b250b3e 0x92464790cf0002 0x1ac6d141bf972e 0x286451083eb05be))) (q (q (w 0x97638c8351000a 0x42c50c82df1441 0xd44002825d021e 0x9741e2916e84bb) (w 0x6fe0df836884bb 0x2f045cb871322b9 0x2440b541bf837e 0x24629680750172)) (q (w 0xdcc69e83871241 0x4048a78e7711fa 0x299478b8091020e 0xd44514855113ee) (w 0x18ac38980750af2 0x1c7c00082e90d3a 0xa0c647859f0aa2 0x433c21281bf172e)))) (q (q (q (w 0x1d40488c3884d7 0x27dc50f810f0123 0x97451483d90e26 0x10cc13581bf0af2) (w 0x43e13583f504d6 0x53439b8e6f07a9 0xa0c46b90f91166 0x1c7c2a8859f172e)) (q (w 0x9763b188cb084a 0x18bc05883230741 0x236412e8bc08163 0xc9c23e81bf021e) (w 0x32743ad83ef193a 0xda438982a6821f 0x39dc00c410f821e 0x42a883371cde))) (q (q (w 0x35409e85ab0e3e 0x86c490401986d2 0x43e44dd40d58e26 0x35617480d51212) (w 0x29944de83911245 0x44f880d514a6 0x433c00c8239179a 0x11ac34d40198eb6)) (q (w 0x24c2a584cf035a 0xf5c52388ad11fa 0x2a243f98717227e 0x2944532825716a2) (w 0x642d580010e26 0x27c45928239179a 0xc9c64e810f0eb6 0x2f40c982bc8033)))))) (q (q (q (q (q (w 0x2f947c889f509ea 0x24e29f80c30276 0x35675283711a81 0x5ac8a590651a8d) (w 0x464083860920ce 0x3a4835410f89b2 0x2eb405c41ad80ba 0x6fe298883109a2)) (q (w 0x6fc88080cd105d 0x413c2058b850232 0x5fc23f81030c12 0xd52066c0750d3a) (w 0x104c728411988e6 0x20c453f9058837f 0x3fbc7e787a105e2 0x47e081811f2056))) (q (q (w 0x21045d6826d1e25 0x1eac178848714fe 0x86e0b4840b0f42 0x8e65a48c5117d1) (w 0x97623f869d1709 0x32a135c3890321 0x18240a340cb8c12 0x1cc29a825c84db)) (q (w 0x35045698b4884bb 0xba620990a68507 0x2b3a178c53f211d 0x11fc03e43278bd6) (w 0x1d944e7407d8d3a 0xd560b688c8866f 0x6e0f9801b0309 0x2e0a0c2c14b033d)))) (q (q (q (w 0x22f21b4c5e70a62 0x22bc529407f80fe 0xa4e14987f686e3 0x3092093c127118d) (w 0x15c16643738032 0x15e126816f05d2 0x15e02b808700f5 0x17403880e91159)) (q (w 0x21e05f837280f7 0x1c4c4dd8fc92195 0x2dcc64e837307de 0x1f4c02b40e9993a) (w 0x44c456892103ea 0x296454c8335023e 0x23f430483d113ee 0x1ec2e2883080af))) (q (q (w 0x258c10d858d17a6 0x18244fb8a590206 0x440203dc8fd08fe 0x10bc1e38d2f16f6) (w 0x51c3f988370776 0x44c0ea8f7d031e 0x413c080810b0ef6 0x1ec0e041018c12)) (q (w 0x11fc08780570202 0x27dc1e88189141a 0x648658a5114b2 0x1d8c3ad83ef0002) (w 0x3a4124872106e6 0x32745b98713193a 0x1ee17c8c9c80af 0x2922074c75b1379))))) (q (q (q (q (w 0x4063ad8a0f001a 0x41c1e181a90121 0x41e3b18a348123 0x3012048c0910199) (w 0x33622184451502 0x42e354867f1a95 0x33408587130121 0x3272048c69d0c12)) (q (w 0xfbc048810fa19e 0x15e1b9805700f6 0x152c7698dcd033d 0x1c4c1538c8e8123) (w 0x280a02bc057023f 0x28ca0a3c00d0ec6 0x434a0d4c1470ec6 0x15e173871900ae))) (q (q (w 0x15e02b875b1939 0x23f2048c47b0121 0x16dc4dd801b0196 0x305446b915d0456) (w 0x327400c805706aa 0x6e86983ef0e26 0x1d944d18e5f117d 0x300410e847f13ce)) (q (w 0x15c1aa8b550626 0x26ca065cc9d0032 0x294c48c8e5f154e 0x235a0eac001119e) (w 0x26ea10dc8b321f2 0x1c4c10ec921154e 0x15c1aa821b1cbe 0x26f210dcc9d0032)))) (q (q (q (w 0x23644918e5f1542 0x32740ea847f0436 0xd5400d80cb1e2a 0x49a065c01900ae) (w 0x32c5108911154e 0x15c1aa8c9d0036 0x15c5a7401b8032 0xd547b789ba8197)) (q (w 0x32ca0eac01900ae 0x16dc0ea88ad03f6 0xd54304825d193a 0x1ec389801900ae) (w 0x1ee06583ef0036 0x450b8f6f024d 0x3274115821c8197 0x1c4c00c805706aa))) (q (q (w 0x6c64e80cb00f6 0x6402b835507de 0x1c4c60a8c9c8033 0x6664e875b0032) (w 0x6e462800d1199 0x668698019023d 0x43a02bc763002d 0x6638680870032)) (q (w 0x1ee6a085ff0ac5 0x21e0b090af09d1 0x28ba03dc53500f5 0x1ea011ca650046) (w 0x1c64358ad100e2 0x452c241804109d1 0x1f643ea88030ef6 0x2c5443687ab0d32)))))))) (q (q (q (q (q (q (w 0xe0c4358bd910c2 0x379c0f288168083 0x1d1203dd08b079a 0x14c42f384b509e2) (w 0x47e1cd8d6e821f 0x67a0b0c6352065 0x412c88f82e304b2 0x179c87841d58aa2)) (q (w 0x4f40e3838083cb 0x6e415e41c78b52 0x30c29f813b0736 0xb8404180128373) (w 0xe6c0a0819e8437 0x6547a880ab014e 0x3b5c63040a78fa6 0xdbc31d904b0742))) (q (q (w 0x40fc20f40a7814e 0x446c0cf40ab80f6 0x50639483930932 0x50e396814306cd) (w 0x2ca0cac0190649 0x3df40c087c500ba 0x9b41f8891f03f6 0x1a74232896d04f6)) (q (w 0x3e4527825d1156 0x3e6a059c0190c12 0x64054418189fe 0x446433b8dda8153) (w 0xaac5a882a506fe 0x28c68087011a5a 0x2aa45ec8233173e 0x21ac1dc87fd0f12)))) (q (q (q (w 0x19c4aa886d10c2 0x29644fb86990706 0x3450680a911ae 0x6410b802307d6) (w 0x6ce00c81b280cf 0xbcc152904b057a 0x1ca432b804713f6 0x19c52841fb8032)) (q (w 0x2942033ca2f03f6 0xaf40fa821b0d22 0xb0c4568ccb033e 0x44fc1148243048e) (w 0x8d41a084a303da 0xee41bc87fd0f9e 0x45844aa88fd10da 0x19c14686a50686))) (q (q (w 0xd4421f83eb1242 0x109452c89f70e62 0x8c51780a911ae 0x19e00c800d141a) (w 0x3e40c580b104a1 0x83a058c019029e 0x142403d81310f72 0x3bc05888fd19de)) (q (w 0x2b4449088ad02d2 0x1c43fe87ab0f9e 0x40bc436886b05b6 0x294415c873300ea) (w 0x26ec07c872d1ed2 0x29644fb865b00ce 0x8c05488d7084a 0x345068a2f0aa2))))) (q (q (q (q (w 0x144443040678032 0x345288a0d0706 0x235c7e489bb01f2 0x4c600c80670152) (w 0xce41348555019d 0x644458e910e46 0x62c03b91608317 0x29448a88e910a3a)) (q (w 0x235c3218425016e 0x299403385790152 0x1de0068a0d0262 0xac456683db1fc9) (w 0x13bc0d140b78032 0x2dc13180750db6 0x1eac5ec8ad11242 0xe0c436886b06f6))) (q (q (w 0x3e45288f6908fe 0x3450680771376 0x29644fb855f0cb6 0x299403380a911ae) (w 0x3ea033c0190262 0x2e7c02283591a02 0x21b43fe87890f56 0x1161f5873312aa)) (q (w 0x283413386a503f5 0x40bc07f804080ef 0xae469683bd19de 0x2df449d80a314a2) (w 0x2aa407c872d07e2 0x26ec20387fd0f56 0x1ccc022886d10c2 0x54c47e8a0d00ee)))) (q (q (q (w 0x157c51780231c46 0x2a452c89f711ae 0x640338a3b084a 0x38bc25781688083) (w 0xd6439987eb176e 0x3450690bb10c2 0x10409283eb151a 0xa62022c0a911ae)) (q (w 0x1160228a6500ce 0x26ec033c2630119 0x21a051c019008a 0x40bc23f81690056) (w 0x21b43d58075180a 0xbdc399886b17b2 0x3e452882670146 0x196c02080451376))) (q (q (w 0x27dc05488d70abe 0x87c0cf40418032 0x141c13b816f009a 0x904022c2170422) (w 0x104043c9d50032 0x1bdc038822c8147 0x27dc1a183af0466 0x1e242a889d514b2)) (q (w 0x2184554825304ae 0x3d5466582c10452 0x458443687cf00ea 0x86a05bc3110032) (w 0x23f41d788ad1a3e 0x10fc1a180711242 0x45842a88a5913ee 0x1ca44fd83110032)))))) (q (q (q (q (q (w 0x283403b80b714a2 0x1044ea88d7001a 0x28c0548023145e 0xdd41ed8d3c8047) (w 0x26ec39682b1052e 0x1044ea8a2f0046 0x410c18840238032 0x45843b0886114ca)) (q (w 0x26ec14e800d141a 0x27542bc821506ea 0x2a446b80230082 0x6403340238032) (w 0x1e6407282188083 0x27c13e837905da 0x14427b9115033e 0x11cc1719149070a))) (q (q (w 0xe6c0a7872d0aa2 0x14600c82b1023e 0x1c600c80070e75 0x76c0098503055d) (w 0x25740278e6f05c6 0xc0449081130e6e 0x2ed4617852b1e2e 0x1d434e862b0656)) (q (w 0x1c412b8551141a 0x4528859f0e3e 0x298486580a911ae 0x275400683eb0046) (w 0x13e0118a61182a 0xcfa03bc02302f5 0x77c1ad8015802a 0x1dc02789bb0562)))) (q (q (q (w 0x29842cf871f00e2 0x1c2027c0190046 0x2aa03bc59f0e3e 0x8fc12983cd2116) (w 0x2aa440887fb1082 0x1e843d387a90f56 0x19c4dc40a38d3a 0x42cc5218d9a80cf)) (q (w 0x1424846816b18b2 0x351c42087fd0f56 0x1824827830f03a2 0x2ae03a89f314aa) (w 0x232011c02314c1 0x39600c80b7800e 0x452882bb1829 0x3944dd80872196))) (q (q (w 0x2a446b804f145e 0x44c28f40878046 0x11fc03a840b01cb 0x1824043800d141a) (w 0xaec4dd81df0e42 0x4528804f145e 0x275405488d72196 0x8a027c0190046)) (q (w 0x1d9402740878eb6 0x8e011808714ca 0x85c2338fdb18b9 0x26a2027c019000e) (w 0x21e5038a030576 0x8a07dd07f17ed 0x14941ee411f8e0e 0x77416180190116))))) (q (q (q (w 0x85c12f8377046a 0x8c06e80190263 0x5ee08f88d482a7 0x8c0a9803b01b9) (w 0xf2c5ff40dd8032 0x1d1c321876a82a7 0x76e38389d28347 0x67c1d281412095)) (q (w 0x331c2d085510726 0x54c47d41418512 0x28e45278e2303db 0xd1c01181410e0e) (w 0x76c0d180dd0046 0x6416e41418046 0x83e37a8f4683b7 0x17fc7d38fff0b09))) (w 0x16c410485f70caa 0x11fc12b8bc503da 0x14ec50583eb149e 0xf6c41b0026))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,2576128490155799620174094440783916),(2,1491011),(3,136901613223976),(4,548888),(5,207993875794555023565875363844),(6,15369674953),(7,819742003801809029),(8,631418638971776183554642706472),(9,14631420108),(10,338962115595657948760355546714683531526185),(11,123159664394264),(12,53),(13,959350290225102872),(14,846779546632224820),(15,1121515618521759816),(17,15369674876),(18,153933305790469),(19,84634842762101855451463685),(20,1012754948353606347544638758937),(23,515044718533180521813973803150),(28,9076798002144061153427),(29,12953264180),(31,1062963875161702575),(32,15369429032),(33,118209782169747),(34,8449568158594825093160),(35,127008962355252),(36,7674638256168252833927),(37,40878406091895764278397132244477444136),(39,1121522215592468520),(40,21011639776885689289723739327507667127371792842793),(41,6937277362911205783907758458003481),(42,8449599697538193727694),(43,136903559741464),(47,29233154995240032919045565305617155745198672855044),(50,42373787587153794746062845087786868788),(51,9150616450848927416360),(52,1031422182813835316),(55,1728750012462785400515650242660890895220494952491670298652),(56,136905708208168),(59,136903627808808),(61,1002837821979234539649605582877),(62,255041945181172799619887079432),(63,7859132685512864088088),(64,1121519462786007127),(65,7859236316688711655569),(66,42373564366741046240971477182202290228),(67,4665508866430490215450297879765017),(68,1121515609998917704),(69,1031410636598706216),(70,1031425482018947112),(71,8449401510561984184360),(72,7969952817073873887303),(73,2765616387828734504866291245387716078613962872),(74,140204376522816),(75,110511187370024),(76,136903694671924),(78,7379346223155702169641),(79,7379382251952721133609),(80,900803498022608937),(81,382498484063758381426629907528258643271688),(82,1031427680707321908),(83,2832506376084213563665117738055216659877249169),(84,1253500),(85,41208644032486984911841048238020075545),(86,9150598493086072537208),(87,1108012517094465743),(88,567041525614722248163667976337),(89,2765604133675090775905312147333487063172874281),(90,8449478081654073696308),(91,1121522213577981992),(92,29319919527911915526496276),(94,71938096854073946101915783),(95,712789),(96,7563957790077264994440),(100,118211795853465),(101,41376521554107570337984927481060466712),(102,314467903397401870129531527193),(103,38386002167939151762148302034351611929),(104,4612122911576070422557),(106,3579091728798478155793),(107,544756488549490769625015885969),(108,125358553890840),(109,6288116487584136505771231159713814),(110,1117018615963779096),(111,58488567378209362339718681320772435999),(112,65894131807252909323853960),(113,116558702321757),(114,9076662876560905633815),(115,119860794851473),(116,136901412503606),(120,31434764827383183528214545),(121,1720444883825246273),(122,402911604426740729721984663035303086448661),(123,12013690932),(124,127008962437172),(125,38386088290163452991971350),(126,136903761297480),(128,1121513413660147784),(129,8322211925),(131,136904633532512),(133,38387342844427242545274953),(134,10330559509787341668357),(135,7708127775836175193176282562609212),(136,1031444175261040773),(138,56221839806624734437081128),(140,1130529415048634501),(143,15369674873),(145,17613609744133712665672854680073576454),(147,1121512861085384728),(149,529902414568492223073016537113),(152,1031429878052192296),(153,9408879935012694573097),(154,123155570753623),(155,9150553418602596302968),(156,1000349247404609903721594560550),(157,7674624745370176069774),(159,562985691509088278),(160,5030604622625991102628697886613528),(161,1144032515134267444),(163,1121522215591608392),(166,968374535332282392),(169,38388006922689403123212317),(170,139649050722388),(171,31132533327431984753090580),(172,172881056634355380324332343279085395582996),(173,116561118470208),(174,136903559659584),(176,64987400612104734696980625),(177,31132238211059700178690070),(179,631412290081838163164841181236),(182,117658012811350),(183,828759099466383400),(184,563003285842878534),(185,46525130010744942251767835077227503641),(186,614073271440214840638880809057),(187,12483698833),(188,1441221704109490231),(189,1117018615964696600),(191,3837359664329499680776),(192,41210855085043704014779594735958818868),(194,824246153117843588),(195,1720444883556638767),(196,1121513418693992488),(197,42373828169306882719445202824191082521),(198,4990042282019698233650276585496711),(199,4685936918815461417022),(200,4503165401215313196312055503683704),(202,1121522215592075304),(204,1004372542402297918),(205,347129224992735438205502181885393776066694),(207,9798992004),(208,8301967165713808564359),(209,136352327786593),(211,118211795820677),(212,1121513411915284552),(213,572010485164548127),(214,5030577384014900443416787589210121),(215,10478448742390829391884),(217,1108009767845683387),(218,38386973832963681350393873),(219,4482952329251437458081546318782599),(220,512562491040582404105995206801),(222,14362550358),(223,68009715129624356646543510),(224,5829743152620454289433),(226,136901614051380),(227,9076766470348660269209),(228,1585335794821365789),(231,66497856856305024539598900),(232,423386195674996755),(233,794789545334485120562950823961),(234,4990039805535267456068700683362450),(235,972895730904850567),(236,10603896862),(237,959354142341644435),(238,101167016476724),(239,136901614297140),(240,824246153117728854),(241,7140101458947501073167453675315225),(242,123315045764145496264917058),(243,9187478466036428816584),(244,869295894159401012),(246,185596643496889149981962759566217271568208079171805225),(253,1040457422434115624),(254,74961924243313238510051448),(256,67102504287595721525436558),(259,69218862193057785738993704),(262,37782769078483210838540293),(263,1071983720075518087),(264,12953460776),(267,125905154768936),(269,64382900799802073435840657),(271,101166076813364),(272,436896998315253785),(273,7674683292164526555269),(274,4021840609816753848364),(275,14352044306644888641580),(279,136902620020800),(280,32946918338680239438708780),(281,103366039732276),(282,103366442385460),(283,123159664861280),(284,2398346968101550211089),(285,90718635196456),(286,12483698728),(287,1945612220541706319),(288,106115287646248),(289,125905692565556),(290,1062975419295572101),(291,125905155432500),(293,1026915284114505769),(294,11879456808),(297,945875655210623438293335089160),(298,11879702568),(302,31133418946813199529615377),(304,103365100068916),(306,100617059360808),(309,4503172828855548908593704898429048),(310,314467903397401870129397481532),(311,106115556941876),(313,69520023849412203543560232),(314,1108012517094187143),(315,828759099600830504),(316,819750800901324841),(317,101717107744820),(318,1035923583015108649),(319,2287643984011888607252),(320,1035927981531652230),(321,29319919442339125835145233),(322,126457260597391),(323,31433842382079911780335624),(324,1031442526463271045),(326,9150449853405433364521),(329,436939841179765994474535833577348393148441),(330,4685968447312595968073),(333,9408839394920943370390),(335,1585335794821455903),(336,9408807868623033196694),(337,8321925144),(340,572013784035090505),(344,12282388532),(345,8449622218285310992597),(347,3579091739246523285552),(349,38387195238940657437827097),(350,12483674284),(353,12550823988),(356,15302557780),(357,136903627317300),(359,20771337607270500553677534112361201693),(361,116556286443604),(362,103366375186484),(364,1004420928229703839),(367,172881056634402424161482288064028697894916),(368,8080633274370245255325),(370,1648378493358686257),(373,15089999660526313381934),(375,68916741670855888661446813),(376,512568837974976400949419147409),(381,8053940326),(382,38387453524891682856165417),(383,136904633532480),(386,77077470577600051557072936),(387,7896071240446439505981),(389,1585320400987480137),(393,16710942784),(394,7969930299079226761256),(395,125908377247908),(397,954848891298914397),(398,125909182619853),(399,103916399468596),(400,15237474523479363805209),(403,4612122919274128392221),(405,257513593465923043311625748505),(406,2398346968101550194705),(407,87421443301508),(408,1031443076219510941),(409,136354542370936),(411,16710983744),(413,8449626700440837095464),(414,1265580220942393389),(415,40878142403239150834437712643332538488),(416,103366442500148),(418,9076626847212521046068),(420,103915527053364),(421,136901479923764),(422,1148524020133707828),(423,101167016550452),(425,9408956492909435781240),(426,117655797940248),(429,9187446939737511731252),(430,56221839806623085169639464),(431,972895731307323525),(432,7084410013000311996468),(433,7822284264151601283133),(434,1860056472474886199),(436,37782769222615993248432136),(438,5030532801247085610380912419717145),(439,121510330744989),(440,628943060570866151695617171481),(442,106115288719412),(443,124806919127092),(444,968361341596360756),(446,29319845655362830996938769),(448,74356907868126720044556438),(453,140200551833772),(454,7969961827572535935108),(455,828760199649271860),(458,981902929958609095),(459,9408636702147627589684),(460,9408969986663806894132),(461,105015642783903),(462,9408623198495705374772),(465,631424986976031819071848169606),(467,1121500773102043188),(468,140200551743647),(469,117112150016204),(470,1121531561642238004),(472,9408970011955728621740),(473,1121500773101920308),(474,990910679572594820),(475,125908377215129),(480,14228095063),(487,75263565330339593451896860),(488,14363033724),(489,8449437548707335872564),(493,1031425481684066356),(497,1441220604597854239),(498,4990022473165680708430662198132760),(502,53171655395067583412431608611286155295),(507,4612172457769041264669),(514,564565947324812473158914457652),(517,3468379737509561810952),(522,105565801275548),(525,123709756711065),(532,257513593465923049908695498769),(540,15034122336),(554,1121531561441165465),(555,262470492295739760873408970758),(556,1585381974309847132),(557,1121513416210718772),(572,9372053976120137269300),(580,1585335794821480477),(581,2398324448454548594696),(592,1035945575865450695),(593,135802304004148),(594,1035941177416278150),(600,16711123008),(613,135802035404852),(616,15053020595190753755202),(623,77078171616918100075544628),(626,1031448572971753524),(631,106397573658627413568462856),(635,9076694405056833142919),(636,130307430523052),(639,8707894651364685422644),(640,693320777726945318909342064648),(642,1148538315932352583),(643,1031441425005322292),(644,1441187617906696221),(646,136903559741526),(649,106115154288692),(655,9076662876560906436660),(667,262472305868950137102397882384),(670,120411020501149),(686,102815344336948),(688,15237479035874883067945),(693,1031432079156740148),(707,1121512867729408024),(708,77078245444445487419154622),(746,136353669947512),(768,12885598272),(792,8412152194057900466201),(798,130857387475110),(808,136904500314208),(814,15302557821),(815,1121514519010779269),(822,125356540403766),(837,1026939476592099475),(847,125357211492416),(853,37782769078483210838769672),(856,123622995615123215393153049),(858,1639370194458083372),(878,9408965512752537133215),(923,9076784491345179041942),(953,1855551772463710237),(958,1842008532686258180),(964,3547447),(970,3481873),(978,139654687866976),(980,3514649),(981,3547417),(982,3350811),(983,3547421),(999,3547433),(1001,959367336615452819),(1011,1441220604597764125),(1015,13208337187766832390185),(1022,3547457),(1032,3481897),(1035,14942340130748496445506),(1036,74356907868128919269482655),(1039,455610297135048691024593666064),(1041,20771337592410081520240230993746149422),(1042,15302574166),(1044,116560447381558),(1053,12987079838376689000521),(1054,1337638912679927846),(1059,3449191),(1060,3481959),(1075,125909249663177),(1082,3416445),(1092,725163654659670032),(1093,140203236565127),(1166,99139259480959275338375193),(1181,1441221704109490207),(1182,1117012568181407864),(1183,31133418915280303409061913),(1185,9371954918371362455710),(1201,436896997912944662),(1229,15089828501747556081668),(1263,572008833883758614),(1270,120960709206169),(1272,136903627563161),(1274,1116972980930379896),(1277,127008962699471),(1293,1585320400853246025),(1300,7181353014),(1313,14905541226988472623148),(1326,9371914350785645805694),(1331,1441187618913443871),(1337,1720444883153903647),(1338,3579060201952221798408),(1348,3383607),(1349,2547993),(1353,3800452665380647936007),(1359,188579062997086),(1361,9408839395470833500310),(1363,69824827285535),(1364,3383679),(1369,972894631594893445),(1370,1031445275444158597),(1374,977347095474798616),(1381,40877614983828106289944744062851145801),(1384,3514721),(1389,8191327264457543114887),(1390,1720444882952658999),(1391,2535563670948496279326200072478766),(1400,262470492037476332793191841836),(1413,74356907868128918866485383),(1420,572004985794428959),(1423,436900847076171798),(1430,136903559987286),(1433,22065294554938933353062422),(1439,136899399237656),(1440,8781681617762845589669),(1442,136903425769556),(1443,125354527137816),(1444,1441187618913329169),(1445,9187433413538822389784),(1446,1121498015665127448),(1450,136903425425472),(1452,292768064666525734),(1468,3449175),(1473,31435650392705809278091272),(1476,3137847),(1477,210560637919270),(1483,136903627808952),(1484,2398355975300804952081),(1487,1441221704109449264),(1488,194072325898302),(1490,5152281742740121736583994464714894),(1498,38385793097212930845515784),(1505,116558434115608),(1507,3579091739246523301948),(1514,31435023117833409453539336),(1516,3514697),(1517,7674633752569565028488),(1522,7674638256168252850309),(1525,1585335794821341257),(1531,1261048030589820950),(1535,4685936901222000156713),(1539,14610298737421724516418),(1542,963857191877664901),(1544,9371594577066536345673),(1546,16711139452),(1547,75566055071195379098968221),(1548,1148538315798208669),(1549,1585320400450560031),(1556,8523409190731657134287),(1557,391851652166107144),(1558,1860056469454905382),(1559,2287643984011888607240),(1566,93695551328666361425813529),(1567,3394583752915957219336),(1571,9150553435095270719608),(1573,1031448573777313925),(1575,3449113),(1578,11437274089914821238809),(1580,1002816059322052934992117514246),(1595,9076811516241478590614),(1599,1736825),(1626,819740898450972726),(1627,1035913683047817277),(1628,900805692213436477),(1633,1720444882482872351),(1635,118211795779737),(1637,89464311009554755215458329),(1642,1867897),(1649,74356059178275094828253334),(1652,14647012062339038109700),(1653,1720444883154198590),(1655,1261030437598470149),(1658,1072087508416986776079123554312),(1659,986406527840805011),(1661,572010485298987070),(1663,572010485097603134),(1666,1585336894333083733),(1671,9150589481488032718968),(1675,136903627808964),(1681,8301967182756440096913),(1685,9150553421901131186296),(1692,1860056469454905366),(1693,1747456585514975276),(1700,168797668150216573936684183442075429158916),(1705,120960709206212),(1708,1720568580225638479),(1710,207993875794555024665588318212),(1714,4685864846374794895368),(1718,11806479192864413949969),(1720,8265123248502197600412),(1729,14905446628855839596585),(1736,9150287690829337731133),(1738,16644866168),(1739,572017630178148407),(1741,572008834085142588),(1748,118761551708253),(1749,227053312335894),(1752,136352394887288),(1759,4685909874125201203225),(1761,8412688192243150422148),(1763,67708000291632357177393288),(1764,123314344747336099095494722),(1767,1144001175092994143),(1769,15301640277),(1776,572010483352567839),(1779,122408425186410819356295234),(1780,119688342092277903713206338),(1783,136903963369685),(1788,5054687129612434219030),(1809,123709488275613),(1814,563003285842878486),(1817,7932955736241568268438),(1823,7969880750134456926341),(1824,4685909894467978453023),(1827,1013430876733325465),(1832,68009715161149554038136982),(1839,136903493345433),(1841,1031445275242807429),(1847,9076770979996205965462),(1851,118761551708365),(1854,292768064666525718),(1856,74357719596934553090506952),(1857,1031448024223228109),(1862,1121518367436087431),(1863,28412155085388391460806675),(1864,140203236565190),(1868,74357461301979076927676551),(1874,1261048029516054545),(1877,3800421132487614603286),(1878,14093884482798926438455),(1879,11437553330685045162015),(1896,9408807852129016660127),(1904,118761551593619),(1906,9408695262138332397718),(1908,58488567378209363114513462012817031212),(1914,1261055726500126728),(1924,193520556818509),(1927,977398225181523992),(1928,1121515609998917656),(1945,65288783381672462371553334),(1947,1400655222267109407),(1948,8264965591174996852832),(1955,1108016365720846471),(1961,136903627710648),(1965,14905446628856175190060),(1973,972878685320454167),(1974,1035945575865442455),(1975,314467903397401870129397424169),(1982,1860043277261791305),(1991,8302007711856162234521),(1992,9150409306713055330424),(1996,75264044945690460454854788),(1997,9150301217023463555192),(1999,31435871731111196889497625),(2003,9150598493085333971064),(2006,9150337241971252297848),(2007,5152281742740121750094793346826382),(2008,4685936918816333946953),(2010,9076811514592278274198),(2015,136899398729752),(2018,154485075001366),(2020,4685909891719199383577),(2024,4685909894469454848025),(2040,53198602834803988945272968),(2042,99135754568056224505733137),(2050,4685909891718998056985),(2057,3210026233039891406868),(2078,467994533489602041545992814728),(2083,1860056471602651158),(2084,1265581320789745686),(2087,423386198627786759),(2099,1265568126448885833),(2100,1860034479222349855),(2101,9150485859658302169097),(2102,711652309847171095),(2108,38386604798997516188327944),(2109,5571380628855558709256),(2110,71939609054679745840750600),(2113,3800421132487614603289),(2114,2150158270771006118245676664365097),(2116,122113314174702019078856733),(2125,9150598491986426708088),(2127,62871669679760696973426833),(2128,1062976519612522641),(2149,16711123040),(2165,571992890830938134),(2166,864795043847962779),(2176,12618144960200965808201),(2186,1035942826683719814),(2188,1720444884026351671),(2191,1031445275377049733),(2194,123160135065756),(2195,117112082825309),(2203,127008962281581),(2215,1031443076353794181),(2216,9408879935014238273736),(2218,1121518367436087494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2713732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ad4723820f0769 0x82632b85b10bee 0x10a41fb8229226d 0x602107c3cb0612) (w 0xbc484f8ba50dd6 0x176410788ab0186 0x247c0ff8fa70caa 0x82447d83cb1632)) (q (w 0x7b432b86cd008e 0xfac011874706a2 0x14ec1db811f1416 0x16c4741841b0026) (w 0x7b600c81a3026a 0x1acc0c184ff0139 0xc2487583f70226 0x8c1e583b701a6))) (q (q (w 0x6047d7409d8032 0x22ac06182f10dd6 0x68432a85d9013a 0x2c6448f81ff1f4e) (w 0x11c10488fb0796 0x1a7452786570d9a 0xd44011853b03da 0x3a0c20d80130e8e)) (q (w 0x282c0d181350b62 0x27600c83b7023e 0x50404e811f13a5 0x33da04ec17b01ba) (w 0x9bc10d40d381ee 0xec0bd40dd8032 0x4c204ec019013a 0x39a07bc0190076)))) (q (q (q (w 0x67c03c81670182 0xe5c042832f03b6 0x1e600c8c1903e6 0xa241a981371545) (w 0xd5478785510192 0xc2c842842e810b 0x1fcc41b8f0907c6 0x8dc834860b1c5a)) (q (w 0x4b42bc8351000a 0xec4e9833307d2 0x8c1db8a551416 0xc2403e40c18032) (w 0x2d62039c53500e6 0x1a742b0407d84ae 0x43c57840e788fe 0x1fcc439880b0a12))) (q (q (w 0x1f41f383e101ce 0xf2c19381710c0e 0x1cc455807911f6 0xd44002869d08fe) (w 0xec4e98a6314aa 0x91c62540738032 0x5f46b840798032 0x27d40f781db0732)) (q (w 0x137437d80791f36 0x454428e85210746 0x3a4444581330e46 0x8c0398a4f0cae) (w 0x298c505803b06a2 0x15e411b80c1123e 0x2143af8019076e 0x27407b811f14c6))))) (q (q (q (q (w 0x4143be407382f6 0x9040f4407d89a2 0x2fac56f40858032 0x21040c38ceb085a) (w 0x1ea43d58aa90ff6 0xb7a04ec2a90f42 0x39e0ac80c1820a 0x3de3a384250ed5)) (q (w 0x34ac68782010135 0xad4204811505ea 0x9dc283816f02ea 0x904042821104e6) (w 0xd4401180f713a6 0x340398a3902be 0x7ec10b8317023e 0x15b40ea40858032))) (q (q (w 0x247c1bc83051832 0x1cc089811d0b26 0xc5c1a987250aa2 0x63204dc019042e) (w 0x23c07689f50096 0x18c835800b040e 0x5a40b2802500ba 0x1cc1a880050abe)) (q (w 0x7ec2a8800d1416 0x47c47d855d047a 0x208a031c019042e 0x299c14f8c1b04b6) (w 0x2fac1a8800518aa 0x27d4025893c81db 0x247c1bc80111832 0x2a243fd884101da)))) (q (q (q (w 0x18c3d087a90f56 0x157411e809b027e 0x15445058a5511f6 0x1c940fd8a4f001a) (w 0x47c10b831706a6 0x12e00c80730046 0x3d6c0f882c5035d 0x1ebc21687e707be)) (q (w 0x18e1e585eb0ffa 0xea411990ed03e1 0x1ad433482bf0e02 0x21ec5f587450d66) (w 0xa1442780631082 0x4842cc891f18b2 0x196c0898117023a 0x282c52a8351000a))) (q (q (w 0x1c940fd800d0aa2 0x109410b831706a6 0xf2c2f581a500e6 0x64011811f0096) (w 0x26e79b8c5480c7 0x27d4140841504c1 0x44695859900b2 0xd44127809b123e)) (q (w 0x1c940fd855100e6 0x47c10b831706a6 0x8c1e581a5084a 0x93404740118032) (w 0x16600c805d20d6 0x4402c806302d1 0x1cc08f800d0096 0xf841f382248023)))))) (q (q (q (q (q (w 0x21043a2842d17d6 0x1eac19e88750ff6 0xf2c00887a30f52 0x8c32d804b0bd6) (w 0x25408f800d1416 0x47c51c808514c6 0x1acc16787448023 0x47463b86f30cd2)) (q (w 0xd4400280230226 0x1fd443a90eb0c86 0x365c2168d9b0d86 0xc5c0568a5507d6) (w 0x274c1e58073042e 0x388c47d80230ed2 0x28b40fd8a4f0022 0x441998019023e))) (q (q (w 0x2a008c11f145a 0x404c747904f00d6 0xd44002860b14ea 0x6b4615400b8032) (w 0x23ec29e800b123e 0x57c2bc85c10abe 0x2e51c8a0b024a 0x5a41b4833d15e1)) (q (w 0x3e7c127825b00b2 0x4fc52a8351000a 0x11fc09289631c5a 0xb1c3a2404b9416) (w 0x20e43fe887500be 0x3fc0e480d11082 0x5a401281650966 0x49409f8351000a)))) (q (q (q (w 0x8c2012c3cb0bd6 0x21d4420874517d6 0x943d187ab067a 0x2c2f583cb0096) (w 0x196c0c58a4f08fe 0x15e452a8351000a 0x38b47e48a63084a 0x44092802312c6)) (q (w 0x28e40068a0b00e6 0x6410f400b823e 0x5bc7d68276804b 0x90401282110a0e) (w 0x12e4e98019042e 0x6b2005c11f0016 0x10b40b483b905c2 0x36ac0fc87f30f42))) (q (q (w 0x49455383eb123e 0xfac19940598666 0x1646c88e7c80bb 0x340088023024a) (w 0x47c005805d00e6 0x67a005c11f0096 0x6cc0cb82bd04ea 0x9bc1b780550386)) (q (w 0x27ec32b8079008e 0xaca008c0190e52 0x12e2cd8c771f6a 0x30bc0b5883d01e9) (w 0x1412b869d013a 0x641f5807506a2 0x388c3a3876a80ab 0x24742cc4059884a))))) (q (q (q (q (w 0xcac67a81131026 0x22ac29a8309050e 0x122c48f863700ca 0x282c03a82570d3a) (w 0x28e400685510016 0x298c39280731c46 0x17600c811f00b2 0x4cc39e85890a79)) (q (w 0x293c0fe8e910d96 0xd4402c8a6300ba 0x58202cc11f0016 0x20c06e81b701ae) (w 0x12ec455852b0652 0xac5ec819f1fea 0x3d46ae87cd0042 0x1d41a880050abe))) (q (q (w 0x1a7412b8e231472 0x9bc0fb82e106f2 0x64090811311f6 0xc3018ee88043) (w 0x2fac1ab82c107e6 0x204442082530522 0x1e9c3d58a891552 0xaa40ab816b0f42)) (q (w 0x95c03a8351000a 0x247c52a80210d3a 0x388c51c82571b7e 0x95c7e2400391f6) (w 0x2f94695826a8043 0x343c061853f0276 0x22ac194808301ba 0x7dc00180211d4a)))) (q (q (q (w 0x388c51c8dbf123e 0x6412b88fb04de 0x184406a40039b62 0x247c4558a63023a) (w 0x440fb820b0ec2 0x1644e98003149e 0x282c00580230cb6 0x1cc47d8e231472)) (q (w 0x4222001c11f001a 0x143f987a118b2 0x1584090811706a2 0x1a7408982a108f6) (w 0x1d145f58d3a8023 0xcf443a8841044e 0x5a461787a30f56 0x122c531891f0022))) (q (q (w 0x1d452a83cb02a6 0x4612b85eb1416 0x2b445f58de90911 0x33bc07a8ce90f9a) (w 0x1d41a8800502d6 0x8600c869d04ae 0xb0429a87e10619 0x332c148864f00f6)) (q (w 0x2aa4408884104a6 0x143d087a70f56 0x1a7412b807506a2 0xac01081688057) (w 0x36c4010c5eb00ea 0x8c32d801113a6 0x282c039800314aa 0x46005811f001a))))))) (q (q (q (q (q (q (w 0x4cc39e862d0eb1 0xae39481fd0d96 0x18bc74c80d3033d 0x195c2a881fd00f2) (w 0xd440ba80190e52 0x293c0018023034a 0x16608f8a2d0022 0x293c02c802b14c5)) (q (w 0x28b400583510022 0x1da44e94011823e 0x8c19981530057 0x4451c80030016) (w 0x15c2001c11f145a 0xc5278c292136 0x15440088a390b36 0x18f2001c11f145a))) (q (q (w 0x4604f804d093a 0x22ac194853f01c1 0x18244e9891f01aa 0x1360928fc9154e) (w 0x9477083b11681 0xa3405780cf0746 0x1c8c4458e910266 0x440268a630ec2)) (q (w 0xd4402386cd00f2 0x2c8418a4f0cae 0xcc429e80131416 0xc2bc86430b82) (w 0x47c006807302be 0x1b041b240138032 0x4940b4907d0f42 0x1994850404787d6)))) (q (q (q (w 0x1bdc2658575071e 0x9e2026c0190dea 0x3d1c008868917b6 0xd2410d40119d02) (w 0x13400886cf0d9a 0x2e640fc88ab0a9a 0x41e41f5828d123e 0x1d40af8351084a)) (q (w 0x195c03c85f7024a 0x28e42bc875f14c6 0xc8418a4f0026 0x34505800b00e6) (w 0x28e40158019023e 0x3f42008c11f0026 0x1da451c40138bd6 0x11c4e980130057))) (q (q (w 0x420c527801111f6 0x3450580750006 0x47c01180730016 0xa341cc83a28027) (w 0x1c8c4458e910266 0xd440098a630ec2 0x420c527857902be 0x282c00580730006)) (q (w 0x64008811f001a 0x2e0de88c88007 0x67a008c0190285 0x12c8a7814902a2) (w 0x3b92009c72d0b36 0x6415882710296 0x86c050805a808f 0x6fc13880c70942))))) (q (q (q (q (w 0x17dc0e18193057a 0x112025c14b03f2 0x2cc50540458032 0x298c13d808d001a) (w 0x4451682d50772 0x26e401d89d309be 0x13600c811f0006 0x13400b85b11f1d)) (q (w 0xee413d8b19123e 0xec4e98a6305aa 0x26e426f8011145a 0x6408f88d50006) (w 0x47c00180668077 0x1bc175404d8032 0x17740f283bf0f5a 0xfc40d58de10bce))) (q (q (w 0x4c07b40598c22 0x47c00189b9145a 0x1e54013877c80b7 0x3bc08d81cd189e) (w 0x1fdc3fc860f03ca 0xa0c1be8239065a 0x88a013c5351692 0xdbc0dd853f018a)) (q (w 0x6c481e405da23e 0x27c772804305ea 0x2f402e8c4713ea 0x1b4c01388ab02ee) (w 0x157411982bd0772 0x282c4f98a550046 0x4c51c804d02be 0x1a41c5800d0076)))) (q (q (q (w 0xc08f89b90562 0x42141f640278032 0x13bc14f8c1b07c6 0x20445ec8ad10ff2) (w 0x3b94127828f0f9a 0x9c1148247188e 0x1a7403a89f314aa 0x3e45278a0b009a)) (q (w 0x4c51c800d0076 0xac4034838b0046 0x64001811f1372 0x449c29a8b82804f) (w 0xa8402888ab08f6 0x9c48f814f0162 0x1d40af82b100d2 0x293c505804d0d3a))) (q (q (w 0x3401d855101f2 0x26e40098a39084a 0x9e00c811f0006 0x17fc05c8123056d) (w 0xf7427b839f0536 0x109439682b10716 0xf600c8151007a 0x151c5c185051279)) (q (w 0xb5c024852b0a7e 0x29540a8803d0646 0x22ac47d807513e6 0x210406f403d86fa) (w 0x2ccc3d5833d0606 0x3b941cf811317ee 0x1094158838b07ba 0x134c01740438032)))))) (q (q (q (q (q (w 0x16640cd8285222a 0x38cc1ef8bc70bfe 0x12600c872d0562 0x12462384730489) (w 0x9f402186bb0646 0x27cc52a8415007a 0x154407c8a4f0d3a 0xf2c2f5837d1156)) (q (w 0x134505802311f6 0x72c109800d1472 0x47c4dc8013004e 0x109401d815f0006) (w 0x26e415882330032 0xf600c811f0006 0x13bc14f8c1b0461 0x21d45ec8ad10e8a))) (q (q (w 0x93c14787c70f9a 0x1aac1c58c471dca 0xf41148243048e 0x1d415889f30cb6) (w 0x293c505804d0d3a 0xf2c006803b01f2 0x8c01388fb0bd6 0xc4dc80131472)) (q (w 0x354a01ec019023e 0x9f489282ad00a2 0x3b4415084f7094a 0x3e4006814f082e) (w 0x1cb401d815f0562 0xc08f89b90026 0xf448f40138032 0x16c53180270026)))) (q (q (q (w 0x47c2128a2d009a 0x338c1ed8c468027 0x4c4e98375016a 0x26e41588a2d0e5a) (w 0x4e00c8003023e 0xe6c0dc83190125 0x7d403481db014e 0xdb436088fb0226)) (q (w 0x182414a80ab0816 0x15e434e82b10e8e 0x11fc53a891f0c86 0xc4dc80f9149e) (w 0x282c02680750026 0x6408f803b001a 0x1b7408c89f4804f 0x1f4c1ce893d008e))) (q (q (w 0xac403483310a7a 0x47c4dc84170e4e 0x1d1201ec0190006 0x1e8c19e88750462) (w 0x23ec1e585eb0052 0x196c0138a63007a 0x57c2bc86430b82 0x13446038a75123e)) (q (w 0x27cc23f836902e2 0x1a74011817f14aa 0x13403a80f9149e 0x3450580130076) (w 0x64001811f1372 0x12c0e789f4804f 0x7e43e985f70562 0xeac73140298032))))) (q (q (q (q (w 0x7e42fb8e510322 0xa41a4907b063a 0x1a418e839b1f4e 0x57c07c8a4f0562) (w 0x15e4505804d00ea 0x26e401d800d0026 0x47c0138a390006 0x67449e40298032)) (q (w 0xc241498d6c807b 0x348c01e40438d3a 0xf67d3820303d6 0x21d42f684ed0e89) (w 0x1e8c30b86130a6e 0x11e0b4840b17aa 0xf61cd803d0579 0x426c1d58e63013d))) (q (q (w 0xb5c05d80c301d6 0x90c1918233005e 0x3418e909f007a 0xc08f89b90562) (w 0x80c2a6803b02be 0x22ac02381130032 0xa447d83cb0086 0x157c32d8d65123e)) (q (w 0x1d44f98a550046 0x11fc01d804d0d3a 0x293c0068a0b0026 0x28e400189b901f2) (w 0xccc00c811f004e 0x9e08f80271472 0x2a4c0e8807d0171 0x1824154817106d2)))) (q (q (q (w 0x11fc34e80750bd6 0x27cc52a80230056 0x282c009803b009a 0x23ec07c8a4f001a) (w 0x26e401389d30a26 0xa600c8003023e 0x247c77a83210f41 0xa4531834d1f22)) (q (w 0x9c4e9837507b6 0x282c02680750026 0x3e452782b1001a 0xec08f80031372) (w 0x17ac7d840038032 0x22cc74683e48027 0x1c7c3a78a730bfe 0x233c1f582571716))) (q (q (w 0x45cb82cb169a 0xb2c45f40278032 0xa600180190eca 0x1d8c16580271195) (w 0x640018077229e 0xb2c46c40278052 0xd5401380190eb6 0xc398855f1e22)) (q (w 0xde41c6836e804f 0xa600c85510ae2 0x243c0148cb917fd 0x281c50182571b7e) (w 0x15435482fc8057 0x6ac48c402f8d3a 0x15442b880290bb2 0x5642f580c08077)))))))) (q (q (q (q (q (q (q (w 0xbec01d88f5196e 0xa448a403b805e 0x95c0a98bb511e2 0xac03a803b146a) (w 0xa402c89088057 0xee4da8005034a 0x2fdc08987371ae1 0x23946f080a31212)) (q (w 0xaa403a803b196a 0x26d44d989a9135e 0x1cc4000865b0056 0x3438f8551000a) (w 0xc2cf914f00ee 0xae00187630046 0x248c52e8e6f0701 0x1d412b83170916))) (q (q (w 0x283c4de8a5302aa 0x1544000855f0eb6 0x453c03b800d0e3e 0xae01580030b3e) (w 0x85c00384cb00e1 0x143201dc0190006 0x1d6c5008a31005e 0x289c011865b001a)) (q (w 0x26b401d80030002 0xd7201ec0270056 0x77433482c30dd6 0x94283819f06ee) (w 0x6410b8003000e 0x28c43ad80028087 0x16bc5118043005e 0x26b4513803d003e)))) (q (q (q (w 0x4011865b0056 0x271a00fc0270006 0xc03b8007008a 0xa4485402b8032) (w 0x95c0108dbf11ce 0x268c4e189cf139a 0x453c3b289c913ae 0x196c2cf87630eb6)) (q (w 0x3401380010046 0x57400f802b0006 0x9b200fc01f0006 0x85c11a83b907d6) (w 0x231400088cf000e 0x15e400b8195009e 0x2cfc00c80030b5e 0xec0ca801f117a))) (q (q (w 0x49487540218006 0xc7c12a835c804f 0x342014c0190692 0x9cc180824d1822) (w 0x28f401488ff082a 0x8c32d875b0202 0xec2d782350002 0x85c012819f084a)) (q (w 0x6400180070a0e 0xee400f80270057 0x1c10b82350042 0x2392010c0190006) (w 0x11fc30483270052 0x26cc4d489af0056 0x141c2d7819f0042 0x13c01d8025046a))))) (q (q (q (q (w 0x7c0118217000e 0x8600c80030002 0x714013c889103d 0x95c7b78eaf118a) (w 0x277a015c0190e62 0x22940e282051ed6 0x157c0d2802b119e 0x18240da83eb0002)) (q (w 0x6475688850f12 0x3dbc0a988ea8057 0xf465b8178807b 0x3ab444287fd0056) (w 0x15e402b802b8002 0x10e0a38002807b 0x10c023d083020d 0x3401e90050002))) (q (q (w 0x7c01180030042 0x3dbc00b403d87d6 0x10e2bc8abd119e 0x401404390831469) (w 0xf42db85af0086 0x1cc4000855f001a 0xfac010801f0006 0x23640aa845a807b)) (q (w 0x64001855f0eb6 0xdc2025c03d0093 0xf4025800d0eb6 0xc000801f0042) (w 0x22247998908807b 0x36a412e83270356 0x141c04086f50c12 0x8c0248763075a)))) (q (q (q (w 0x196c03f847f169a 0x22f42db80011366 0x8400f80190006 0x834521404b807a) (w 0x13444cd82eb1b36 0xda420586c5102e 0x182414a82a902e2 0x13634e847f00ea)) (q (w 0x140268763135d 0x3a400089b3136a 0x7c011800d1352 0x12c001803d0042) (w 0x1c02288be8043 0xf600c8003032a 0x1b4147802d096d 0x1fba016c80b0f8a))) (q (q (w 0x1344880882b1092 0x1df40f286450a62 0x3df43618837005a 0x95c23f8609052a) (w 0x124094812f0d3a 0x34117803d1d56 0xcdc00f80050046 0xb600180210626)) (q (w 0xa4823877311cd 0x275c0cf82350c12 0x1143ad80250a0e 0x840118217000e) (w 0xc00f802d024a 0x420c17f40258032 0x40068025045e 0x7c01680210006)))))) (q (q (q (q (q (w 0xec2d789c8804b 0x640018007008a 0x11c02b80028053 0x4006822f0052) (w 0x7c01285790006 0x1d944d1401f8042 0x7e010801f0006 0x22cc3e981850a3d)) (q (w 0xaa419380591162 0x233c46c847f0c12 0x24788801b11a2 0x4011855f0cb6) (w 0x1d9415883db1cbe 0x26439081df0eb6 0x2600c801f0006 0x6e00c80b70005))) (q (q (w 0x16428f81e11225 0xd4451489e1034a 0x140448940218032 0x23bc18380a31bc2) (w 0x289c03a82a90042 0x27845148a011462 0x612010c01906a2 0xee458c890f0fa6)) (q (w 0x64158851f0682 0x2c7c08983a6804b 0x23ac6cd85eb07be 0x40430480251972) (w 0x6c00480210cb6 0x343b2875b172e 0x1c840ef82b107b6 0x8c0018001003e)))) (q (q (q (w 0x42c02640258032 0xa634e8609019a 0x9401481550695 0x6c00480210abe) (w 0x343b2875b172e 0x1c840ef82b107b6 0x8c0018001003e 0x41245fb40258032)) (q (w 0x945038a5301ca 0x401180090042 0x1d9400682b107b6 0x1c840ef8b970eb6) (w 0x6400f80030036 0x67c1cd83b28013 0x242c47387d307a6 0x27344eb893f0026))) (q (q (w 0x244e38fbf045e 0x1d943ad8b970036 0x397c0008023001a 0x7c0ef82b107b6) (w 0x147a004c0190006 0x11fc6b289151e72 0x288c00b8a3500ea 0x1d8c0d48b97147a)) (q (w 0x432d87650eb6 0x77c15883db0e42 0x2400f80410006 0x167c00a40038032) (w 0x77c15887210e62 0xc63f40098032 0x1752009c5d5001b 0x356417240158006))))) (q (q (q (q (w 0x360c09c911904ae 0x5e42c80f3173e 0x5ca00dc0a5033d 0x54530401f9a0a) (w 0x4e0018012802b 0x2a2455487fb002d 0x7c6f387a10f52 0x5e324883b1436)) (q (w 0xa8a00ac00d0029 0x25c19d401f8032 0x9a010c019042e 0x95c0da81531d5e) (w 0x3ab444287890042 0x1cec0de8a210de6 0x2d2c55e82cb0eb6 0xb4c5aa8127118e))) (q (q (w 0x6425587310006 0x2b6c0eb82d88043 0x6443384e5033e 0x5438880208047) (w 0xc9c4764021803e 0x32c23f86090116 0xb4c5aa89ff1442 0xb2c0de87310006)) (q (w 0x8438880190eb6 0xc5e18015003e 0xc50f4021803e 0x1e2411f8d48804b) (w 0x4342f080610516 0x30f43d0816304fe 0x30b408e8e410916 0x33fc12b8a591242)))) (q (q (q (w 0x305a013ca6507d6 0x67c12381110c5e 0x1be437f8b0b1032 0x176407183790046) (w 0x133a014c0190006 0x1cdc37481131bf2 0x91c23581110cde 0x1bfc5858819033e)) (q (w 0xe2016c0190046 0x9c014802d0332 0x2994528825707d6 0x3d4c2d3875b000e) (w 0x40c51784b10e3e 0x26ec00c8001004a 0x9e0108015000a 0x2e8469c87a103c5))) (q (q (w 0x29646e78921023a 0xc7c00e402987d6 0xcc2b5401d8032 0x8f41ae816f033e) (w 0x6410b8379003a 0x5641dc8234803b 0xa400e88fd0212 0x1c460a8a5901fa)) (q (w 0x1c7c10b80070eb6 0x640128103145e 0x1ac454581388053 0xb62f08dc9102e) (w 0x30fc42087cf01e9 0x48422b802d002e 0x63c617832b022e 0x294452c82570d3a))))))) (q (q (q (q (q (q (w 0xfac67f80750206 0x2834000865b0032 0x27540148025182a 0x1401389bb0eca) (w 0x288200bc0150042 0x1c3ad8f530256 0x6a013c0190006 0xee438086ff1616)) (q (w 0x1c7c1bc8bff0046 0x284404488ed1222 0x12ac7e481531b7e 0xc169802704ae) (w 0x27145a280190e62 0x20a43b287110006 0x5c00a80210006 0x7402c89108037))) (q (q (w 0xc50c831b0bd6 0x23b41b180e68047 0x8c0d58911003a 0x288403885bf0552) (w 0x85c003875b0996 0xb4c212815f0c86 0xc4ff8a190e62 0xbc5a2401d8032)) (q (w 0x196c16989ff003a 0x7638880030e62 0xc00a876502b5 0x6c00b8005003a) (w 0x20a200dc0150042 0x5e00b801b0006 0x77200dc103145d 0x641a0401d8032)))) (q (q (q (w 0x8e00c82b08043 0xd12013c019074d 0x645a640298032 0xbe00c834e805b) (w 0x18c2019c01906c1 0x641c740398032 0xf600c83ce8077 0x1012022c01907b5)) (q (w 0x641a540478032 0x12e00c845a8093 0x128a027c01908f1 0x6428040518032) (w 0x15e00c851e80ab 0x26202dc01901f1 0x640ef405d8032 0x18600c81c480bf))) (q (q (w 0x8ea003c019000d 0x641ad40638032 0xc00b84388033 0x1d8c0068a60802f) (w 0x1d8c009400d802e 0x6a006c00d002e 0x432c53040138e22 0x6e63f8a1c802f)) (q (w 0x6a020c0410019 0x17ac02c40658006 0xf7c04e40598356 0x24440a78055004e) (w 0x288450982a900b2 0x28a4396875b0ec6 0x285c4ee83510af2 0x27fc03a802500b6))))) (q (q (q (q (w 0x161c020805f1ea6 0x96006800300ca 0x92013ca610e16 0x6aa013c0270e22) (w 0x27c446c88cb0bc6 0x3401380250eb6 0x53402b4041803e 0x17c39684250082)) (q (w 0x82020c00d004e 0x28340e9893b0772 0x8c60a89f72196 0x3d4c1a885791452) (w 0x94013800d00be 0x10601287110082 0x17c396814f0051 0x9402081d9001a))) (q (q (w 0x960138763004e 0x2c00180bf0035 0x2fc2c34027804a 0x940058003004e) (w 0x1c441e8400b801a 0x6e01280030036 0x179c3d58b7900a5 0x284c67d88851102)) (q (w 0x186450f87631986 0xc50c8a171422 0x6c005802500b6 0x9400983f1001a) (w 0x9e0018b448027 0x2c110875b0f49 0x4c0138025165a 0x1c84014400b8036)))) (q (q (q (w 0x28ba009c00d00be 0x940018a110e22 0x514022819e8037 0xc48880130296) (w 0x5402f800b0046 0x2e00d80bf001a 0x2c00186011389 0x3354001c0150eca)) (q (w 0x71c37b80468017 0x168409e8e3f1b86 0xc2a88cc70192 0x2c0018d94801b) (w 0x4e031801c8017 0x374a00ac0030591 0x2e5c00a87150006 0x209200ac00b000e))) (q (q (w 0x79a00ac0150006 0x370a00dcdef224a 0x7600185510b3e 0x22cc56e8b8901b5) (w 0x18401c88bf005a 0x17fc5cb80030002 0x5401e839522aa 0x44c73b853d034a)) (q (w 0x15442b8836f1cde 0x96005859f0e3e 0xe432f804b1189 0x2c00a8025003a) (w 0x54c45e40258006 0x22fc00f88cf1162 0x184014c039004f 0x2e5c016c0030002)))))) (q (q (q (q (q (w 0x2c00a81a70012 0x260058765004a 0x4405481531351 0x281c4758039118a) (w 0x1d9401280091386 0x5400580010e8e 0x3c444340098006 0x371c34b83eb04ae)) (q (w 0x22fc46688cf117a 0x40308039001e 0x2e5c00180150016 0x641af80371cde) (w 0x15c400e8d1705de 0x2c2cf85510e3e 0x3e00180090956 0x250a008c05f0059))) (q (q (w 0x3600689ed224a 0x1cc40118019067d 0x34014859f0e3e 0x43a3801b0022) (w 0x2c2cf868b002a 0x24255800f0006 0x362004c00b0eca 0x197400f400d8072)) (q (w 0x32007c00302be 0x2400a800f0006 0x24328800a8013 0xe446440098006) (w 0x288c00a873102da 0x26001800b0012 0x364ea82bb14a1 0x2c0008009003e)))) (q (q (q (w 0xec20981c0801f 0x283456580330046 0x294401187210312 0x18244ea8a471376) (w 0x2400180070002 0xf44005800f003e 0xfa007c0090af2 0x9541b784f90a72)) (q (w 0xec2b8802f1b86 0x3db2008c0030026 0x15c40238315224a 0xc5a340158006) (w 0x3e6422c80148033 0x2b744418ad10032 0x400486090af2 0x1bdc0088da90026))) (q (q (w 0xc003873b0dea 0x4c2db8b468027 0x2c001869f0006 0x3f2434f4013801e) (w 0xc00780090026 0x56001865c8027 0x19b2009c00f0026 0x4200cc0030312)) (q (w 0x1c37a86f70e6a 0x160c54f836a8023 0x11fc01d811304ca 0x26c45028023009e) (w 0x1c3c0018747147e 0x1c00080110c12 0xc33640078032 0x281423f83268023))))) (q (q (q (q (w 0x1c3c0018a3f11e6 0x182400c80070037 0x3c00580090002 0x1e00780150026) (w 0x1744dd80010019 0x3ec043400d8b66 0x3e0048351024a 0x1d4490906700a9)) (q (w 0x283449f872100be 0x43048a511376 0x2400f800d001e 0x27540058001000e) (w 0x1840288454801b 0xb44559824a801f 0x1154025800f0dea 0x3e00180610b66))) (q (q (w 0x4e2d9805d117a 0x1a5c0ed80910fdd 0x233c013888720da 0x16cc000800f119a) (w 0x211c001811306a2 0x2b741f5888113be 0x243048013036a 0x10a007c00b000e)) (q (w 0x4004802b0b6e 0x42009c55f0e62 0x4c5a385b700ba 0x340058007001e) (w 0x3f24008400f8006 0x4600485b300ba 0x26a44da804d1365 0x6a002cfc9000a)))) (q (q (q (w 0x225c02640138c12 0x3fc444d88a7114a 0xf7c1b582ed05ea 0x303401a80310472) (w 0xee412581131b36 0xec010802f009e 0x1c8402f80130092 0x57c00880050046)) (q (w 0x18242bc8747001e 0x2c00080070012 0x1a7a000c003001a 0x600680010006) (w 0x2400080150781 0x43b2800a8003 0x28cc3878a3b0003 0x291a000c0030002))) (q (q (w 0x2002c7070006 0xc0028a450ec6 0x5a003c709000b 0x1c3c00080070c86) (w 0x1c3c5328001800a 0x1d6c00180011492 0x16 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h74 h116 h120 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z4104,Z811,Z811⟩,Z1583,Z2383⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,Z988,Z1774,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z462,Z3961,Z462,Z462⟩,Z1182,(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R Z612 u74 74),(R Z4032 u126 126),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1430,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3331⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u85 (R u65 Z862 65) 85),Z4123,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1604,Z2409⟩,⟨⟨Z192,Z3909,Z192,Z192⟩,(R Z1038 u116 116),Z1812,Z2662⟩,⟨⟨Z520,(R Z3979 u126 126),Z520,Z520⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨⟨(R Z669 u69 69),Z4049,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1449 21),Z2253,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4142,Z926,Z926⟩,Z1653,Z2433⟩,⟨⟨Z334,Z3926,Z334,Z334⟩,(R u21 Z1077 21),Z1853,Z2806⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,Z1316,(R u120 Z2049 120),(R u121 Z3150 121)⟩,⟨⟨(R Z719 u74 74),Z4066,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1511,Z2274,Z3505⟩⟩,⟨⟨⟨Z149,Z3858,Z149,Z149⟩,⟨Z959,(R Z4165 u126 126),Z959,Z959⟩,Z1749,Z2574⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z567,Z4015,Z567,Z567⟩,Z1369,Z2135,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z765,Z4083,Z765,Z765⟩,Z1554,Z2340,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z816,Z4109,Z816,Z816⟩,Z1587,Z2388⟩,⟨⟨Z180,Z3896,Z180,Z180⟩,Z1001,Z1787,(R Z2642 u116 116)⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,Z1199,(R u37 Z1959 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1434,Z2201,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4127,Z883,Z883⟩,(R (R Z1627 u16 16) u28 28),Z2415⟩,⟨⟨Z286,Z3913,Z286,Z286⟩,(R u21 Z1044 21),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,(R u120 Z1228 120),Z2009,(R u121 Z3039 121)⟩,⟨⟨Z690,Z4053,Z690,Z690⟩,(R u85 Z1478 85),Z2258,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z4147,Z930,Z930⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z344,Z3930,Z344,Z344⟩,(R u21 Z1085 21),(R Z1867 u116 116),(R Z2830 u56 56)⟩,⟨⟨Z554,Z4000,Z554,Z554⟩,(R (R Z1337 u74 74) u122 122),(R u120 Z2054 120),Z3231⟩,⟨⟨(R Z723 u74 74),Z4070,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1515,(R u101 Z2304 101),Z3510⟩⟩,⟨⟨⟨Z155,Z3862,Z155,Z155⟩,Z969,Z1753,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z404,Z3948,Z404,Z404⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4019,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1388,Z2145,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1559,Z2344,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,Z4114,Z822,Z822⟩,Z1595,Z2392⟩,⟨⟨Z184,Z3900,Z184,Z184⟩,(R Z1014 u28 28),Z1798,Z2646⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,Z1214,(R u37 Z1970 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z645,Z4040,Z645,Z645⟩,Z1438,Z2218,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,Z4132,Z899,Z899⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2424⟩,⟨⟨(R Z297 u69 69),Z3918,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),Z1830,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R u121 Z1271 121),Z2022,Z3052⟩,⟨⟨Z700,Z4057,Z700,Z700⟩,(R u85 Z1488 85),Z2262,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R Z4152 u126 126),Z941,Z941⟩,Z1723,Z2465⟩,⟨⟨(R Z352 u69 69),Z3934,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120)⟩,⟨⟨Z558,Z4004,Z558,Z558⟩,Z1341,(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4074,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1529,(R u101 Z2316 101),Z3517⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z979,Z1757,Z2594⟩,⟨⟨(R u1 Z411 1),Z3952,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨⟨Z598,Z4023,Z598,Z598⟩,Z1392,(R (R Z2166 u74 74) u122 122),Z3319⟩,⟨⟨Z776,Z4091,Z776,Z776⟩,Z1563,Z2356,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z829,Z4118,Z829,Z829⟩,Z1599,Z2401⟩,⟨⟨Z188,Z3905,Z188,Z188⟩,Z1020,Z1808,Z2655⟩,⟨⟨Z516,Z3974,Z516,Z516⟩,(R u120 Z1218 120),(R u101 Z1987 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,Z1442,Z2222,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4138,Z922,Z922⟩,Z1646,Z2428⟩,⟨⟨(R Z326 u5 5),Z3922,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1069 85),(R Z1843 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z543,Z3992,Z543,Z543⟩,Z1282,(R u120 Z2043 120),(R u128 Z3097 128)⟩,⟨⟨Z707,Z4062,Z707,Z707⟩,Z1500,Z2266,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z946,(R Z4158 u126 126),Z946,Z946⟩,Z1728,Z2537⟩,⟨⟨(R Z379 u16 16),Z3939,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1111 85),(R u101 Z1892 101),Z2850⟩,⟨⟨Z562,Z4011,Z562,Z562⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2106 121),Z3263⟩,⟨⟨Z755,Z4079,Z755,Z755⟩,Z1540,Z2329,Z3524⟩⟩,⟨⟨⟨Z172,Z3878,Z172,Z172⟩,Z983,Z1763,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z447 65),Z3956,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z608,Z4027,Z608,Z608⟩,Z1423,Z2170,Z3323⟩,⟨⟨Z807,(R Z4100 u126 126),Z807,Z807⟩,Z1572,Z2373,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z812,Z4105,Z812,Z812⟩,Z1584,Z2385⟩,⟨⟨Z177,Z3885,Z177,Z177⟩,Z989,Z1775,Z2636⟩,⟨⟨Z463,Z3962,Z463,Z463⟩,Z1187,(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨(R Z613 u74 74),Z4033,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1431,(R (R Z2195 u44 44) u59 59),Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4124,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1605,Z2412⟩,⟨⟨Z193,Z3910,Z193,Z193⟩,(R Z1039 u116 116),Z1813,Z2663⟩,⟨⟨Z521,Z3980,Z521,Z521⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u121 Z3036 121)⟩,⟨⟨(R Z670 u69 69),Z4050,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1455 21),Z2254,Z3433⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4143,Z927,Z927⟩,(R u37 (R u1 Z1666 1) 37),Z2435⟩,⟨⟨Z335,Z3927,Z335,Z335⟩,(R u21 Z1078 21),Z1855,Z2823⟩,⟨⟨Z548,Z3997,Z548,Z548⟩,Z1319,Z2050,(R Z3155 u126 126)⟩,⟨⟨(R Z720 u74 74),Z4067,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1512,Z2275,Z3506⟩⟩,⟨⟨⟨Z150,Z3859,Z150,Z150⟩,⟨Z962,Z4166,Z962,Z962⟩,Z1750,Z2577⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,(R u21 Z1132 21),(R u101 Z1901 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4016,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1372,(R u58 Z2136 58),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z766,Z4084,Z766,Z766⟩,Z1556,Z2341,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z817,Z4111,Z817,Z817⟩,Z1588,Z2389⟩,⟨⟨Z181,Z3897,Z181,Z181⟩,Z1008,Z1791,(R Z2643 u116 116)⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,(R Z1205 u56 56),(R u37 Z1961 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z617 u74 74),Z4037,(R Z617 u74 74),(R Z617 u74 74)⟩,Z1435,Z2204,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4128,Z894,Z894⟩,(R (R Z1628 u28 28) u64 64),Z2417⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,(R u21 (R Z1059 u5 5) 21),Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z530,Z3984,Z530,Z530⟩,Z1229,Z2011,(R u121 Z3040 121)⟩,⟨⟨Z691,Z4054,Z691,Z691⟩,(R u85 Z1481 85),Z2259,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z4148,Z932,Z932⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z346,Z3931,Z346,Z346⟩,(R u21 Z1086 21),(R Z1868 u116 116),(R u120 Z2837 120)⟩,⟨⟨Z555,Z4001,Z555,Z555⟩,(R (R Z1338 u74 74) u122 122),(R u120 Z2056 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,Z1516,(R u101 Z2307 101),Z3512⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,Z970,Z1754,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z405,Z3949,Z405,Z405⟩,(R u21 Z1144 21),(R u37 Z1907 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4020,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1389,Z2148,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,Z1560,Z2345,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z826,Z4115,Z826,Z826⟩,Z1596,Z2394⟩,⟨⟨Z185,Z3901,Z185,Z185⟩,(R Z1015 u28 28),Z1799,Z2649⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z647,Z4041,Z647,Z647⟩,Z1439,Z2219,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4133,Z908,Z908⟩,Z1635,Z2425⟩,⟨⟨(R Z298 u69 69),Z3919,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),Z1837,Z2753⟩,⟨⟨Z539,Z3988,Z539,Z539⟩,(R u121 Z1274 121),Z2026,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z701,Z4058,Z701,Z701⟩,(R u85 Z1490 85),Z2263,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z943,Z4153,Z943,Z943⟩,Z1724,(R u128 Z2477 128)⟩,⟨⟨Z353,Z3935,Z353,Z353⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨⟨Z559,Z4005,Z559,Z559⟩,Z1358,(R u121 Z2096 121),(R u128 Z3241 128)⟩,⟨⟨(R Z748 u16 16),Z4076,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1532,(R u101 Z2317 101),Z3519⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,Z980,Z1758,Z2600⟩,⟨⟨(R u1 Z417 1),Z3953,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),(R u37 Z1915 37),(R u121 Z2936 121)⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,Z1393,(R (R Z2167 u74 74) u122 122),Z3320⟩,⟨⟨Z804,Z4097,Z804,Z804⟩,Z1566,Z2362,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z4119,Z830,Z830⟩,Z1601,Z2402⟩,⟨⟨Z189,Z3906,Z189,Z189⟩,Z1027,Z1809,Z2656⟩,⟨⟨Z517,Z3975,Z517,Z517⟩,Z1219,(R u101 Z1988 101),(R u121 Z3026 121)⟩,⟨⟨Z657,Z4045,Z657,Z657⟩,Z1445,Z2250,Z3418⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3760,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z923,(R Z4139 u126 126),Z923,Z923⟩,(R u128 Z1648 128),Z2429⟩,⟨⟨Z331,Z3923,Z331,Z331⟩,(R u85 Z1073 85),(R Z1844 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z544,Z3993,Z544,Z544⟩,Z1288,(R u120 Z2045 120),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z713,(R Z4063 u126 126),Z713,Z713⟩,Z1501,Z2269,Z3496⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨Z954,(R Z4159 u126 126),Z954,Z954⟩,Z1732,Z2541⟩,⟨⟨Z388,Z3940,Z388,Z388⟩,(R u85 Z1112 85),(R u101 Z1894 101),Z2851⟩,⟨⟨Z563,Z4012,Z563,Z563⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2109 121),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z759,Z4080,Z759,Z759⟩,Z1543,Z2330,Z3525⟩⟩,⟨⟨⟨Z173,Z3879,Z173,Z173⟩,Z984,Z1765,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z450 65),Z3958,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,Z1424,Z2188,Z3325⟩,⟨⟨Z808,Z4101,Z808,Z808⟩,Z1573,(R Z2376 u126 126),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z814,Z4106,Z814,Z814⟩,Z1585,Z2386⟩,⟨⟨Z178,Z3886,Z178,Z178⟩,Z995,Z1782,Z2639⟩,⟨⟨Z470,Z3963,Z470,Z470⟩,Z1193,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z614 u74 74),Z4034,(R Z614 u74 74),(R Z614 u74 74)⟩,Z1432,(R (R Z2196 u41 41) u59 59),Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4125,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1606,Z2413⟩,⟨⟨(R Z270 u5 5),Z3911,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1040 u116 116),Z1814,Z2667⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u121 Z3037 121)⟩,⟨⟨Z671,Z4051,Z671,Z671⟩,(R u21 Z1461 21),Z2255,Z3434⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z928,Z4145,Z928,Z928⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z336,Z3928,Z336,Z336⟩,(R u21 Z1079 21),(R Z1865 u116 116),Z2824⟩,⟨⟨Z550,Z3998,Z550,Z550⟩,Z1325,(R u120 Z2051 120),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z721,Z4068,Z721,Z721⟩,Z1513,Z2276,Z3508⟩⟩,⟨⟨⟨Z151,Z3860,Z151,Z151⟩,⟨Z967,(R Z4167 u126 126),Z967,Z967⟩,Z1751,Z2586⟩,⟨⟨Z402,Z3945,Z402,Z402⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4017,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1375,(R (R Z2139 u41 41) u44 44),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z768,Z4085,Z768,Z768⟩,Z1557,Z2342,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,(R Z4112 u126 126),Z820,Z820⟩,Z1591,Z2390⟩,⟨⟨Z182,Z3898,Z182,Z182⟩,(R Z1010 u28 28),Z1796,(R Z2644 u116 116)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R Z1206 u56 56),(R u37 Z1962 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,Z1436,Z2205,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,Z4130,Z895,Z895⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2420⟩,⟨⟨Z288,(R Z3916 u126 126),Z288,Z288⟩,(R u85 Z1060 85),Z1825,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z531,Z3985,Z531,Z531⟩,(R u121 Z1265 121),Z2016,(R u121 Z3041 121)⟩,⟨⟨(R Z692 u16 16),Z4055,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u85 Z1482 85),Z2260,Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,Z4149,Z933,Z933⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z347 u69 69),Z3932,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1103 85),(R Z1869 u116 116),(R u120 Z2838 120)⟩,⟨⟨Z556,Z4002,Z556,Z556⟩,(R (R Z1339 u74 74) u122 122),(R u120 Z2057 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z742,Z4072,Z742,Z742⟩,Z1525,(R u101 Z2310 101),Z3514⟩⟩,⟨⟨⟨Z157,Z3864,Z157,Z157⟩,Z971,Z1755,(R Z2592 u122 122)⟩,⟨⟨Z406,Z3950,Z406,Z406⟩,(R u85 Z1156 85),(R u37 Z1908 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1390,Z2154,Z3317⟩,⟨⟨Z774,Z4089,Z774,Z774⟩,Z1561,Z2349,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z827,Z4116,Z827,Z827⟩,Z1597,Z2395⟩,⟨⟨Z186,Z3903,Z186,Z186⟩,Z1016,Z1800,Z2650⟩,⟨⟨Z513,Z3972,Z513,Z513⟩,Z1216,(R u101 Z1985 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z648,Z4042,Z648,Z648⟩,Z1440,Z2220,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,Z4134,Z920,Z920⟩,(R u128 Z1639 128),Z2426⟩,⟨⟨Z300,Z3920,Z300,Z300⟩,(R u85 Z1066 85),(R Z1839 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,(R u121 Z1277 121),Z2029,(R u128 Z3084 128)⟩,⟨⟨Z705,Z4059,Z705,Z705⟩,(R u85 Z1493 85),Z2264,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z944,Z4156,Z944,Z944⟩,Z1726,Z2483⟩,⟨⟨(R Z375 u16 16),Z3937,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1109 85),(R u101 Z1890 101),(R u120 Z2842 120)⟩,⟨⟨Z560,Z4006,Z560,Z560⟩,(R (R Z1362 u25 25) u28 28),(R u121 Z2100 121),(R u128 Z3245 128)⟩,⟨⟨(R Z749 u16 16),(R Z4077 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1537,(R u101 Z2320 101),Z3521⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,Z981,Z1760,Z2601⟩,⟨⟨(R u65 Z443 65),Z3954,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R u121 Z2937 121)⟩,⟨⟨Z600,Z4025,Z600,Z600⟩,Z1421,(R (R Z2168 u74 74) u122 122),Z3321⟩,⟨⟨Z805,Z4098,Z805,Z805⟩,Z1569,Z2366,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4121,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1602,Z2404⟩,⟨⟨Z190,Z3907,Z190,Z190⟩,Z1036,Z1810,Z2657⟩,⟨⟨Z518,Z3976,Z518,Z518⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨⟨Z660,Z4047,Z660,Z660⟩,Z1446,Z2251,Z3420⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z924,Z4140,Z924,Z924⟩,(R u128 Z1650 128),Z2431⟩,⟨⟨Z332,Z3924,Z332,Z332⟩,(R u85 (R Z1075 u69 69) 85),Z1846,Z2798⟩,⟨⟨Z545,Z3994,Z545,Z545⟩,(R (R Z1309 u25 25) u28 28),Z2046,(R u121 Z3143 121)⟩,⟨⟨Z717,Z4064,Z717,Z717⟩,Z1503,Z2270,Z3500⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z956,Z4160,Z956,Z956⟩,Z1736,Z2560⟩,⟨⟨Z391,Z3941,Z391,Z391⟩,Z1129,(R u101 Z1895 101),Z2852⟩,⟨⟨Z564,(R Z4013 u126 126),Z564,Z564⟩,(R (R Z1366 u28 28) u59 59),Z2112,(R u128 Z3297 128)⟩,⟨⟨Z763,Z4081,Z763,Z763⟩,(R Z1550 u126 126),Z2332,Z3545⟩⟩,⟨⟨⟨Z174,Z3880,Z174,Z174⟩,Z985,Z1770,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z455 u74 74),(R Z3959 u126 126),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,Z1427,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3327⟩,⟨⟨Z809,Z4102,Z809,Z809⟩,Z1580,(R Z2379 u126 126),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z815,Z4107,Z815,Z815⟩,Z1586,Z2387⟩,⟨⟨Z179,Z3895,Z179,Z179⟩,Z996,Z1785,(R Z2641 u116 116)⟩,⟨⟨Z471,Z3964,Z471,Z471⟩,Z1196,Z1958,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z615 u74 74),Z4035,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1433,Z2198,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1608,Z2414⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R Z1041 u116 116),Z1815,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R u121 Z3038 121)⟩,⟨⟨Z677,Z4052,Z677,Z677⟩,(R u85 Z1475 85),Z2257,Z3436⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R Z4146 u126 126),Z929,Z929⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2457 u16 16) u44 44)⟩,⟨⟨Z343,Z3929,Z343,Z343⟩,(R u21 Z1080 21),Z1866,(R Z2829 u56 56)⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R Z1336 u122 122),(R u120 Z2053 120),Z3211⟩,⟨⟨(R Z722 u74 74),Z4069,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1514,(R u37 Z2278 37),Z3509⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,Z968,Z1752,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z403,Z3946,Z403,Z403⟩,(R u21 Z1142 21),Z1905,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4018,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1378,Z2144,(R u128 Z3309 128)⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1558,Z2343,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,Z4113,Z821,Z821⟩,Z1592,Z2391⟩,⟨⟨Z183,Z3899,Z183,Z183⟩,(R Z1013 u28 28),Z1797,(R Z2645 u116 116)⟩,⟨⟨Z475,Z3969,Z475,Z475⟩,Z1213,(R u37 Z1969 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z643 u5 5),Z4039,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1437,Z2217,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z898,(R Z4131 u126 126),Z898,Z898⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2421⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),Z1828,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z532,Z3986,Z532,Z532⟩,(R u121 Z1268 121),Z2020,Z3050⟩,⟨⟨(R Z695 u16 16),Z4056,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u85 Z1487 85),Z2261,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4151,Z936,Z936⟩,Z1712,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3933,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1104 85),(R Z1870 u116 116),(R u120 Z2839 120)⟩,⟨⟨Z557,Z4003,Z557,Z557⟩,(R (R Z1340 u74 74) u122 122),Z2059,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4073,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1527,(R u101 Z2311 101),Z3515⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z972,Z1756,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z408 1),Z3951,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u37 Z1910 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z597,Z4022,Z597,Z597⟩,Z1391,(R Z2164 u122 122),Z3318⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,Z1562,Z2354,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z828,Z4117,Z828,Z828⟩,Z1598,Z2399⟩,⟨⟨Z187,Z3904,Z187,Z187⟩,Z1018,Z1801,Z2651⟩,⟨⟨Z515,Z3973,Z515,Z515⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z651,Z4043,Z651,Z651⟩,Z1441,Z2221,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,Z4136,Z921,Z921⟩,(R u128 Z1645 128),Z2427⟩,⟨⟨(R Z323 u5 5),Z3921,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1068 85),(R Z1842 u44 44),(R Z2777 u56 56)⟩,⟨⟨Z542,Z3990,Z542,Z542⟩,(R u121 Z1280 121),(R Z2035 u56 56),(R u128 Z3085 128)⟩,⟨⟨Z706,Z4060,Z706,Z706⟩,Z1496,Z2265,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z945,Z4157,Z945,Z945⟩,Z1727,(R u121 Z2516 121)⟩,⟨⟨(R Z378 u16 16),(R Z3938 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1110 85),(R u101 Z1891 101),Z2849⟩,⟨⟨Z561,Z4008,Z561,Z561⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2102 121),(R u128 Z3247 128)⟩,⟨⟨Z754,Z4078,Z754,Z754⟩,Z1538,Z2325,Z3522⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,Z982,Z1761,Z2613⟩,⟨⟨(R u65 Z446 65),Z3955,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R u121 Z2938 121)⟩,⟨⟨Z601,Z4026,Z601,Z601⟩,Z1422,(R (R Z2169 u74 74) u122 122),Z3322⟩,⟨⟨Z806,(R Z4099 u126 126),Z806,Z806⟩,Z1571,Z2368,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4122 u126 126),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1603,Z2408⟩,⟨⟨Z191,Z3908,Z191,Z191⟩,(R Z1037 u116 116),Z1811,Z2661⟩,⟨⟨Z519,Z3978,Z519,Z519⟩,Z1222,(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨(R Z668 u69 69),(R Z4048 u126 126),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1447,Z2252,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z4141,Z925,Z925⟩,(R u128 Z1651 128),Z2432⟩,⟨⟨Z333,Z3925,Z333,Z333⟩,Z1076,Z1848,(R Z2804 u126 126)⟩,⟨⟨Z546,Z3995,Z546,Z546⟩,Z1315,(R u120 Z2047 120),(R u121 Z3144 121)⟩,⟨⟨(R Z718 u74 74),Z4065,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1504,Z2271,Z3501⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,⟨Z957,Z4161,Z957,Z957⟩,Z1737,(R Z2564 u49 49)⟩,⟨⟨Z396,Z3942,Z396,Z396⟩,(R u21 Z1130 21),(R u101 Z1896 101),Z2858⟩,⟨⟨Z565,(R Z4014 u126 126),Z565,Z565⟩,(R (R Z1367 u25 25) u59 59),Z2117,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z764,Z4082,Z764,Z764⟩,Z1553,Z2333,Z3546⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,Z986,Z1773,(R Z2619 u59 59)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,Z1180,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z611,Z4031,Z611,Z611⟩,Z1429,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨Z810,Z4103,Z810,Z810⟩,Z1582,Z2382,Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
