import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871887822876) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 106115557105825) (lf 69826438291503)) (node (node (lf 1384585) (lf 11274838056) (lf 1384585) (lf 1384585)) (lf 15906349229) (lf 14832738501) (lf 16577650871)) (node (node (lf 118208171532435) (lf 16913186940) (lf 118208171532435) (lf 118208171532435)) (lf 6936804533563976614036) (lf 14832853147) (lf 3416479)) (node (lf 7010483411371519295630) (lf 106115557187765) (lf 9003074085041039229124) (lf 3539285))) (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1613893) (lf 15906513073)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 16040714439) (lf 16846119099)) (node (node (lf 828750302433935496) (lf 16912449643) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107859607) (lf 1135030266232520908) (lf 3211559)) (node (lf 123708011454623) (lf 9298023808194401697964) (lf 108203214782563297027211302) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 139648580960286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 118211393151111) (lf 2023669)) (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 1843409) (lf 1139544861982818492)) (node (lf 120407194820755) (lf 12416622761) (lf 123710025097375) (lf 3424565)) (node (lf 1351843) (lf 69823216672815) (lf 1908967) (lf 3539321))) (node (node (node (lf 13356032135) (lf 1835171) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 1679555) (lf 16980549861)) (node (node (lf 12147925125) (lf 15302418532) (lf 12147925125) (lf 12147925125)) (lf 3557187603) (lf 1531274456344330260) (lf 1148553160883421374)) (node (lf 8117288054694580748428) (lf 1548349) (lf 1013431976714698912) (lf 3473729)) (node (lf 125905692598437) (lf 140200551833759) (lf 68726792429645) (lf 86871082516496)))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 869299194305052832) (lf 16040911055)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 14832738445) (lf 2056315)) (node (node (lf 118209782210711) (lf 1835115) (lf 118209782210711) (lf 118209782210711)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3522823)) (node (lf 8191210140077751713934) (lf 139100906021045) (lf 9003074083391570215076) (lf 3514795))) (node (node (node (lf 2483200005) (lf 98966650126366) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 13758931077) (lf 1071986469257216176)) (node (node (lf 88520417992841) (lf 138550545711156) (lf 88520417992841) (lf 88520417992841)) (lf 12819226767) (lf 16040714383) (lf 14020102025499227553884)) (node (node (lf 101165808402568) (lf 139654889193596) (lf 101165808402568) (lf 101165808402568)) (lf 9076653869361651925142) (lf 1135030266232406172) (lf 3457321)) (node (lf 106113677893777) (lf 35738356244535) (lf 9076870068535266394278) (lf 3342703))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 15637995717) (lf 2007219)) (node (node (lf 29139004465171) (lf 15033958464) (lf 29139004465171) (lf 29139004465171)) (lf 11879702673) (lf 1728595) (lf 69827243663423)) (node (lf 981886983952621714) (lf 4228358203) (lf 140202699579599) (lf 3359031)) (node (lf 1351717) (lf 106115691405471) (lf 15638241449) (lf 3391869))) (node (node (node (lf 1188959098322862084) (lf 15436374118) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4094009381) (lf 1794255) (lf 2023543)) (node (node (lf 30238650327047) (lf 1925187) (lf 30238650327047) (lf 30238650327047)) (lf 12550840499) (lf 122609976533143) (lf 8658083905)) (node (lf 8117414157133615890572) (lf 33539064504349) (lf 6913040483) (lf 3211591)) (node (lf 99517413499013) (lf 9371810785588751483038) (lf 16980484325) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 100617059360903) (lf 565315) (lf 16040714415)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 6375989319) (lf 8523833435)) (node (node (lf 12416376981) (lf 126459138850916) (lf 12416376981) (lf 12416376981)) (lf 11437260579116744491030) (lf 8389369885) (lf 3227927)) (node (lf 35736342749201) (lf 106115557073053) (lf 61029942616103) (lf 3539301))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 1630279) (lf 1007735)) (node (node (lf 7674638256168252850312) (lf 13087719478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 15101206735) (lf 139105067180221)) (node (lf 32437673631771) (lf 106115288719541) (lf 1576312102422429726) (lf 3244331)) (node (lf 15100813457) (lf 69823350956087) (lf 9076870067985174806694) (lf 3424627))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 127557309087940) (lf 2023603)) (node (node (lf 3557007381) (lf 15772155968) (lf 3557007381) (lf 3557007381)) (lf 11879686289) (lf 14430134419) (lf 115457138711704186097745982)) (node (lf 85837127663781805736280076) (lf 12685107379) (lf 9371954918371161129118) (lf 3522871)) (node (lf 55528894308389) (lf 140200686117047) (lf 909419) (lf 3539325))) (node (node (node (lf 1122439) (lf 1925283) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 1053962173398220994) (lf 8523800679)) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (lf 12550824083) (lf 1108007568553951382) (lf 3187075)) (node (lf 34636831121431) (lf 68723839311925) (lf 57731139264549) (lf 3162443)) (node (lf 8412490009117514285188) (lf 11806492703664705601568) (lf 16980484269) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 1614019) (lf 16040960209)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 14966989007) (lf 16980599003)) (node (node (lf 10805747849) (lf 15435915366) (lf 10805747849) (lf 10805747849)) (lf 11437512784544503480342) (lf 139103322218701) (lf 3522847)) (node (lf 123705863954589) (lf 139100905971885) (lf 108203214782563847118798918) (lf 3457383))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 128104984289417) (lf 15503909063) (lf 1007667)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 14027432081) (lf 1139548161054703804)) (node (lf 120407194837147) (lf 12953526455) (lf 123710025162959) (lf 3457327)) (node (lf 303139) (lf 34638576148511) (lf 7047274537) (lf 3408249))) (node (node (node (lf 10134610055) (lf 1597603) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 127557309087880) (lf 1859795)) (node (node (lf 12147925139) (lf 1753283) (lf 12147925139) (lf 12147925139)) (lf 7084346957107568115856) (lf 679957) (lf 1148555360443678942)) (node (lf 121506840682637) (lf 16845889723) (lf 123709890896033) (lf 3178813)) (node (lf 88255274378863047984037892) (lf 140200551866551) (lf 1958123) (lf 3441023))) (node (node (node (lf 1122437) (lf 17046986878) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 7315628109) (lf 17114783959)) (node (node (lf 12282159239) (lf 15302574180) (lf 12282159239) (lf 12282159239)) (lf 1387137825643986964) (lf 1794139) (lf 3260675)) (node (lf 86441664369572614550798350) (lf 33538661785629) (lf 13134550210374361710628) (lf 3342667)) (node (lf 56628003282983) (lf 106115691421857) (lf 139104127393965) (lf 126453501706256))))) (node (node (node (node (node (lf 286725) (lf 10469269532) (lf 286725) (lf 286725)) (lf 56628540137479) (lf 106115288670369) (lf 13503516619794991923246)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 15906480325) (lf 1056887)) (node (node (lf 118209782145171) (lf 17047404670) (lf 118209782145171) (lf 118209782145171)) (lf 9002857885867424759972) (lf 14967070931) (lf 3514795)) (node (lf 8191075032088930599054) (lf 106115557187741) (lf 9003074085041039229092) (lf 3391835))) (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 6778626117) (lf 15638077617)) (node (node (lf 927837191354318991) (lf 126455917625396) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 87970997764232) (lf 16913358972) (lf 87970997764232) (lf 87970997764232)) (lf 105015642742935) (lf 1008927827197264028) (lf 3375401)) (node (lf 10805813393) (lf 9298023808194401632412) (lf 128108608413863) (lf 3162479))) (node (node (node (lf 1105927) (lf 11274616867) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 127008023044231) (lf 2056437)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 97318524493969) (lf 15101206673) (lf 2089087)) (node (lf 981871590655615122) (lf 12953526441) (lf 140202833862815) (lf 3473717)) (node (lf 1368227) (lf 69823216672799) (lf 15638257833) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 1794253) (lf 16980549813)) (node (node (lf 810733704834072708) (lf 15435874371) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959873587) (lf 122609976631495) (lf 9408965512754617893054)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 123709957996704) (lf 3522881)) (node (lf 99517145063557) (lf 140200551768223) (lf 68726792429613) (lf 9663963152)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 869299194036617376) (lf 16040911023)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 15906480269) (lf 8523849851)) (node (node (lf 118209782145159) (lf 1925344) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424645268) (lf 1810525) (lf 3178761)) (node (lf 1318945) (lf 139100906021021) (lf 9003074085041038983332) (lf 3375461))) (node (node (node (lf 4630683653) (lf 100066161770526) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 15369543813) (lf 130857723101360)) (node (node (lf 7674566190327676371080) (lf 139650057355316) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 8781650092566125265038) (lf 14020102025499227553852)) (node (lf 101165808386184) (lf 9076626847213796245654) (lf 1826911) (lf 3522857)) (node (lf 123705863938193) (lf 69823350956091) (lf 8781695141208057757862) (lf 3482023))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 13356277897) (lf 2056439)) (node (node (lf 1946329107) (lf 125357211287616) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 745555) (lf 115457138711704186634747998)) (node (lf 1286173) (lf 8254906427) (lf 122609976598687) (lf 3408183)) (node (lf 29140078370853) (lf 140200686117051) (lf 15638241449) (lf 3416479))) (node (node (node (lf 9731907719) (lf 876579) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 1925327) (lf 1040503)) (node (node (lf 1252017190627065862) (lf 1597547) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12148170899) (lf 135804116066455) (lf 8658067521)) (node (lf 1302559) (lf 68723570860085) (lf 15504023779) (lf 3227975)) (node (lf 125906229502117) (lf 1581121) (lf 15906676941) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 14362574876) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 581699) (lf 140203773452495)) (node (node (lf 918828892453732493) (lf 139649252048936) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468967) (lf 7449731143) (lf 8523833403)) (node (node (lf 10805764233) (lf 15772450916) (lf 10805764233) (lf 10805764233)) (lf 11437512784544503578662) (lf 139103322218715) (lf 3277079)) (node (lf 35736342732817) (lf 139101174472877) (lf 61029808365639) (lf 3359079))) (node (node (node (lf 13221568645) (lf 14362591262) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 1468216364241534982) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 14362787894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 123709085573265) (lf 139104664527037)) (node (lf 50029859676187) (lf 101717107974313) (lf 123710025195735) (lf 3309867)) (node (lf 15101075617) (lf 35738356146207) (lf 1908841) (lf 3539315))) (node (node (node (lf 10134560903) (lf 548899) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 114362498449544) (lf 2056419)) (node (node (lf 3556941829) (lf 138551351017536) (lf 3556941829) (lf 3556941829)) (lf 12953460905) (lf 14698569875) (lf 115457138711701987074490430)) (node (lf 85837127663781805736230924) (lf 12685107355) (lf 9371950412022486253726) (lf 3359035)) (node (lf 55528088969221) (lf 106115691307167) (lf 876643) (lf 3359103))) (node (node (node (lf 9731907717) (lf 16912449571) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 1679437) (lf 8523800631)) (node (node (lf 10671546503) (lf 17046683715) (lf 10671546503) (lf 10671546503)) (lf 1482805) (lf 1108003719927611542) (lf 3195139)) (node (lf 52229017165847) (lf 35738221912093) (lf 59930430971941) (lf 3195211)) (node (lf 8412526037914533249156) (lf 11806492703664705503264) (lf 15906480301) (lf 14362476560)))) (node (node (node (node (lf 1335443) (lf 10469859356) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1630403) (lf 16040960177)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 16040730831) (lf 16980598971)) (node (node (lf 12416458901) (lf 15772467302) (lf 12416458901) (lf 12416458901)) (lf 101717107957927) (lf 123709890863261) (lf 3178789)) (node (lf 10805829777) (lf 139100905971869) (lf 108203214782563847118798886) (lf 3539303))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 14430036103) (lf 811059)) (node (node (lf 10403094675) (lf 12214689846) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 15101206733) (lf 1139548161054572732)) (node (lf 102814874558611) (lf 12416639145) (lf 140202833862871) (lf 3244337)) (node (lf 319523) (lf 69823216705591) (lf 7047258153) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1753123) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 127557309071496) (lf 1859763)) (node (node (lf 99516339626131) (lf 1835075) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 761877) (lf 1148555360443678910)) (node (lf 121508719763613) (lf 12550824091) (lf 123709958095056) (lf 3375425)) (node (lf 88255274414894044026257412) (lf 140200551866527) (lf 1925347) (lf 3539327))) (node (node (node (lf 11342520453) (lf 98967321215016) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 14027432133) (lf 17114783927)) (node (node (lf 14429642887) (lf 15436791910) (lf 14429642887) (lf 14429642887)) (lf 1387141674136010772) (lf 6376104027) (lf 3293443)) (node (lf 88521357582479) (lf 68723570810925) (lf 128108474179749) (lf 3391829)) (node (lf 30239321546759) (lf 106115691389105) (lf 9298226494919463764140) (lf 15771762704))))) (node (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 869299194305118384) (lf 13503584176538449985582)) (node (node (lf 24740957921293) (lf 14362673192) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 13758931085) (lf 1056873)) (node (node (lf 100615985488007) (lf 15302656100) (lf 100615985488007) (lf 100615985488007)) (lf 9002857885867424759956) (lf 14967070875) (lf 3547567)) (node (lf 8191210140627843104918) (lf 139101174472891) (lf 8707908163813707907236) (lf 3211615))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (lf 57727649128487) (lf 6778560517) (lf 130857723298000)) (node (node (lf 927837191354310790) (lf 12080472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 16040845519) (lf 2072701)) (node (node (lf 101165808402580) (lf 17046683755) (lf 101165808402580) (lf 101165808402580)) (lf 7010591510958326464662) (lf 1135030266232520860) (lf 3408169)) (node (lf 12953329821) (lf 9298010295745849426076) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 8486466157489704943750) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 1712273) (lf 70927023824959)) (node (lf 981886983952629915) (lf 864792845495992488) (lf 140202699612375) (lf 3506485)) (node (lf 1466531) (lf 69823216607263) (lf 15638257833) (lf 3219847))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1925325) (lf 16443547829)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 118211661586583) (lf 8658083965)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 123709823778976) (lf 3547567)) (node (lf 125906229469349) (lf 7084410014100092207262) (lf 13429720636300764741676) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 869298094524989600) (lf 17114718415)) (node (node (lf 112710479093893) (lf 11275165736) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 8707854109071898083468) (lf 8389615707)) (node (node (lf 7896026205551422750854) (lf 16913268860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 8389369947) (lf 3178773)) (node (lf 18144022470673) (lf 106115557138605) (lf 1892455) (lf 3391845))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 125907840311429) (lf 130857454665904)) (node (node (lf 7674638247921714299016) (lf 105565330604086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 15101206735) (lf 14020102025499227422780)) (node (lf 1269787) (lf 9076653869361651826838) (lf 69825364451359) (lf 3162411)) (node (lf 123708011454621) (lf 35738356211759) (lf 9076843046387410583718) (lf 3359091))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 15638077639) (lf 2023651)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 11879686313) (lf 679955) (lf 115457138711704186634747966)) (node (lf 85835946946058649289785356) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3424567)) (node (lf 55528357437477) (lf 106115691372719) (lf 1908905) (lf 3441021))) (node (node (node (lf 9731907719) (lf 1925155) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 1794243) (lf 974951)) (node (node (lf 10671546515) (lf 1925315) (lf 10671546515) (lf 10671546515)) (lf 12550856883) (lf 1108007568553951430) (lf 1729453183866994752)) (node (lf 18144022454295) (lf 35738221977645) (lf 8634112179769926238370) (lf 3293511)) (node (lf 125906229436549) (lf 11806208975238779502624) (lf 15906676909) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 15033663516) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 680003) (lf 9372022478413690945710)) (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 7449862223) (lf 8255135803)) (node (node (lf 12416458903) (lf 138553766936676) (lf 12416458903) (lf 12416458903)) (lf 11437512784544503578646) (lf 123709890977949) (lf 3490077)) (node (lf 10805829789) (lf 139101174472861) (lf 61029808365607) (lf 3408231))) (node (node (node (lf 10000375941) (lf 15033679902) (lf 10000375941) (lf 10000375941)) (lf 128105521160359) (lf 14430101703) (lf 1007715)) (node (node (lf 1204243) (lf 15033876534) (lf 1204243) (lf 1204243)) (lf 26941189333009) (lf 15101206733) (lf 139104127525053)) (node (lf 87421711769747) (lf 12416639157) (lf 140202833862875) (lf 3326251)) (node (lf 8265006124671624773776) (lf 69823350956079) (lf 7047274597) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 1044949476048404616) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 139650862661696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879653521) (lf 981902380672499858) (lf 115457101795695841518534718)) (node (lf 121506572230805) (lf 16845873339) (lf 123710025212065) (lf 3391803)) (node (lf 55528894341157) (lf 140200686117039) (lf 1007723) (lf 3383707))) (node (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 6241755205) (lf 7986798647)) (node (node (lf 12282224791) (lf 17047249022) (lf 12282224791) (lf 12282224791)) (lf 1387141674136125476) (lf 1108007568553853078) (lf 3227907)) (node (lf 52229017165839) (lf 68723839311917) (lf 13134568226422340206660) (lf 3244363)) (node (lf 1368103) (lf 11806492703664571285536) (lf 139104127590605) (lf 15033565200)))) (node (node (node (node (lf 1597587) (lf 15771861020) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 1728707) (lf 16040927409)) (node (node (lf 113810124972175) (lf 14362771508) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 14027448463) (lf 17114816731)) (node (node (lf 12416360585) (lf 138553901154406) (lf 12416360585) (lf 12416360585)) (lf 105015777091751) (lf 139103322218653) (lf 3227941)) (node (lf 12953329823) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3178861))) (node (node (node (lf 13221666949) (lf 15771877406) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 15503777927) (lf 679987)) (node (node (lf 14161191059) (lf 15772074038) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 123709085556881) (lf 1139548160517701820)) (node (lf 120407060603027) (lf 106115288703145) (lf 123710025162911) (lf 3375413)) (node (lf 417827) (lf 69823216705567) (lf 15638257893) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1753251) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 10537312389) (lf 1835203) (lf 10537312389) (lf 10537312389)) (lf 3691421747) (lf 565269) (lf 1148555360443547838)) (node (lf 121506572181645) (lf 16845856923) (lf 1013431976714698912) (lf 3408193)) (node (lf 99517413531813) (lf 105015642808479) (lf 2056427) (lf 3178881))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 14832771277) (lf 16577781975)) (node (node (lf 14429905047) (lf 1753195) (lf 14429905047) (lf 14429905047)) (lf 103916265447589) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 122608365609119) (lf 68723570810909) (lf 130307497435301) (lf 3473749)) (node (lf 56628540153895) (lf 106115691389089) (lf 1957999) (lf 138548129792016))))) (node (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 100617059377319) (lf 869299194305118368) (lf 17114718439)) (node (node (lf 42333143965709) (lf 15033761832) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 15906611405) (lf 206716776923240)) (node (node (lf 118208171532423) (lf 15436873830) (lf 118208171532423) (lf 118208171532423)) (lf 9002839869819446395028) (lf 14698569883) (lf 3383707)) (node (lf 8191210140627843072142) (lf 103916399665309) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 4630585349) (lf 92369580261406) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15369609413) (lf 130857723297968)) (node (node (lf 1187857) (lf 15772057652) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14966972559) (lf 68726792364093)) (node (node (lf 101165137297544) (lf 17047576702) (lf 101165137297544) (lf 101165137297544)) (lf 9076653869361651925158) (lf 1135028616763637916) (lf 3424553)) (node (lf 15100813469) (lf 1564735) (lf 9076870068535266394310) (lf 3285391))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 14027382981) (lf 2007251)) (node (node (lf 1220629) (lf 14362869824) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 15101206673) (lf 70927023726655)) (node (lf 981886983818403986) (lf 1531963) (lf 122610245099679) (lf 3522869)) (node (lf 1859747) (lf 106115691405495) (lf 1908965) (lf 3375485))) (node (node (node (lf 22541129293831) (lf 15435874339) (lf 22541129293831) (lf 22541129293831)) (lf 7315267629) (lf 1695939) (lf 138554908639412)) (node (node (lf 30238650327059) (lf 876611) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 135804653068487) (lf 70927023841345)) (node (lf 8117414155484147122316) (lf 68723839311931) (lf 1859683) (lf 3162439)) (node (lf 125905424130181) (lf 9371810785588751548590) (lf 13429788191944845393964) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 1597507) (lf 17114718383)) (node (node (lf 774704907479523460) (lf 15771959336) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228243495) (lf 1695823) (lf 8389615675)) (node (node (lf 10805764245) (lf 17047486590) (lf 10805764245) (lf 10805764245)) (lf 34638307680295) (lf 8389369933) (lf 3211543)) (node (lf 35736342749213) (lf 139101174472885) (lf 57731273482279) (lf 3457381))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 1026932878448541828) (lf 129757943038128)) (node (node (lf 7674638256168252850316) (lf 12214362166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 1712335) (lf 14020102025498287898684)) (node (lf 17044376608787) (lf 9076653868811560468630) (lf 69825364353055) (lf 3195179)) (node (lf 12953329809) (lf 35738356211743) (lf 9076870068535266164902) (lf 3391859))) (node (node (node (lf 79187223900077411688054791) (lf 12885426211) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417379) (lf 15637995657) (lf 2023635)) (node (node (lf 29139004465157) (lf 12885778496) (lf 29139004465157) (lf 29139004465157)) (lf 12953460909) (lf 14698602707) (lf 115457138711704186634616894)) (node (lf 85837127663781805736280084) (lf 12819341499) (lf 140202699514015) (lf 3473719)) (node (lf 29139809902597) (lf 106115691372703) (lf 893035) (lf 3506557))) (node (node (node (lf 11342520455) (lf 1335403) (lf 11342520455) (lf 11342520455)) (lf 90673421238059478307602444) (lf 1925339) (lf 974903)) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 999917328870719638) (lf 3162371)) (node (lf 52229017165851) (lf 35738221977629) (lf 1876069) (lf 3342663)) (node (lf 6641602578041397330052) (lf 11806492703664705601584) (lf 16980484301) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 811075) (lf 16040960233)) (node (node (lf 43432789811215) (lf 105565196386356) (lf 43432789811215) (lf 43432789811215)) (lf 7449600047) (lf 14027448519) (lf 17114833147)) (node (node (lf 12416376969) (lf 139653278580836) (lf 12416376969) (lf 12416376969)) (lf 11437512780695877238806) (lf 139103053766813) (lf 3522845)) (node (lf 88521357631633) (lf 103915996946589) (lf 61029808136231) (lf 3424615))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 128105521225897) (lf 15503843527) (lf 1007699)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 1712333) (lf 1139548161054703836)) (node (lf 102815008792731) (lf 106115288719529) (lf 123710025195679) (lf 3391789)) (node (lf 1335331) (lf 69823350956063) (lf 57731273498665) (lf 3375481))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 127556637982856) (lf 2056371)) (node (node (lf 10537312403) (lf 1753155) (lf 10537312403) (lf 10537312403)) (lf 12953460881) (lf 761939) (lf 140203773386943)) (node (lf 103914386186381) (lf 12819325083) (lf 123710025113761) (lf 3522875)) (node (lf 55528894275589) (lf 105015911309471) (lf 1941739) (lf 3408255))) (node (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 15906250925) (lf 7315497029) (lf 17114783975)) (node (node (lf 14429708439) (lf 1835222) (lf 14429708439) (lf 14429708439)) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 3252619)) (node (lf 34636696870935) (lf 68723839311901) (lf 13134568226422340206628) (lf 3293515)) (node (lf 30239724216359) (lf 106115691421873) (lf 139104127590573) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1859779) (lf 16040730801)) (node (node (lf 927828394321764486) (lf 15033860148) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702671) (lf 14966972615) (lf 17114816699)) (node (node (lf 12416458889) (lf 139653412798566) (lf 12416458889) (lf 12416458889)) (lf 105015777091735) (lf 139103053652125) (lf 3309861)) (node (lf 15100813471) (lf 7084401006900703232156) (lf 108203214782563847118569510) (lf 3309933))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 127008023109831) (lf 13651140118577370775602)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 14027432081) (lf 9335178535360133824700)) (node (lf 120409073885339) (lf 12953526453) (lf 140202833862863) (lf 3391797)) (node (lf 811043) (lf 34638307647519) (lf 15638257893) (lf 3473785))) (node (node (node (lf 13355901063) (lf 1835043) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 1695949) (lf 9224480056518695862450)) (node (node (lf 12147990677) (lf 15301640259) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 6241689621) (lf 1148555359906676926)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 123709958095008) (lf 3440961)) (node (lf 95119098552453) (lf 140200551833775) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 1187977) (lf 105564391079976) (lf 1187977) (lf 1187977)) (lf 12684992653) (lf 15906513101) (lf 16577781943)) (node (node (lf 100615985488019) (lf 1925334) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 14967087323) (lf 3350935)) (node (lf 122608365592719) (lf 95507501207548606221221916) (lf 134705543946405) (lf 3490133)) (node (lf 56627600613383) (lf 106115691323553) (lf 69826438291535) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae0c783af07e1 0xc9619286510659 0xc0618086490615 0x1b3a196c2e70651) (w 0x19cc1e1892d8d16 0xf2c1ea825e925f 0x1e363e5878c8797 0x1af636086430d79)) (q (w 0x1b0633c854909d9 0x1f22498c7d50e91 0x19142c549338f96 0x7dc18945858b0a) (w 0x1cc40ec824b0782 0x1bd437886f70e36 0x162e339800b0dde 0x24d632786550db1))) (q (q (w 0x5840b483530291 0x24e631c8314926f 0xb7418a493b8d9e 0x24fe34b86b6927b) (w 0x3dc4a0c67909e1 0x25163ea87d29287 0x251e35686cf0f8e 0x252607680f3003d)) (q (w 0x13be277864f09e9 0x22824a5c539086a 0x1ada4a6c8a90bd2 0x67c094494f8c96) (w 0xf241e9825e92a3 0x254e0ce81288793 0x1eda4aac5690b31 0x1aea4abc7d30faa)))) (q (q (q (w 0x1f2c3ae49598d2e 0x25763e2877292b7 0x257e0d9819d1069 0x156a4b0c3430252) (w 0x198c4ac49638982 0x18fa4b3c38f12cb 0x1b3a3d6c7070f5a 0xf8c12f49698dd2)) (q (w 0x1d063de874092d7 0x258644389611191 0x25840d9819f1059 0x10ec03149618252) (w 0x25be498873c92db 0xf8419449718626 0x1f2c3bd49738cf6 0x25d62f485808ef7))) (q (q (w 0x10e433e820d0b59 0x231c43f88cd115a 0x25e64ad873e92ef 0x1714466497b87da) (w 0x13ca4bbc87f12ee 0x14f4278497d8872 0x260634b86b892ff 0x19e42a6843b09e9)) (q (w 0x260e21d84ee89eb 0x260a4c2c3b10d9d 0x1f543ad49878a76 0x262e2da89049313) (w 0x1d6a4c6c4c108b1 0x1d0417d498f9262 0xc124c8c3ed0ebe 0x1c3c07549938ca2))))) (q (q (q (q (w 0x2656165825e8e1f 0xa4614a82910625 0xc4a14ac2d30819 0x13042b249978e92) (w 0x266e16e82f89333 0x1af24cec54d09dd 0x1c0c38a499f8bd2 0x1ccc3c387768e07)) (q (w 0xc1238ac24b08ba 0xb4c20249a185d6 0x269621d801e9347 0x269e331838f0d75) (w 0x1cd612586ff0e69 0x13ca4b8c9711335 0x1f2c3dc49a98c8e 0x19bc4b849ab8e7e))) (q (q (w 0x19ec194497185ba 0x26be0308240935b 0x15e24d8c20b0649 0x15344a149b38c76) (w 0x22141a0889c9287 0x1c463da8710936b 0x26de43d833b1129 0x26dc1a0833510f9)) (q (w 0x115c23d8458936f 0x26ee138825e9373 0x22ea4dec7cb0e7d 0x1af24dfc88d0676) (w 0x270e28f89c18bde 0x27163bf87890e89 0x7a4e3c5050aa1 0x81c19249c985de)))) (q (q (q (w 0xf661ec825e9397 0x1dfa3e9c9890fa5 0x6cc44b477f8f12 0x106c4d24789913e) (w 0x69c0d288c89313 0x69c0ca8834934b 0x7040e18240939b 0x27462ef86bc939f)) (q (w 0x1d7c4e9c7bd0f75 0xfcc4ebc68713ab 0x276e299898293b3 0x1e4a4eec53d09dd) (w 0x27863c589df8faa 0x13044f1c5e90c49 0x193c32e832a93cb 0x27a634c850893cf))) (q (q (w 0x26420c0c0bb0301 0x146435d499186de 0x12ec28c855a93d7 0x27be33d832a93db) (w 0x158a399c7330495 0x157a4f8c19f0a86 0x128430a49f38a02 0x27de241862493eb)) (q (w 0x19fc21e89c90655 0x120423849c9841a 0x158c2b2849f09fe 0x27ee32486b693f3) (w 0x27f6269813d0a11 0xb2e16581dd0489 0x1cfc18a87010e95 0x27fe337899b05ba)))))) (q (q (q (q (q (w 0x28060d280df0255 0x20c64128831003d 0x280e07b80fb01e2 0x217446c89491065) (w 0x1a0419549499406 0x70c0e2884d140b 0x17341698242940f 0x6941ca840c9413)) (q (w 0x28364c783f09417 0x1f323a0c7410f99 0x1d043564a0f8f7a 0x284603f81228e83) (w 0xc42509c07f0251 0x28561d7892b131e 0x1ab418989310f8d 0x285e34583b10ce6))) (q (q (w 0xc4a50cc63305e9 0x28341894a1b8762 0x1f22506c6730762 0x28761f8895b92b6) (w 0x287e39f87cb0e49 0x3740954a218456 0x2896350865e9447 0xbd2513c4b708b5)) (q (w 0x25743d24a298e82 0x28b63018a2b88ba 0x1b62517c1c90455 0x1ef43a64a318d2e) (w 0x1b3c189874d8fb2 0x28d63da86f49467 0x97a51bc00b0e62 0x1ef43934a398732)))) (q (q (q (w 0x28e61c48a388e4f 0x11740058a350ee9 0x28ee16e82f4946b 0x142251ec6350aed) (w 0xc4a51fc1390a2e 0x290e3398a4185ba 0xe2e1c5839d04bd 0x1bf2522c1d10af1)) (q (w 0xbac06246fd8dfe 0xf5c13c825e8dff 0xb9c1968307060a 0x2926176865e948f) (w 0x1b3a4d0c0db1341 0x7441154a4b8d12 0x293e176825e949b 0x28ca521c3b11485))) (q (q (w 0x1a6432f4a518762 0x29561e3840694a7 0xfc252bc7c70d59 0x296e17b8a5992f2) (w 0x297631682770c49 0x97a52fc6250bf6 0x256c3554a618d3e 0x1bdc37a800a94c7)) (q (w 0x1bde38389968deb 0x1c1e151829b0809 0x189c316847f0bf5 0x29962678a24932f) (w 0xca2533c4770d51 0x29a60e18213149e 0x229a535c2e70605 0x1c143954a6d85ce))))) (q (q (q (q (w 0x1d4638287508e57 0x1d1a537c3a70d99 0x28dc12547058e0a 0x28de2ef86a88e8f) (w 0xc4a398c7310495 0x1dd422e4a718c76 0x29ce1c0825e8eeb 0xe1e1cb838704bd)) (q (w 0x1c921cbc5e90b05 0x9e41824a758f1a 0x286e3398a1a94ef 0x1b3a53cc5f70b05) (w 0x1bbc0054a7b8c72 0x1eac39446ef8de2 0x1ca62ee8a608de3 0x1b6a530c2ed06bd))) (q (q (w 0x18cc1884a7d8d2e 0xb7418b43118632 0x39429584f08633 0x2a0631c86ac94ff) (w 0x1cfc3e48a8385ee 0xb6c19447018e02 0x1f2609a80c48e7f 0x2a0a542c3db0dc5)) (q (w 0x2aa3e7c7cf0e8a 0x19cc5284a8780e6 0x2a263ea872294a3 0x65409247498e92) (w 0x2a361d78a409517 0x197a547ca5905e9 0x1e12548c35d06b6 0x2a1a3c2c45d12ba)))) (q (q (q (w 0xd4c1d0495d8112 0x2a1634f8a849527 0x4aa54ac2a50141 0xdf44064a978102) (w 0x29ce1c68a729533 0x158254dc2790745 0x157254ec50b0316 0x125c2ae4a9f8a7a)) (q (w 0x2a8e395822a9543 0x2a9617c863b0aed 0x2a9e316847f0c4d 0x1b52152c2a50149) (w 0xc0a554c5990c6a 0x9dc35c865704e2 0x2aae163840a84ef 0x1c5204dc09b0161))) (q (q (w 0x114a556c1310266 0x1ef43ec4aaf8982 0x93412883e89563 0x133c29984ec9567) (w 0x40c26884f2956b 0x14ec36e4ab78d02 0x29ca55cc68107a2 0x97a55dc38f1246)) (q (w 0x97a1c1c3830722 0xb3c2064abd859e 0xba40f88302957f 0x1841954ac184a2) (w 0x180438a4ac380be 0x130422d4ac58bfe 0x2b26285855a958f 0x86a565c56b0b51))))))) (q (q (q (q (q (q (w 0x279c1948acd8546 0x1540944acf8cba 0xca45618acc95a3 0x2b3607e84f30656) (w 0x102c20683cd0705 0x97c1c18a5495a7 0x295656982cf058e 0x2afa56ac2c714e5)) (q (w 0x12d42b24abf871a 0x1ae256cc51915af 0x2ac43cb4adb8bbe 0xb3c1e44ab18daa) (w 0x1e6256ec407081a 0x12c42b147998f56 0x2b8629e856295bf 0x2b34571c0fd140d))) (q (q (w 0x2b9629c8562959b 0x14542af4ae78962 0x2a243c94ae98a66 0xa6c07c821a8f27) (w 0x2a2619383290386 0x24b2575c0791445 0x27142704aed874e 0x13cc2d1832a938b)) (q (w 0x1eac3c74aef81fa 0x4a401781248f1f 0xc141a78a9a95e3 0x37c1804a9b860e) (w 0x2bd614d840a95e7 0x10341e383cd1579 0x283c3dd4abd880e 0x4de09b835e8f77)))) (q (q (q (w 0x283e01780310601 0xa8c191805d042d 0x2bde2f486b88647 0x26ea57cc6b91245) (w 0x15c2d649bb853a 0xc2c17489ba95f7 0x1b6a185c40d060a 0xf2c5554afd8ca6)) (q (w 0x191432d830295ff 0x2c0e30386d89603 0x2c16322865b060d 0x252583c47f0ac9) (w 0x1bf40054b098916 0x54c0428aac8dfb 0x16a2585c18d029e 0x14cc2774b0d8cee))) (q (q (w 0x102c155862a961f 0x14ec2774b11858e 0x16f433e85ac9627 0x2bd41934b158ad6) (w 0xf345394af5879a 0xfa258bc40d0816 0xf7c1ec4b19869e 0x2c6e28886ac87b3)) (q (w 0xc1a58ec2570745 0xc9a58fc66503da 0xf7c36d8b21854e 0xcaa591c67b0d2e) (w 0x2c96173832d0546 0xcb2593c5690b35 0x2c9458c4b298cfe 0x29dc1834b2b865a))))) (q (q (q (q (w 0x2cb629d894094ef 0xc923b1c7650ec5 0xf641964b2f8536 0x2cce2b4859c9663) (w 0xc145928a471655 0x19ec5984a4785ce 0x1a2c37386ac9663 0xf4433d832c966b)) (q (w 0xb9c5918a38966f 0x2cee39486da9673 0x11624f0c9e10af1 0x102a59ec4c10b82) (w 0x1e5a59fc1a10792 0xc3457147978f7a 0x97c1e68aaa95c7 0x1602555c393070a))) (q (q (w 0x97a5a0c5eb084e 0xe925a1c393070a 0x169a5a2c24d04ae 0x2cbc2054b478ad6) (w 0x5dc0a74b2f879a 0x1084228417782e2 0x1c663b287189693 0x2cf25a5c68b0d99)) (q (w 0xddc4054b4d887a 0x183c3944b4f917e 0x20625a8c6e10dba 0x1b725a9c91d06ee) (w 0x1a2418a8b55874e 0x3d44b94b578c72 0x25ac5a8497385ce 0x25ae33b8607150a)))) (q (q (q (w 0x2a1658b8ad51579 0x2b5635b86530b11 0x1ca412f83db0db9 0x195c2eb86b8962f) (w 0xe3c20383050616 0x1b7c32586e08617 0xa9602d82a48dbf 0xc8a02dc05b1529)) (q (w 0x70c10e43238386 0x8660e18218843b 0x1852351c5dd0d45 0x106c22246158bb2) (w 0x15b620f856c888b 0x10ba26ac41d09a9 0x70c10b442f8832 0x87e0e1821e842f))) (q (q (w 0x17ea10dc1c30435 0x7040f845fb8bae 0x7be0e081ee83e3 0x27d20f9c1c103e5) (w 0xcc459b46e18bb2 0x25ce19a897293eb 0x179a4ddc1c11375 0x173c2f245e78b9e)) (q (w 0x8160dd82048bcb 0x1812219c4130865 0x174430146058ba2 0x7660dc81d88c07) (w 0x13d20edc1b903b5 0xcfc50044f5820e 0xb2e19e82ca9403 0x257253cc66114f1)))))) (q (q (q (q (q (w 0x19ac4b4495d8346 0x2616339898492d3 0x9da54ac66115a9 0x10644fc42778732) (w 0x29a633f8a6893f3 0x2b3a560c25b1581 0x106c4e44acf8c9e 0x28ce3398a329393)) (q (w 0x2aa256ac67d15dd 0x17445624aa98ce2 0x2bbe3188b56958b 0x2b3250bc6e7142d) (w 0x6e42c54acd861a 0x1bee37d800a8b17 0x2a379c6f30015 0x1c24027400b8df2))) (q (q (w 0x1be6396824a809f 0x9ba125c72f0495 0x1ce414c426f8e6e 0x1c263a9834c8533) (w 0xd32396c7550699 0x1dc422e434d8eae 0x1cde3b9845c8e5f 0x117239cc77708b9)) (q (w 0x1e0c27e445d8ef2 0x1d4e3d7863e89fb 0x18fa3aac7b10c7d 0x1f54384463f8f66) (w 0x9be3e5826e8e13 0x13f2396c7cb0e59 0x1f2c3a944fd8f96 0xa663d582988ea7)))) (q (q (q (w 0x1c5a3aac7bd0ea9 0x1d9402747178eca 0xd363b2834c809f 0x1e8a3abc7c30ecd) (w 0x1f0c37c47658f86 0x1cbe3e1872e8df3 0x92a379c7c50de5 0x1f1439b424b8f8a)) (q (w 0x1c763da871c8e6f 0x2a3b3c7b50ed5 0x1e1c3b6400b8f4e 0x1bee3c386fa8ed7) (w 0x7a39cc7870e71 0x119c00f476d91da 0x107620e801e88cf 0x7a20cc419003d))) (q (q (w 0x23ac00f477190aa 0x103e207801e8ee7 0x7a20dc41b003d 0x118400f441f883e) (w 0x11b6236801e88c3 0x7a3bbc883003d 0x231400f477991c2 0x1e1e478801e8f07)) (q (w 0x7a3d1c8f5003d 0x22c400f47a791b2 0x1ebe472801e8f57 0x7a3d8c8dd003d) (w 0x1fc400f47b39136 0x7e408801e8f6b 0x11c200ec01d08e1 0x4c23847bd90b2))))) (q (q (q (q (w 0x6600c84708027 0x1db2238c8710f79 0x71c2b6476d90e2 0x1dc60db87708adb) (w 0x103a3b9c86f0ee5 0x71c20f440f90ae 0x1dde4228776883f 0x1e0a3bcc8650ef1)) (q (w 0x21d43c3478390a2 0x1e8e43c87a28f0f 0x1eaa3d3c85d0f4d 0x21a43d747ab909a) (w 0x1ec643087b08f5f 0x1ed23d9c8490f65 0x201400f47b58fca 0x9de3318276803f))) (q (q (w 0x2b323deca690649 0x18ec17c47c38d02 0x1f2e0e88aa48f8b 0xbd23eac9d707e9) (w 0x27623f2c1d11366 0x2d323f8c6e9076e 0xdc440f481180e2 0xb7c3a3484d86de)) (q (w 0xbec17b81cf05c2 0x29dc01881f090ab 0x1e343f24859860e 0x10ac22d47e5937a) (w 0x16b2438c5c70982 0x226e10688838cfe 0x160c17485ed0745 0x19945828301060e)))) (q (q (q (w 0x62458c5c903ca 0xc12462c5350a7e 0x195c34f8a770746 0x1a1c4d582f691b3) (w 0xf644d648dd85ba 0x23964ea83f091c3 0x1a1a475c36f0fa9 0x23b61db88e591ca)) (q (w 0x173422c48f18dd2 0x11dc38a48f58982 0x15dc2bc85cf04ce 0x170c30386269357) (w 0x1b7415583e49367 0x23024ecc6971462 0x24aa534c3b7075e 0x78c1834aa593ae))) (q (q (w 0x1bac3748928959b 0x236632188d8966f 0x2d361b883771011 0x2d5e4f3820b0839) (w 0x16a25acc4b10ab5 0x1b325adc607041a 0xb6c18a4b5d8bfa 0x2d8601d830296bf)) (q (w 0x97c560cac105d2 0x10342038277053a 0x132c51a4b638616 0x7fc3a34a35899a) (w 0x1a5c36e4b6583f2 0xe3c3318b6296cf 0xec13e81f096c7 0x1aec32b8303060a)))))))) (q (q (q (q (q (q (q (w 0x2b041824b698d7a 0x19542794ac185d2 0x2db60fe8b2696d7 0x4da5b7c481085d) (w 0x6e4115413785d2 0x133c51f4b718376 0x31251fc6990a8e 0x4d417584d10202)) (q (w 0xf3c19440db81b6 0x1a0417383310212 0x2dce37887be8203 0x26025bac67916cd) (w 0x237c47985750bbe 0x29aa5bbc411082e 0x1a6c35d4b798662 0x2df6242809496f7))) (q (q (w 0x15a45bfc1fd0b39 0x2e0e21a86c09703 0x4c00c801d0f05 0x2e1e31c8312970b) (w 0x249c00980190f45 0x22403a80b29713 0x2e2e198832880eb 0x218a5c6c3bd0d9d)) (q (w 0x2e3e0dc81bf0aee 0x2482083c1071305 0x2e462e785d50d56 0x13ba1bfc75906fd) (w 0x1a3c35647598a96 0x2e5633c86e29727 0x2e5e145828d0d99 0x179a5ccc3e116e9)))) (q (q (q (w 0x1cbe2e7872f0f3a 0x2e5a5cdc1c90459 0x2e1e1458289170e 0x2e7633e843909d9) (w 0x15da5cfc2670bcd 0x18ec2ce4ba18ba6 0x2e9614583129747 0x2e9e0dd81b90459)) (q (w 0x16725c9c3671725 0xa245934ba98096 0x1e3c3df4bab851a 0x2ea60248ba8975b) (w 0x18b25d7c3a70625 0x15a42ba4bb18c0e 0x2e7c39a87a09767 0x174436547a18b9e))) (q (q (w 0x1a4c4b44bb58baa 0x181c36f4bb78756 0x2eee21c85a69773 0x2ea25dec6070b82) (w 0x20fa5dfc66d0ad2 0x131422a4bc187c2 0x247c3ff85c10872 0x2cce3368b329787)) (q (w 0x1aaa5d0c5cf1741 0xfc25e2c5e304ca 0xb9c5c54bc78756 0x2f2601f84189717) (w 0x28f62f18a3d1789 0x8b25e2c5f103e1 0x643bc4bcb8052 0x2c9a5e6c013003a))))) (q (q (q (q (w 0x1a045c54bcf8cda 0xe3c43a8aba9717 0x19e430385ae9577 0x2f260e08bc897a3) (w 0x13ba5e9c109065d 0x23445c24bd58a56 0x2f562188bd4970b 0xecc1f94bd781ca)) (q (w 0x2f6634986cc8767 0x28c25edc5670af1 0x1e643df4bdd8c1a 0x2f862f8898097bf) (w 0x97a5f1c6630732 0x17f45374be59582 0x2f9e0fa832e94df 0x17925f4c01d0835))) (q (q (w 0x180a5f5c7390f3e 0x1d9c3ba47a98f52 0x2f1e1b38bc68eeb 0x2fb630582130b51) (w 0x7400980190f4d 0x19c43014bef91fe 0x169a5f8c6cf0da2 0x10e430384f70cb2)) (q (w 0x194c3714bf38b82 0x2f445f985a70646 0x2f4621c867d0c0e 0x1a0421d810b09e5) (w 0x2f8c1ec86dc97e7 0x1a4c5f84bf58d2e 0x1cdc38a87a50756 0x2f9651c8be497e3)))) (q (q (q (w 0x1b4636986310da1 0x2612369c3f30fa6 0x24c44a283150c72 0x2fe633a8b6c97ef) (w 0x8ba5fdc3cb16a1 0xf2c59d4bfd8f26 0x8b259dc2cf058e 0x15a40fe857914ea)) (q (w 0x2ffe4a286ce94eb 0x16725e8c5c117a1 0x15a42db8b6d0926 0x2a9a5b6c1fd0cea) (w 0x181c59d85c10c0e 0x300e21c84589803 0x3016072843109dd 0x2cd2603c5c11805))) (q (q (w 0x1a6c35c4a1d943a 0x28c41558b169813 0x1ae258bcbe316ea 0x302e12f8a390be2) (w 0x1e6a606c0191791 0x298c1f84c0f8ea2 0x1bde37b872294c7 0x2e26493801d1711)) (q (w 0x1672608c6730d99 0x15a433a81fd17fa 0xb1c12f4bfd8b6e 0x7041814c13859e) (w 0x195c1834c15838a 0x10d421d8be8982f 0x306633a8b7e97d3 0x306e3ad89310629)))))) (q (q (q (q (q (w 0x116a5fbc67317ed 0x10e42774c1d8852 0x26e42178456983f 0x71452984709843) (w 0x2fda529c41f0836 0xa9c10b4bf78762 0x1162611c5ad0b4e 0x15b2612c06d098a)) (q (w 0xcc228456d8bb6 0x10bc2284c2788b2 0x13945038ace9853 0x2d8418244e5861a) (w 0x30ae0fe822a96c3 0x13bc616c0e50621 0x2b6e1b08ada985f 0x30c621d810b09dd))) (q (q (w 0x114a619c4d10839 0x1a2c3654c35885e 0x30e63068a5e986f 0x1d7a61dc60f0db5) (w 0x2f141814c3d8f2e 0x192c32886b916c2 0xade15b83b296c3 0x10ca1d9c3af0629)) (q (w 0x804189404d809a 0x13b25e2c675075a 0x17042d34c3f8a8a 0x2ef633c8bbc9883) (w 0x166a5adc5c316b5 0xdc43554c438bfa 0x14a42318524988b 0x2c401680948a4b)))) (q (q (q (w 0x150456f4529815e 0x60c15480a0988f 0x11a429b8c49830a 0x31363a987d69897) (w 0xd4244815d0129 0x9d605580b104ea 0x2ada627c0710eed 0x3840954c518872)) (q (w 0xc2a62ac07918a7 0x19ec53e430b8cc6 0x31662d9898c98af 0x1aea62dc52b12d1) (w 0x17a435b4c5d8aaa 0x2af2630c66118bf 0x3f40924aab9556 0x19dc3038b3a98c7))) (q (q (w 0x319e1a9814698cb 0x2bea634c0f712fd 0x17ac3174afb80aa 0xcac02a812698d7) (w 0x15a42ef857498db 0x31c607e84f098df 0x2d0c202861b1301 0xc92639ca7d0c1e)) (q (w 0x169410d42118422 0x4aa2d2c061054e 0x31de06e8c7580e6 0x31e607e89e709e5) (w 0x4a263dc0710839 0x1ac0cd8c7d81e6 0x2afc1e5840698ff 0x38450781269903))))) (q (q (q (q (w 0x494029812a9907 0x17b40f58582990b 0x32262b58582990f 0x86a590c2ab1641) (w 0xa6c10d4c8b80ba 0x13043174c8d864a 0x14441be8946991f 0x14e45ac49478d16)) (q (w 0x324e26085629923 0x32560dd81bd0625 0x1eda14ac33d0529 0x2fc2784c979262) (w 0x28763738a1c9933 0x2f2264dc1b30abd 0x3276180830505d6 0x327e282850112c5))) (q (q (w 0x15d2650c60f0dbd 0x236a5d6c687175a 0x1e44384c9f993e 0x3296260855c9947) (w 0x203c1bb85111439 0x302a653c18b034e 0x1a5c47488571942 0x32ae21b85a69953)) (q (w 0x15e2656c6770c26 0x220446f8caf8b76 0xc241a081c903da 0x103c0a3835b060a) (w 0xc02658c4170822 0x2c0a659c34103ca 0x1eb452b4b038cee 0x105c20a82dd06e2)))) (q (q (q (w 0x2a8629c8aa094af 0x50c009808d126d 0x50a65ac8e9081e 0x4a65bc1a7033e) (w 0x14f44a5855d096a 0x12b42ae4cb981ee 0x32d265ec5391977 0x103c65c814301ba)) (q (w 0x2eea65accbd11d2 0x238c2b58cb98cfa 0x16ec2dc85fd11be 0x6443f886d30b66) (w 0x14ac29e82bd105e 0x1ba41d888810fde 0x23cc040807f0aba 0x745968123096a))) (q (q (w 0x32d405d80c3017e 0x1b4e33788e9197a 0x7465389c111dd 0xebc596894b11e6) (w 0x20bc06180bf06a6 0x69c0cf8cb7028a 0x4a369c8e90da6 0x2041a24cbf8962)) (q (w 0x235a660c123024a 0x22bc4618c9f0da6 0x14fc36f46d391b6 0x741ab8cc38c1a) (w 0x13044f88143028a 0x23cc477851d0a32 0x331647486e90dd6 0x158c65b80c31931))))))) (q (q (q (q (q (q (w 0x326646b853b0cf2 0x331e00e8013081d 0x23a423e8cc98962 0x319e6338cb09997) (w 0xdbc4e2c9c505ed 0x104420a82dd01a2 0x191c63488d69963 0x16ec3434ccd8c82)) (q (w 0x1e3444088df0f72 0xc2463381e303da 0xd4c6588899199a 0x203c0a1814706b6) (w 0x309a1adc40f0cde 0x1a1c2d988d7086a 0x2cf430088e298cf 0x1c3421a80790df2))) (q (q (w 0x1b3406a837511ae 0x25142708b930d5a 0x1ee43db877b1266 0x4c3458a5718ce) (w 0x52c28e851b11de 0x1054474840f06b6 0x2400288e710a6 0x19bc662850b0822)) (q (w 0x332c64c88f30762 0x203c1bb8b34800b 0x7428c851b11de 0x23a449988d71296) (w 0x64c3f740098a16 0x116c1bb807f143a 0x146c24088ef101e 0x235c4a5801d0a32)))) (q (q (q (w 0x243dc86870b66 0x23cc1d88005017e 0x142c4748ccb1932 0x230c46d86d3198a) (w 0x1664f88af0cde 0x203c0708cb11131 0x1405d8155081e 0x22bc46186d30a16)) (q (w 0x158c24e8186800b 0x4c20385410222 0xbdc1be88ef0a32 0xd5c382889905ba) (w 0x203c3c080e106a6 0x13842078143028e 0x23a406380bb02aa 0x6cc2858411082a))) (q (q (w 0x3563308af68013 0xd0c44081d111be 0xbdc1be88ef080e 0x13843c087051336) (w 0x104420a82dd01a2 0x4aa0aac1b30a16 0x55444c833f141e 0x51c1a9835d06ae)) (q (w 0x235a0aac1b3101e 0x4c0d9835395ce 0x23a420781550a36 0x252c46b41558012) (w 0x2fc474801d06b7 0x1b4e06882f6893b 0x146c477880f06fa 0x1e04382849d0a32))))) (q (q (q (q (w 0x146c407449d85ba 0x13841ad80d1003a 0x104420a88e9093a 0x49224ec0bf0a16) (w 0x2fc24e8899067e 0x236c0d9800902aa 0x2fe0ce81248013 0x5560d2819d0285)) (q (w 0x22bc64f80090009 0x127633e84f28013 0x105c20881d1195d 0x10e42b58c228e1b) (w 0x238c46f87818cfa 0x22042d985b90b76 0x295e040812691cf 0x25f257bc1b311b5))) (q (q (w 0x104c5bf497d8cfa 0x14ec2af4413882e 0x32f456b801c96ff 0x327c47488db196a) (w 0x160028af70012 0x235a004c4bb1991 0x13046134005800a 0x150c36f4af78872)) (q (w 0x30a66138c2898cf 0x327e64784c10bde 0x198434b83930d71 0x17bc35b45f78bee) (w 0x105c2088a44995f 0x2a8e5518790996b 0x3740b4802d0245 0x332629e855e998b)))) (q (q (q (w 0x13ca665c7050f21 0x1cf417b4ccd886a 0x131c2b24ccf8f5a 0x105406889c499a3) (w 0xb5405949c58822 0x306e60d83f099a7 0xfca66ac3570db9 0x10a45134cd7857a)) (q (w 0x336e2fe859899b3 0x3352004c8e90011 0x1b9c4c2435d86ba 0x14ec46b4cd58d16) (w 0x1a2c6268cd499bb 0x14ac66e88f30ce6 0x337e16e8417082a 0x13c2670c68916a9))) (q (q (w 0x62671c4ed00be 0x339e25d8ce58962 0x4a2674c51b0abd 0x11042774ceb80e2) (w 0x33b602e84f28883 0x62677c6890ea5 0x159428284990976 0xb7417b4cf18abe)) (q (w 0x33d61b782f699e7 0x26e267bc37d05ed 0x16d446f4cf98876 0xd844e14cfb91c6) (w 0x141429e814299fb 0x1a1c5ef85988287 0x2c1e58386bc99ff 0x50c65b851d19e1)))))) (q (q (q (q (q (w 0x260c00a88e90a0a 0x236c00288d701f6 0x33c616e87529307 0x340646b80fb13b5) (w 0x2262681c53d020d 0x13bc66f814301be 0x5407d843b0246 0x23bc65b88d700e2)) (q (w 0x236c4c18d01002a 0x27ca0a1c8af000a 0x12d446249f38a0a 0x3262462c5650abe) (w 0x27cc462851b19ca 0x62462c1b311d2 0x10ec4a589b9161e 0x1a1c46b85b301f6))) (q (q (w 0x1a2c37287530f72 0x226416e88c511e6 0x105c20a88e91402 0x38a462c0710cde) (w 0x27ce0948123067e 0x23144f980fb11ad 0x3400a81b300e2 0x12d42138452918b)) (q (w 0x32de29d8c929933 0x230a66fc6e511e6 0x260c4778143118a 0x1600288af11b6) (w 0x23d20a1c38f0529 0x464207824100c2 0x17a445880d901c2 0x19941a081e50b06)))) (q (q (q (w 0x261a14ac1b3034e 0x23cc46b88e701f6 0x1bac1bb8ca7154a 0xebc0d3880f0cde) (w 0x6cc461819f105e 0xa8431248b1915e 0x267c2f48a39191e 0x215c26088b111de)) (q (w 0xa5614a88c591d2 0x235a004c0190011 0x12ec25880090a66 0x260e47485650abe) (w 0x116c02b808111cd 0xa544c14ca788a2 0x3c406c80c4852b 0x11624c1c6590cb6))) (q (q (w 0x339620780710876 0x10ac46b89839306 0x34062608295000a 0x2314222849f0ab9) (w 0x15c03c80811306 0x1304680845108b6 0x171c14a856b000a 0x23cc331893e852b)) (q (w 0x230c37586e911de 0x1a1c2ef85650366 0x277c3c687b70aea 0x238c44084130f2a) (w 0x105c20885c10b9a 0x1852462c4c10cde 0x156c15084a519ba 0x15d42ef862f0c4a))))) (q (q (q (q (w 0x163420987950f1a 0x260e33784170822 0xa6c14e8afd0b51 0x181c52e862d05b2) (w 0xaf43f888f30cee 0x6c441788c30fde 0x22040c5819f0366 0x260c471856515fb)) (q (w 0x235a4c1c66f1102 0x31266ec4c1180e 0x3c406c82eb09a2 0x904162821e9a03) (w 0x34045e48d05848a 0x116466e88d70876 0x341e1a0808108b6 0x1445788c51306))) (q (q (w 0x2316260829511be 0x238c440808119b9 0x237c46285b50b76 0x276c00c4295852a) (w 0x6466348c59296 0x276e2f48c089307 0x2625888e90011 0x11824c1c8e91305)) (q (w 0xcfc4088c551a02 0x260a604c85711ae 0x13fc649435386a6 0x1edc343435386a6) (w 0x104c46b89df19be 0x146460488ef11c6 0xa54337800506a6 0x30260d985bb115e)))) (q (q (q (w 0x32a4663c29d0c55 0x260c51c83890c1a 0x23cc331851316ee 0x177c37586e911de) (w 0x1e343db85750d0e 0x23a442b879513be 0x156446f84170822 0x170457e4b778aaa)) (q (w 0x15645bb841311c6 0x237c44085bb0cde 0x22c4570435386a6 0xddc55288d7105e) (w 0x12ec477880f0dd6 0x230c1a985190a36 0x19bc44085bb1812 0xd4e46f8295115e))) (q (q (w 0xd0422d8c5516dd 0x22c626085cd0102 0x341a57ec3b11439 0xa544588559000a) (w 0x110214ac3530b9a 0x110629c835381f6 0x235c6808ca319c9 0x1414a84c10b8e)) (q (w 0x22c625a8452852b 0x3ec21d8c991189 0x14cc4f44b6f80e2 0x10ec45888c493d3) (w 0x364207807101f6 0x260a458c8e901c2 0xfba462c5330a72 0x1a742844b778762))))))))) (q (q (q (q (q (q (q (q (w 0x17344404c098a6a 0x32a64de82f69933 0x6cc4078cb11185 0xdf44e24cb1834e) (w 0x146c477880f138b 0x260a66ec50b0a32 0x203c28a8ae595ca 0x32c446b88ef138a)) (q (w 0x337e16e8cdd0a16 0x337466f851315c9 0x142c16e88d71962 0x11f4289800895cb) (w 0x12b428a89828013 0x11f428589c5101e 0xb74572800911de 0x271604084588013))) (q (q (w 0x1a2c3728c4d125d 0x2b963378417082a 0x3943a583c30629 0x31a42788753105e) (w 0x1424479864b0d12 0x105c20a84cf1812 0x2416e866f000a 0x235c45782951132)) (q (w 0x145ac8982800b 0x22bc14a88990012 0x114a002c8d7118a 0x103c2148b5980f2) (w 0x313607d80f109d2 0x1e3465a88f51101 0x230a65ac5b30f72 0x337637485650366)))) (q (q (q (w 0x270426d836111b9 0x2b94477866f1962 0x14f4417853b11e6 0x2b9616e852b11ae) (w 0x32c633e84390b5d 0x23cc66e8ae50ac9 0x1425a88d70a76 0x22bc14a88990012)) (q (w 0x109c21c8cfa95cb 0x2b942d98ca708b2 0x2b9600284b511ae 0x1edc47189df0825) (w 0x239c268868712fa 0x1c403c8881081e 0x313466e8ae50102 0x24337853b11e6))) (q (q (w 0x235c45782951132 0x12d42ad8005096a 0xa5444c8009000a 0x1c42224005915e) (w 0xa561d883148013 0xbd2209c4cf19c5 0xe9c0c248af86e2 0x2b96268897c91cf)) (q (w 0x352626c08110b1 0x22c0594ca78d2e 0x3396257862c99bf 0x114a67dc6110c4d) (w 0x3ec27780710932 0x342603884669a0f 0x30ea002c00511b5 0x17346104d0b8cf2))))) (q (q (q (q (w 0x2adc68484569a1b 0x23a442b8be91306 0x231446d4d09800a 0x1a0468484cf09e2) (w 0xcba684c00501fa 0x289c6844d0f874e 0x23cc0c887f09a13 0x236c6348b2d105e)) (q (w 0x16e419c88c3057a 0x25f447187c30cda 0x1fbc20782ef09a2 0x20403f80711102) (w 0x1434080fd1a12 0x344626784f09a13 0x12d4689c983118a 0x236c68ac0050d02))) (q (q (w 0x1e422d8457092e 0x235c00280fd1a12 0xb4c1768a88892f 0xf442058c651826) (w 0x23bc37288f30cf6 0x1447488571556 0x342607c8cea9513 0x492636c0f918d9)) (q (w 0x168c4f34d17834e 0x125a2d1cb2d1626 0x3f446b44978b8e 0x1a041974d19800a) (w 0x6cc19c8a889a37 0x1a5c62f4a89800a 0xf441924c5f8cc2 0x347e040845a9a3b)))) (q (q (q (w 0x237c2dd88810982 0x230a690c8db092e 0x1a1c15e8a899512 0x1e3439587b90462) (w 0x1fbc38681d10f22 0x194040807f1102 0x348e24b88df11b6 0x2a2268ccd190251)) (q (w 0x2b1a692c8db0dd6 0x349e69088db1a46 0x34a607e84391625 0x19b446b88f311c6) (w 0x236c0028d270cd6 0x23ac15e8c989a4f 0x69c46187ef101e 0x34640c581b30362))) (q (q (w 0x16cc69288db1a46 0x3f42d147ef9a4e 0x19b446b88f311c6 0x1469387ef0cd6) (w 0x286434345a391b6 0x1f943c887b90e0a 0xdc42dd870d03a2 0xce419d88c31102)) (q (w 0x142088d250b46 0x1ada2d1c49711be 0x260c1ec85190bf2 0x10fc32384cf16ea) (w 0x1a5c5968b130a76 0x235c47988e301fa 0x23a442b866b0cda 0x156a2fcc8db000a)))))) (q (q (q (q (q (w 0x191c32a86b708fe 0x1fbe46d85a311de 0x1fbc1adc35b1305 0x138c267800501fa) (w 0x14641ad47ef91b6 0x3f42d188ef11b6 0x2c1a1adc4cf000a 0x6cc19c8af51686)) (q (w 0x260e00288e910ae 0x1e342ba85df0d6d 0x105c20886870f72 0x23bc2fc849711be) (w 0x104632386550b46 0x104250cc5b31a41 0x23cc4c188c30dd2 0x1fbc2778b13118a))) (q (q (w 0x23bc46d865d06b6 0x3f43408a190b46 0xdbc478435b800a 0x6cc0d388c3101e) (w 0x23bc2fc88db0316 0x348c09444118b46 0x1c34440833b0822 0x237c34387b90f1a)) (q (w 0x168c47785f9092e 0x3f459688f31432 0x236c1ad8c69105e 0x2a22208c0050d02) (w 0x2cb447984110dd2 0x236c00280fd06b6 0x834195435b91ae 0x3f44588a568823)))) (q (q (q (w 0x226419a88db11ae 0x25f22d1c00506b6 0x49c10d88590c8e 0x22c4636832b164a) (w 0x125c46b868101fa 0x226419a82e711b6 0xd6e2d1800506b6 0x49c5e4844b156d)) (q (w 0x125e07e868118da 0x34240f881b31565 0x2dbc4c38d030416 0xfc24b80d91792) (w 0xcac196835b11d2 0x1407e82e70d02 0x6cc5958302892f 0x261c6818d090c8e))) (q (q (w 0x3f434082e717e6 0xcc01e81268b47 0x1fbe22581268bf3 0x17e42078ab701b2) (w 0x235c07e84970b46 0x2ada24bc35b000a 0x3f42fc840f0fde 0x1af22d1c00506b6)) (q (w 0x23bc4c183e9069e 0x168c06b880f128e 0x1204241847b19ba 0x23cc29588c50cd6) (w 0x13c463483a70546 0x1344194832b165a 0x125c44c840f05de 0x1407e85f90d02))))) (q (q (q (q (w 0x69c07145a386b6 0x1407e85f90252 0x31e23f7c01506b6 0x203e340805500ae) (w 0x168c40787ef024d 0x235c24b800501fa 0x112c55b88d6892f 0xcc207800506b6)) (q (w 0x1a04689403386b6 0x1ba434345a3800a 0x1e3447987b90cd6 0x237c268870d165a) (w 0x168c2148427081e 0xd6c00280fd1296 0x220419c88c311ae 0x125c19a88990676))) (q (q (w 0x10e446b435b800a 0xd6c2dc8c5911c6 0x125c19d88810066 0x32d43434033800a) (w 0x116446f866b0dd2 0x2dbc68a88f318b2 0x23a44a589870876 0x235c038800501f2)) (q (w 0xcd444c83391186 0x236c0198005092e 0xd6e23185508067 0x103e1738665060d) (w 0x19940f280d9060d 0x168e0408128892f 0x1b62386cc4d024d 0x14fc5ee47ef8a76)))) (q (q (q (w 0x134c09e80c4905f 0x22c62f6858290b3 0x231633d83e1065d 0xdc41f848df8cba) (w 0x309c241842e91c7 0x12c461c48e988a2 0xf6c09b498388be 0x13c42218c32826f)) (q (w 0x1d1a50cc67d09de 0x2f1418b83a9016e 0xba41814a898626 0xb044ca4ab383ca) (w 0x2bd633f8326932b 0x114422d84a10011 0x2cae01e842e8013 0x11725eec6770b4d))) (q (q (w 0x2922619c47909f6 0xfc0f74a498cfe 0x31361cd880c9873 0x3166122829b0481) (w 0x31b606680d30df9 0x27a628984cf13d1 0x315a64cc357028d 0xd3c12f4c5787b2)) (q (w 0x1aec35b8281196b 0xa437e8c3299bb 0xbd435682f70d56 0x16407a809e9a27) (w 0x345602d8339064a 0x346601d802f0475 0x30fe33c84cf187d 0x13ba690c0d90615))))))) (q (q (q (q (q (q (w 0x6f44574d2381fa 0xdc452c88af8372 0x3f42794a59908e 0x349e2e687c29a4b) (w 0x1f5c2ce8bd50d9d 0x349c26487530f2a 0x6fc0de81bb10ce 0x1c32693c0fd0b66)) (q (w 0x191c268877101c2 0x349c56a82150b7e 0x1a04196832b074e 0xcd433582e701fa) (w 0x2b56478884e8e1b 0x1a2c372870d10b5 0xddc0c788e48e1b 0x18143b2870a9a4f))) (q (q (w 0x167415e849300d2 0x277c5b8822d0b36 0x1a1c3e087b70e56 0x6ec2e088670cda) (w 0x6fc0dc80070006 0x1bac38685b30492 0x92629d8d228007 0xc3b2c5cd1085)) (q (w 0x34ae07e88f68007 0x21b40db8a850366 0xc42789f5066a 0x2f92001c70d10ee) (w 0x2ce45918be301aa 0x198c173886d036e 0x6cc555470d8d2e 0x21cc43681b70662)))) (q (q (q (w 0x1a1a542c85f0006 0x310c3154b238b66 0x15dc2e085df10ce 0x6e40dd85c710c6) (w 0x1e3433585b3037e 0x2f963db89df0f72 0x2f92621cc4310cd 0xac415e87e3098e)) (q (w 0x2c8c3e0872b16e2 0x1c3443b866b0dd2 0x217c00188730b66 0xcd41108a85109e) (w 0x1a1c5ef859a8007 0xe00187648e1b 0x216a3b2c68110b5 0x9cc65a4a8581fa))) (q (q (w 0x78c03b8301048a 0x9125efc86d036e 0xd3c1d182730102 0xc043318a73070e) (w 0xc43681b7060e 0xb9c542832d164a 0x3125f2c3330eca 0xf1c1ab8a470c8e)) (q (w 0x2f940ee8b3104be 0x21b40db8bdf0ee2 0x82c1968b250006 0x1d941738a850656) (w 0x3843b84bdf8666 0x82c5ef8be581b2 0xb9c3b28a850656 0x63c1f84bdf8666))))) (q (q (q (q (w 0x1d945428b24996b 0x2a161098aca8ecb 0x1d92565c4391629 0x2ef442d4765866a) (w 0x2c258ac66b10ee 0x2ef2696c4c70362 0x2ccc4334d2f8ad6 0x34c60dd84310872)) (q (w 0x116c22c842113c2 0x86a4f0c1bf0372 0x1c4195877118a2 0xb9c19a80fd00f2) (w 0x1d96340876517be 0x2f940708ac31841 0xb9c19a80fd024e 0xe3b286810006))) (q (q (w 0x2f7e5f28b6f10bd 0x21b419a80fd024e 0xe42d87650006 0x4a23b2c0130ee1) (w 0xd6406a4c51901e 0x27cc12f806f1582 0x38413b829d01f6 0x34842038be501be)) (q (w 0xe3c0d9830b081a 0x198c43681b7067e 0x8a43a48a1a84ef 0x1f8c58982bd10ee) (w 0x1bc03580571086 0x6e40de81bb00ca 0x1ba41f9430b81f6 0x6ec50d89310eb6)))) (q (q (q (w 0x35456049f3837a 0x14ec34b89d90712 0xaf44f988770cf2 0x208c1d786631086) (w 0x27ce42780031096 0x64690c5ef1301 0x28c420984a10712 0x19e429d8b1313b2)) (q (w 0x104e331800310da 0x1f8c4f9843b11e9 0x4a44a8818b0362 0x9dc427830b01f6) (w 0x218a185c0031096 0x1edc34385bb16de 0x6ec50d86e91262 0x212c337886d037a))) (q (q (w 0x2c5c20949f38006 0x27cc43b86790a76 0x3ec18583411086 0x9dc427886d036e) (w 0x128426887648617 0x104e4368b13165a 0x1dc42b1849b0025 0x144c20980f1022a)) (q (w 0x2d9c1558cdd0a32 0x19e429d86971462 0x32fa209c86d036e 0x158c2af85190a26) (w 0x19f4611476590da 0x219c3c0886293e7 0x16cc3c0c5b90b76 0x1ba449887b70d0e)))))) (q (q (q (q (q (w 0x19bc20988771436 0x6f40dd83411086 0x213c33180031096 0x210a209c30b04ee) (w 0x28523c0c5b30f02 0x3274411880306c2 0x116c07280f7034e 0x20426081270256)) (q (w 0xc42581bd0376 0xe244ec4a1597ca 0x1ba407b8c9d10ee 0x49c27584e908b6) (w 0x20447a84c1142a 0x2f9433185b30f02 0x9dc42784130616 0x328c3b844eb8006))) (q (q (w 0x49c4f080f110c6 0x27862e680810982 0x32fe33c853b16cd 0x286c64a8877074e) (w 0x34ce33781bd0376 0x28c44f08bd11885 0x1ba443b86790a76 0x24c43cc87b70d0e)) (q (w 0x6ec2758d330e9e 0x104c1858be5037e 0x212c13b884f0cde 0x325c34342778006) (w 0x6400e87708617 0x216a275c0130827 0x29f213bc85f04ee 0x1dc24f0c6070cee)))) (q (q (q (w 0x15ac5dd4c4381e2 0x21dc2188b129777 0xc5c50d859d01ca 0x6f40dd893113be) (w 0x1d343664d33837e 0x34de32a84f69a6b 0x152c2754d398dc6 0x219a69dc86d0a8e)) (q (w 0x34f62fe86070b42 0x14ec43b868b14a1 0x1bac0de81bb0a56 0xc425827710e6) (w 0x34cc3db4a5190b6 0x21cc375866f0d0e 0x216c001884b04ee 0x21b45b78a149a67))) (q (q (w 0x216c13b88730dd6 0x210c43186650682 0x34cc2d985b90b6a 0x307a50ac86710be) (w 0x294442d8a1501ee 0xd045664d3390be 0x19645f28c230ee2 0x3ec07886470cba)) (q (w 0x285433e84ef09da 0x16cc42f8a5110b6 0x325449887b70d0e 0x19bc6998823075e) (w 0x212c13b88730dd6 0x216c50a84390006 0x29460d9885e942b 0x3ec078877118aa))))) (q (q (q (q (w 0x2854427833f12fa 0x308e2528018959b 0x3ec03884ef1372 0xa9c539830517ca) (w 0x21b40db85a70b5a 0x2854427833f0cfa 0x133c32c865d0c8e 0x216c2e08439159a)) (q (w 0x19941c08ab2959b 0x31546214be5867a 0x217c5b781b3024a 0x2f7c50a884f10da) (w 0x213c19f885b10da 0x2bfc5394bdf942a 0x6cc57fcc81157e 0x1a1c372887710be))) (q (q (w 0x212c337886d036e 0x16d413b88730006 0x2b344338bdf10c6 0x285650a884f067e) (w 0x1cdc34684cb0ea5 0x1c0de84330ed2 0x2e3c2f0886b10a6 0x9dc43987b90f1a)) (q (w 0x277c2ce859b0926 0x19bc0df8a150f6e 0x218c2da80031096 0x6ec566886717be) (w 0xc45788468007 0x9de3068ce4800f 0x77e03b81df0489 0x2742249c3171095)))) (q (q (q (w 0x147435d475386c2 0xbd406883611006 0x211c0dc81bd05f2 0x1c143cd48538006) (w 0xbd450f8b7090d7 0x27463078b42915f 0x48a04dc2c30135 0x12642b242c38102)) (q (w 0x1ba41db83f0942b 0x2b365b98686943f 0x2962542c67f1509 0x325c5464a598006) (w 0x211c0dd866f0d0e 0x130442f4b718006 0x16d403b8867180e 0x208c3b88b710f02))) (q (q (w 0x216c07d80f701e2 0x25f443347819096 0x34ec4118b710b6a 0x212c42d878109e2) (w 0x14740d38b7e8f03 0x216c374885f10ee 0x14cc662841296e3 0x216c436851d034e)) (q (w 0x13cc24f885f0827 0x2dc43c080fd09e2 0x191c320885b1386 0xbd41b0866110c6) (w 0x6f417c80d11006 0x1e0600188470372 0x69442f851d1331 0x3444018781109e)))))))) (q (q (q (q (q (q (q (w 0x211c0dc81bd05f2 0x21b427547818006 0x39407e849289d7 0x6f40dd897d162a) (w 0x124e323864510b6 0x16d42bc8d311691 0x6e4260849310ce 0x1e3c42f885b037e)) (q (w 0x1cf43a1893113be 0x124e33088630f02 0x1e06215807908ad 0x308a572c0f115c9) (w 0x25f427789b9099e 0x2b943b880fb15f6 0x15ac21c85a70f02 0x1e0642d886d0cfa))) (q (q (w 0x3f4425866f062d 0x216c0de81bb01ca 0x14e4583841295f7 0x200c278851d034e) (w 0x214c068864b0caa 0xbd41b082f910b6 0x6f400188470372 0x18bc24d86148827)) (q (w 0x1e04431449b8c4e 0x294455547818b76 0x218e43681b70672 0x21dc0ce83c31045) (w 0x2c56209885e94a3 0x2dc63a58b49937a 0x1945d38b490e49 0xf0c411819d0246)))) (q (q (q (w 0x32541d389e110ee 0x31a25a4c66f16e2 0x217c3d688230992 0x1a1c43b86c50786) (w 0x26f41d387b913c2 0x31c17c89710e7a 0x6f40dd87811692 0xc42381bf0372)) (q (w 0x218c425866f0926 0x102a362c85b0cfa 0x1e061d389e114a2 0x200c3c080d112e1) (w 0x210c1a182d31416 0x211c0dc81bb0d8a 0x1b16431884b0006 0x1e061a180c714ad))) (q (q (w 0xf0c43b867918e5 0xe9c205819d1046 0xd0c169878112e2 0x6e443681b70376) (w 0x124c42d8003108e 0x29f23c0c8631096 0x17f436388770cf2 0x277c3dc859b0d0e)) (q (w 0x25c439e89bd074e 0x6e40de81bb05f2 0xc423885b037e 0x34842754a0b8cde) (w 0x183c30685451686 0x21b40db8a7d16ea 0x1b1c3434a5190b6 0x277c3df859b0d8f))))) (q (q (q (q (w 0x1945d387230de2 0xf0c411819d0246 0x16e433781bf0376 0x21dc33c8a509693) (w 0x31c42d83a71692 0x2902505c5b91416 0x210c5058a5196e2 0x19bc36288670f02)) (q (w 0x211c0dd88631096 0x2942362c4930006 0xc42381bb0cde 0x208c2638ae08f03) (w 0x62c0c9818f0fc6 0xc423836f07e2 0x69c4cc486390b6 0x200c528c51d1417))) (q (q (w 0x26f43ae885f10c6 0x124c362884f162a 0x337423e84ea90c7 0x151452e83df0a92) (w 0x181c4f08c570db2 0x19b443b88670d2e 0x1a0443681b70cd6 0x277c69e41b790b6)) (q (w 0x14ec39e84310db2 0x217c34b84131626 0x6dc43186e910ee 0x6ec3c0884b0d02) (w 0x213c249885b037e 0x14ec42f41b78d8a 0x9cc16c41bb90b6 0x208c29e885e8827)))) (q (q (q (w 0x216c0dd8877076e 0x6ee362884f036e 0x1dc442f819f0ec9 0x1974268832f00c2) (w 0x208c425868109e2 0x13bc43b83b70762 0x6dc1d381bb16ea 0x6de42d86c5109e)) (q (w 0x6fc26c8cef10a5 0x211c0dc89bd05f2 0x19bc42f81bd0006 0x3f457d884b0e96) (w 0x6de42d8493036e 0x6ee2f784bb0c5d 0x22ba249c519160d 0x200c3f1836f057a))) (q (q (w 0x6cc0d381b1109e 0x6f42e68c931086 0x16cc00188470372 0x158a362c85f036e) (w 0x219a3b2c1b1098e 0x1dc60db866d0b82 0x62c0d9836115a9 0x17bc25d85650d7a)) (q (w 0x21dc27588230a32 0x14ec29c853d0a66 0x16cc362877110be 0x6de42d8873036e) (w 0x142c52c8ce10d59 0x14ec649855b0316 0xdc4375885b0cf2 0x1c143e88003108e)))))) (q (q (q (q (q (w 0x217c26081b7000e 0x2cd426b87ac8d8b 0x6fc0de866b0d16 0x1cf4001884706e2) (w 0x6dc00387050fa2 0x1c3628876800f 0x6fe65b885a800f 0x159429984bb09d5)) (q (w 0x1b1642d8ae70abe 0x146c401837d1451 0x142c649853309d6 0x21dc372868b0d8a) (w 0x6e40de81bf15ce 0x6dc001884710b6 0x213c42f81b310be 0x69c1614003800e))) (q (q (w 0x6de2408b2a800f 0x2f3a0dcc5b51665 0x16d45df41bd8b6a 0x13ae33b8b5a837f) (w 0x30ca362c66113b5 0x199455947718b9e 0x125e1a084968f03 0x2f1a3f1c69711b1)) (q (w 0x1a0463c48038dce 0xade0c882b69047 0x2372421c46b1305 0x19ec5fa48478cde) (w 0x213e33b8c009097 0x2d82429c673170d 0x198c5b4485b8c82 0x218e33588f090bf)))) (q (q (q (w 0x1fc2433c66f1549 0x198c60547f18cd6 0x21ce2db8a7490db 0x16ba43bc2631479) (w 0x125a2d5c5ab0c9a 0x16dc5fc449785d6 0x213e232884e8b5f 0x3082457c679162d)) (q (w 0x244246cc457007a 0x1fe246ec5b90b76 0x2d5a478c7f70b6a 0x2adc34084f3140e) (w 0x276e2b48a449307 0x1d1a503c01d1819 0xa2c1a480b71752 0xc5c11582f905ea))) (q (q (w 0x1d4439587051482 0xc0fe867505ba 0x8ac13282f48e8f 0xb7439587050e8e) (w 0x1bdc115426583fa 0x19d42db8bab052e 0x1bea37bc5af03fa 0xc5c0158ba9016e)) (q (w 0x1e3449882f90af2 0xb743928723137a 0x19d42b4830d000a 0xc0fe85b703a2) (w 0x99401182f88057 0xc3400282dd0e0a 0x1a34266863e816f 0x9c23b8b9f0df6))))) (q (q (q (q (w 0x1e442bc85771356 0x8b41158047016e 0x1ccc37c879d0056 0x16745b6830d000a) (w 0x15a433a81fd0b6e 0x17440e882dd0dee 0x18fa013c0030b5e 0x11dc397868f146a)) (q (w 0x132c31f402b8006 0x99c013802b0d2a 0x2dc3c885790aee 0x17445b6830d000a) (w 0x8b4023822b0b5e 0x19d40fe85b70b3a 0x75c17c402b8ad2 0x11de0fe831684cb))) (q (q (w 0x15e231fc51d1019 0x166a347c2f91996 0xa34145869594e2 0x1bde4898bcc8517) (w 0x1cbe2f883990d79 0x115a3a3c53b0ec9 0x3c43d149ab8b82 0x127c4e34a3d81f6)) (q (w 0x38a4e3c4f309e2 0x13da522c015001a 0x51a52cc679099e 0x6260c38189032a) (w 0x31d20edc71b03b5 0x364092471b81c2 0x19bc4604a7181e2 0x19bc4594a758cd6)))) (q (q (q (w 0x285650a855e954b 0x2ace33c853b09ed 0xc54189804901d5 0x17403084ee95ab) (w 0x14c02b84ee95f7 0x255e4ab8686960f 0x2ad258ac66b125e 0x30d255ac67d0872)) (q (w 0x4a036c00d00da 0x2ab258bc4bd0966 0xc5854aad8006 0x2b160018ac49617) (w 0x2d9242ac00310a9 0xc3774b2b8006 0x2e001800a8ddf 0x28d2379c0030de5))) (q (q (w 0xc37e4a358006 0x1bd600186f48dfb 0x1cca37dc0030df5 0xc39a47338006) (w 0x1cc600187308e6b 0x92a37cc0030df1 0xc5f8424b8006 0x1c5600187149667)) (q (w 0x2a223d0c0030f41 0xc6894a898006 0xe0018c6c9693 0x22e253dc63314f5) (w 0x49a5adc8b70b6a 0x13fc2a84b619a56 0x2da62df8bba96cb 0x18a25b8c07d0475))))))) (q (q (q (q (q (q (w 0x1c2a5b9c27d04e2 0x1bec38f46ef8dde 0x643d8470b83b2 0x1c7e485801d0026) (w 0x2dfe2f784b70c49 0x29025c3c6fd08b9 0x80430083c11a6a 0x1a0408184f0971f)) (q (w 0x1a642914b9f89a2 0xbe25d3c6b90d7a 0x274453e4bab83a2 0x27ee32b89fa93a3) (w 0x2eee335866d123d 0x2c925dfc1b30ac9 0x141c0a34b25866a 0x2c1c09141478186))) (q (q (w 0xce41944bc781f6 0x2f3632e864f01fa 0xbd417b80290e15 0x1c2e19f8c548053) (w 0x2f3e1268257073d 0x180a5efc33314d5 0x81c5274bf1851a 0x2a0a527c32511c2)) (q (w 0x24cc4de851101a2 0x38419a8b1e9507 0x2fe6141809297eb 0x1042600c36f0da5) (w 0xb4c44744118cfe 0x2fbc2e08cb89817 0x11bc23584650bb2 0x13043124c0d8bb6)))) (q (q (q (w 0x1ae2611c5d70bb2 0x30ce2eb85dd0cc2 0x16a2621c0c71335 0x283c6294c6d8b7a) (w 0x314e07e832a941f 0x1db4639c0fb19d5 0x11945078bef14e2 0xffc1fd846f08d6)) (q (w 0x3ec47f4a0f87ee 0x1bc411780650252 0xb740fe83130e9e 0x22f263ac5b90cda) (w 0x302c1d38c751a12 0x246c1ff83fb0562 0x302e50788a7181a 0xbbc4f387c311fd))) (q (q (w 0x2e40954c7581de 0x8bc0328c798252 0x7f4520874f0de2 0x86c2dc8c75117a) (w 0x302c3b682d3111e 0xe9c12c82b10cda 0x303448d83ff07f6 0x8ba605ca0f114e)) (q (w 0x7f452087498e92 0xac40328239111e 0xc5263ac6750b66 0x19d416e81fd0e92) (w 0x2bc407e88fe8e93 0x32061fd83ff1816 0x20746198cf71245 0x74406380dd1226))))) (q (q (q (q (w 0x16cc63a822b0256 0x1d2c4de81fd0562 0xb7418a874f0de2 0x30ce57880e50cea) (w 0x4ac489803d0b09 0x8ac03281c903a2 0x1bc461985b90e92 0x223c0fe83150e9e)) (q (w 0x22f416e867505a6 0x302c57880e51902 0xfec1d385d70562 0x303448d83f707fe) (w 0xbe23a4ca0f114e 0x283e16e81fd1442 0x2b12510c1fd1481 0x302e366892d0a5a))) (q (q (w 0x11942e38c230e3d 0x22f2619c46f08d6 0x31d60fa81fd064e 0x31e409480fb0ed9) (w 0x244e61989128edb 0x1d2436d867911fd 0xc42619c5dd0bb2 0x20f445e81fd0786)) (q (w 0x320607280f701fa 0x31d264ac1fd045d 0x22f263ac68105ce 0x7444538c75192a) (w 0x8c62db8231045e 0x22f445381d1141d 0x1db407e80c701c2 0x1940d981290256)))) (q (q (q (w 0x244c44785b70562 0x229c0e882fa8edb 0x4941b08abb018e 0x9640d98c81080e) (w 0x24c43df86870dca 0x1c9439186f1137a 0xac4485876d0462 0x19c444785b70e92)) (q (w 0x11bc5f78c33124e 0x8c6489846508d6 0x1efc51086c70b5d 0x1c8c378893113be) (w 0x229c0fe81d10456 0x8c419c833f117a 0x223c48985b70562 0x8c661989270ce2))) (q (q (w 0xbd41dd826d004d 0x26f433882dd1442 0x15dc39189df1262 0x15a40e887250f1a) (w 0x322c19440278b6e 0x2a8c2bb43bb864e 0x8c6169823088d7 0x1aa2237c6770db5)) (q (w 0x1ea2363c68b0dca 0x30e42c047238e6a 0x31c42347258b06 0x246c21c88fe8e93) (w 0x17410b476d8462 0x2aec3458b1a8f53 0x174568491386c2 0x2a8e33e88fe941f)))))) (q (q (q (q (q (w 0x310255dc33918c5 0x8c448d876d1546 0x1fc2118c5db0bb2 0x3f409445db831e) (w 0x37406b841a8edb 0x2dda551c1a30246 0x29ec1894ad18dd2 0x1f043db8751128a)) (q (w 0x30ce4f384f096ef 0x2be261cc0f512a1 0x17741f7892d06c2 0x8c446882b10bae) (w 0xdc44534c418a56 0x9b42bb49239246 0x308c485426984d2 0x177433c87ee84db))) (q (q (w 0x42419247ef8bb2 0x25e64bc83ee9847 0x80c2ff80030ee1 0x261417b86ab166a) (w 0x26f44998a410d9a 0x1d6c3ae8931128a 0x19c41d882dd07de 0x902001c3710d16)) (q (w 0x11623b8c07703c6 0x2e8c50d4c7580fe 0x1f043a8867103fa 0x1dba5d1c7b713be) (w 0x346a3b7c4330dfa 0x20741d388eb14da 0xac40c5819707e6 0x65e084823111a2)))) (q (q (q (w 0x1bce17286f30e1d 0x23fa034c6ef00d1 0x22f2377c90b0fde 0xedc1d8883d1846) (w 0x3dc277470f874e 0x8e44a8890a8fdf 0x2e8c343423984da 0x9b42d98431103b)) (q (w 0x1ba4606891b0ce2 0x223c46886ef124e 0x29b611c84ef0462 0x308e2958b770d0d) (w 0x8e444781fd14da 0x246c338826d0b66 0x249c1d886e9181a 0x3dc11888d10dde))) (q (q (w 0x14ac0fe8b768473 0x188c16a8563111e 0x62c0c8890b0ff6 0xac43e0876307e6) (w 0x303448d867104da 0x1bbc49383b10dd2 0x16cc343823111a2 0x303448d867104da)) (q (w 0x234437789270dd2 0x19c459147fb8462 0x234437789270dd2 0x303448d826d0462) (w 0x2e8c5ea8b7694db 0x223c07b81fd14da 0x1fec41e8239046e 0x19c413685b30762))))) (q (q (q (q (w 0x23443748c0d1236 0x8e637789270462 0xcd43fdc6b91245 0x17742788c330c8e) (w 0x223e1b086810bae 0x9b43118ae11215 0x1ba415883f30316 0x1bbc493823111a2)) (q (w 0x3102311c7c10ec6 0x3f4447832f0c92 0x9741f7862307d2 0x303448d86710562) (w 0x1bbc49388d10dd2 0x1d8c11c88bd0d02 0x8c43db89450f82 0xdc457c462384b2))) (q (q (w 0x223e2eb85dd06c2 0x223c17b80c71421 0xb6c32482e7114e 0x20f40848197065e) (w 0xb6431183a7076e 0x9b42d9825904a6 0x1ba4606891b0ce2 0x1bbc493823111a2)) (q (w 0x1d8c11c88bd0d02 0x1fea0cbc7c10e0a 0x175c2ee864905ce 0x17761b0823111a2) (w 0xcac193810907d1 0x8dc38783ef0bba 0x9643e08763032e 0x1ba413682b104ba)))) (q (w 0x1bbc493823111a2 0x1a1c11c88bd0d02 0x246c338826d0b66 0x8c446886e9181a) (w 0x65e47f86ef124e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2596462903820124490364731645141040),(2,1491011),(3,1013402835428229268),(4,8818588628804915822788),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(19,89767428043307229095829545),(20,51177306242105847302383458256748167174),(21,59488956659663841706005026728650768388),(25,67),(38,179225630400551),(39,130868802688602808906743815),(45,113260906021007),(52,2435051291319650533380),(54,8412652158497523376263),(58,7674638256169058181253),(77,62870599741582824055120008),(91,589428544610069734352581354115625377890313),(95,869295893823799444),(106,139105000005820),(109,968373436358566035),(128,968380035039142047),(131,122060220391559),(155,77078245219249011094184093),(161,1139516820744904864),(163,116010960257179),(170,981890832444645522),(187,703177749932507118923143110676),(192,57429880105953286979477646),(196,549711270910478344306795102350),(203,15772033190),(219,125359158239381),(220,1612345298226036774),(221,1139538264174731440),(222,1612349146651205670),(223,1612345298225651719),(236,10773348923201055662084),(237,14315123789751604518916),(239,8560118009301302583429),(247,810742502202318980),(248,1026915284316102788),(249,1026919682362613892),(258,10847144907794660253702),(264,7010591510958125006983),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(280,15772164273),(292,1148541614467629239),(293,1769972931565568044),(306,11363649242107861958661),(308,13134550210374361653293),(310,1925352),(311,126034501461787381667758092),(314,66800826099900788803485832),(315,140203303493808),(325,7261870196598804012843447135625254),(328,11437512780695877312527),(330,93696437024588977114857494),(332,128452426897000134244352014),(338,113260906135695),(347,11806492703663698731025),(353,92919471194260),(357,8560158544446727987336),(384,846777897163456660),(389,170982649020520),(392,1396149973036613654),(396,11437512780696078565398),(401,105014636109975),(402,855785096552431766),(406,9076653869361651949718),(422,130870721258093759498174490),(425,122060220784775),(429,9371954918370355814558),(430,1148553159809392795),(447,117268165960611931365933084),(449,8633945525139679756445),(451,8633927506343123763357),(453,9335106447525364908189),(459,9335151507164830122148),(473,93696104744499372198453270),(477,609136019573626447386241253544),(484,8633945526239057166495),(485,9408893426020367302818),(492,9408893424920318804130),(519,8449437548707872800916),(520,8523224525002509721750),(521,7084401001952498221200),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(535,125358017388676),(537,179225630400518),(544,123709488226439),(546,1035945575865442438),(558,15053020595190753755202),(560,923326993851793540),(563,932334193106534532),(565,267426484283635801780595769380),(566,986377388634980484),(567,1148555359906750654),(568,119860593524899),(571,93696104915636158038614038),(585,1139534414541717664),(587,125906229469331),(589,9372008966515296960686),(590,1040449725517054102),(618,119861130453138),(626,569517405619501529370367164550),(629,1148544913740587177),(631,122060220711062),(634,140202162249863),(638,126035018123768025208995866),(658,138553499295900),(660,515044718053547161499015979150),(694,15436906723),(706,1062977070777794724),(709,28318010464902690997973752619012672195767316824068),(721,101166412464278),(722,131404995559591),(725,1071984270166769830),(727,13208364209366676987945),(749,4685941404820822024221),(754,1639370194458083372),(755,1639378441399271468),(763,1148557008569901229),(764,108314244595845),(765,1135037413527748780),(769,1648378493358686254),(770,1648386740299874350),(778,1144045712428351662),(799,9335065932722111774748),(839,257522057164172478927826354196),(842,7261870196599025378302320429162534),(849,1144052860663316666),(862,139104060407996),(864,1148536116574019782),(866,139103590383803),(867,1711437685778645084),(872,14093889002892771967038),(873,1387141674136125469),(879,140203706269886),(880,1144045712428294318),(888,3481897),(889,19949305395189564647194628),(890,1787965337157812228),(891,1026940575633997924),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,7748447747163028619411),(896,126035239624308496091488276),(897,3514653),(898,3547445),(899,869298094524981415),(900,124826092160020613624643610),(901,106115020095621),(902,38689980154722669573193766),(904,3252503),(906,262470492037476332793191841836),(907,3547421),(908,3547423),(909,828761847977091205),(910,3252517),(911,123159933731020),(913,33551602663459632861003820),(914,604186074354943536044875022504),(915,3449129),(916,1148555905367113890),(917,3547433),(918,126035017979635242799349786),(919,139102986346669),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(923,14499618272979467206722),(924,14942340130748496445506),(927,9076653869361651695667),(928,11400664367032471093308),(931,140202833797265),(932,5497706251896381431861),(934,3137847),(936,3547447),(937,139102985756733),(938,15532708014095745040434),(939,3187015),(940,968387732626989206),(945,3547457),(946,15101313169),(947,3252551),(949,3318087),(950,968375087236645000),(951,2878011867357325082628),(952,8560118012049813192837),(953,80273342496875),(954,12064648055249806393410),(955,756685010740740136),(956,1026900988382969956),(957,3416405),(959,3514709),(960,8449455565305607004329),(961,864771401797632064),(962,12950091770787864870978),(963,1134987379439861884),(964,98966851551284),(966,3416421),(967,3481957),(969,2941225),(971,3449191),(972,3481959),(976,37480722140567033904218156),(977,1143994578694602878),(979,117657543164036),(980,819750800968704151),(981,819735405523927094),(982,15237560108916392214578),(983,1035908187637710950),(984,123155101302916),(985,810728206269186100),(986,657604719426961424),(989,3121529),(990,70730683699002957085638806),(993,69521167673649961752740008),(994,1387163114612752404),(996,63475173286816934754680979),(997,881506399244266231986032812052),(999,129359785628248726321930260),(1001,3137857),(1002,38689980127679628446138400),(1009,77078282130749907755303060),(1010,126034354072493372836585513),(1015,122060220711071),(1016,4685941404820822032415),(1025,11806488233050628382752),(1031,968375087236456583),(1032,15503990919),(1038,2596462901704541366163213671391273),(1041,968382783885336742),(1047,1148557009711014095),(1048,711649014467035166),(1057,9408974512256620175567),(1059,4722834890219932000276),(1061,77078356106898277798420642),(1062,1134992872366907445),(1063,1148544912331382946),(1065,115463853331053361089617967),(1066,51177427936563469212387987541813526534),(1068,8080475631340185878675),(1069,76473671809121789301661864),(1071,76472970796818191319736488),(1073,4685941404821627338783),(1075,38689463443202429996490781),(1077,2941237),(1078,76473782516606729610182818),(1080,125909181988997),(1081,31133566403654604560826376),(1083,940942028977764200924332826669),(1089,8560329705973257527462),(1101,8560329705973257527465),(1111,631425893227710709316847943839),(1112,9003056068993060544676),(1122,9408663734191356371094),(1132,1044960471164297352),(1134,126459138875433),(1135,9408789837729701814422),(1136,631420148985217471730276384918),(1137,96718788498638895332106272),(1138,38689980127679628580454432),(1139,8191075032088930598975),(1140,1067480670338154694),(1141,316948317205951512382475075613),(1142,316951037805730126345328132127),(1144,1035953268285317136),(1146,123708347064456),(1161,940892767501369921841881145373),(1173,96718788228420168440864797),(1174,115457138711705835902058558),(1175,115457138711705834291126303),(1176,3383607),(1177,3416445),(1178,140203706269907),(1179,544759509646406076895413289100),(1180,11437535333329435811862),(1181,7748648030109607269857580502409238),(1182,11437512784544503603222),(1183,1148557009576886492),(1184,1148539965200285846),(1185,140202162667679),(1186,3383679),(1187,316951038064047609715098034205),(1188,10134519838),(1189,123709488226454),(1190,1067452076055625780),(1191,1139546511787262172),(1192,1013411081899655304),(1193,869295893823799432),(1194,108203214782563847118823494),(1195,210565067620456),(1196,1148557009576755388),(1197,3121473),(1198,936835043887792261),(1199,12953329694),(1200,6789077433840306552862),(1201,15101313244),(1202,1148557007965880501),(1203,1148557007965921461),(1204,14093884496543291547710),(1205,77077655117112677214994591),(1206,7932847631706153353351),(1207,2548021),(1208,2287643992259098345492),(1209,140200014946463),(1210,9335151507164830122180),(1211,8338793068524560891944),(1212,11400664334043095466032),(1213,11400380605617169367072),(1214,127008023134358),(1215,9076811512392851906710),(1216,1148557009576886460),(1217,532374065510010513126495125558),(1218,115457138711704185023766583),(1219,1148541614467235975),(1220,968383332164452484),(1221,125359358812263),(1222,127558449938568),(1223,2629943),(1224,160950945412874526877777371156),(1225,9113790554088039424148),(1226,8633945523490613698722),(1227,76171108339870595208839340),(1228,15101296800),(1229,1387138925356941332),(1230,1148536115768320150),(1231,139103590645948),(1232,9002857885867424587923),(1233,869299194305118377),(1234,10805813312),(1235,1139548159443738805),(1236,1108020212937572502),(1237,127006882168968),(1238,9408695262688423854230),(1239,70125040170545079710187655),(1240,7010591510957722353799),(1241,1148547662855143593),(1242,117660159737896),(1243,101708449873960),(1244,127557107761288),(1245,1053947328648847525),(1246,3416373),(1247,101712006660136),(1248,139102986543292),(1249,139101979771037),(1250,127557309087913),(1251,628947897159989213744088703126),(1252,571988448998597585581366231172),(1253,7010591510958125162646),(1254,10805813278),(1255,1044936279962443912),(1256,631425893670486598187381924002),(1257,3449209),(1258,3088705),(1259,176480207159400),(1260,631425893670432554441829171358),(1261,107598235332395619655786537),(1262,1013428126947205270),(1263,3383655),(1264,140204712976574),(1265,1139541563179573456),(1266,1139541563179573473),(1267,950360688727212182),(1268,1139534415481462938),(1269,9335178535359395504316),(1270,139103322226893),(1271,9408668240540568174742),(1272,140202833739935),(1273,574474002033395896488501248134),(1274,1148524020133961878),(1275,1071984268623323333),(1276,8634089650774794084512),(1277,139104060407987),(1278,9224371956933029240979),(1279,2287643992258964013076),(1280,106115020071048),(1281,118207634505758),(1282,7932928714643804045462),(1283,8634058124478226407589),(1284,869295894495019144),(1285,15101296797),(1286,316951035850177090650282180640),(1287,101166278246535),(1288,87970997764241),(1289,101165808402577),(1290,123709823770784),(1291,314474552304843223513463930918),(1292,8523395679379461947524),(1293,11437553318590417354790),(1294,38388006873149807692054560),(1295,11806488200064943783967),(1296,93696104915640006664953897),(1297,828750302903599237),(1298,74357940935341590908985522),(1299,127557107744904),(1300,316950433490340225675640061988),(1301,13540387581146570522690),(1302,274854729019115366590001463342),(1303,10921215642752396894246),(1304,1148557009711120606),(1305,316951037953259041289128001574),(1306,32039596730626465721270276),(1307,14020592919508079820892),(1308,9335106447525834768546),(1309,1387141674270367780),(1310,1144032512986611838),(1311,1139531116677685405),(1312,11437512784544503603238),(1313,11437553318590417379366),(1314,98966516703367),(1315,345767763502031222306502102209136212230292),(1316,75566866777478066511241399),(1317,115461676615252667590754366),(1318,89464348029142593159110694),(1319,5172593862300327173842513933123734),(1320,16980385949),(1321,42041825443638678169279933591151755396),(1322,70729281719431206230294685),(1323,101166412382356),(1324,9408839397120100843670),(1325,316932297389292598356305248276),(1326,130857454665901),(1327,76171108339870595209101516),(1328,9224227824150620070042),(1329,316950433490412286019061121056),(1330,74357940935341591244529842),(1331,114852675792889671047553093),(1332,1144014365272825887),(1333,9002857885867559002276),(1335,115461234177122225445879926),(1336,968375087102427283),(1337,8633945525140149616802),(1338,17047142519),(1339,9002839869819446468756),(1340,9335097462319832473764),(1341,14093889002891697963059),(1342,1148557009711120574),(1343,1108003719926767639),(1344,14020102025497213894707),(1345,15385161086949573173277),(1346,8781695141208258961583),(1347,7674566190327676371077),(1348,28317910111549796070685366212282779530186689921028),(1349,828749753147900052),(1350,93696104744499372399837215),(1351,316932297389292598356305281056),(1352,9076897086833086128283),(1353,9298023808193998979227),(1354,9335115476717939490980),(1355,101166412464276),(1356,7084252354570109820981),(1357,5111771392894879038909064716451988),(1358,1013431975908450337),(1359,8302025743298779676831),(1360,8302025743298712887456),(1361,60150036978055297937506438),(1362,14362787959),(1363,130857454641328),(1364,7748766872050519959116362566647870),(1365,76473192036147686804832416),(1366,2150128559605231334346751075393563),(1367,123708347285640),(1368,108505778332911723763974206),(1369,9408852905719624155286),(1370,127008694296791),(1371,118210789040275),(1372,9408965501208202059959),(1373,968380035038970004),(1374,70729281737446155904893088),(1375,869295895300382880),(1376,73752887558569537844977832),(1377,9076694401758298259591),(1378,314470321470415540720478142508),(1379,127558449922184),(1380,123709957996637),(1381,127008962699430),(1382,163286067626088),(1383,569516195697485668369336287366),(1384,11806488200064943972400),(1385,579414275845580449135289696413),(1386,767606849055109841977375703058),(1387,123709823754400),(1388,139103322087584),(1389,1139548161053663293),(1390,70729281737446154495590559),(1391,123709957988512),(1392,1013428127618302111),(1393,118209849516195),(1394,15503909011),(1395,123709488226464),(1396,1013430327111319709),(1397,101165808459909),(1398,115459463005963822914519134),(1399,93701159967618915289718806),(1400,101165808402565),(1401,846777897163456669),(1402,8523251547150365376678),(1403,1044962122244219013),(1405,122060220457095),(1406,38388006873149807557795872),(1407,77077654945955001257967776),(1408,1022420481855627428),(1409,140204511650014),(1410,1022418282630906004),(1411,122060220211335),(1412,1067447680156934276),(1413,3166850113202627131669033295454382120826470417),(1414,9408911461862038323366),(1415,1013430327111630998),(1416,8707800057628622971040),(1417,1148541614467629206),(1418,38690312263669990151348255),(1419,8634089656273022886021),(1420,9371810785588952809630),(1421,14020102025499227160605),(1422,9298023808193663434908),(1423,8449437547608159715461),(1424,9076874545743393079471),(1426,1107986125795221654),(1427,108203214782563847118823462),(1428,8523251547150365401238),(1429,2150190453584585897409895756611588),(1430,1148541614467727510),(1431,7121271975400382398614),(1432,631420148985217473379543826582),(1433,4259616578594857141790073091914923799635935276),(1434,14020097521897586565180),(1435,139654889218113),(1436,631425893227562073486848860322),(1437,77078097870502242115002530),(1438,127008694124680),(1439,579423947584183263095757750431),(1440,1099005867797004493),(1441,9335106449725394895010),(1442,1135011022027219100),(1443,9076870068535266418886),(1444,284377893893036945809181798646465561298794058120052742),(1445,115457138711705835902189630),(1446,810733703222796349),(1447,9297978754048064987190),(1448,9408947485158747242658),(1449,9298194926832661831741),(1450,1148555360443547711),(1451,522466313918402277334697787524),(1452,114362498449541),(1453,1035953270835454006),(1454,115461233893394898830147646),(1455,11437787534908568559638),(1456,1008907483882881160),(1457,5132029054578151165235470724776096),(1458,9371954918371362455710),(1459,1148557009710989502),(1460,1108016365720871127),(1461,1130538760830238870),(1462,13208332683068297371689),(1463,1053968221987332231),(1464,6789194545579406164113),(1465,1071984268623061157),(1466,1148557008100319422),(1467,933445479933408866566993797158),(1468,9002880406064719110308),(1469,1139544860908814523),(1470,887303695062114436),(1471,139104194724045),(1472,886400735277397602011667947561),(1473,140202162667727),(1474,981897982156210240),(1475,262470492037476332790507159556),(1476,1144034165945630846),(1477,7932969250889076744342),(1478,945824880326280696910781571103),(1479,316951037953367150220173287471),(1480,1711506405456699452),(1481,14020102025497213935675),(1482,9408965508355497582782),(1483,115457138711704186634248239),(1484,9408979010357816647839),(1485,10921215642751927107592),(1486,127008492937426),(1487,122060220588179),(1488,1603340298196131876),(1489,933445176853336168330711982121),(1490,93696104699460627078701094),(1491,76473561164705936614850716),(1492,108203214755541699262603271),(1493,11363649242107862130708),(1494,38689980145715470184235076),(1495,11437841578103627202598),(1496,1148545463832150192),(1497,13134568226422474448964),(1498,14093889002893308944478),(1499,1720444882952659003),(1500,140203236507838),(1501,17047535735),(1502,140203236540631),(1503,123709823779009),(1504,9408974489713611079710),(1505,76774722528260949912895504),(1506,11437445232199360462895),(1507,999917325514866823),(1508,108312969494662),(1509,89464347758918367367462917),(1510,968389931314954423),(1511,864795044384989340),(1512,1148544913472413864),(1513,74356870862035935812698271),(1514,118207567093831),(1515,118203875909655),(1516,115457138711701987074228283),(1517,13135104154777997049892),(1518,9408911461862038323398),(1519,9002857885317668872356),(1520,1148557009576493229),(1521,140204712566957),(1522,1031430430090764457),(1523,9076653868811560337447),(1524,70730204196258027511496836),(1525,269902968788186869195566759980),(1526,9076843046387410460847),(1527,119861130412236),(1528,1648378493358686257),(1529,118211594346631),(1530,1031424932129947781),(1531,124826313813702166018711574),(1532,1067465272343003277),(1533,77078097852481246535712930),(1534,31133566412661804285370376),(1535,124826313813717562738589758),(1536,1387144422915194909),(1537,1044962121573073032),(1538,122060219670551),(1539,127008023117960),(1540,9408852908469007302810),(1541,34894779011852227190011069044398328064087014342687),(1542,1925351),(1543,2941239),(1544,115457138711704186097483831),(1545,1053948428160475298),(1546,1098981675520925859),(1547,9261364504478491115668),(1548,108202698242201285109932073),(1549,2596440602764017399259205999001622),(1550,1044949476517675141),(1551,127008492937366),(1552,1044960471164190852),(1553,552159947833511747395621675046),(1554,127556637565063),(1555,127557309087877),(1556,1044960471835836614),(1557,89464348038150891925479460),(1558,1396198901773951014),(1559,93699942342885263777652774),(1560,122060220588167),(1561,74357129229043508522041494),(1562,8412652158497523302532),(1563,115457138711705835902189662),(1564,1013411083510341768),(1565,1148555360443285679),(1566,2941249),(1567,140202431144134),(1569,1387190602537803812),(1570,114852675792889672121196597),(1571,123708950970527),(1572,549707643026093256057979797638),(1573,557139212270719285252192338054),(1574,9334917296341484306460),(1575,756685010942066728),(1576,7932928714642595954823),(1577,9076766459352336187558),(1578,101167217770629),(1579,77078356124919273377595554),(1580,8560118008751278293128),(1581,14094316844858177232958),(1582,76473782561664169179316385),(1583,140204712960220),(1584,139105000005852),(1585,968375087236645012),(1586,9408893446911222489250),(1587,1148548761964232863),(1588,1108009217821393055),(1589,1044961021591658672),(1590,9076870067985376362662),(1591,13135149190774405242948),(1592,1108007568553951415),(1593,118209849327751),(1594,127557309087889),(1595,828750302903672965),(1596,101165808377992),(1597,950348591616041092),(1598,828750303037816967),(1599,101165741252743),(1601,846777897163341957),(1602,101165808386183),(1603,9003056068993060610221),(1604,9003074085041173471396),(1606,569509848836932696514374058118),(1607,129757943177392),(1608,123709823836367),(1609,15101313184),(1610,89464348038150891925479432),(1611,3088695),(1612,981889732597473426),(1613,123709958095041),(1614,73751743860435318383739014),(1615,9335097461770009755824),(1616,140202632265903),(1617,15369773189),(1618,123709958095008),(1619,140204712960188),(1620,1878034033519509524),(1621,9076870068535266394319),(1622,1148545463832297679),(1623,1139548161054572749),(1624,1071984270166909094),(1625,1031427680908943508),(1626,96718788228421268288036893),(1627,140202833797280),(1628,1071984270166999255),(1629,1013431976714690720),(1630,1013430876867518624),(1631,1148557008301646014),(1632,7084369478403434397844),(1633,140202833731774),(1635,1071986467646464175),(1636,1013430876867133599),(1638,1108003719927685270),(1639,302093036513242585241462652948),(1640,123709823385745),(1641,7674606730970861240456),(1642,14093884498192558989367),(1643,96718788228421267012976657),(1644,127557107253381),(1645,108207678930658481849253958),(1646,626473226745193404664540151970),(1647,62871706577752443885592712),(1649,1108007568553951367),(1651,1053966022494265479),(1652,1013431975707672733),(1654,9076766473646993891463),(1656,126035018231857714196570165),(1657,1387141674270367764),(1658,11363487112521276694548),(1660,1044953324808372359),(1661,1062977069301235887),(1662,139101979516989),(1663,38689980154722669573193798),(1664,118209647952019),(1665,123709487833223),(1666,574473698252265855907775185030),(1667,968387732627292295),(1668,101167351988359),(1669,1148555358362910895),(1670,1026929578034135172),(1671,9076622340864584368191),(1672,1108007568822427798),(1674,7600927857562304512143),(1675,1013411081765437588),(1676,6789194545579406041221),(1677,7932955736241568268438),(1678,9408708773487305867414),(1679,127557309071529),(1680,1148557009576632508),(1681,122060220711095),(1682,1108003719927611575),(1683,316950433342820319030874988573),(1684,1148544913673740471),(1685,15033884823),(1686,1013406682913554568),(1687,140203236565207),(1691,9261373532570748764310),(1692,631423777755100336306609701014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131461285c700d9 0x8c412982d908ca 0x303412c821b00c2 0x8cc136406d832e) (w 0x33b2036c19700da 0x1e4c593419780c2 0x1a2c3554231949a 0x8de0e482fa8467)) (q (w 0x67c07b8af11431 0x94e0e882f48473 0x1b2a12cc36105ed 0x1be43ce425d8bfe) (w 0x1196595859c84db 0x74e0e984250af1 0x177639881fb0de9 0x188e33589571259))) (q (q (w 0x816102824b0e41 0xeae1da83ab0e65 0x18aa365c05b030d 0x1b42eb85d90982) (w 0x142c2af406d9216 0x20447a45d78d5a 0x1bbe15e88ea8bb3 0x2902387c6350b35)) (q (w 0x1ae2390c3ef0446 0xa5c2cd47fb8c82 0x2c389428f851e 0x2dc116429795aa) (w 0x1f2205bc1d10ad2 0x19842c147c985de 0x223e06986f4907b 0x1aaa453c1cd0e65)))) (q (q (q (w 0xe3c62648bd8bc6 0x23ae3728c3691a3 0x23fe28a851b1709 0x242e0e8836f05f5) (w 0x22f21d5c3ab12d1 0xcd459448bd86ea 0x248e4b988349237 0x1704493c4c108a1)) (q (w 0x2936038878692e7 0x29b62f485c70c5d 0x27ba491c9231169 0xce468e49ef866a) (w 0x2be61c7840c95ab 0x2c8e19c83d10651 0x97a593c2150b59 0xcac1e383cd0386))) (q (q (w 0x2f2a606c06d0652 0xcd445f40238046 0x27be17389ee9797 0x30960cf81b10fc1) (w 0x2be215ac2b50e61 0xbea57cc33f0366 0x2e32620c1cb06da 0x171c2284b8d8d26)) (q (w 0x72c2c54c4d8982 0x234a2c5c1d105ba 0x1b3a640c6e90dca 0x2f721a4c6930692) (w 0x322e2de86070ad6 0xcba591c67b1645 0xce40924cc58cf6 0xad615d82b49997))))) (q (q (q (q (w 0x33862f485c70b09 0x8b231fc63f1191 0x1cc415a828900d2 0x1c22034c0330dea) (w 0x8aa0b6c17102da 0x1a60198b2b00d2 0x5c6189834b0f59 0x2a52144c33f0601)) (q (w 0x17a44cf8361046e 0xad60cf8800846f 0xd2e0e5837905f5 0x11ba54ac2df0f59) (w 0x181c636446f8c0e 0x1b72595c6770ad6 0x167a636c67b07a2 0x16f42c04ce583fa))) (q (q (w 0x33b60fa8b2a99d7 0xf2a675c56b19d5 0x1b412f43cb80da 0x27e603689f884bf) (w 0x1ef21e4c06d0791 0x1b44cb47bd80da 0xe2e036838a932f 0x29ca1c3c06d070d)) (q (w 0x1b41c14a7380da 0x297e0368a5e8707 0x2b72569c06d15a5 0x1b44b54add80da) (w 0x26ee03689ba92d7 0x2af21ecc06d07b1 0x1b459f4abd80da 0x2d0e0368b42967f)))) (q (q (q (w 0x291a51cc06d1471 0x1b459c4a4780da 0x2cc60368b309673 0x4a470c06d11c1) (w 0x1b45b1401380da 0x66036801896c7 0x212a00ec06d0039 0x1b4457484b80da)) (q (w 0x2cee0368b3a915f 0x2fea436c06d10d9 0x1b46094bfb80da 0x2bfe0368afe9827) (w 0x2aaa632c06d18c9 0x1b452a4aab80da 0x2fa60368be894ab 0x33725b7c06d16dd))) (q (q (w 0x1b462b4cdd80da 0x2656036899498af 0x2c5a673c06d19cd 0x1b45034b1780da) (w 0x274603689d0940f 0x5c2036c06d149d 0xac4115417185c6 0x6cc40a4a4f8392)) (q (w 0x248c4874cef834a 0x4c3d94923913e 0xdfe37c837e99ef 0xe3c3318c1516c5) (w 0x4c00e87aa96c7 0x229e37d88a69a27 0x4c00e80190f5d 0x21040cf8c929a3b)))))) (q (q (q (q (q (w 0x2042e68ac69a63 0x2b1c0db855a9a67 0x33da69ac5cd0982 0x22c267bc01d0032) (w 0x33ba69dc5c903c2 0x743bb4d3d81a2 0xf1c4ca4d3f8026 0x3282203c40d080e)) (q (w 0x350651c8ca187c6 0x97a6a1c5690aed 0xba44ec43e387c6 0x19044c94d458ca2) (w 0xa413183ee9327 0xdb43994d4785ea 0xddc4034d4986c6 0x35360d38a969a97))) (q (q (w 0x353e0e281c1060d 0x334a6a8c5690af1 0x1b7a669c1b1098e 0xad440a4d538bfa) (w 0x173464742b5939a 0x35066a08964939b 0x1ec24d8c0f91361 0x97a6aac0d701ba)) (q (w 0x20326abc2c5059a 0x2f7a6acc1b3034e 0x97a5efc66503ca 0x115a1ebc3dd07ae) (w 0xf6403643dd8b9a 0x356e2fe895480db 0x28e46ab860f0c55 0x1adc35c847d0712)))) (q (q (q (w 0x357633186970bde 0x4c00e8019003d 0x13f634684fc9abf 0x358626085cd0c59) (w 0xbd26a0c5431a81 0x10420eac36d03aa 0x6c43ef4d6385de 0xb343134d65834e)) (q (w 0x34fa6b3c5c30c0e 0x35a656c8d3f8032 0x97a689c0191a25 0x196c44d4d6b878e) (w 0x912208c5c50822 0x7945f285cb132a 0x35ae1e68d6a97cb 0x41607f81050f61))) (q (q (w 0xfba6b6c26b05e9 0xfba5f8c6cd17e2 0x27242084d6f972e 0x272606f8d4c8823) (w 0xe0a52ac1ad14a9 0xb062038ad30582 0x101e07a819f0249 0x2b4e25a842908a5)) (q (w 0xb9c53b8c0d148d 0x6b60d682c09a9b 0xb062028a6f0c4d 0x16a2537c1e114f1) (w 0x1ca409b4d718c16 0x173462c413784be 0x35ce2a08cba98b3 0x18aa625c1411895))))) (q (q (q (q (w 0x17241224d758c22 0x17a42e485829aef 0x2bce1cd8af29af3 0x26ba53cca7904bd) (w 0x26be04085d90b9a 0x28e43c08b0114f1 0x1e0612082450536 0x29e606f83870601)) (q (w 0x1e060f289cf0f01 0x97a580c6390d99 0xc1418082e903ba 0x726bec3871af7) (w 0x225a6bfc5150a36 0x33726c0c809072a 0x25526c1ca310556 0x13044fc4d8593be))) (q (q (w 0x361e69985d90366 0x362630986771461 0x362e2f584270b09 0x265a6c6c4ff0a45) (w 0xe0e1c183910c1e 0xe46289851919ed 0x1ab24cbc3b51add 0x16126b7c2f709b6)) (q (w 0x363e2e581e70856 0x36463b187051a8d 0x364e320864d0b0d 0x10c446c4d958856) (w 0x3666561841a9b2f 0x1c526cdc29b043d 0x17926cec50f0a1a 0x27e4699426d84da)))) (q (q (q (w 0x18ba6cfc4c10bb2 0xcdc0d64da1896e 0xa5616e8294835b 0x97a6d1c5f104bd) (w 0x14646894da59ae2 0x3444104da78a26 0x35e60e08d789b53 0x10946d5c9df0055)) (q (w 0x9c17c868f0e7a 0x36b616e81d10ad2 0x36aa2c5c1cf0b15 0x15dc3c8878b0e56) (w 0x1e2e16e856903a2 0x5c22fbc5f70795 0x12945b341719262 0x34fa6d5c6970db6))) (q (q (w 0x1c1c1dd4daf8a26 0xd2c42a4db1864e 0xbec3a987ca9b67 0x36d630485aa8ea7) (w 0xf6222ac42f08a9 0x18b26dbc9e10be2 0x2041654db98c12 0x10ac0f685868597)) (q (w 0x281c257862e9b77 0x160434c8c13084e 0x16ec4824a078b06 0x19841cb4dbd910e) (w 0x2bd61768af4872f 0x36fe4e789950485 0x3543628653140d 0x273a503c5e90cc2))))))) (q (q (q (q (q (q (w 0x16ec43d49cf8102 0xd0c4e74dc19142 0x35ac07787bc9b87 0x1e640e9802a9b8b) (w 0x1d2c3a7878d0de2 0x371e16e81d10ad2 0x3440fa81c912e1 0x67407a8b2e9b93)) (q (w 0x54c0438b0a965f 0x281e2e38a069617 0x304a536c4c114d9 0x10dc6da4dcb8d8a) (w 0x144c28c8b849b6b 0x359e2f88d669b9b 0x18ba6dcc4af1b71 0x14226e7c4b70bde))) (q (q (w 0x37463238643027e 0x2882655c6091955 0x183c62b4dd39b8e 0x350a1cec38b073a) (w 0x18443124d438b6e 0x37563e98a7a8c23 0x28361d88a0d07e2 0x67c4cc8c470721)) (q (w 0x1c9413885829baf 0x1a6428b86be9bb3 0x36be56c8dae9bb7 0x16aa1edc3db07c5) (w 0x25621f1c5fd03ea 0x16f464449598a3a 0x36b62db8dac9913 0x32a26a4c6fb1a91)))) (q (q (q (w 0x69c2b24ca98c66 0xe7e1a7839e9bbb 0xbd26efc2dd1801 0xec2c34de18396) (w 0xee03c842b0246 0x5226eacdd514b5 0x141c26a4de38a0a 0xbb4524835f0186)) (q (w 0xec44bc82f68187 0xe45be435f85ba 0x141e2458bf889ab 0x2da2524c54514b1) (w 0xb9c5fa4a598cfa 0x26c619d89b096d3 0x36d25bec5c71b15 0x16dc4ed4bf58b82))) (q (q (w 0x1dc61a0877093b7 0x2722475c66b11d5 0x1f466949c98682 0xa56339829497f3) (w 0x36ea669c1c71af1 0x19fc5f64d798cca 0x32ae2e08caa97db 0x22ba51ac4151469)) (q (w 0x99c3d048af8a9a 0x32562dc8c948f43 0x2882619c6811865 0x1b943114a218cea) (w 0x339633a8ce48c47 0x4da19ec33d17c9 0x546254137870e 0x312e6a78d7c97cb))))) (q (q (q (q (w 0x35ea6bec01b1b89 0xc344c14d7b982a 0x2e3e3398b8e9307 0x8e25bbc67316ed) (w 0xb9c6a242398a7a 0x291e6a78a469a8b 0xa2a64fca6d193d 0x1b9c001428b8402)) (q (w 0x8c62db82308007 0x1e2a69ac0811a69 0x744015478b8b6e 0x2a2633a8a888057) (w 0x35f2669c66119a5 0xdf45414d7d8672 0x362e2db8dc69507 0xa2a58ac6e51629))) (q (q (w 0xe541c1428b8cea 0x36d62958c928707 0x368a6ddc19f188d 0x368e35d86bd0d36) (w 0x369e4178da718bd 0x311c6b44dc5916e 0x25bc5104dc7833e 0x277c378802a92df)) (q (w 0x9664de82589bcb 0x33926f3c75b07d9 0x1ada6f4c311181e 0x171c4ba4deb8902) (w 0x12d4256801292eb 0x36e414d82169bdb 0x2aaa6f7c5c117ea 0x6dc2294df18672)))) (q (q (q (w 0x2b7a6f9c12b036f 0x46c1844adf8a7e 0x37566ea83f09beb 0x48a6fbc5fd0b5d) (w 0x34440c4df980e6 0x37f61a783e49bf7 0x2d8e0d9833f16c5 0x222a6bdca391af5)) (q (w 0x37fe46e88890b6a 0x221c700c5b9120d 0x144c29b855e9c07 0x322413c87249c0b) (w 0x359c1ec4e078ad6 0x71c2754d6793c2 0x16d448f44eb9ace 0x16d44514d67922e))) (q (q (w 0x262c4834e099142 0x382e0698d489317 0x35ea625c0df1895 0x2dec12f4d7b8cc6) (w 0x21a25bdc6631472 0x20c2706c8650b6a 0x181c5864e0f803a 0x2c360e181c710f2)) (q (w 0x384632986450d75 0x7444de878d0ea5 0x89e11382fa8ea7 0x384e0e281c30655) (w 0x1cfe17b83a70e7d 0x15da70ac29d04bd 0xdcc39947a18f42 0xde43994e1786ca)))))) (q (q (q (q (q (w 0xb7c17b437986d2 0x386e1c28c129c33 0x270a4fec9fd0039 0x3bc6b1439d873a) (w 0x33c37d4d638676 0x32221bcc3790192 0x25e41294c898cc2 0x387616e825292f3)) (q (w 0x8465a183f90421 0x1e645d580cf0055 0x1d2c3a789bd0de2 0x370c4224e1f85ba) (w 0xd0c0408a089b87 0x17a42de8e069c43 0xe4c1e589d09c0f 0x17c4139862a93a3))) (q (q (w 0x1c140118baa9c47 0x1e2c6a187910e56 0x7f416e85b703a2 0x1e2c56d82528f17) (w 0x12943154adb85ba 0x32ee2588cbb1c4b 0xe145a18c131ae9 0x389e29a8b02870b)) (q (w 0x11626d1cb431b45 0x33ec12f4e29895e 0x194c34d8a6f1aae 0x29f2537c5c90bd2) (w 0xd846f34cfb8bfa 0x18543154de79262 0x38b6238841c9c57 0x37c22a0c5410ac5)))) (q (q (q (w 0x14fc6c44e2f8366 0x1cbe3978b7a9b13 0x2de39581fd016d 0x2dee5038e1b14d9) (w 0xf624b7c96f15b5 0x2e8405b4adb94ba 0xacc1f940b783a2 0x36e62e08db89743)) (q (w 0x1c925d0c3b51741 0x267c3298393071e 0x18aa70dc5e918c2 0xb2412f4e318562) (w 0x22d4082832e8593 0x2cba082c3a70762 0x23446c04b2f8672 0x305660a884891a3))) (q (q (w 0xdce1b982b907e9 0x1ed26c0c1c31c41 0x5c0e081c316e2 0x1e025b8c01b0022) (w 0x10c42cf47818b96 0x23342da88ca8b3f 0x38d6009841c9c67 0x2bd66df83c715e9)) (q (w 0x4a65ac36f1969 0x2b426dfc4af096e 0xf1c5304e378562 0x38e61da83ee94c3) (w 0x38ee12d82570e5d 0x38f644983b110f9 0x13b271fc0fd12f9 0xdc45314e418a76))))) (q (q (q (q (w 0x246469489089c87 0x34a649288fd1176 0x1dcc722c5f91a65 0x1a044378ac3159e) (w 0x14ec1248b9f0b1a 0x391e07e8b2d0cba 0x1bac2ad85191241 0x1dcc00986870976)) (q (w 0x277c4c3894b0f6e 0x26fc2dc866d0b32 0x195455c88cf1c8e 0x9245968d110862) (w 0x1a042e985d101fa 0x391e45d853b173e 0x2422724c7bb0d0d 0x34a449288fd1c8e))) (q (q (w 0x229462288ce9a53 0x392e40787729c8f 0x2044c1803d08ad 0x16cc2dc888d14ae) (w 0x17442d0859b0862 0x24222d0c0fd0ba6 0x21bc37488cf1c5e 0x2bc472581289307)) (q (w 0x25f448c4e4b81fa 0x1f644e986870b72 0x19ac278852b176a 0x17442dc870c9c9b) (w 0x2944490470d8ba6 0x24cc65a8c451036 0x1f6c3eb83b70ec6 0x14ac29e8bb51076)))) (q (q (q (w 0x1ba433585d50b9e 0x33fe2dc8cfe976b 0x13bc21884391232 0x233c3748909176a) (w 0xcd419c89bf114a 0x19ac07e85d30ba2 0x32d440d45d39176 0x69c3b188cf1076)) (q (w 0x24243ed81b3033e 0xca472583a70d9a 0x1754726865d09a2 0x19ac07e86810ba2) (w 0x34046418772937f 0x392a3b9c34f06ae 0x6cc1f44bb594e2 0x1dcc5da89090472))) (q (q (w 0x1e5c2d08919042a 0xe9c0fa86cd0fb2 0xb9c592832d0656 0x1a042e885d510de) (w 0x85633580fd0d86 0xedc65a87d30d99 0x67c0d3883b1036 0x168a2d0c5d10baa)) (q (w 0x1684467477381fa 0x242433587730366 0x85445289bf111a 0x1b944c18920842b) (w 0x85645d85d3042a 0x13b22d0c609168d 0x85469445d38c8e 0x18545b9421591fa)))))))) (q (q (q (q (q (q (q (w 0x1dce126845f096e 0x1cb22eec1f70bb9 0x3f4197472d8262 0x169c03082169037) (w 0xe04609483b8b52 0x22ee55f8add167e 0x218a48cc51312c5 0xcdc4e5498386de)) (q (w 0x1bbe0c986ee937f 0x31b24e5c5331231 0x10d42764add8a6a 0x2d1e38786cc967f) (w 0x2cfa5b9c66b1205 0x309c20e4b3f8a72 0x10d459f8c31173e 0x2cfe29c8681095a))) (q (q (w 0x347420c8be912e5 0x2ed600c801d0026 0x2214636c5bb11f1 0x34963408d249907) (w 0x38bc694cae310b9 0x19642d84e2f8672 0x393633e84ed1c97 0x28c2727c65909d9)) (q (w 0x7444394e518cf2 0x394e25d8cf690e7 0x2efa4a7c641129d 0x19042e94bbf8976) (w 0x390633c8e408ba7 0x33dc70f83c31481 0x2d8c37b81fd1062 0x2ed46af8d3f0a7a)))) (q (q (q (w 0x29446c38c93189a 0x19bc20c8e411712 0x64689841d17d2 0x2b9c2388013003a) (w 0x38bc0d989cb15b2 0x11642e3842e96c7 0x2dae3258b6a989b 0x2dac4a789a90d6d)) (q (w 0x13cc28185509353 0x10fc5ee4e1f89de 0x40c20c4bdd8c26 0xb440594e418216) (w 0x129c0514e55898a 0xfa20bfc17f1caf 0xcac14e82ed132a 0x1845954995864a))) (q (q (w 0xce452a4e599916 0x37861bd8de09cb7 0x19543448c5b09e1 0x40c0624c5b8c96) (w 0x13b272ec4d105de 0x39863288e5f8cba 0x398e20d841d09d9 0x1e8a732c52b0c45)) (q (w 0xf944338cbf0dd2 0x399e3d587831062 0x1d6a48dc0f51235 0xbb46094bff97fe) (w 0x39ae1dd840b1cd3 0x39b60e181c70b59 0x39be42e867d0872 0x39c62a4854519ed))))) (q (q (q (q (w 0x157c739c51508e1 0x1cc273acce915ce 0x92a3b3c4330ece 0x10cc51a876902e2) (w 0x350c133822a82e3 0x1e343e0872b039a 0xb8c1254a358f72 0x18145d487a5062e)) (q (w 0x1d443db866f02e2 0x17a464441718f82 0x322619a8ae29753 0x39ca73bc33b15c5) (w 0x255c3664e738a36 0x39ee345866b1cf3 0x3942298c7850a61 0x206c3d547858a76))) (q (q (w 0x71400d83a70762 0x39f60e180170022 0x158c2af847d08e1 0x39ba73fc1b11396) (w 0x3a064348e6f8b82 0xebc41289491339 0x39f440d87a30f56 0x1e9c0e181c5074e)) (q (w 0x267600b801b0022 0x211273eccbf10c1 0xbec3d581d11cee 0x5c008801b108e) (w 0x6c21a8a529d07 0x2072529c0170022 0x20762dc866d0dd2 0x12840a38e7f1891)))) (q (q (q (w 0x20743d187851286 0x14f40cf84ef0862 0x96c12a8e6701ee 0x3a042dc87ab0f06) (w 0x4400d8017003e 0x96c12783a310c2 0x24cc2eb414786c2 0x16e437586870f72)) (q (w 0x10c44ce45d78cda 0x18e431a83130b3a 0x7f433c853b0bae 0x1edc4ef87c10ea2) (w 0x19b42dc86eb0d0e 0x5c00d80110f4e 0xae417187148baf 0x125427d850f0566))) (q (q (w 0x2cd45688a1b1cf6 0x175c43c83b119aa 0x24cc4a28861034e 0x1ee43db87630ea2) (w 0x21d437586870f82 0x16e40fe81470736 0xc1c1b083410eee 0x215c0e081c50612)) (q (w 0x1e9c740866d10de 0x443d588490f06 0x218215cc01b002e 0x4400d87a7196e) (w 0x2f545bb45d7802e 0x1ba41d8881d0d0e 0x1e8a40ec1fd0cda 0x44408d881d0bae)))))) (q (q (q (q (q (w 0x1e9c7408147182a 0x5c00887ab0f06 0x44642480df0036 0x2184669853b1a69) (w 0x5c008801b0f4e 0xac40c98b70828f 0x1f043b18ad107e2 0x21e437483b10d0e)) (q (w 0x30541b083a3028e 0x93c08888450682 0x1e0c740866d04b6 0x212406f801f0f56) (w 0x446008801b002e 0x16e44228341139d 0x250c3d141478b66 0x1ee44128933166a))) (q (q (w 0x14441bb868710ce 0x191c33188750dd6 0x19b406f8111003e 0x21240a387830f4e) (w 0x5c00887ab1d02 0x329443041118036 0xfc4295850b0316 0x93e1d88cd5166a)) (q (w 0x644095807f0f69 0x20c41d783f10316 0x6c12787a31286 0xc041b080170022) (w 0x24cc3e087630382 0x1a1c3db89450f72 0x19b40a388750dd6 0x4400d87831d02)))) (q (q (q (w 0x2674616424f802e 0x7f40dc843109e6 0x277c12783410eee 0x1a1c3e087b70ea2) (w 0x199443a87790dd6 0xae432086470cc6 0x1e9c33687ab0222 0x5c008801b0f06)) (q (w 0x32247408849028e 0x6c00887a71092 0x10c463a4111802e 0x219411185c70b3a) (w 0xbdc74182fb0c76 0x1ed450884c5018e 0xfc41f7818b057a 0x1edc3b1870513be))) (q (q (w 0x1bac1b886870f82 0x206c1d380fd0cda 0x16e40e281c30d02 0x5c0088e770eee) (w 0x3446d9424f8036 0xae6437885706de 0x70421385f50b11 0x11c21d1c661038e)) (q (w 0x198421a8a53099e 0x152c1f4459d8746 0x133c23885d78a92 0xe8c2ce84f309de) (w 0x13ba1d1c25b04aa 0x96c12a84350bae 0xfa429e88608b3b 0x21822ebc25b04aa))))) (q (q (q (q (w 0x3f427785d70492 0x1a040e281c31036 0x6c00b80110f4e 0x14643238cae8beb) (w 0x21d434b8861165a 0x55c0458c48903b 0x147c0ca86bf091a 0x10840ff82b9100a)) (q (w 0x276c0dc84b70bde 0x1804382878d13be 0x191c3e087b90f6e 0x13c43438cff0caa) (w 0x21e41f485d70dd2 0x9542fa8431103a 0x1ddc2dc866d04b6 0xe8c3bc85691cee))) (q (q (w 0x3a043c1824f10ea 0x1a0440d80fd0b3a 0x443d381c50386 0xfa20abc0170036) (w 0x11c468885450a8e 0x96c12a859d02ae 0x7140e186811036 0x6c00887a701fa)) (q (w 0x15242384157802e 0x270c40241c58a8a 0xd841b8836f10ea 0x5c008878303ff) (w 0x39f443a424f8036 0x6c37486eb0f46 0x2a2a15cc0170022 0x201454688251292)))) (q (q (q (w 0x1f0406380d10ea2 0x19b415c8687108e 0x5c00d80110f4e 0x21821d1c1fd0b72) (w 0x300440281951cea 0x28842a6874b137a 0xe8c1d383e707ca 0x9543bb8345049e)) (q (w 0x1e0c3d38e8104b6 0x55c3d582dd05e6 0x93e00d80170022 0xb0c0718ce910c1) (w 0xb0e17980110036 0xb7406680d3052d 0x3dc161824e8747 0x96c1f283e70a9a))) (q (q (w 0x1e9c12a811102ae 0xb0e00b80110036 0xf94161819f10c1 0x4440ab825b04aa) (w 0x7045be8e0c8587 0x124438a43e78b1a 0xf9c0ff88468a3f 0x5c00887ab0572)) (q (w 0x270c43a41ff8036 0xc5a2cec36106e2 0x1bd40ec8203037e 0x21bc42b87310e3a) (w 0x1a4c0b641bf8cda 0x80c13183a3037e 0xa545218ad107e2 0x93c11088570762))))))) (q (q (q (q (q (q (w 0x20142ce8a3b0ec6 0x7fc06680d31802 0x1edc4ef82dd178a 0x1a1c3e087050ea2) (w 0x19b416182b907ce 0x1eac3c187a71d02 0x5c008811102ae 0x1cec15f416d8036)) (q (w 0xe8c37a81d98322 0xea452083f10406 0x88442b8263037e 0x167451d8763049e) (w 0x3340698c01100a 0x277c16e8bc503fe 0x1f0438287510f6e 0xb0c15c83e70d0e))) (q (q (w 0x1e0c3d38e810cda 0x4408881570f56 0x8fa15fc01b002e 0x2842e482d500fa) (w 0x7542a6818910ca 0xebc0df88251292 0x1e8c15f83ef0752 0x20142ce8a3b02da)) (q (w 0x7fc60080cd01a6 0x1d4438289df178a 0x1a1c3e087b70ec6 0x88416182b907ce) (w 0x70422f8463049e 0x19b412d82550386 0xb743c187a71d02 0x5c00881570f56)))) (q (q (q (w 0x34e2050c1110036 0x5b633c84a30952 0x5b40dfcd1108e1 0x252433c81c5030e) (w 0xebc0c587a3104a 0xfbc1fa8ad1074e 0x5c00d80110f4e 0x71433c81be83ff)) (q (w 0x11a40b68188837f 0xec43d181c5037e 0x5c008801b074e 0x5b40c3418984b6) (w 0x2114040823e82db 0x31c42385b30b72 0x6241f8818b1982 0x70c0e088251292))) (q (q (w 0x7fc15882f30f4e 0x4440ab87ab0142 0x4400d87831d02 0x172c1a24189802e) (w 0x114c0ae842f0256 0x2942518cbd18ea 0x130c03f80b30162 0x1ed412a80170022)) (q (w 0x20140c5819110c2 0x5ac1d7892b07e2 0x1e9c0ff82b10312 0x55c3d582f30f06) (w 0x44400d80170022 0xecc4a4415d8142 0x2114430800701ca 0x1a1c40280c70b72))))) (q (q (q (q (w 0x26f44e98c0119e6 0x1d6c3ae875f1262 0x1e0c740866d02ba 0x440ab87ab05ba) (w 0x1e088801b002e 0x19e44e5882f08e1 0x1bac3d1887510c2 0x5c008801b0dd2)) (q (w 0x32f44e5847082af 0x223a0aec51d034e 0x5744304189819a 0xdc41b78875100a) (w 0x4440508157000e 0x4400d87830f4e 0x128c0c14007802e 0x1dda050c4ef1892))) (q (q (w 0x16e46e141119442 0x1e9c5b1886082af 0x1c00b80110036 0x2014739855e82bb) (w 0x444a4894b1506 0x209429e8007033a 0x16cc0ab41838f72 0x1c0c1868702af)) (q (w 0x21840ae88750cea 0x55e0ab80068307 0x1f046c087510221 0x4400d81570d0e) (w 0x1b9433a8007002e 0x21d437281830786 0x6cc65b411182ba 0x576430800702af)))) (q (q (q (w 0x4400d81110f46 0x34a2088c85d002e 0x1eac00381838672 0x44400b801b0022) (w 0x6fe0d98c928223 0x1b9449788610a56 0x1e9c57187ab1292 0x5c0088007067e)) (q (w 0x1b944ab41c58036 0x244c158840c83ff 0x1ee43958933192a 0x1ddc343801f0f82) (w 0x4a42d180df00ca 0x19b412a81b3024a 0x1e9c57187ab028e 0x6c0088007067e))) (q (q (w 0x7143728861002e 0x2124336814703fe 0x1e8c0ab8860828f 0x1c3d38875028e) (w 0x5c00d80110222 0xe3c3318c14828f 0x212419f81471092 0x158a088c0070222)) (q (w 0xce457141478a76 0x166c026859882af 0x1cf46f28742809b 0x68457041c585ba) (w 0x14f458a883083ff 0x3dc4ee424f8a56 0xb741b88c1a84ab 0xae62998ce284b7)))))) (q (q (q (q (q (w 0xafe06c80e10f4d 0xb0e07780f90f4d 0xece03780770f4d 0x94a1f3c4371851) (w 0x10364de89331502 0x167615e819107e9 0x168e25984bd1711 0x11aa2e5c43f0b41)) (q (w 0xc62235c1fd0ad2 0x151c68845d783fa 0x1c761b88a8e8beb 0x97a39dcdbf08b5) (w 0x13ba402cc0d05da 0x295a40ec4a1094a 0x15a434748258682 0x219603f80b290af))) (q (q (w 0x5a213dc27b09a9 0x304a0b0c1611526 0x64c1fa41699582 0xce4628486f86ee) (w 0x215e0e8885690f3 0x25ca447c5331a21 0x5dc18b49138872 0x255e0c88cd682ef)) (q (w 0x36824b9c07f158d 0x3c4279499d8be6 0x2fa421a8012939f 0x126423e8cf693bb) (w 0x19746344a5389fe 0x2a0606e812294af 0x2612545c2ad0149 0x4544a54a938fa6)))) (q (q (q (w 0xedc50e4ac195ce 0x2dc60d88cd095c7 0x2f5607d80f10f65 0x1a525f4cbf70eb5) (w 0x33da3cbc7510f2e 0x272c573839115ae 0x30362588e5295af 0x305608581030f65)) (q (w 0x157c2b285331819 0x314621889549837 0x31d631282c70c29 0x1aa42ef84c1191e) (w 0x1e2460d8ae70a16 0x1b9434387b91266 0x19c436183eb0d16 0x228c44e887b0b72))) (q (q (w 0xe146e5862e9913 0x198470d83910962 0x15bc64488a9129a 0xef46ce43859092) (w 0x255414384910a62 0x185427c8e7b11d6 0x189c2588c0d0bfa 0x177c2f085e30c5e)) (q (w 0x22641b086ad0d56 0x24cc34586c3114a 0x1edc4a289df0f72 0x19c445486e50d0e) (w 0x36d431145319146 0x16e40d98409074e 0x2d8c45488a10a62 0x21ec2dc8385113a))))) (q (q (q (q (w 0xce41dd45319146 0x21243408d6b05da 0x18040238766929b 0x2db464a8a350372) (w 0x253444a81fd0b5e 0xb1c1678c13068e 0x1cac4ef85310562 0x1b9434387c10f6e)) (q (w 0x22944248b631152 0x21ec2dc889d0ce2 0xe161c288a11146 0x18ba298ce690809) (w 0x1e5c3ec476798ea 0x1e5e33986cd0fb6 0xfac44f8789028d 0x22ac44f84c1129b))) (q (q (w 0x12dc6354c75913a 0xb1c5a18dca98d7 0x32960c887f09913 0x172a671c2f10189) (w 0x17ac67545cb8cfa 0x2506738894099d7 0x2a2a694ce490d8d 0x1a0463844a98952)) (q (w 0x31c65a688669517 0x294c44f85591925 0x1b0649a86c094a7 0x2cd2608c3b11821) (w 0x347a69cc66b1c92 0x2d0c5034d1f8b9a 0x37042ec889e9b03 0x36ce704889d0872)))) (q (q (q (w 0x36cc6daca6d113d 0x16e42b588a29b87 0x372e2d9887b1bb2 0x379644e89cb113d) (w 0x146442489dd0bb1 0x1a6c44f8de518c2 0x19842f48dcb1aae 0x370c44e88491b66)) (q (w 0x31844a583909b67 0x1a6c6e1c89f113a 0x21246c78d5717aa 0x227a6c7c5e9113a) (w 0x22746e18bd51946 0x19846c78dd90ca6 0x1326c7c5c70bd2 0x363c6da4dc38bfa))) (q (q (w 0x19e42fb8daa9b1f 0x24e649c8c108bef 0x37aa6dacbc908ad 0x191c27184530906) (w 0x31ee03c8c7a9b97 0x2272384c2e30e11 0x117c1ad4dd996c6 0x13041c8855a86b7)) (q (w 0x227421a8deb913e 0x386e29e889e9c1b 0x218a706c89d1c1a 0x376435e889706c2) (w 0x15944ee818b0bde 0x227c6f284c10722 0x20a421a8db31092 0x227a1c8c89d1c1a))))))))) (q (q (q (q (q (q (q (q (w 0x22741c888ab0a76 0xe4644e84351bd6 0x14f41b088631051 0x14646f586bd112e) (w 0x36cc22f85ef1bb2 0x227444f8ad70316 0x1dac6e1862a9bb3 0x218c2ed8e170562)) (q (w 0x1ba434387b713be 0x375c44f476b8cd6 0x10840548aae9b87 0x185c3f48bb30956) (w 0xedc3b589570bbe 0x1e345d08dc31052 0x1a1c3e087b90ec6 0x6cc2b488970dd2))) (q (q (w 0x17342e0887b1146 0x324428e8c291012 0x376467b848f0a72 0x22846d988a50cd6) (w 0x13046f283911b1e 0x227444f8ad70316 0x20bc29d8dea8153 0x2a445583918cf2)) (q (w 0x3942054c89d113e 0x172a255c60d0a92 0x294c2af45cb8b7a 0x19e45fd476b8ac6) (w 0x1276221849c97f7 0x1a0417781030655 0x1bac63888089b1f 0x14cc29c8cf69b67)))) (q (q (q (w 0x1a5c6c186dc99ef 0x6ae0d5855c9b07 0x36d26e1c3571c29 0x254a6dacae50872) (w 0x9cc70a495381ee 0x113c2794273869e 0x19fc21e8b26889f 0x28962698a249baf)) (q (w 0xb9c18283210dfd 0x2a14155832e8643 0x72542c67f0426 0x220c5a0c4a11682) (w 0x376626986650ad6 0xb9c1a7831d0609 0x120c655801c863b 0xbf46f2c5870b06))) (q (q (w 0x15ac33f80c31652 0x30426886550cca 0x37642d440c189a6 0x19fc05e80c1063a) (w 0x16a205ec6650ad6 0x197c35088831682 0x19fc2b582e7017a 0xbfc6f240c18cca)) (q (w 0x30419080b91652 0x2a441aa86a106b2 0x15ac33f80bd0cbe 0x97a05ec66505ce) (w 0x19942b58213190e 0x22c2060c0bd0036 0x2a14195825f05fe 0x6c33282e70172))))) (q (q (q (q (w 0x19fc2b580c1017a 0x160c14083088173 0x3694061c66503d6 0x6c05e80c10172) (w 0x6e173856b0cfe 0x161c01e8dd70831 0xb9c2b581eb0186 0x375a05cc01b0cca)) (q (w 0x35e400d87a70ad6 0x199464340bd8ad6 0x19fc2218b268183 0x10b430480128187) (w 0x186422842fd8832 0x97c53282fd0b02 0x169c73682130172 0x1994173867f0b5a))) (q (q (w 0x15ac05e80c30036 0x162200dc0bd0872 0x2e633281ed085a 0xc2200dc5bd0035) (w 0x2f633281eb0732 0x35ac53981eb16f1 0x238452342fd8cca 0x20d217fc2e714ee)) (q (w 0x13f218ec7f50322 0x2a52190c4cb0a1a 0x1cdc1258415082e 0x11e413386030f4a) (w 0x2e4424a84fb051a 0x1b341f78b35188a 0x25143ae87d112d2 0x1ba439e89bd0e0a)))) (q (q (q (w 0xdc434586a50cd6 0x125427d8a2c86ab 0xfbc4b486cd051a 0x25143e087630cd6) (w 0x11e43528b910f6e 0x2cd4372868b188a 0xa363dc893306e2 0x21ba1acc2ed1375)) (q (w 0x10644d54399857a 0xc2c50d44158836 0x105e33586e90c72 0xf0c3438c970621) (w 0x28aa216c66f0dca 0x34e43558bf108f2 0x13ec34586e50cd6 0x1f043b1868b0d5a))) (q (q (w 0x1edc4a287b91266 0x188c24a866b0d0e 0x2c32265c6eb1cf6 0x57442e44fd8b82) (w 0x171c41e415d8796 0x7060e381c10bd2 0x2ec4581829d0e51 0xf2e4478b16838f)) (q (w 0xdd41f782670d55 0xfbc4ad8b3484cf 0x180e37383b106ee 0x1a8616e83c31465) (w 0xb0a0bfc2a902fd 0x14d448c42a981fa 0x1cde1e689be8587 0x2b720a3c1b3028d)))))) (q (q (q (q (q (w 0x1a0440d483d8d3a 0x16862de85a09037 0x31aa15cc4cf0571 0x13444e7486f8b8e) (w 0x22c63408bd29107 0xbf2119c6e50465 0x334c53742fd879a 0x256e3308e0691c3)) (q (w 0x39ea0b6c54f02d9 0x3e443c454f8dca 0x1b062a486c090f3 0xaa391c5d10e45) (w 0x353c6a6402b85ba 0x84600b82109357 0x275a386c66d0e19 0x11c45da49bb8cde))) (q (q (w 0x273e2db8a34937f 0x215a4ebc66d1599 0x1b9c69c48578b6e 0xbfe6a782fe9457) (w 0x265251ac6751ba5 0x19b467f49959c26 0x11ae2db846a948f 0x2da537c6eb18e1)) (q (w 0x19546e540b78b6e 0x6360c68b0a8b6f 0x2921d1c0330745 0x29605980ab053e) (w 0x240c4598ad1118d 0x2a1601f8ac6853f 0x2a4641c85b5106d 0x2a5648e85b51229)))) (q (q (q (w 0x391a56ec4c11761 0x109c6754b0b8b9e 0x2c9e15a855c962f 0x2162594c69d1c4d) (w 0x13fc4cc485985de 0x2d425a0c1b3037e 0x117c2934b7987b2 0x2de633d8b78976b)) (q (w 0x2f4e2f682cd191d 0x2fc60ae800707b1 0x22421c1c3830811 0x297a204c9150b76) (w 0x2cdc46a4a5f93ee 0x31c66328bb098d7 0x194c394829b0b51 0x9ac51d4c878cee))) (q (q (w 0x1f04382837b0466 0x26fa64bc7b91266 0x244c2e58ab5084e 0x93458e49bf8b1a) (w 0x107469287aa963b 0x276c4834cd38836 0x13ec35649db920a 0x12c437b468d8d1a)) (q (w 0x2fa450f4ceb8976 0x2e941154be98dd2 0x16fc2158586974b 0x3c407d87b099ff) (w 0x34e607082889a4b 0x177c4a28b5d0c51 0x2394531875b0b66 0x2d76373868b07e2))))) (q (q (q (q (w 0x177266bc19319ad 0xb8c31c830f04ce 0x324468e430f85ca 0x353e28e8ddc9a9b) (w 0x14746a784b51a99 0x25a26a6c8fb1396 0xc3c18847d38fa6 0xc3400283b1062a)) (q (w 0x4f407880c4861f 0x353e4ee843b0836 0x346a69dcd3b04bd 0xbb469d4da58216) (w 0xb7452d4d3b8cb6 0x122624480b29b97 0x2a025dacbb50aa5 0x12046144a8180f2))) (q (q (w 0x1e640154dd388a2 0x27e64fc8ac68057 0x14226eccce913b9 0x1dc209cc1390a2a) (w 0x170c12247718b9a 0x24c43ad83ed0562 0xd8458e8311043e 0x78c3b8830103ea)) (q (w 0x22fc1d780e1001a 0x2ef459b477191a6 0x2c7c48e840910ce 0xc5418882db03fa) (w 0xd841f6875b1262 0xebc3378b050602 0x1e4c1154b1d9122 0x24742fe81fd0b5e)))) (q (q (q (w 0x19e429d8b030db2 0x10242ed89290fc6 0x2c740e481ed122a 0x22fc3b88891057a) (w 0x62c072890101fa 0x67c41f81b10ffa 0x69c40f81b311a6 0x1c823b8c0e10256)) (q (w 0x1e1a390c7510ec6 0x9123c9c0e101b2 0x2d143834b1d83ce 0x2cde21281c48e0f) (w 0x2392526c0791499 0x17042224ddd86c2 0x28ec1bc899a9bcb 0x109c25b845086f3))) (q (q (w 0x24044df890c9bd7 0x224420485b9123a 0x3ec07887868813 0x383614e82d89c0f) (w 0x3662709cdbf08a5 0x385617380e101b2 0x39326bbc2b11aed 0x247429c84350952)) (q (w 0x7d40fe80a512ba 0x1ff418884c30112 0x26ec3e089570ea2 0x69c44884090d0e) (w 0x394337890d1392 0xebc703807901f6 0x22648080f7107e 0xc4418a82e50bb9))))))) (q (q (q (q (q (q (w 0x1f041b983650ea2 0x102434389bb10ce 0x19bc47789211122 0x2432052c18f075e) (w 0x207c05283410ee2 0x20fc01080790112 0x240407280f71c0e 0x91430f8cb88113)) (q (w 0x2962e68d05184e 0x173405284391a09 0x3ec70381e3160a 0x24041a0882501fa) (w 0x23d448640a58102 0x3643c3843b0102 0x296052890101c2 0x28121b2c643182d))) (q (q (w 0x31cc480437385ce 0x130e5d1891c8953 0x24744be867d1c95 0x1b440fa81fd0bfa) (w 0x10ec277852b16ee 0xec434387b7128a 0x2f2c19f88d31902 0x224448080fb0952)) (q (w 0x24a433580a50812 0x19f421c8e4a8953 0x7f42fe891d12fa 0x25145bb86d103ea) (w 0x10e426145dd8f6e 0x177429584ef0862 0x102434389010112 0xec405288910cd6)))) (q (q (q (w 0x29c452640899252 0x1e4c48084c38256 0x224469833f0952 0x17761e1893a8113) (w 0x224640833f0985 0x12a43c989291202 0x22fc5e58c628113 0x240425487930112)) (q (w 0x12a619f8afe8113 0x130e07884d11659 0x24040448cb71219 0x381c08987708113) (w 0x25b23b8c0891202 0x2a6c05187930232 0x1b742d2881d0556 0x2c4c32a865d126a))) (q (q (w 0x14ec0d38771165a 0x19e405280890362 0x2432051c90d1202 0x1fc415e87fd0362) (w 0xaae41f818b1252 0x1e6c184872b145d 0xf940fe8ce5069e 0x1b7448e85fd0c1e)) (q (w 0x10c415e8b03126a 0x2c4c3fe86550cba 0x19e40d8853b165a 0x224404484090556) (w 0x16964698901014a 0x19bc34389d512ad 0x4543b84793875e 0x46c05147718112))))) (q (q (q (q (w 0x2cb4323830d0b4a 0x67c15589010ee2 0x22420488d3121a 0xbfa051c0a51122) (w 0x28c45f8bcb1c2a 0x1dc45968b130c8e 0x24340cf82ab0cf2 0x2244480887511a6)) (q (w 0x28e05284090112 0x22405181b31219 0x16d42b48bac8113 0x2962e38df28147) (w 0x2bd2155c01b11f5 0x13044f84409841a 0xdfc09983208b4b 0x11cc2f18601158a))) (q (q (w 0x1b1c35688eb171a 0x1dac285852b19ee 0x229434581b31836 0x24cc33683eb1132) (w 0x31d43db89450f72 0x2a445481ff1052 0x227426085c11146 0x67c2a1876a86ff)) (q (w 0x227c29d889c8ee3 0x303452e81c6903b 0x21243038b290dbe 0x2f5420e8940838f) (w 0x2274213843b0986 0x328c43d8d1f0bb2 0x228c2608e090b72 0x71e42485b3038e)))) (q (q (q (w 0x195436e83a711c9 0x1bac53788951516 0x20a405488a9169a 0x20240c586790ee2) (w 0x1dc629d876b034e 0xeea412c1af1425 0xb4416448759642 0x180e28886028593)) (q (w 0x307244cc51115f9 0x4c6df88eb80f6 0x10ec03f8aa291df 0x1f6c3b1880291eb) (w 0x34ea490cb330e2a 0x14e4691493b8c92 0x24b41db88289283 0x1b94335852b0a7a))) (q (q (w 0x14ac576832892bb 0x2bc43d98a1905de 0x225c3c4833910f2 0x1b94335867f1092) (w 0x227a4e4c0fd1156 0x28aa4eac89d137e 0x257460f4a058a16 0x251444e80fd1392)) (q (w 0x27546e086870f6e 0x227c05488a90dca 0x272611088ab0cd6 0x49a4eac0d70f65) (w 0x110c3d980771a32 0x3f411c8823132a 0xc344db867f1092 0x272443d820d1ac6)))))) (q (q (q (q (q (w 0x38fa3d9c89d113e 0x1ecc4cacbbd0cb2 0xe4444e47b3913a 0x22a4455889f0723) (w 0x22a24dbc6eb0dd2 0x71c3b849c98152 0x1dc63d988a30cda 0x142c51588f51699)) (q (w 0x255c3f481b10aba 0x16e434387c10ec6 0xedc336884910f6 0xcec7228b569427) (w 0x1ecc45188491426 0x348c3b888ab136e 0x13c44478c0d173e 0x1dc64e4868101fa))) (q (q (w 0x7ba4dbc6911589 0x109c65187731a66 0x297a509c5c716fa 0x188a517c4311ab6) (w 0x2a44548a131c12 0x14ec67b88ab076e 0x227c3d987710a56 0x67c3b54771913a)) (q (w 0x29363b88829113e 0x2932537c0dd1bf1 0x1dc4414889d1c36 0x29365e68a8a8ee3) (w 0x24ee39b893b0651 0x227203dc07b1639 0x35ac03d893b182a 0xb4c19b85b317a6)))) (q (q (q (w 0x21ec7048771112e 0x21243d988a30b72 0x24ec340889c9277 0xdfc2e388a09277) (w 0xd842ef82c086ff 0x202428886ad0d52 0xe1419b82d3035a 0x1ecc451866d1092)) (q (w 0x227c71788a90d16 0x1ee44998771112e 0x1a1c1bf87b7128a 0x225c3d988a30cda) (w 0xb0644f893b0ee2 0x20f4606894d1139 0x1dc444b82c11156 0x1b9463a42c1913e))) (q (q (w 0x225c1608e2f1152 0x1be2160c89f0ee2 0xa0c584437f875a 0xb4c2e18bb08507) (w 0x227429d876a870b 0xe444544771913e 0x69c41481c71b66 0x22543b8819f103a)) (q (w 0x22620e3c89f0582 0x22544e48391969a 0x225c0e388ab0582 0x227c0d388090316) (w 0xb041c888948f67 0xe4640481c71156 0x301c14186e10c51 0x3dc2d98123006a))))) (q (q (q (q (w 0x144444e8a2b04aa 0x2fe403e82d50136 0x64c41487e9098e 0x227c5a68391031e) (w 0x26e40481c71156 0xa0e44f8ad71139 0x145467b8dd90bb1 0x26c44f88490a36)) (q (w 0x27521c8c2831152 0x13a421d81231502 0x13042ec80810aba 0x22a404d889f0722) (w 0x225c3d9889d0506 0x2f54010830e8137 0x225433788a501ca 0x1d443b186e90582))) (q (q (w 0xc3e3dc89330f82 0x10e445185b91745 0x257418784ef0862 0xb0444a87b7128a) (w 0x2a605488a9113e 0x16e46e089bf1145 0x19bc44e80a90d0e 0x1ba4160889f112a)) (q (w 0x26c43d81c71156 0x3014188409b912e 0xec40fe85b91746 0x32e2054c7c10ea2) (w 0x244c3b341c79c9e 0xf0c187c6230b66 0x294c24384811052 0x306c5738cf70a7a)))) (q (q (q (w 0x14ac1608895113a 0x22ac14188a90ed6 0x26c1f587890ee2 0x3dc091409b913e) (w 0x50c64481688507 0xcfc331838f15f2 0x217447b81438366 0x2da4154832c82d3)) (q (w 0x2a9433682aa8583 0x1d443958ba48557 0x38145f7439183ee 0x1694481476b95b2) (w 0x36ec3b589010dca 0x1dc625d8bee8ed7 0x102c59d861d0011 0x18761e8867b0672))) (q (q (w 0x24c438181770625 0xb74679873d0e8a 0xdf430e88b303fa 0x204c254809b01a2) (w 0x146c240890111f6 0x14fc5f78519109e 0x13045a08c9310ba 0x361c44289990a16)) (q (w 0x28d42e088fa82ef 0xf0c5bd88f91852 0x38bc0b488b30136 0x1b9422f849f1202) (w 0x22140bb89030aa6 0x324c6c38b410982 0x20cc341868510ba 0x2fba0b4c8f70ed6)))))))) (q (q (q (q (q (q (q (w 0x1a0e161817795be 0x23dc1618ad902ed 0x1ba437589031202 0x2fba0b4c169118e) (w 0x144c28c86250c1a 0x23e463085e90982 0x5de34b85b30b6a 0x1b7c381c2730c55)) (q (w 0x2fbc29f860d0962 0x17a406a85130a32 0x1d1634b885d18c2 0x1c0e2f787030d79) (w 0x33ca254c4a90135 0x21ba3b5c0d106fa 0x20ea3c4cb7d149e 0x19dc303856b0b7a))) (q (q (w 0x1fa6539809a8f67 0x202647b81b302d1 0x31c2248c4910b31 0x9ba2ccc4c10b82) (w 0x9a40e682bb010a 0x1c0a134c78d0bc6 0x2c0c5f785570aaa 0x278459486071b12)) (q (w 0x104a137c69710ba 0x253c53e860f16e2 0x17bc35e885d04e6 0x23dc28c86e91206) (w 0x202446386eb1202 0x22cc3828cf28577 0x11144aa89b10f36 0x19b43a288f90862)))) (q (q (q (w 0x5a413788fb02ee 0x240c47b86eb1202 0x176440488c70dd2 0xe2c40980d10576) (w 0x29f404d85fd0c1e 0x253c1b082730cc6 0x14642f786bd0d6e 0x240434b885d08be)) (q (w 0x1ba448188f70dd6 0x253a15dc809118e 0x144c36f8b670c36 0x104e6618bef0a6a) (w 0x1af4320861b1461 0x1a5c29a851319ba 0xbda2f1c273053a 0x186e16e836f12f6))) (q (q (w 0x26c4da8d351af5 0x88429f829d0e8a 0xaec20985e317de 0x1ba448186eb1202) (w 0x202446388f710ba 0x1c0e068861a853b 0x1c0c14e87651c19 0x25645f088b31026)) (q (w 0x14fc41786410cf6 0xe9c13985e317de 0x217415882bb0826 0x1ba448181690316) (w 0x231c375890111ee 0x37d442d429d9012 0x2fbc235882f0392 0x144c28c85df1a8a))))) (q (q (q (q (w 0x1a5c4b2898118ba 0x9bc47d874511f2 0x229a15dc8850cc6 0x8ac07380e905c6) (w 0x1c9c188831303a6 0x1d743af89310f1a 0x28e41f682870eb6 0x217441982bb06c2)) (q (w 0x231c0c588d711fa 0x7f43a288f90ad2 0xaee13788fb110a 0x104e289851917dd) (w 0x21741ed8d411986 0x19b415d446b97c6 0x5a413788fb02ee 0x23dc2358833075e))) (q (q (w 0x1ba448186eb1202 0x358215dc809118e 0x2174235c72f0c1e 0x2fbc3068d608bc7) (w 0x35742f1881d8a26 0x23dc14e885d0576 0x1ba448186eb1202 0x240215dc809118e)) (q (w 0x240c47b86eb103a 0xa7440488c70dd2 0x357414e88f708d6 0x2404374890310ba) (w 0x26c40488c70dd6 0xaf40d887f288d7 0x5a415d846b110a 0x202446388f70136)))) (q (q (q (w 0x183c51c8c5c8577 0xaec4598c5716f2 0x217404d866317c6 0x240c34b88f702d2) (w 0x231c37589010dd2 0x32bc5f742bb9012 0x360c34b85350aaa 0x11ae417841310ba)) (q (w 0x104c16187710ab5 0x240c47b867b105e 0x231c37589010dd2 0x2f9c11845e39012) (w 0x10a444282a9057a 0x23e40d887f3139a 0x9bc47d866d0e8a 0x11ac32482bb053a))) (q (q (w 0x240c33d85ef02d2 0x1bac48088f70dd2 0x114a118c809118e 0x1d4c08f879518a2) (w 0x23ec47c888510ea 0x17f436b82310bfa 0x204c068862b139a 0x2fbc2f786bd0716)) (q (w 0x19242f185350aae 0x19ec417841308d6 0x5dc336874510ba 0x24040b4826f11f6) (w 0x1ba448188f70dd6 0xaec14e8809118e 0x9dc477842e8463 0x27342e68d330bde)))))) (q (q (q (q (q (w 0x20cc1d78a35110a 0x1d1447c82c3033e 0x5a413788fb02ee 0x240c47b86eb1202) (w 0xa7440488c70dd2 0x8c40b4c8b30576 0x183c62b816882ef 0x240c4808177049a)) (q (w 0x202446386e90dd6 0xe3c04d416990ba 0x8c623a8a6682ef 0xa7629a853f17dd) (w 0xec40fe84170f2d 0x15ac2de80c08577 0x19f421c81c68183 0x193c19a82fe838f))) (q (q (w 0x1c8451d438f8c8e 0x3ec24e44178e0a 0x11d63f1809a88d7 0x215a29ac07118f9) (w 0x155e16e8bab166e 0xf241e985ed0935 0xa8c10f43c987f6 0xfee1be884687a7)) (q (w 0xa6209cc5370271 0xa4430082010516 0x151468842018782 0x14443a042918cf2) (w 0x178e3b5829986fa 0x1c86030805508a5 0x17ea3a0c33106e5 0x323c03d88eb03be)))) (q (q (q (w 0x38bc19b82d30b9a 0x14ec5bc407b8982 0xc94383880483bf 0x17ee6b586811716) (w 0x2d141d283510775 0x14c62988db08777 0x4452a80fd0bf5 0xb9c1dd47079c5e)) (q (w 0x323c31585c110ea 0xeee2608e2f0802 0x1dc62e08439184d 0x117c23485271921) (w 0x1b9469447978c2a 0x440d98abc8fc7 0xa043cb862a903b 0x38bc6b583cd07ee))) (q (q (w 0x100473543f78982 0x9343cb4401858e 0x1304717862b0776 0x1c1a1ddc40b0d02) (w 0x10041dd42818502 0xeee52a868107ee 0x2ae436f865710e9 0x100634083d10a76)) (q (w 0x1a0429882810775 0x13043b884010022 0xfdc40e428180f6 0x4452a84010502) (w 0x1ee260877100f6 0x1ea140c86b12a9 0x19b447d407b8672 0xfde167899c8777))))) (q (q (q (q (w 0x1e45638de515a5 0x1ec214845f001a 0xffc2018c8c80f7 0x158c27f856487ff) (w 0x159472d85268807 0x1c1e2608b410366 0x1ee03d8e2f0022 0x323a383ce2f0e0d)) (q (w 0x217438347978b8e 0x15402983248e0f 0x390420d8450903b 0x1142414c10b0206) (w 0x277400c801d0832 0x1a0459f8829111e 0x2adc44789dc9077 0x6241ec6810206))) (q (q (w 0x1a0408582b91296 0xc3441e8cd29093 0x1ec38381571092 0x304c2f98e2a8e0f) (w 0x117c1e38d6b079a 0xfdc41485fa907b 0x38bc19b85cd035a 0x100430a41ad8982)) (q (w 0x26742f985c10c56 0x29542fd824d059e 0xce422f84c11c5e 0x11820d6c157035a) (w 0x55c0d6810b0206 0x3e4077846082af 0x1b430a41ad90ba 0x104439b8d6107ee)))) (q (q (q (w 0x117c19b82d30b9a 0x1204427861c80db 0x6cc0df89990aa6 0x2174231845f0982) (w 0xb3c6be821a8803 0x2cbc205832508c2 0xf3c03683391a12 0x6b442e84010342)) (q (w 0x1b603d870702ae 0x268a03dc86d0135 0x9ac17d4157866e 0x6b61bd82330343) (w 0x34e2200cae50435 0x1734165440b83d2 0x10062008cd28597 0xd6c257842f0e41))) (q (q (w 0x100421d8c311c3e 0xbf4539840b0596 0x2e2c3a08b25100a 0xc3447b86810202) (w 0x1b0c69588610662 0x27d2080c09b00da 0x1b4080890f1a56 0x170441e41018136)) (q (w 0xb2e1e884b7133a 0xbf62a884af1c49 0xc7c47b89dd09ed 0x36e43708452863f) (w 0xfc6df80130c56 0x56414281f30062 0x2e9c17e831f1556 0x1ae432586550d32))))))) (q (q (q (q (q (w 0xb2c1e68d81079e 0x17c435e83c71826 0x38fc3e141599ad6 0x192403688f70672) (w 0xbcc03681590c8e 0x20420441598202 0x56419b85cd0936 0xf1c6b58c130be2)) (q (w 0xf340c18b43079a 0x5407783fe82b3 0x29846d1850102aa 0x14c460986410c96) (w 0x55c19c8df1080a 0x34ac3de415582b2 0x55e19c8405059e 0x5520f9c3390809))) (q (q (w 0x5560ac806d02ae 0x5ec02c84c5013d 0x196c157862d065e 0x2fb430582131b72) (w 0x7ca04fc5c10cfe 0x5560ac8155058e 0x27e163809f1be1 0x277c48281b9120d)) (q (w 0x49c06382f70e7a 0xbbc4ee846d00f2 0x1ac4359865f05b6 0x10c42b683610bde) (w 0x55e34080fd09e6 0xbf419484ff13f5 0xc9410881f502ae 0x1a045268bcd01fa)))) (q (q (q (w 0xce45978df111ee 0x1b45a1809f058e 0x27e080815502b2 0x193432d833910e9) (w 0x17a44ad87250c4e 0xbcc04f85c70cc2 0xb1c1c981590202 0x388204fc1551686)) (q (w 0x5545a1809f040e 0x289400e409f8306 0xbdc31c8c4482ab 0x4241e5855c82af) (w 0x142c20641598a7a 0x146c28a801282f7 0x7ce26089f88307 0x25f2108c6e7132d))) (q (q (w 0x1ac20e42139052 0x33ca142c12314de 0x1241d142af86e2 0xa5452182f9058f) (w 0xec433987510e0a 0xb1c18942cb85ba 0x382a163c2dd062a 0xa5417a82f901d2)) (q (w 0x143a887050596 0x179217ec2dd061a 0x1e7c12382b312f2 0x11e424a8739145a) (w 0x311466a86cd09f6 0x1f443ed8b351722 0x19cc34586e7082e 0xdc416e830d000a))))) (q (q (q (q (w 0xc7e07b8758848f 0x91e35283b1048d 0x60e0c18d7f0835 0x2e12198cded184d) (w 0x38d219bc4b5095a 0xe4e25a84ad19ce 0x22421d1c0131c59 0x11e451643c79a96)) (q (w 0x2e44531868d1822 0x1d744a28bf71266 0x141f88afd0eb6 0xf2e1d8868b061a) (w 0x204a1e3c3c710fd 0x6aa1ffc8c706ee 0x641d141ab897a 0x552204c1550803))) (q (q (w 0x35b4355415585e2 0xa8437042f186f6 0xb741d88a5a8817 0xdfe1d4837e8823) (w 0x157c25a85331a7d 0x221a231cae70aca 0x75c347449b8a66 0x3dc05f41d7884a)) (q (w 0x18ac3448a36817f 0xb5c66f44b58db2 0x51c44241a98352 0xb5e44384c11126) (w 0x22442438481061d 0x15946d7852b1a7e 0xf0c36185630806 0x221426081ff104e)))) (q (q (w 0x6cc036887d05ae 0xb5c0d98ae685af 0xc3e44382d7910a 0x32c227dc435063d) (w 0x10d468345318b82 0x157e2e08adc8aa3 0x1edc3a889451271 0x179633983b10f82)) (q (w 0x2bf22fdcdff0d0d 0x60c40383c70326 0x1a9443f88450a16 0x201c1e388988c3b) (w 0x346c6a510fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,314474552710676099483480530992),(2,1491011),(3,1573027),(4,8818588628804915822788),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(13,127008962437301),(14,119860593524883),(15,702641815212294172),(17,10920940888539839766533),(19,89767428043307229095829545),(20,51177306242105847302383458256748167174),(21,1052338497703708889209842769924),(25,67),(29,73753035317191151109456005),(38,886463599936557923641494093902),(39,130868802688602808906743815),(45,113260906021007),(52,402911936814960922834865905627892243546116),(54,15101075639),(58,7674638256169058181253),(61,9335178503470135394356),(68,16912916604),(77,1474612),(79,139654956851383),(80,549710363109187388973622886534),(81,4722897967006215872580),(82,70428083390290315542003848),(84,933473892936837304670130462761),(91,1072164286016540534145626316841),(92,8707894651364148945029),(94,9335083925129450070164),(95,968380035106070676),(96,127008962420909),(97,8560329705974398378119),(106,139105000005820),(109,968373436358566035),(128,12953509940),(130,4990027413439234782682565512273983),(131,122060220391559),(136,1335399),(155,77075699505508196780597405),(156,9224385467181551575197),(161,1139534413736353954),(163,1148541614467711169),(170,74357940935334443680751763),(171,7708078259142072955460352238592020),(172,4990029902014842348417731548815493),(174,140200686117036),(176,5111711971772587458231506138464396),(180,1753217),(182,77076954032733892203765910),(184,18933933461835283113755172354048807061197363834918961947131908),(187,139101174472756),(189,1032508790638470345880202813481),(191,122608365469839),(192,57429880105953286979477646),(193,68010231742054406217244806),(196,1787965339506745350),(198,386578382959305066761281567924922548912145),(203,1108003719927357575),(208,11363685274753373151252),(212,7674768878700193783944),(213,8302034753246612136081),(214,114859316629765052390809620),(219,8412710707491702481032),(220,1612345298226036774),(221,1139538264174731440),(222,1612349146651205670),(223,15101313217),(224,16980418723),(226,93393320049403090404974596),(227,1071984270166966487),(233,13134550210374361489413),(234,11363649248705133297709),(235,31435797993665151767838725),(236,980468157966578024442530897951),(237,14315123789751604518916),(239,9408852905717812002978),(247,810742502202318980),(248,1026915284316102788),(249,1044958821964054664),(255,1013428127618572447),(256,70622499146272975151635090492348579887),(258,262474118076930293647676858374),(264,7748672788608087753610719203393583),(265,574474001627545014366379458692),(266,876598),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(275,93089501958333012635713545),(280,14020102025499227299909),(281,1711437685778645052),(283,93096623194273017586163732),(284,8523409190179820552351),(291,38388006918185803495940137),(292,1148541614467629239),(293,1769972931565568044),(295,37389060891150720877375522711272226871),(297,11363649245956354228265),(298,123709488152735),(300,1878104952019501076),(301,2596457949942945193948532864974870),(302,945824880326280696911385837647),(303,102266259734690),(306,11363649242107861958661),(307,940931148645387679154949308461),(308,8458074321168365905515481684746257),(310,32947139744644019507281964),(311,9408979015306290315425),(313,105016045478050),(314,66800826099900788803485832),(315,140203303493808),(317,108312969576589),(320,93393873492284639728672838),(321,968361891486400648),(322,522459663977790119690865098897),(324,869298094323564692),(325,108210298305266000844955695),(326,933445177628094913627862581301),(327,108203214755541699262930991),(328,140202431144086),(330,11437553318590417379350),(331,51509978324425546537373816983709073412),(332,11400664367032470773789),(334,1148541615004631244),(335,96723437479035664016572464),(338,113260906135695),(340,12282159236),(341,125908444160119),(343,11363757335096324431892),(346,10804772892),(347,11806492703663698731025),(348,1108009218089869447),(349,316951037510582242057031966761),(351,117659892097158),(352,9076829513045721407669),(353,140204712927451),(355,93696104730988573517660181),(356,102266460979345),(357,130870905739042546293964830),(363,123708011511848),(376,940927521867928835266619785261),(382,8782597827190084324403359206637586),(383,609140250887782074883392061588),(384,846777897163456660),(389,170982649020520),(391,12953387048),(392,1396149973036613654),(396,11437512780696078565398),(398,1008893187613794337),(399,118211393142943),(400,1878069770399211546),(401,105014636109975),(402,855785096552431766),(406,9076653869361651949718),(408,1044958823239434373),(411,1013429776953114688),(414,8449478080004202184840),(420,115457138711701986000478267),(421,11363433064927097757716),(422,130870721258093759498174490),(425,122060220784775),(426,93394205601230858849075253),(428,860288146155643045),(429,1144037465621373086),(430,1148553159809392795),(431,316951035850177090650483589140),(434,1130504673687797908),(441,7932928714644005372054),(444,6247244621162348395399592877989894),(447,14352044306644888641580),(449,5172588922025297391581114213335197),(450,1148544912532709545),(451,851279847053607069),(453,1139514621251829917),(455,7785390790851347792020),(456,1072091741169988442425332670500),(457,8302016733900568805522),(459,1139538264443338916),(460,96718788498638893922623505),(462,9408979001009820156061),(463,7084410015749225414812),(465,8043730788922128744582),(469,1000371008844382951361867161644),(473,117659086766217),(477,15436791927),(483,9298023796647515365416),(484,5152306513027436810056835399958687),(485,2810068140690752023176134157350666251308105750),(489,1035932929870848134),(491,860288145685758111),(492,1148522920622260386),(493,1148522919883980959),(494,108864805871752),(497,1044962120431427623),(499,8560329707073440440524),(507,127557107720365),(509,38690238382091162351804436),(511,963875883843559485),(512,981900731069595794),(513,123709756670112),(515,1013411083510341780),(516,4990076945549834728880645088960690),(517,1144045712428294321),(518,1032480683002375749970774368297),(519,8449437548707872800916),(520,316951035850177090650483458068),(521,1139534415615672526),(522,8523125425466923597956),(523,8782600306696940385536842815414313),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(534,38388006927187504051511318),(535,125358017388676),(537,179225630400518),(544,123709488226439),(546,1035945575865442438),(551,9076847541189870796937),(554,70126110189806989656260740),(558,15053020595190753755202),(560,923326993851793540),(561,8302025743296095322152),(562,32702415023542671729326757736682564768141433520132),(563,932334193106534532),(565,127008023134343),(566,986377388634980484),(567,140204511649982),(568,119860593524899),(570,77078282130749906077515828),(571,93696104915636158038614038),(580,66800826302577616448790664),(584,886400735498763035597200941135),(585,1139534414541717664),(587,125906229469331),(589,1004423127856644136),(590,1040449725516660871),(596,1148524018724503604),(597,140204712845519),(602,63143502423370873744854321813806620764),(609,140202833797267),(613,2576175536713955090868480648921148),(618,108313439338637),(626,569517405619501529370367164550),(629,1148557008704037033),(631,122060220711062),(634,140202162249863),(637,14430101663),(638,15503483006),(643,130302598054029),(655,2150170653798176453410861072367660),(658,138553499295900),(660,515044718053547161499015979150),(664,130857387614374),(666,101165808476295),(672,1013424279260496031),(679,572025879535616062),(680,118211393126535),(683,3800484172986658922516),(687,140203236532400),(694,15436906723),(706,1062977070777794724),(709,421971238626495623837783361260723659489286),(716,1148544913673560226),(718,96718788228420167501340689),(719,108206203191135883687157798),(720,1108012517295775942),(721,9371959419221404950654),(722,17114603679),(725,1071984270166769830),(727,13208364209366676987945),(731,76472786306872102081896584),(741,127008962699471),(745,134705074331846),(747,93696104915636158239940630),(748,15101116585),(749,4685941404820822024221),(750,7748648030109607269857580032450582),(753,4722929499896967241757),(754,113945981437179299539378198),(755,1639378441399271468),(762,1108005919286091926),(763,77078356084376432981581986),(764,108314244595845),(765,13872987496699478933622),(769,4686035980413466705949),(770,1648386740299874350),(776,1062977069368598703),(778,1144045712428351662),(781,160950945486684027767822196756),(782,2509134678678710779416935252822585274351812625),(785,572025879132880958),(799,1139532214645030940),(833,9408979012007017152672),(838,475419755725966016859825569824),(842,7261870196599025378302320429162534),(848,316951037953259037440702988319),(849,1144052860663316666),(862,139104060407996),(864,1148548761293283526),(866,139103590383803),(867,1711437685778645084),(869,549707644132933932576710770832),(872,14093889002892771967038),(873,1387141674136125469),(879,140203706269886),(880,1144045712428294318),(887,316948317205951512382005288977),(888,3481897),(889,19949305395189564647194628),(890,1787965337157812228),(891,1026940575633997924),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,7748447747163028619411),(896,126035239624308496091488276),(897,19647332212729983858376733),(898,3547445),(900,124826092160020613624684570),(901,106115020095621),(902,576519583088058406),(903,108203399286036679835312166),(904,3252503),(906,262470492037476332793191841836),(907,3547421),(908,3547423),(909,828761847977091205),(910,316950431387276289435437924384),(911,123159933731020),(913,4095636594410358423596),(915,3449129),(916,1148555905367113890),(917,3547433),(918,1032478867289171909012273487901),(919,1139531664151920802),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(925,1044954973471834245),(927,6247591280041382783849506246402068),(930,1148557008570163414),(931,140202833797265),(932,5497706251896381431861),(934,3137847),(936,3547447),(937,1032518465439133596883513319444),(938,15532708014095745040434),(939,3187015),(945,3547457),(946,15101313169),(947,76775497453693314849685697),(949,1387177408398270493),(950,968375087236645000),(951,2878011867357325082628),(952,127008023117957),(953,9371990951015598104741),(954,12064648055249806393410),(955,756685010740740136),(956,1026900988382969956),(957,3416405),(959,3514709),(960,9335083926778918805640),(961,864771401797632064),(962,1148557009174143191),(963,1134987379439861884),(964,10921503928657643905062),(965,3984960646211910934569),(966,3416421),(967,3481957),(969,38689463443199680277897233),(971,129757741850800),(972,3481959),(976,59153161088741666315560494115192160292),(977,1143994578694602878),(979,117657543164036),(980,819750800968704151),(981,819735405523927094),(982,15237560108916392214578),(983,1035908187637710950),(984,123155101302916),(985,9408879935012090527912),(986,657604719426961424),(989,3121529),(993,69521167673649961752740008),(994,1387163114612752404),(996,63475357754257671850197139),(997,881506399244266231986032812052),(999,129359785628248726321930260),(1001,11843381719550726250558),(1002,38689980127679628446138400),(1009,4686036009554082070620),(1010,126034354072493372836585513),(1012,869298643609600052),(1015,122060220711071),(1016,4685941404820822032415),(1021,1139548161256030396),(1025,11806488233050628382752),(1028,14362878081),(1031,968375087236456583),(1032,15503990919),(1037,968378385771675814),(1038,855785096552194183),(1041,968382783885336742),(1042,106115221340305),(1047,1148557009711014095),(1048,711649014467035166),(1053,574472188238806583024339402884),(1057,9408974512256620175567),(1059,4722834890219932000276),(1060,1013428127350055047),(1061,9408979010355669147810),(1062,1134992872366907445),(1063,1148544912331382946),(1065,115463853331053361089617967),(1066,51177427936563469212387987541813526534),(1068,8080498149338322731155),(1071,76472970796818191319736488),(1073,4685941404821627338783),(1074,936845490254913676),(1075,38689463443202429996490781),(1079,15369609392),(1080,125909181988997),(1081,31133566403654605366173704),(1083,940942028977764200924332826669),(1084,968380035038969991),(1089,135254360244371),(1095,1108009218089869462),(1101,8560329705973257527465),(1111,9408979006507244077215),(1112,7932955736241568268447),(1117,68009198625297191075578015),(1118,114852675792889671651434541),(1122,9408663734191356371094),(1128,1139514613868953628),(1132,1044960471164297352),(1134,126459138875433),(1135,9408789837729701814422),(1136,1139548709803647145),(1137,96718788498638895332106272),(1138,38689980127679628580454432),(1139,8191075032088930598975),(1140,1067480670338154694),(1141,1044949476517945477),(1142,316951037805730126345328132127),(1144,1035953268285317136),(1146,7932996257091933094033),(1151,8302030241949530955840),(1157,93091014645392451370721300),(1161,127008694264004),(1164,139103322226907),(1165,1040435979809628319),(1168,11693429366126127678381703574029929645944753979424),(1169,1008875589387845662),(1171,127558449938628),(1173,96718788228420168440864797),(1174,115457138711705835902058558),(1175,115457138711705834291126303),(1176,3383607),(1177,3416445),(1178,140203706269907),(1179,544759509646406076895413289100),(1182,11437512784544503603222),(1183,1148557009576886492),(1184,1013428127551504567),(1185,140202162667679),(1186,3383679),(1187,316951038064047609715098034205),(1188,10134519838),(1189,123709488226454),(1191,139104798736604),(1192,1013411081899655304),(1193,968380035106070664),(1194,108203214782563847118823494),(1195,96718788228421267012968465),(1199,12953329694),(1200,6789077433840306552862),(1201,15101313244),(1203,1148557007965921461),(1204,14093884496543291547710),(1205,9408879931163128643743),(1206,7932847631706153353351),(1207,5132068673491790788065318878486569),(1208,2287643992259098345492),(1209,127558449922193),(1210,1139544861513105604),(1211,8338793068524560891944),(1214,127008023134358),(1215,9076811512392851906710),(1216,1148557009576886460),(1217,38387231988294922868613149),(1218,115457138711704185023766583),(1219,1148541614467235975),(1220,968383332164452484),(1221,126459139850345),(1222,127558449938568),(1223,2629943),(1224,160950945412874526877777371156),(1225,1112492474403037332),(1226,140203236450487),(1228,15101296800),(1229,1387138925356941332),(1231,139103590645948),(1232,9002857885867424587923),(1233,869299194305118377),(1234,10805813312),(1235,1139548159443738805),(1236,9335115471769801638038),(1237,628947897897719350262158770324),(1238,9408695262688423854230),(1239,1013411082570858631),(1240,104465886945415),(1241,1148547662855143593),(1243,314473948543080836582510903340),(1244,127557107761288),(1245,176480207044663),(1246,3416373),(1247,127008962781399),(1248,139102986543292),(1249,139101979771037),(1250,127557309087913),(1251,628947897159989213744088703126),(1253,139103322202327),(1254,129757473013929),(1255,13909308957866978517030),(1256,9408979023550479835298),(1257,3449209),(1259,163286067511399),(1260,631425893670432554441829171358),(1261,107602884474919767849213993),(1262,981902929958592674),(1263,3383655),(1265,1139541563179573456),(1266,1139541563179573473),(1267,950360688727212182),(1268,1139534415481462938),(1269,9335178535359395504316),(1270,139103322226893),(1271,1148518522441482390),(1272,140202833739935),(1273,574474002033395896488501248134),(1275,1071984268623323333),(1277,139104060407987),(1278,75566055071188231870718099),(1279,2287643992258964013076),(1280,106115020071048),(1281,118207634505758),(1282,8154032906458754457660),(1283,1139536612759666850),(1284,869295894495019144),(1285,15101296797),(1286,316951036920110767672687640608),(1287,101166278246535),(1288,87970997764241),(1289,9371981943267929989300),(1290,123709823770784),(1291,314474552304843223513463930918),(1292,8523395679379461947524),(1293,11437553318590417354790),(1294,38388006873149807692054560),(1295,11806488200064943783967),(1296,11437445230550093045801),(1297,828750302903599237),(1299,127557107744904),(1300,316950433490340225675640061988),(1301,4686036001856426614844),(1302,274854729019115366590001463342),(1303,487326224818734696106135890901865453117541),(1305,316951037953259041289128001574),(1306,31435871794157193626296361),(1308,1139514621721690274),(1309,1387141674270367780),(1310,1144032512986611838),(1311,1139531116677685405),(1312,11437512784544503603238),(1313,11437553318590417379366),(1314,98966516703367),(1315,4722861935460082040873),(1316,1148538315932745878),(1317,115461676615252667590754366),(1318,999917327729803447),(1320,16980385949),(1323,1108009217821139103),(1324,130857387729111),(1325,316932297389292598356305248276),(1326,130857454665901),(1327,9298230997419579539653),(1329,316950433490412286019061121056),(1330,74357940935341591244529842),(1332,1144014365272825887),(1333,9002857885867559002276),(1334,139103590686896),(1336,968375087102427283),(1338,17047142519),(1339,9002839869819446468756),(1340,6789217066326187851933),(1341,14093889002891697963059),(1342,1148557009711120574),(1343,1108003719926767639),(1344,87971467542661),(1345,1878071421746716701),(1346,1044958819682156677),(1347,7674566190327676371077),(1348,3456759802610970310560007358970267057571020804),(1349,122060220809399),(1350,93696104744499372399837215),(1351,316932297389292598356305281056),(1352,1035953269224841246),(1353,97021019962581090109497399),(1354,1135033565236396137),(1355,101166412464276),(1356,7084252354570109820981),(1358,1013431975908450337),(1359,8302025743298779676831),(1360,8302025743298712887456),(1362,14362787959),(1363,130857454641328),(1364,7748766872050519959116362566647870),(1366,2150128559605231334346751075393563),(1367,123708347285640),(1368,108505778332911723763974206),(1369,9408852905719624155286),(1370,127008694296791),(1371,118210789040275),(1373,968380035038970004),(1375,869295895300382880),(1376,123709488226489),(1377,9076694401758298259591),(1378,314470321470415540720478142508),(1379,127558449922184),(1380,123709957996637),(1381,127008962699430),(1382,163286067626088),(1383,569516195697485668369336287366),(1384,11806488200064943972400),(1385,1013422629388877957),(1386,1148524020133838998),(1388,139103322087584),(1389,77077802695561171212624034),(1392,1013428127618302111),(1393,38388006873149807557607455),(1394,15503909011),(1395,123709488226464),(1396,1013430327111319709),(1397,101165808459909),(1399,93701159967618915289718806),(1400,101165808402565),(1401,1139511872942538909),(1403,1044962122244219013),(1405,122060220457095),(1406,38388006873149807557795872),(1407,9408708773487171616928),(1408,115457138711701987074228275),(1409,140204511650014),(1410,1022418282630906004),(1411,122060220211335),(1413,114855037223832386125381739),(1414,127558852305022),(1415,1013430327111630998),(1416,8707800057628622971040),(1417,1148541614467629206),(1418,4686036001856560750623),(1419,134155922612429),(1420,9371810785588952809630),(1421,14020102025499227160605),(1423,8449437547608159715461),(1425,1148524020133937302),(1426,1107986125795221654),(1427,8302034753246812422172),(1428,140203236532443),(1429,140203236565158),(1430,1148541614467727510),(1432,77075810226509984157679766),(1434,14020097521897586565180),(1436,77078355904215403845820578),(1438,127008694124680),(1439,8560302678328783331490),(1440,15101288641),(1441,1139516821281816738),(1442,1135011022027219100),(1443,63477898218318878034925729630801870886),(1444,284377893893036945809181798646465561298794058120052742),(1445,115457138711705835902189630),(1447,9297978754048064987190),(1448,9408947485158747242658),(1449,9298194926832661831741),(1450,1148555360443547711),(1452,114362498449541),(1453,1035953270835454006),(1454,4219176990841382892281190762905632),(1455,11437787534908568559638),(1456,1008907483882881160),(1457,139103322169537),(1458,9371954918371362455710),(1460,125906363785349),(1461,138003139313814),(1462,13208332683068297371689),(1463,125909182636167),(1464,15101296785),(1465,17047404663),(1466,1148557008100319422),(1467,113945981437170503245029414),(1468,1148539963052490914),(1469,1139536614907191458),(1470,15369609380),(1471,139104194724045),(1472,886400735277397602011667947561),(1473,140202162667727),(1474,981897982156210240),(1475,262470492037476332790507159556),(1476,1144034165945630846),(1477,7932969250889076744342),(1478,115457138711701986000461855),(1479,38690312250158638896160815),(1481,14020102025497213935675),(1482,9408965508355497582782),(1483,115457138711704186634248239),(1484,9408979010357816647839),(1485,10921215642751927107592),(1486,127008492937426),(1487,122060220588179),(1488,96718788507646093580116000),(1489,933445176853336168330711982121),(1492,139103724937380),(1493,11363649242107862130708),(1495,11437841578103627202598),(1496,1148545463832150192),(1497,13134568226422474448964),(1498,628949710511852173540000514204),(1499,1720444882952659003),(1500,140203236507838),(1501,17047535735),(1502,140203236540631),(1503,123709823754433),(1504,9408974489713611079710),(1505,76774722528260949912895504),(1506,11437445232199360462895),(1507,999917325514866823),(1508,108312969494662),(1510,968389931314954423),(1511,864795044384989340),(1512,1148544913472413864),(1515,118203875909655),(1516,115457138711701987074228283),(1517,13135104154777997049892),(1518,9408884439714182652111),(1519,1031427681043259561),(1522,68010157747890537482051728),(1524,314465182133594509408584589334),(1525,269902968788186869195566759980),(1527,119861130412236),(1528,140200551833772),(1529,118211594346631),(1530,15503843494),(1533,9408839394919600980130),(1534,31133566412661804285370376),(1535,97021019962581091720347710),(1536,1387144422915194909),(1537,1044962121573073032),(1539,127008023117960),(1540,9408852908469007302810),(1541,34894779011852227190011069044398328064087014342687),(1543,2941239),(1544,115457138711704186097508407),(1545,106115355779234),(1548,108202698242201285109932073),(1551,127008492937366),(1552,1044960471164190852),(1553,552159947833511747395621675046),(1554,123705862897680),(1555,127557309087877),(1556,1044960471835836614),(1557,89464348038150891925479460),(1558,1396198901773951014),(1559,93699942342885263777652774),(1560,122060220588167),(1561,8191322743814277611670),(1562,8412652158497523302532),(1563,115457138711705835902189662),(1564,1013411083510341768),(1565,1148555360443285679),(1566,2941249),(1567,140202431144134),(1568,11363487112520941248532),(1569,1387190602537803812),(1570,114852675792889672121196597),(1571,123708950970527),(1572,549707643026093256057979797638),(1573,9002839869819178000541),(1574,7674764377852029763716),(1575,756685010942066728),(1577,9076766459352336187558),(1578,101167217770629),(1580,828758550046343304),(1581,115461677007078480159449150),(1583,140204712960220),(1584,139105000005852),(1586,1148544911525945506),(1587,1148548761964232863),(1588,1108009217821393055),(1589,1144052856703164542),(1590,125358687723561),(1591,13135149190774405242948),(1593,118209849327751),(1595,828750302903672965),(1596,101165808377992),(1597,116009349562505),(1599,101165741252743),(1600,138551351058559),(1601,125358688239721),(1602,101165808386183),(1603,631425288912419899384035377314),(1604,1139536612759576738),(1605,140203236565190),(1607,129757943177392),(1608,123709823836367),(1609,15101313184),(1610,10920936392637465042952),(1611,13909417057452846129197),(1612,981889732597473426),(1613,123709958095041),(1614,73751743860435318383739014),(1615,1139538264174674096),(1616,140202632143007),(1617,15369773189),(1618,4685941404820822024209),(1619,140204712960188),(1620,1878066469582315540),(1621,135255434215631),(1622,1148545463832297679),(1625,1031427680908943508),(1626,96718788228421267818274845),(1627,140202833797280),(1629,8707876633667238756512),(1630,1013430876867518624),(1631,1148557008301646014),(1632,7084369478403434397844),(1633,140202833731774),(1634,9408695262138332397718),(1635,1071986467646464175),(1636,1013430876867133599),(1637,869295344135094420),(1638,1108003719927685270),(1639,302093036513242585241462652948),(1640,123709823385745),(1641,7932829615108083712054),(1642,14093884498192558989367),(1643,96718788228421267012952081),(1644,127557107253381),(1645,108207678930658481849253958),(1648,139103590449316),(1649,7748474768760792842387),(1650,108202919607636518030991401),(1651,123709689569415),(1652,1013431975707672733),(1653,1026944424730042468),(1654,140203236565031),(1655,12953329692),(1656,126035018231857714196570165),(1658,11363487112521276694548),(1660,1044953324808372359),(1661,1148557009710727279),(1662,139101979516989),(1663,9003051565393433100421),(1664,118209647952019),(1665,123709487833223),(1668,101167351988359),(1669,1148555358362910895),(1670,1026929578034135172),(1671,9076622340864584368191),(1672,1108007568822427798),(1673,981897982156128310),(1674,7600927857562304512143),(1675,1013411081765437588),(1677,7932955736241568268438),(1678,1035947774888738918),(1680,1148557009576632508),(1681,122060220711095),(1682,123159731953796),(1683,316950433342820319030874988573),(1685,15033884823),(1686,1013406682913554568),(1687,140203236565207),(1688,1144038015309430814),(1689,15101100201),(1691,9261373532570748764310),(1694,106113677041685),(1695,981897982156013608),(1697,13134568225872583925796),(1698,77078356052838589461323934),(1699,29233467235619820632305282683280144284232951414790),(1700,2150098845719558045365482201071620),(1702,1139537164662710374),(1703,4361238061264168407081345621328004),(1704,13134550211474074664996),(1705,140202632265839),(1706,123155839623302),(1707,102266461036706),(1708,123705863176220),(1711,981897982155915292),(1714,123705862881296),(1715,1144040764491153513),(1716,76472860107356444338421800),(1717,869299743725289634),(1719,940927521867928835267089571890),(1720,9076843046387410395302),(1721,1013430876330262687),(1722,1062963875161702575),(1723,8449437541010150326321),(1724,1044961022799421573),(1727,1013431426018943123),(1729,77078356160953570572337314),(1730,124825944802264998271033414),(1731,15101075625),(1732,1148557008704381135),(1733,11474338740137988890665),(1734,1008928926910218396),(1735,968375087236694163),(1736,4828285576670432177932011346524413708424331270),(1737,1112516666678870180),(1738,1112516666678608005),(1739,1044960467875856455),(1740,609126650177158998776142250116),(1741,1035927981732978822),(1742,309517049787010571166598676524),(1743,15100879008),(1744,129757943013552),(1745,9335151500565344010402),(1746,7932955736241568268423),(1747,77078356160945324436144182),(1748,1144000075715223573),(1749,1148557009710866622),(1750,38387195256937462955843604),(1754,8560329699923728597126),(1755,9408979018605227597986),(1756,15503843504),(1757,15101190303),(1758,125359359328361),(1759,14631444613),(1761,860284847150874779),(1762,77078356160943122526535734),(1763,9335065931071234498600),(1764,6161955648646058254365),(1765,316932297389292599456018202644),(1766,9335065932723052347456),(1767,139103791849648),(1768,9039904516195933970589),(1769,1044960472708284614),(1770,2596462894449547417784606192304148),(1771,1044962122311065735),(1772,557140121105158535093331165341),(1773,9335151509363181977757),(1774,57126467874756033147027488),(1775,1387144423049437213),(1776,11363757328498919055401),(1777,1004404982089474194),(1779,11474726029915203174432),(1780,2231322579062277784231813463719958),(1781,127558718431430),(1783,1040445325591249030),(1787,13208945173718607781929),(1789,1035913683047718933),(1790,7084410015749359648926),(1791,126459139391593),(1792,126458870439977),(1793,126458870956137),(1799,65894058146376852752597022),(1800,139103456428220),(1801,981893583572369541),(1802,74356280539203979544117397),(1804,1387141674538803220),(1806,11363649245956488470569),(1807,628947897159989211547749826710),(1808,12953395366),(1809,1139541561568633005),(1812,127557241979016),(1815,139103321989303),(1816,130857723101233),(1817,1035953271506542656),(1819,11806713414131508543543),(1820,96718788507646094452588591),(1821,139102986395829),(1822,9371765736939972976680),(1823,127008023134391),(1825,316950433490412286019061063712),(1830,8781690632659889864870),(1831,1108010317802823878),(1834,779210706197250184),(1835,1004398385019617423),(1836,140203236565127),(1838,968374535534575763),(1839,1108007568553853107),(1840,122060220711091),(1841,74357129229031411410845828),(1842,1004372544281444414),(1847,1892515),(1849,1013431426018992285),(1852,38690312250166888924774462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e413380971241 0x1d8c38c8933056e 0x1f6c3eb84730642 0x340466a8d3f025a) (w 0x3304295849b104e 0x69c06b855d153e 0xc3444688810d1a 0x3c44a5887f0762)) (q (w 0x2a7c41342b78d16 0x187415b818b0322 0xade078894b10fe 0x284463c80d90689) (w 0xc8607881b100fe 0x2244536840b13c5 0x1f9c26086c3056e 0x328c5b787770642))) (q (q (w 0x34fa15bc30d061e 0x252c15b8deb161e 0x2dbc651877701e2 0x1a1c2d98887110a) (w 0x156a15bc6730bf6 0x10ec5838ce7036e 0x2b9c6b441b78572 0x12ac4f68d3e8573)) (q (w 0x224c190c9cb0a76 0x102e37586e91122 0x221420582d710fd 0x183c66386da8817) (w 0x1b6c711839e8937 0x102c443439f8d2e 0x13bc03084e48817 0x139607e8a8b1866)))) (q (q (q (w 0x26a06fc0df0135 0xcfc04d42eb85d6 0x280c20d84ee867f 0x17ee00c8013003a) (w 0x26a0f4c1e90135 0xc0c04d41dd83ba 0xc1e183809a8607 0x26a196c32d0135)) (q (w 0xe0404d4305860a 0xe361c6809a8703 0x26a184c3090135 0xbcc07143018602) (w 0x36606c809a81c7 0x26a070c0e10135 0xbcc333461d8cc6 0x1996332809a8cc7))) (q (q (w 0x26a1a0c3410135 0xccc04d41e383c6 0xcd619a809a8667 0xe92173c2e70135) (w 0xba404d43a585e6 0xe261c4809a85d3 0x26a0f2c1e50135 0x7b404d41eb83d6)) (q (w 0xd16179834483db 0xe820f7c2f303dd 0xe6c04d43a185e6 0x199e500809a8737) (w 0x26a346ca6b0135 0x2afc04d4387870e 0x1ac653b809a8d1f 0x26a359ca390135))))) (q (q (q (q (w 0x2cc404d47079672 0x1c9658f809a8e43 0x2d1239bcb050135 0x36c04d473985e6) (w 0x1d065c5809a81b7 0x26a3acc84b0135 0x259c04d479f915e 0x1f9e42f809a8f7b)) (q (w 0x26a402cc550135 0x32cc04d482995fe 0x212e64e809a907b 0x26a42bc9a70135) (w 0x1bfc04d485b9a02 0x103e207809a8dff 0x26a24bc4970135 0x1c6c04d485f94e2))) (q (q (w 0x21ae1798a448e37 0x26a385c70b0135 0x2da404d486d964a 0x21ee1798bce90eb) (w 0x26a440c9ef0135 0x351404d488d9356 0xcf619e809a912b 0x26a09bc1370135)) (q (w 0x264c04d489797be 0x227653c809a9133 0x26a44fcaf30135 0x35e404d48a19342) (w 0x1e063c0809a9147 0x26a452ce3b0135 0x22ec04d472f8e5e 0x22a648d809a914f)))) (q (q (q (w 0x3302144c2890135 0xbcc0b048ab85e6 0x6e00d809a82c3 0x26a457c2f31615) (w 0x2e404d42ff85fe 0x2f605e809a8173 0x26a45dc2f31425 0x22404d437386e6)) (q (w 0xd961b2809a8113 0x26a477ce150135 0xaac04d42c18582 0x50e0a1809a8557) (w 0x26a15fc2bf0135 0xe3c04d491b9896 0x26e060809a871f 0x1b4a060c2f3073d))) (q (q (w 0x1c415f42f385ba 0x332a1cfc1250252 0x342415487a701ae 0x1e9a369c1b315d6) (w 0x49409480d700e2 0x16e4311492195d6 0x240c47d83c31273 0x24046bf853f1bde)) (q (w 0x6fc52889990a56 0x1e9c06b8a97110a 0x24844a486d31166 0x1162369c1b315d6) (w 0x6cc2608999014a 0x1b4c029805f014b 0x321202fc1b31242 0x36b447d46d390d6)))))) (q (q (q (q (q (w 0x1a0c47c8def1206 0x217456c8b7b0826 0x361c16b81b31332 0x23ea341c06d1166) (w 0x16e464189030f66 0x121c423868b1622 0x2404293837d0bc6 0x202406886d30d06)) (q (w 0x2664260805f1026 0x361c16b8b410366 0x2ed216bc06d1166 0xb5c41488a70286) (w 0x17c0df89991682 0x23ea02fc1b310ba 0x1a2c2dc89030b32 0x20241be85e3108e))) (q (q (w 0x22cc1a1888510ba 0x17c19f80d10672 0x340388c348287 0x2dec2098683093e) (w 0x3440a1890115b2 0x130402f833f10ba 0x50e0d98999037e 0x7d40fe8bf511f5)) (q (w 0x311c34588330d42 0x240414e8bef1206 0x50c4098a510a36 0x6fc4cc8b410a56) (w 0x221419f81b31012 0x17c19c88b30686 0x50e2b58cfe80bf 0x3ac1dc83bf0e65)))) (q (q (q (w 0x2e00586fb0e26 0x17ac317847b0b09 0xee606382f685af 0x383a1dfc05f11ed) (w 0x197a23dc0190026 0xc02341c69f05d2 0x14040a2469f8392 0x1b4e318870e8a03)) (q (w 0x1b8a387c54d0fdd 0x184c2e28e4d0646 0x196432a84ef195a 0xc8e21c867d09da) (w 0xcb22e2c1b30e15 0x24cc0ab4613866a 0x1c6694157937a 0x1cce1bb88668e27))) (q (q (w 0x1c0634387010f71 0x302a219c4331831 0x223c00947b38d16 0x10ac0188b7d1b26) (w 0x14644ee47ef90e2 0x13040ff48098a26 0x20a60cc8ce883ff 0x277c189863b1831)) (q (w 0x21c63e087b70ea2 0x2cb42188cdb1269 0x13c2453c53b1626 0x2b42490c679126a) (w 0x24a49dc6e91526 0x6bc1c685070172 0xa240208737034a 0x7b438580790856))))) (q (q (q (q (w 0x151436c40b9867e 0x10b2283c6790d3a 0x281c482470b83fa 0x253643088c9121a) (w 0x4245e6897f1201 0x234c41f88bf0d02 0x17a4acc901121a 0x27c45a495b96c6)) (q (w 0x25664ac86c312b6 0xca410d823511d5 0xe8c21c865d1a36 0x13bc278841d066e) (w 0x340c4a58b9f1a22 0x232429e86810212 0x214441688ad118e 0xed41e283c112b2))) (q (q (w 0x232a11ac3a7050e 0x4541834337937e 0xe8e2e98e6109de 0xf0654580fd071d) (w 0x165e2188597185d 0x174e3208651060d 0x2e12475c37d1635 0x256642889dd1c52)) (q (w 0x1f0e19a82e70f85 0x21c60fe867510e1 0x277c1d38d5319c9 0xc5a4aec7b710e2) (w 0x326a0fdc1fb01d2 0x51e29d814708fa 0x109c2f585c70b01 0x1c407d812288fb)))) (q (q (q (w 0x37406b84608bd7 0x1cee2e3873a92cb 0x259e495898f1519 0x189a4bcc8750551) (w 0x11da4bdca7d04e6 0xb6c17388b30cea 0x37c1824477910a 0x29b447b497f8736)) (q (w 0x24043f882b1131f 0x204c1ff8903031e 0x7ac06f85b90e42 0xaa4346830511f6) (w 0x217417388750036 0x7ae1b083eb0cca 0x48405880590f4d 0x37c0d188a100ea))) (q (q (w 0x1fc4c7890107fe 0xac415e87f3098a 0x1d61b083eb0cca 0x1e9c390c2eb0609) (w 0x23ec6518811057e 0x1d7c4e986870b72 0xaac0b483f311ee 0x37c09548a18cca)) (q (w 0x1fcc409807f131f 0x264e0c58191031e 0x7ac45083af1165 0x24020f5c99306c2) (w 0xecc3c080df07fe 0x1e061b0883d092e 0x1e04442807503d5 0xd84653407587d6))))))) (q (q (q (q (q (q (w 0xfac06f83ff1202 0x16e4566822a83d7 0xc9447d81c903ea 0xec445988a90d1a) (w 0x5a41d381eb1206 0x20cc1b086650556 0x7ae03a80e11292 0x7ac450818b0a69)) (q (w 0x1d44198361057e 0x1e9c038812683d7 0xc140f682eb1292 0xd8433281eb0602) (w 0x7b44a441eb80ea 0x26415f83010242 0x13140cd807f0162 0x7ac15882bd0fe6))) (q (q (w 0x1d603a883306c2 0xfac03a87811109 0x2664a888f680eb 0x125c1d980e11292) (w 0xecc6bb40b182d6 0x1c6a0f5c1e5092e 0xa84371468d8336 0x23dc11d891b0a86)) (q (w 0x64c1d381f51026 0xfd41f7829f062e 0xfac0b487630ea2 0x16cc451429f9166) (w 0x1fcc14f87c10d0e 0x5a407289490d1a 0x125c1d980750556 0x1cdc2e9836502d6)))) (q (q (q (w 0x2c418382db081e 0x2640f581e50cca 0xafa04cc4970766 0x79447b8127135e) (w 0x432058c4970766 0xfba0f5c2bf081e 0xac42d983af1376 0x3e411d82411166)) (q (w 0x20cc05881eb00ba 0x79424b83b30132 0x23da04cc07502d2 0x26ec2dc88fb1022) (w 0x34b447b40b182d2 0x16741f787f30562 0x14c4a483af0162 0x1660b4800d00b2))) (q (q (w 0x221415e868d0fe5 0x33b447d40b18132 0x7ae16d8477062e 0x1d6c1fa818b1009) (w 0xec40f589028477 0x8ec49883150556 0x5a43d3810d0162 0xafc18382db01ca)) (q (w 0x26444288b300b2 0xbac33282ab00ea 0x22cc02c82bf060e 0x26444280750cca) (w 0x2c64c983f080b3 0x7b44a483af02d2 0x25e4459807500b2 0x278c1e58900821b))))) (q (q (q (q (w 0x24ec608852f0bfa 0x23dc59584c11206 0x25142d982251326 0x23ec086875b1376) (w 0x18e40fa81f703fa 0xaac0b483150622 0x39404c888500ea 0x1640f68949075e)) (q (w 0x2c2086c9791166 0xebc08689310eb6 0x22cc02c81ed1292 0x16603a816912f2) (w 0x1fcc419819b073d 0xfd41f882bd075e 0x264442807502d2 0x62c1cf40b180b2))) (q (q (w 0x2c60588059021b 0x1bfc48085051231 0x2fbc48184d30c06 0x8a40fa8bf51656) (w 0xaf403283070392 0x1fcc409812705d6 0x69c58b82bf0f4e 0x23ec4088ca30362)) (q (w 0x1a1c2dc88f7073e 0x2c43af89d30e4e 0x221433282ab02d2 0xfd2058c0590132) (w 0x1f043b182bd021a 0x492086c1690d0e 0x4343f9806b057e 0x22cc00d88fb0b72)))) (q (q (q (w 0x26444280590162 0x16409482ab00ea 0x7ac0d888f683d7 0x23ec2dc810d0fe6) (w 0x16405888b30036 0xaac03a8099110a 0x1d61df88c680b3 0xb94075405980b2)) (q (w 0x21c450d83110096 0x1c8c38881fd0b72 0xec43e087510e62 0x5a464186868133) (w 0x3ae31c86aa8163 0x243a086cc8118d5 0x268a0f5c90d0dca 0xf6436d422982ba))) (q (q (w 0xa7e30886b28477 0x20ea155c3631c31 0x134443e87c31176 0x328c4e98777056e) (w 0x16cc3ec84c116de 0x102c4228623125a 0xe4a1cfc8850d86 0x14f4634855d173e)) (q (w 0x3f4413888f033e 0xe7c71e83b70d02 0x221c3618845110a 0xedc5ff8a1e8727) (w 0xae4634818b104e 0x253c1b086550d12 0x221c4cf86b71396 0x224444286610bd2)))))) (q (q (q (q (q (w 0x19c42c6840b0726 0xe4c187887e8727 0x224c29d89628727 0xe4e44288870726) (w 0x1dda131c2631475 0x2dbc5728ab50662 0x221421c85bf110e 0x11721c9c3931116)) (q (w 0x1321cfc52d0a5e 0x1b3412586350ed2 0x221a1d9c67117b2 0xe4e1c9852b12c6) (w 0xf2e226848d13b9 0x103e068836f0821 0x12652080491279 0x34fa226c49b0d65))) (q (q (w 0x221c1c9851b0a2a 0x2cd43dd82b688ef 0x26fc1c9850b0816 0x7ba15bc887110a) (w 0x161464787ef04e2 0x121c24086870b66 0x223c54185270f72 0xe4c20580fd066a)) (q (w 0x26fc445866d100e 0x22144438ac11122 0x130c6518776892f 0x221c5b782b71126) (w 0xf1c448887f110a 0x21f43408496856f 0x1f0a24bc885056e 0x2b3c29d85271176)))) (q (q (q (w 0x1a0407e84e5111e 0x2dbc4df8393108a 0x21f2272c885110e 0xade24b84e5056e) (w 0x3c43bb842b16b1 0x34fc24bc4ad1296 0x211428c85131012 0x22144438b6f0726)) (q (w 0x139418782b689cb 0x11dc4ee8496856f 0x2dbc15b851b0a2a 0x21141c98887110a) (w 0x14545738d3e856f 0x69c23181a70a36 0x220c6278c208727 0x126c1c54463856e))) (q (q (w 0x11de25b85ef1386 0x1321c9c393110d 0x125e3b487a50c0a 0x13964ee860d0d81) (w 0x221215cc9cb0571 0x1c1417943938726 0x18dc14c8c008c0b 0x1f3c3bf84e10c7a)) (q (w 0x316c4f58d3e8533 0x183644289cb1296 0x43c43e8b5f0609 0x183407280fd022a) (w 0xd8430e8751128a 0x218c4c187c10f6e 0xe4c403840b0d0e 0x209c1db818b0cd6))))) (q (q (q (q (w 0x183644289cb1b8e 0x19f421c877108c5 0x221415b85b31bfe 0x21fc30682b888c7) (w 0x22142608463061e 0x18362888b348573 0x24cc15c8891078e 0x19ac23186870f72)) (q (w 0x13041c988070816 0x21f215cc30f10fe 0xf1c35680fd15de 0x19e41c9840b1122) (w 0x229c19080e5110a 0x1edc3a8893313be 0x19b434387c10f72 0x222c6ff850b0ad2))) (q (q (w 0x224c29d8bd112c6 0x2224205830f0572 0x102215bc885056e 0x15b43418a650a32) (w 0x225430389d91b06 0x1e143ac879f0c3a 0xae629d8679105e 0x270215bc2b7110d)) (q (w 0x2b645c4430f8a32 0xada190c9cb15ce 0xb746a343438686 0x71a1c9c30d000a) (w 0x225c15b41c78b82 0x10263758d26878f 0xa321d0c34f0741 0x32a43ae440b8762)))) (q (q (q (w 0x142c1be86ac88c7 0x1ad414f84128c23 0x71451d429f90ba 0x117c2348522838b) (w 0xa66068829888d3 0x25e297809702f1 0x158a0bcccab11f5 0x218c2d989e3094a)) (q (w 0x1d14481895b118e 0x148e20984b106c2 0x12c429185411065 0x11f45f745238826) (w 0x31843298699142a 0x11f2291c6610a46 0x150663086530cc2 0x18de41981910fe5))) (q (q (w 0x2fbc65d8d730592 0x318434c869b0a82 0x17a44ad88c710ba 0x36ec41946838a46) (w 0x14742098813031e 0x256c46385230d06 0x3445808a5a8a47 0x278c14f89450bfa)) (q (w 0xedc50f85b30eb6 0x204c0cf883310c6 0x231c0b4815b0ab2 0x1d145b9890312b6) (w 0x56e291818b06c2 0x17f443185b313c9 0x287c3ad89450d9a 0x5a4291818b06c2)))))))) (q (q (q (q (q (q (q (w 0x240c4ad88c7076e 0x2dcc0ad8c610d12 0x67c419415b8e8a 0x22ca0adc52302b6) (w 0x104a14fc059066a 0x148e0ad899f1b76 0x18ac2d985fd1cf1 0x16e40bc45598c5e)) (q (w 0xedc2ac82b10fe2 0xadc2918833031e 0x1a2440984b111c2 0x1474209864b0ca6) (w 0x2dcc0ad899f01aa 0x5a43a285e91206 0x204a06ac95b118e 0x231c15885db14a2))) (q (q (w 0xf9c47d415b92b6 0x23e40ad85b30b6a 0x56e258845f01aa 0x16d4316860911f5) (w 0x56c6dc41798b66 0x2944253852887cf 0x255c3f981b11926 0x117c2f885cd056e)) (q (w 0x1a1c3e08763076e 0x231c258815b02f2 0x35447c816912b6 0x255c3b287f2894f) (w 0xadc4ad88c702d2 0x129c31584a5139a 0x1a1c3e08763076e 0x231c258815b02f2)))) (q (q (q (w 0x35447c816912b6 0x1342118774894f 0x177c36680a30d22 0x129c316862f0bfa) (w 0x25141f388fb0ad2 0x5e434387b713be 0x235c47e83b702b6 0x23e44ad88c702d2)) (q (w 0x136258848f01aa 0x12c431284a10bb1 0x108469940a38b9a 0x1e3405185df0aea) (w 0x35447c86870f72 0x286c45940a382d2 0x16ac481889b03ea 0x23ec6c484370c12))) (q (q (w 0x28c31d85670ad2 0x1a1c3e087510b9a 0x256c46380d511f2 0x11144e240a382d2) (w 0x36ac27589b10b9a 0x240c45982b70cf6 0x287c495859d074e 0x13040b4836f196a)) (q (w 0x1fcc0c58a511026 0x56e0cf88330362 0x23ec1dd85b50d0d 0x34cc1a0884a82f3) (w 0xafc50f80b106c2 0x1874137890316e6 0x62c0cf883302b6 0x1ee40bc88110eba))))) (q (q (q (q (w 0x2c60b480d511f2 0x2b64614849f0825 0x17040588c931332 0x23e43dc81790982) (w 0x56a058c16901aa 0x5e430e87c10ec6 0x26642f7826f127e 0x23e40b4841317de)) (q (w 0xada0adc2c301aa 0x1fcc2da87930146 0x19ec3b288fb1166 0x20bc29f8d890cd2) (w 0x5a44f8883302b6 0x28e26080d511f2 0x240c6dd804d1065 0x2292026c0a316e6))) (q (q (w 0x17f43168d571802 0x320c4a28a7b0da2 0x287c431875b0b66 0x26f406a816910ba) (w 0x62c52888130162 0xedc260855b0a56 0x240c4cc819f1066 0x187435d40b18146)) (q (w 0x1a64058836106de 0x26642ad819f0aa6 0x294440984c10826 0x243a026c04d0146) (w 0x36f42958b151876 0x14bc2968a2c8147 0x153c43880b18bc2 0xf0c3f18b150d0e)))) (q (q (q (w 0x1b74218890f03d6 0xadc6de80a30746 0x241448480e10066 0x19bc1438089007e) (w 0xfe4044851118b2 0xd942e981770fd2 0x20d4008803f0602 0x22d40958cef017e)) (q (w 0x38419f812701fa 0x14bc1018b868147 0x24bc0dc812f0266 0x277c4a2890702a2) (w 0x1f443e384390e2e 0xe8c37284310d5a 0x1444345847306b6 0xe3404180890126))) (q (q (w 0xc04020836102ee 0x20d448480210066 0x6bc0c58667017e 0x22d4361812b19de) (w 0x38419f812701fa 0x7f40fb80b08127 0x10b43f18b150a9e 0xf0c48289091b7a)) (q (w 0xcc28882b70ce6 0x241c21c8e5e8163 0x11a42ef8b651a86 0x1d2c3c687e70d72) (w 0x226416d8657062a 0x22430e8177060a 0x7240f182b70162 0x1b0c1e186730126)))))) (q (q (q (q (q (w 0x33bc33380bf106a 0x3f445a80e50256 0x2414070833f024e 0x151470940938146) (w 0x7a40088bfb09d2 0x1fa41fc8d0a8163 0x243c058830106ca 0x4ac00880a30126)) (q (w 0x46070833f024e 0x42049c245056d 0xefc03c80e10172 0x4443d740118b8a) (w 0x14ec254815d1772 0xcfc0d9885f0d1e 0x1ebc4df87788147 0x20c458a85b90b76))) (q (q (w 0x7fc3d582b70a56 0x1e8c0808d9f1926 0x2d8c42f80890146 0xc12051c33f0366) (w 0x1ec2058c61d02ee 0x44051833f10be 0x1c2438a40b9877e 0x25c0a88087010a)) (q (w 0x1f443e387190e2e 0x7ac34583c30d5a 0x141445a8bfb121e 0x514143874109f2) (w 0xe341c087e907f2 0x4b4484886106c2 0x1b0c4e340878316 0x1444043889909a2)))) (q (q (q (w 0x257c67781af0fea 0x2e41f589a5033a 0x349442d80b10112 0x1ec406c82eb0066) (w 0xefc00880a3067e 0xcfc11481f0812f 0xa440a240bf8512 0x25c48780bf04a2)) (q (w 0x144404383050cca 0x257c0d78cef0fea 0xcc05c89a5033a 0x22442d8d2507d6) (w 0x1ec406c82eb0162 0xcfc00883bf0146 0x387c32c8caa8023 0x19f424e8443010f))) (q (q (w 0x31342a840978d86 0x387c24c80710147 0x3ec277835b001a 0x380c58a40b18d86) (w 0x2e419e8d0c8173 0x2c434088b500e2 0x3400b84ef0a56 0x3ec0ce809712be)) (q (w 0x363442b40978876 0x10ec2778b6b06b6 0x3ec36180970112 0x25e0ce83eb134a) (w 0x5dc3de84871301 0x120c23f84528163 0x1c425b84528173 0x35445de8906817f))))) (q (q (q (q (w 0x1384482877d0f1e 0x72405f84210af6 0x49c06386590992 0x1c44dc85b3067e) (w 0x5427785490802 0x3ec33c84f30522 0xa9c1568062817f 0xc0c3f483f90db6)) (q (w 0x5c19f8071017e 0x224288865d16d6 0x13bc2a484010162 0x13cc3238291002a) (w 0x25c48780fb0cf2 0xefc008843b19de 0x18e16982b6802f 0x31ca04bc1e5056d))) (q (q (w 0x441df833f002e 0x202c58a8820802f 0x6cc63940b19002 0xefc0088017067e) (w 0x5e08888688023 0x2fe06c82eb060d 0x3c41d18bc908a5 0x39bc20a410181f6)) (q (w 0x4b66078c188223 0x21b2097c0d90e41 0x1e346a8415b81fa 0x6be27e801682f3) (w 0x2efa037c06f056d 0x90415b41e58a36 0x7ac1fd890c8453 0x7d450482b68483)))) (q (q (q (w 0x4465728110848b 0x9be20c841b07b9 0x15245ee86531605 0xe142e1847f0e3e) (w 0x141c4308c651366 0x1ea42d842898c0e 0xf541e8865309ee 0x10fc5dc8b03126a)) (q (w 0xab633b86070a92 0x1c7a161c0fd0651 0xa2428382ad109e 0xa2647b88610c0e) (w 0x19dc5de84391c9d 0x3394302879a855b 0xd8445a8e21056e 0x17f41ca881502ee))) (q (q (w 0x2d0c3058907054e 0x380a0bbc43110c2 0x182c15381771c42 0x14c20bbc8611686) (w 0x26e438f42d38c16 0x19642818c7b1956 0x10ca181c5c110c2 0x16da182c56916da)) (q (w 0x220c27984b718f6 0x30fc36086790e3e 0x10c42cb85fd121e 0x1a1c60c859b0dd2) (w 0x21841d783130c76 0x1d2c0fe866f11ee 0x253219ec7b90f2a 0x19e43ab89d1060a))))))) (q (q (q (q (q (q (w 0xf0c376890f0fba 0x23240088a210d0e 0x23dc3528861067a 0x1ee43ca874b0cde) (w 0x33ea182c0e901ca 0x18ec487859b0cf2 0xc4418b83a70786 0x7f433788f7060a)) (q (w 0x1c7a182c7950e96 0x1c8a18bc54b0a8e 0xcfe608833d892a 0x2fba1c0c63914f6) (w 0x1f821c2c4ff090e 0x4921c6c193031e 0xcd409243dd81be 0x7c0c7883087cf))) (q (q (w 0x1f821fcc0e101b2 0x2004418819300e6 0x7c03987de87f7 0x3bc1fd818f0322) (w 0x62c0928c850256 0x1ac1c68812803f 0x3e4507812906e6 0xcd40c5801f07f2)) (q (w 0xcd40c58d08803f 0x36438982be871b 0xe34203830d01c2 0x7e1f58335003e) (w 0x7c06f8335080d 0xcac32086b0871b 0xb9c40e805507ae 0xcd40c5812487af)))) (q (q (q (w 0x18da1fcc01f01be 0xfe407e82a900e6 0x7c06f812b071a 0xc7200fc3350316) (w 0x3e407787b10e36 0x7c19a818b01ea 0x1fd40c98814871b 0xc42e9886d113a)) (q (w 0x62c070812100e6 0x7c1f58007066a 0x1f243d84031871a 0x37c090838f07ae) (w 0xf9a003c007066a 0x1ec2039c18b071a 0x1fd403980d918fe 0x20d400388150326))) (q (q (w 0x7c1f583350316 0x2052003c031071a 0xe34003818f07ba 0x1e0c58335003e) (w 0x7e26085c713c5 0x9ba018c34704bd 0x17044f940738102 0x2dac1b087fa84df)) (q (w 0x34c07281c509e6 0x1e2c2ab83190bbe 0x9bc68e81fd1b16 0x107c669830d0cde) (w 0x119c20e841b0f4e 0x1de40e8846108da 0x1e4c3da41c5856e 0x1e8c23d807f0dd2))))) (q (q (q (q (w 0x106415c8255155e 0xc341378d1d0b72 0x11b4233841f0836 0x443c182b708c2) (w 0x25d20e2c7b1038a 0x39bc00b426f8cc2 0x334a1c6c419068f 0x11b45f78073038a)) (q (w 0x9bc1a3846708c2 0x1ce20f838d0f0e 0x398a0e2c5cd056d 0xa721ebc6790a9a) (w 0x14f418b429d8a76 0xf7669e8010862f 0x22ba0e0c1c1140d 0x19bc49e43e78baa))) (q (q (w 0x3fe07f87c887f3 0x60a1c7c011071d 0x146c0d541839ce6 0x6a625f81a88357) (w 0x25fa191c5490645 0x19bc18c43fb8c3a 0x100619a88ee8633 0x1cea160c3350581)) (q (w 0x19bc02444078856 0x8ee33d823a8093 0xf02136c5cf04d9 0x173c5f543c18022) (w 0x105633587e28827 0x75a20cc4710bf5 0x63c4c141d781a6 0x55e1b88156883b)))) (q (q (q (w 0x84215dc5b90575 0x1a040ac42118d16 0xa160d1828482b3 0xf2a216c6730bb9) (w 0x19c410043cb8892 0x2e019800a8403 0x1ca14cc37d0531 0x19ac5ae424f849e)) (q (w 0xb3616682b68867 0xada0eec1dd056d 0x170c15b44438b92 0xb5616a82b6888b) (w 0xada162c2c5056d 0x20415b407d80fa 0x1de03b82b68103 0xada0f1c1e3056d))) (q (q (w 0xccc15b433b8676 0x81e10382b68667 0xada104c209056d 0x83415b420f841e) (w 0x7860f082b6841b 0xada0f3c1e7056d 0xd0415b420b8416 0x8f611e82b68683)) (q (w 0xada121c243056d 0x88410e423f847e 0x8661108218843b 0x86a10bc221042d) (w 0x8840f8421b8442 0x7be11081ee83e3 0xd1215bc22105b1 0x19c43d942218442)))))) (q (q (q (q (q (w 0xd16493871e85b3 0x161c2c0827d03dd 0x106c1c683448893 0x171c233846d08c2) (w 0x11860408456868b 0xe3420d8467838a 0x11b6151821688d3 0xd140e18acb002d)) (q (w 0x5a0e1c7790f4e 0x5e3d3838d1226 0x93e127853b0f45 0x3943d1870b0f5d) (w 0x398c27786790cfa 0x334c12a8831049e 0x16ec03980170836 0x5e3d881c30f4e))) (q (q (w 0x11a2039c3c307f1 0x169a00bc017068e 0x107c3038b0d0836 0x1a9c2bb41c38f46) (w 0xbe617c82fb0c76 0x70e33b84450385 0xc4417182930701 0x70c3d14293862a)) (q (w 0x304445e82928387 0x8fa149c68b0762 0x6d20f0c2cd03c2 0x204114434585aa) (w 0x130460143818676 0x1a0419d8c52871b 0xf840b686ca8837 0x612084c109118a)))) (q (q (q (w 0x11120b6c1410a6e 0x194c2d385b1042e 0x97a1f0cb030c0e 0x208a20fc2cd058a) (w 0x71422c44698416 0x19cc18a44718102 0x144057447b8762 0xdc2c440518166)) (q (w 0x3e400b40af8916 0x5a23fcc790252 0x5a245c47f103a 0x35c00b448f80de) (w 0x2aec5788879093b 0x127e07e8339034a 0xf0c1fc8a7f1629 0x4a2250c8b5121a))) (q (q (w 0x203c24e407d80fa 0x127607e8129024a 0x22d2253c0e507f1 0x1ce07280fd00e6) (w 0x822185c66b0616 0x38446d183611c3a 0x12a629885a70c8a 0x1b540f588c90bfa)) (q (w 0x19ac36186cf12d2 0x170421c867d10c2 0x10e433e84a8897f 0x2d0c35e44a98b82) (w 0x2324254860b0c32 0x59a254c8610dd2 0x232465a88150716 0x169c10486451b46))))) (q (q (q (q (w 0x1b442dd85fd0a62 0x1a2c48684a90616 0x26f43ad87db097e 0x14ac5b285050786) (w 0x22d43a589310ea2 0x3f403984ed120a 0x133c01e842b0072 0x12bc6df84571c3e)) (q (w 0x5ac361877100f2 0x170421c867d10c2 0x25f41818a1880e7 0x10e457280731a4a) (w 0x28a039c8610cfa 0x387c3d88c7b095e 0x3494430888309e6 0x25bc21784668147))) (q (q (w 0x24144c58b15121a 0x2dac2958073120e 0x22d41e186411a4a 0x5ac1ad80a30d02) (w 0x26940b241678d86 0x136401482af06c2 0x78426682f10122 0x80c67887051266)) (q (w 0x20543ed87d703ea 0x178c49686a10b1e 0x24340f5868b162a 0x14ac5b2850518c2) (w 0x1c7c69284ef16d6 0x26e425784c50856 0x1b0c040847108ce 0x241c46d866b02d6)))) (q (q (q (w 0xb742e3856f00e6 0xbcc40a40298786 0x23244a68361072a 0x1a1c0f586e50dd2) (w 0x1d2c49889bd0f6e 0xf0c01485b91442 0x1cc483866b0d86 0x31ec71440298ade)) (q (w 0x3f455b84f31c3e 0x171c01488b50d02 0xa6430816b0d86 0x24637582891191) (w 0xd841b889a502c5 0x26941a1812a85e3 0x3b400b42f39192 0x1d4418c40ed81e6))) (q (q (w 0x241c4ed81fd0f22 0x26b41ef821a81e7 0x5c57282ef1b1e 0x49c03c808100e2) (w 0x4ec671438b81fa 0x4ec20f862e8277 0x120c692801709a2 0x10ec22d89650852)) (q (w 0x20443089b9096e 0x27744414395838a 0x218469280170522 0x36fc23843df8cf2) (w 0x379c0af446793ba 0x45418e813f07f2 0xac416a841f0682 0xe401f823f0452))))))))) (q (q (q (q (q (q (q (q (w 0x187c283413f81ca 0x1d2c26e817882bf 0xfe44ff89051316 0x8fc1a081c903ce) (w 0x4fc22d815f0486 0x20d448388b5075e 0x250c21c80e501fa 0x119c2678c3f0522)) (q (w 0x21846aa82f307be 0x23dc1ca81c50102 0x11c4257871e827f 0x4fc07d843b0522) (w 0xe8a09fc8f7072a 0xfc45a893701e6 0x3f42e384210072 0x114c3d88d5501ca))) (q (q (w 0x14841a984ef08b2 0x1524257888318f6 0xc7c5c183230956 0x19e4430871f13ba) (w 0x17f41d38de88073 0x7f4283803f8dba 0x3f448388b50b72 0x1a74218843901ca)) (q (w 0x19e461f82910a8a 0xe9c0f48b5081e7 0x1e6c3a883110632 0x13a42b481fd1832) (w 0x24144c589070862 0x101c3b88e130082 0x259403c8429011a 0x3f407d8d25116a)))) (q (q (q (w 0x3cc33c886101ca 0x195401f408d896e 0x10c433c84f11242 0x6e4482403f83fa) (w 0x16e437887990f12 0xb5c1c1415f83fa 0xfdc09d81ef1826 0x48c540844f002e)) (q (w 0xebc46489a50022 0x10ec4b28679074e 0x153441a84e310c2 0xfb467e808882f3) (w 0x232418e86eb057a 0x15340bc8a210022 0x1d8443088f50fea 0x10c421c890702be))) (q (q (w 0x185c4c0808882f3 0x88422d86eb070e 0x49c2148cef134a 0x31ec30787b10246) (w 0x13c4490864709a2 0x57c3df868702f2 0x23425b86790296 0x218421d89650862)) (q (w 0x10e448385b90cda 0x10c40af874f061a 0x250a0afc439120e 0x1bac3ea831d11be) (w 0x23244868371057a 0x22d424f839d1102 0x1fd433685b902be 0x218421c88f5120e))))) (q (q (q (q (w 0x68c72a415f811a 0x5e66d28bf102fe 0xa14639822101bd 0x5fe63d81a30352) (w 0x5e40bf849b1cad 0x10a4242801712da 0x197463d80b908a6 0x220c27984ef16d6)) (q (w 0x12dc046815f0e1e 0x218409f80f30072 0x86209fc8f70cf2 0x37c1c7415f8936) (w 0xaf437587d506e2 0xe74464890d063a 0x21843fa815f093e 0x57e483866d0cf2))) (q (q (w 0x12140af81a30155 0x11f405c84531316 0x191c32c8c7b0606 0x13cc2778b6b054a) (w 0x19e4430870f1106 0xe5404684b708be 0xc742a681088173 0xaf437587d50316)) (q (w 0xc6c464890d06e2 0xe74436866d0b72 0x241c3fa838b093e 0x23d44b2821d0436) (w 0x23405c843b0872 0x23633c8861072a 0x250c27d84cf0e3d 0x42625784708173)))) (q (q (q (w 0x218401c871f13ba 0xf4c3078b948073 0x65c21c80fd043e 0x30fc14885450d3a) (w 0x4fc0468039099e 0xd0201cc8f70cf2 0xebc6e5408d84b6 0x57e57d821a827f)) (q (w 0x13ba0bccc310435 0x21844ee871f0a92 0x322c482417f8522 0x1ccc46441a98b76) (w 0x1a1c3dc8a830022 0x265445a42198cde 0x10e40d480910432 0x17043038b7e8123))) (q (q (w 0x1c3c41a8091121a 0x3cc19184390e3e 0x24601c881511ee 0x198418282591a41) (w 0x1e220d4c2dd0b72 0x24343b587430de2 0x24140fe85b90352 0x232400880d10aae)) (q (w 0x1d2c4de876a8353 0x3942fb8319121a 0x866430817f0e3e 0x250c323865908f9) (w 0x241410c81a9106a 0x232400880d10aae 0x6a648381fd01e6 0x3442ab847d1209)))))) (q (q (q (q (q (w 0x2bc0f680408433 0x1bac3cf890c8083 0x6e44ef87b70d0e 0x8640708041120a) (w 0x31ec1eb84310852 0x2e4323865909a2 0x21844a184f50e1e 0x1060fe85b90cda)) (q (w 0x348425b85ef0899 0x187434b8861015f 0x2e4255871e8173 0x243418289bd1bbe) (w 0x10441a83af0812 0x241c2dc866d0352 0x3482020c0f30cf2 0x1024323890d0e0e))) (q (q (w 0xcb410d83a7032e 0xcd4440892310da 0x16e433686c310c2 0x3f40bf8679120e) (w 0xa0448540b9916a 0x9bc22989050862 0x218432c84d118f6 0x1cf46c2890481e7)) (q (w 0xb6c32d8c0104de 0x86c21886d71036 0x3cc5f984f31516 0x1adc06084810bfa) (w 0x3441f589071a42 0x12dc2f7849b102a 0x19e434b80fd02fe 0x264436b8e308183)))) (q (q (q (w 0x241410d81d1198a 0x19243308bf31516 0x17bc24d80c10c8e 0x241c2dc866d096e) (w 0x34407e817f0cf2 0x206a079c697102a 0x30424d86490436 0x5fc33c84b70bde)) (q (w 0x2fca0cbc69701fa 0xe9c06081970c8e 0x241c33685b901e6 0x144437587008183) (w 0x2e62079c36f01a2 0x3040c788350a9a 0x205405c80f3121a 0x22d448385b90cda))) (q (q (w 0x86c15386da8173 0x2c8c1c5865710d6 0x4419c83d115aa 0x22d407e80b91192) (w 0x205447b86790082 0x2e52020c0910072 0x30642fe863b175e 0x19d449889df19ca)) (q (w 0x33644c4409183fa 0x1c3c2688c7b02fe 0x218447b894301ee 0x2e641a8041038a) (w 0x30621e820f0b55 0xebc39e893107f1 0x39407e88b51bbe 0xa9424280ac832f))))) (q (q (q (q (w 0x71416a824308b6 0x6d4056c4b908be 0x6a6040817f0252 0x65c0b583eb0082) (w 0x86601c88150172 0x1bac48681c51b9d 0x186c09f817f0562 0x86419d88b5075e)) (q (w 0x63c02080d1032e 0x4fe01c88150172 0x78c0da82d50125 0x7140d48d25100a) (w 0x5ac1f580390102 0x2e602083410172 0xdbc05c413f827e 0x23dc01c8815027e))) (q (q (w 0xfdc07d817e8173 0xf440ae83d5043e 0x10ec10f413f8512 0xd4438f82c31372) (w 0x1ce45fd83a50a8a 0x4fc20289d104f2 0x71413b82430126 0x19e400888610102)) (q (w 0xe41a180630512 0x23dc05c88c90082 0x10658a88348073 0x18bc3158df70389) (w 0x14ac18b80408173 0x4fe4a2842c8083 0x25820aec3c31069 0x18aa0bfc3430102)))) (q (q (q (w 0xb3c25b81978be6 0xf346b589dd0c2a 0x3f43408a4d1a22 0x6320d4c4350872) (w 0xf1438b894504ba 0x14444a387d10f8e 0x236c4af80d111d6 0x20943fa866b1212)) (q (w 0x1a2c0f5833901fa 0x27c486837d121e 0x241c008849f102a 0x23240d4852b0872) (w 0x1c020c6c8610072 0x31c04085b90a22 0x241c0c68abb0252 0x3f4487866b0872))) (q (q (w 0x24341be81eb0672 0x127c40a8039013e 0x251a0c6c8c90022 0x13cc2958bcd074e) (w 0x24340f5818d09de 0x243c3358011013e 0x205407e86810072 0x155a0c6c8c9093e)) (q (w 0x257c0bf85eb018e 0xe4487890502ce 0x63445a88c90022 0x3ec21d84ef001a) (w 0x20d44dc831682cf 0xe448780290b8e 0x13bc03888c90022 0x241a0d4c0fb0876))))))) (q (q (q (q (q (q (w 0x30840b382198b82 0x34038843b0352 0x3dc2fa8dbe82cf 0x170441a8017184e) (w 0x1cc57284390cfa 0x23240088039121e 0x257c14141a982ce 0x18c049421d906a)) (q (w 0x8741e18a350686 0xf45e489051316 0x3c03c84570856 0x23240088039121e) (w 0x241c0b3818d116a 0x20461042598352 0x262c020890d12de 0xf0c014835b120a))) (q (q (w 0x22d401c890f02d6 0x241c4648011031a 0x34942778b6b0352 0x9643d888830c82) (w 0x1084439425b82ce 0x11f42288065120a 0x5fc18b84b71372 0x1904326825b106a)) (q (w 0x34943d884ef1106 0x440c688b504b2 0x6a448381671192 0x96e0638dac84b3) (w 0x25c43a780230055 0x96c10e83c31442 0x744013822d00ca 0x7142e381fd120a)))) (q (q (q (w 0x22d401c890f0b66 0x241c4648011031a 0x4b4510402b8352 0xc4c60781b8825b) (w 0xd0c031824303ea 0xb742da8569025a 0xf74091425d8022 0x79c4b88d25018e)) (q (w 0x90c04981f50392 0x9e6008834300c6 0x17a422381770c49 0x159c0f5826f0382) (w 0x16e4438812d0d0e 0x19ac12e890504f2 0x63445a8039121e 0x6a448388c90022))) (q (q (w 0x97601582590862 0x15a40f5826f1209 0x21c409686870ace 0x974040844b0b72) (w 0x22d401c890f0cd6 0x241c4648011031a 0xac12c84310352 0x275c5cd8b7c825b)) (q (w 0x24340f584f10082 0x44224826f0c82 0x3dc0bf81fd0b72 0x243c09683c3106a) (w 0x6a448388c90072 0x112c032818d116a 0x1ec4268802b04b2 0x7ba0f5c16700f2))))) (q (q (q (q (w 0x27745be825d8ee6 0x1e40f5864d0bea 0x9640d4801110c2 0x20d407b817f0056) (w 0xe4487812d0786 0x7ae464818d116a 0x17a464481770c4d 0x355440a82410382)) (q (w 0x21840f5821d018e 0xac12c81670022 0x20d407b817f0b72 0xe4487812d0786) (w 0x6a4483818d116a 0x19410e402b9192 0x744013825b045a 0x16e40fe802b120a))) (q (q (w 0xf0c41a80f702fe 0x22d40d48907025a 0x4401c890f031a 0x279a013c8f71192) (w 0xcec015ce3f041a 0x3f448285bb1316 0xcec07e802a825b 0x90c176841e8057)) (q (w 0x6e20b3c33b0836 0x7140b381f51b2e 0xcec093802b120e 0x1edc4ef80fd10c2) (w 0x19ac47b812d0d0e 0x243c01386e9120a 0x255c3fa402b8072 0x205415a81a3076e)))) (q (q (q (w 0x4a4063890b02cf 0x9c01c890f024e 0x14ac37d83aa82ef 0x35540218c31084a) (w 0x18e417088150af2 0x31045d5890b0f8a 0x1c1448488db018e 0x25143dc878d0f82)) (q (w 0x1ba433586870f6e 0x74401c890f004e 0xe40b3890e82ff 0x3444854167804e) (w 0x5fc0918167031b 0x1c143b180fd0056 0x23dc09686870f82 0x9c37489050cd6))) (q (q (w 0x33d2015c039121e 0x82c20d412d85b6 0x38406c88f70f62 0x5fe19a8b6105ce) (w 0x5f4051c35b0145 0xdcc57d8ac3065a 0x36447b87b10d02 0x34ac093812901c2)) (q (w 0xe4015833505ce 0x10040518afa8057 0xdcc43681270436 0x218419a88750036) (w 0x28e340802b0072 0x255c3fa88f50051 0x1a1c40a87c10ec6 0x1cc48385b9083a)))))) (q (q (q (q (q (w 0xedc374866b10c2 0x9c01c890f106a 0x2772051c02b0146 0x14ac68884ef015a) (w 0x52c1b781b51baa 0xedc37483eb10c2 0x9c01c890f106a 0x262423440ad8316)) (q (w 0x205406b8d5501ba 0x49c09480c7015a 0x2184051833b02fe 0x12dc38f40a38d02) (w 0x16e448385cb180e 0x109c2e38a26815b 0x17d427d871f02fb 0x3f401586810146))) (q (q (w 0xdbc472402b91ee 0x2052051c18b056a 0x2cc624417f99ea 0x10441af818b0562) (w 0xe5c1b7844704f6 0x3554292881504de 0x216c0628509018e 0x1ba443089890282)) (q (w 0xac45a890f004e 0x133c08384ef0b66 0x17d4328864d0c96 0xc5c0b584fb0832) (w 0x31647b803902fa 0x16e406281e71b29 0x13bc2fa8439120e 0x5ac27d83170832)))) (q (q (q (w 0x31647b817d0b66 0x24c3458e430681 0x33842ef8621121a 0xc742dc81e70b0a) (w 0x116c4be84c5120e 0x1ba4203842b099e 0x243c01588b50762 0xe447b85b3004e)) (q (w 0x390c42d41a9818a 0x177c48685050d16 0x364c2c28ce109e2 0x133c0138039121e) (w 0x7066ed8814836b 0xd841b786610bd2 0xb7438e8a8f121a 0xc740da81c9012e))) (q (q (w 0x115c22d8989098a 0x22d41d886e910c2 0x16cc013890f0056 0x16e40d480c50072) (w 0x23dc267897d120e 0xd841b781c0836b 0x70638e8a8f121a 0x63c18e88f51029)) (q (w 0xb7401481c103d7 0x72404b857d0afe 0x243c1d886e910c2 0x20d447b80270072) (w 0x20d443081ea8383 0x2434178843283d7 0x107c278839709fe 0x353c09d86510cb6))))) (q (q (q (q (w 0xe44878d55027a 0x262421d84cf004e 0x205210ec8f710c2 0x111c0f5821d081e) (w 0x243c1d886e90052 0x20d447b80270072 0x37c1a240298382 0xd0409381290126)) (q (w 0x16e40da81c10052 0xfac267897d120e 0x16cc01588b5004e 0x6a406288f702fa) (w 0x27740568108818b 0x21840be80c50e3e 0x277471440ad91ee 0xe5a062c8610e3e))) (q (q (w 0x2ddc48681fd0382 0x14ac02083170c9a 0xec4277845709e6 0x22d433580ad0d0e) (w 0x243c01386e90056 0x133c4be89070072 0x23dc2e3817d018a 0xa41a080928083)) (q (w 0x10c4438842b0382 0x133c4be89070762 0x1a1c2e3817d018a 0x1fc415886e90cd6) (w 0x22d447b804103d6 0x20d401c890f0056 0xd02014c0ad004e 0x364c67080930942)))) (q (q (q (w 0x10c443887c10ea2 0x133c4be89070762 0x1a1c2e3817d018a 0x1fc415886e90cd6) (w 0x22d447b804103d6 0x20d401c890f0056 0xa601480ad004e 0x25c4cd80cd05f9)) (q (w 0x1fc414580290392 0x1d44484883503d6 0x1edc4ef87c10e0a 0xec4020843110e2) (w 0x314267897d120e 0x1a1c47b85c702fa 0x243c374866b015a 0xac45a80270072))) (q (q (w 0x72416580968053 0x504622885a8213 0x24342ef89890d16 0x364c1cb85830856) (w 0x17d4320864d0212 0x10c4438802902d6 0x133c4be89070082 0x21842e3817d018a)) (q (w 0x24cc3e088f70762 0x19ac05686870f72 0x9c374802b116a 0x1c92014c039121e) (w 0xc4416d81fd0682 0x50c3a8890708f6 0x3840f686870f82 0x1ba4335830b0cca)))))))) (q (q (q (q (q (w 0x9c01c890f0762 0x3dc41a8d2501ca 0x234049404191ee 0x16146708621121a) (w 0x241c18e85b903ce 0x115c22d8439098a 0xec4374866b0856 0x3940138039121e)) (q (w 0x16cc47b80f71a4a 0xac45a80290082 0xd841a083008053 0x20d418e8be900e6) (w 0x3dc2958db5007a 0x2e7423580e51a4a 0x115c06284cf12fa 0x301c21c84c5096e))) (q (q (w 0x243c2d985bb1316 0xac45a80270072 0xc42020c029120a 0x1d441d885e507c6) (w 0x126438f40738f82 0x3944be84ef099e 0x243c4dc845900e6 0x170421c80270072)) (q (w 0xac45a80410d0e 0x243c01386e90cd6 0x62c6ee40738072 0x78c1a0812b0602) (w 0x35540bf408d81c2 0x39c6a440ad818e 0x62c05188e50213 0x80407280ad0246)))) (q (q (q (w 0x236c16e82950092 0x1d443df83b11212 0x1edc4ef87c10e0a 0x19ac01588b50d0e) (w 0xe448780270dd2 0x2a42958b768147 0x241c051808d03fa 0xec4006802100e6)) (q (w 0xac45a80410d0e 0x243c01386e90cd6 0x140435f40738072 0xc240f8825104fa) (w 0x1fd4486819b0c3a 0x52c66b837706c2 0x48c0c5816711ca 0x1d8c42d80d905d6))) (q (q (w 0x1cc6928c5b0f82 0x1a1c3db89450762 0x19ac01588b50082 0x243c01386e90052) (w 0x7f410c408d8072 0x13bc610852b16ee 0xec4430808d1312 0xac45a80410d0e)) (q (w 0x9c37480290cd6 0x1cc6928039121e 0x2341108176811b 0x1f04382876307d6) (w 0x19ac01580410d0e 0x9c3748029120a 0x1cc6928039121e 0x26240e28c20811b))))) (q (q (q (q (w 0xa4430801502cf 0x9920b5c08d00e6 0x214c10280a301a6 0x62c47283f306c6) (w 0x7540b580ad0246 0x242416e8a430092 0x1c143a887630762 0x1a1c3db89450f82)) (q (w 0x19ac01588b50082 0x9c3748029120a 0x1cc6928039121e 0x3640b3402b811a) (w 0x2340158341024e 0xa443080731a4a 0x24cc4a282928053 0x1f043dc87b70ea2))) (q (q (w 0xa601488f68057 0x10607081e30601 0x9c01c86e9121d 0x7d40e4823e80e7) (w 0x28e0388028811b 0x1942dc8acd1929 0x20403f87f5057a 0x2b944838671004e)) (q (w 0x28c01480790f62 0x26da056c039121e 0x2aa44b4833506da 0x7d40828d8f07de) (w 0xc5c1178bb708e6 0x1d8c39589df128a 0x32943e087b7106a 0x19446d85b90d0e)))) (q (w 0x20403f87f5057a 0x2b944838671004e 0xbbc3408039121e 0x10c42688a8b0a56) (w 0x1ec405688b5156e 0x9e051802900f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,314474552710676099483480530992),(2,1491011),(3,100609676443681),(4,8818588628804915822788),(5,262462330939499567825362665476),(8,1581108),(9,119860593524869),(11,9798992004),(12,119860593524871),(13,127008962437172),(14,119860593524883),(15,139104194699489),(17,10920940888539839766533),(19,15034146944),(21,62642465764267981188646744037108670486),(24,95669055668283),(25,67),(28,2089184),(29,73753035317191151109456005),(31,42373645592950570606373965446938697750),(32,846777893941313576),(36,1396149973036736519),(38,139103322161217),(39,130868802688602808906743815),(40,7674638256168252833927),(44,125908444184628),(45,113260906021007),(47,15101247681),(49,12953460776),(52,402911936814960922834865905627892243546116),(54,15101075639),(55,9195020328),(57,1835137),(58,1753152),(59,9195003944),(61,9335178503470135394356),(62,828750302433910824),(64,1122344),(67,5152341175650583887257640564408470),(68,16912449588),(70,8560081958505124519973),(72,68626567915882336072864278090709655593),(73,8560118009300698333224),(75,125905154768936),(76,4203863351810606868990910415458149282041110558),(77,127008962355252),(79,139654956851383),(80,549710363109187388973622886534),(82,1013418780763029640),(84,933473892936837304670130462761),(87,631425893818114622011139702836),(88,628928551911639402836749172764),(91,1072164286016540534145626316841),(92,108207568655557588473913399),(94,9335083923479846879284),(95,1098979475155214388),(96,1071984270166253608),(97,8560329705974398378119),(98,8560298176378960445576),(106,139103590686934),(108,10000425012),(109,968361341596360756),(111,10537312308),(112,10000310324),(113,702643465285042229),(117,14020102025498287636531),(118,10671546500),(121,4612217500362384777245),(127,7748456757111532191891),(128,4503227309099011803410965543845940),(131,122060220391559),(132,144290691023950803611259265665017258754052),(134,139654889734273),(136,1040449720550473860),(150,11364000529476068024340),(151,1098981675520647220),(155,77075441242078467832651828),(156,9224385467181551575197),(157,7748474770410060284051),(159,1022632168923682732530775351318),(161,1099005318040682629),(163,1148541614467686593),(170,74357940935334443680751763),(171,126035239624317292520054804),(172,557139516531424126707732455557),(173,1108003718115483700),(174,1008893186472927287),(175,8486502191232848289833),(176,5111711971772292256281481385705525),(180,1753217),(182,68010157882999076662984851),(184,18933933461835283113755172354048807061197363834918961947131908),(188,69521425950584441463431209),(189,1032508790638470345880202813481),(190,15369609352),(192,57429880105953286979477646),(193,8302030241950000717958),(196,1787965339506745350),(198,11363649248705133223965),(203,1071971074282225837),(208,11363685274753373151252),(213,1013431975707648145),(214,114859316629765052390809620),(215,1335422),(219,74357350635029282178637959),(220,1612345298226036774),(221,1139538264174731440),(222,1612349146651205670),(223,15101313217),(225,8523053361275547402280),(226,1908776),(227,130857387671767),(233,13134550210374361489413),(235,3837377684773578096645),(236,980468157966578024442530897951),(237,14315123789751604518916),(238,95118829191208),(239,9408852905717812002978),(240,8560320669634796781608),(241,90718635196456),(242,123708817023133),(243,125905155432488),(244,95118829854772),(247,774709854475821097),(249,1044958821964054664),(253,93696104699460626541699079),(255,123709488111775),(256,8620910540316525224013882622099503),(259,100617059360808),(260,127005338427432),(261,100616522227752),(262,127005875298344),(263,127004801294376),(264,945882908765635709908103430191),(265,574474001627545014366379458692),(266,876598),(267,819750800901324841),(269,1035923583015108649),(271,1035927981531652230),(272,864792845494951977),(275,93089501958333012635713545),(276,8560118003803140194344),(280,14020102025499227299909),(281,1711437685778645052),(282,69827310379055),(283,93096623194273017586163732),(284,8523409190179820552351),(285,9408965508352879984802),(286,8560118009300832780328),(289,8560118009300832550952),(290,869295892279394343),(291,38388006918185803495940137),(292,1148541614467629239),(293,1769972931565568044),(295,557140423225622190197937340471),(297,11363649245956354228265),(298,123709488152735),(302,628943666140936430689460854825),(303,102266259734690),(305,11363464595622852960301),(307,940931148645387679154949308461),(308,8458074321168365905515481684746257),(310,4021840609816753848364),(313,105016045478050),(314,66800826099900788803485832),(315,140203303493808),(326,933445177628094913627862581301),(327,108203214755541699262930991),(330,11437553318590417379350),(331,51509978324425546537373816983709073412),(332,38690238328055114454442013),(334,140202833862860),(335,125908443119668),(338,113260906135695),(340,12282159236),(341,1387144423317872660),(342,140203236507863),(343,11363757335096324431892),(346,10804772892),(347,7084346957107567919145),(348,631425893006363291231953633332),(349,38690312196115444038819881),(351,117657744490548),(352,1108011415166705716),(354,11879702568),(355,93696104730988573517660181),(356,102266460979345),(358,11879686184),(361,127008022847654),(362,11879456808),(364,519972726879302066632230407426301267116063),(371,12282388532),(372,12550823988),(373,12013690932),(380,7221300427746963705813745826824212),(383,609140250887782074881311670324),(384,846777896022474804),(387,9002839868169239298100),(388,9002857882567748780084),(391,139103322087612),(392,1396149973036613654),(396,1396146124611698710),(400,9372085523859664797822),(402,855785096552431766),(406,9076653869361651695668),(408,1044958823239434373),(409,101717106917416),(410,12416639028),(411,8523409190180356915264),(413,12416639016),(414,4095636603756207259692),(415,519972726879294638690464212009996689719340),(416,12415565864),(417,12953526312),(419,163),(420,115457138711701986000478267),(421,11363433064927097757716),(422,130870721258093759498174490),(425,122060220784775),(426,93394205601230858849075253),(428,860288146155643045),(429,1144037465621373086),(430,1148553159809392795),(431,316951035850177090650483589140),(434,1130504672546816052),(441,7932928714642998607924),(444,6247244621162348395399592877989894),(447,14352044306644888641580),(448,1044935730005311528),(450,1067475722066116814),(452,139100906020916),(454,1044962122244219016),(456,1072091741169988442425332670500),(457,3568538480910622633302666605803879922495799302),(460,96718788498638893922623505),(461,139100905775156),(463,123315119551120690450546719),(464,9298023809294114586677),(473,4259929638539003874870168485508562734377451564),(476,1387190602873348146),(477,15436791927),(479,1753281),(480,999917327058370612),(483,1031427681042202664),(484,5152306513027436810056835399958687),(485,584378126589241337263638724748),(489,1035932929870848134),(492,1148522920622260386),(493,1148522919883980959),(496,631423777496845909927753269382),(499,14020390257524848025653),(507,127557107720365),(508,1396149973036736534),(509,1139511872741154868),(511,963875883843559485),(512,9076694401207132921908),(513,123709756670112),(516,37783285762968656699187229),(517,933445177628094913627862523957),(518,1032480683002375749970774368297),(520,316951035850177090650483458068),(521,32946918338680239438708780),(522,572025879401398364),(523,8782600306696940385536842815414313),(526,4685941404821157568541),(535,125358017388676),(537,515036253764817218455659315232),(544,123709488226439),(545,15638241320),(546,15638257704),(548,604184865318429929678664278057),(554,70126110189806989656260740),(558,15053020595190753755202),(560,127556637982760),(561,1445720905354747924),(562,32702415023542671729326757736682564768141433520132),(564,7932991765588678336552),(566,860287595594170409),(567,140204511649982),(568,13960265768),(570,77078282130749906077515828),(571,77078356178969067452121245),(574,134155788370125),(575,828762947488645252),(580,66800826302577616448790664),(581,7010591510957118341252),(583,80273543823400),(584,886400735498763035597200941135),(585,1139534414541717664),(587,7951590967785100356357357407158318),(590,7932928714642596012164),(591,118210453495965),(595,1396198901773951029),(597,140204712845519),(602,63143502423370873744854321813806620764),(609,140202833797267),(613,2576175536713955090868480648921148),(618,108313439338637),(626,9408821380522031284386),(631,122060220711062),(637,14430101663),(643,140203706245335),(655,2150170653798176453410861072367660),(666,101165808476295),(672,139103590645965),(679,572025879535616062),(680,118211393126535),(683,3800484172986658922516),(687,140203236532400),(694,15436906723),(709,421971238626495623837783361260723659489286),(715,767589927672524290240012599351),(716,1148544913673560226),(718,96718788228420167501340689),(719,108206203191135883687157798),(720,1108012517295775942),(721,9371959419221404950654),(722,17114603679),(727,13208364209366676987945),(731,76472786306872102081896584),(747,93696104915636158239940630),(753,4722929499896967241757),(755,1639378441399271468),(757,118208238616711),(762,1108005919286091926),(764,108314244595845),(769,4686035980413466705949),(774,14020097521895774584861),(776,114856106900799831186776093),(777,1107989974219931700),(778,1144045712428351662),(782,16980549684),(785,572025879132880958),(799,1139532214645030940),(817,138554908639285),(818,16443547700),(842,7261870196599025378302320429162534),(847,846777894947946533),(849,1144052860663316666),(857,1139514621251829812),(862,139104060407996),(866,139103590383803),(867,1711437685778645084),(872,14093889002892771967038),(873,13208422760010325221414),(879,140203706269886),(880,1144045712428294318),(887,316948317205951512382005288977),(889,19949305395189564647194628),(890,1787965337157812228),(891,1026940575633997924),(892,1751958533056086060),(894,1842008532686258180),(895,7748326147773932134452),(896,316950433342820333874147926036),(897,19647332212729983858376733),(898,3547445),(902,576519583088058406),(905,7932964723096904826934),(906,262470492037476332793191841836),(907,3547421),(916,1148555905367113890),(917,3547433),(918,1032478867289171909012273487901),(919,1139531663682060340),(920,1783483730447679532),(922,1842030525603495980),(927,6247591280041382783849506246402068),(930,1148557008570163414),(931,140202833797265),(932,5497706251896381431861),(934,3137847),(936,3547447),(937,1032518465439133596883513319444),(938,15532708014095745040434),(940,9408979010355668992052),(945,3547457),(946,15101313169),(947,76775497453693314849685697),(949,1387177408398270493),(950,968375087236645000),(951,2878011867357325082628),(952,127008023117957),(957,3416405),(961,864771401797632064),(962,1148557009174143191),(966,3416421),(969,38689463443199680277897233),(971,129757741850800),(976,59153161088741666315560494115192160292),(982,15237560108916392214578),(997,881506399244266231986032812052),(1001,11843381719550726250558),(1002,38689980127679628446138400),(1010,126034354072493372836585513),(1016,4685941404820822032415),(1025,11806488233050628382752),(1026,101165808263220),(1028,9335065932723656384674),(1032,15503990919),(1038,855785096552194183),(1042,106115221340305),(1044,1013431975707664541),(1047,1148557009711014095),(1057,9408974512256620175567),(1059,4722834890219932000276),(1060,1013428127350055047),(1062,1134992872366907445),(1066,51177427936563469212387987541813526534),(1068,8080498149338322731155),(1069,118207835955252),(1071,968375085693034548),(1073,4685941404821627338783),(1074,936845490254913676),(1075,38689463443202429996490781),(1077,85771907293237),(1079,15369609392),(1080,113945095885355379990126633),(1082,125906363392052),(1083,940942028977764200924332826669),(1085,864795044049289269),(1094,628947897897719350260078379060),(1095,1108009218089869462),(1103,1139511871801630772),(1106,139102986395700),(1107,7261734055537343684592722969944162),(1109,7084369467407647014965),(1112,7932955736241568268447),(1117,9371981943267929989173),(1118,114852675792889671651434541),(1128,1139514613868953628),(1132,1044960471164297352),(1134,126459138875433),(1137,96718788498638895332106272),(1138,38689980127679628580454432),(1139,8191075032088930598975),(1140,1067480670338154694),(1141,14020102025499227103261),(1142,316951037805730126345328132127),(1144,1035953268285317136),(1146,7932996257091933094033),(1151,8302030241949530955840),(1157,93091014645392451370721300),(1161,127008694264004),(1168,1148548761763111062),(1173,96718788228420168440864797),(1175,115457138711705834291126303),(1176,3383607),(1177,3416445),(1178,140203706269907),(1179,544759509646406076895413289100),(1180,4686036001306804994089),(1184,1013428127551504567),(1186,3383679),(1188,10134519838),(1189,123709488226454),(1191,139104798736604),(1192,1013411081899655304),(1193,968380035106070664),(1194,108203214782563847118823494),(1195,96718788228421267012968465),(1196,70125741286450712454168640),(1197,16980385985),(1198,933483866832999959601661534249),(1200,6789077433840306552862),(1201,15101313244),(1203,2596440602763943589763812707000349),(1204,14093884496543291547710),(1205,9408879931163128643743),(1209,127558449922193),(1211,8338793068524560891944),(1213,631425893670504636228209975458),(1214,127008023134358),(1216,1148557009576886460),(1218,115457138711704185023766583),(1219,1148541614467235975),(1220,968383332164452484),(1221,126459139850345),(1222,127558449938568),(1223,828750302903599156),(1228,15101296800),(1229,1387138925356941332),(1234,10805813312),(1236,9335115471769801638038),(1244,127557107761288),(1246,3416373),(1247,127008962781399),(1253,139103322202327),(1255,13909308957866978517030),(1257,3449209),(1260,631425893670432554441829171358),(1262,981902929958592674),(1263,3383655),(1265,1139541563179573456),(1268,1139534415481462938),(1270,139103322226893),(1275,1071984268623323333),(1277,139104060407987),(1278,75566055071188231870718099),(1282,8154032906458754457660),(1285,15101296797),(1286,316951036920110767672687640608),(1288,87970997764241),(1291,314474552304843223513463930918),(1292,8523395679379461947524),(1293,11437553318590417354790),(1294,38388006873149807692054560),(1295,11806488200064943783967),(1296,11437445230550093045801),(1297,828750302903599237),(1300,316950433490340225675640061988),(1301,4686036001856426614844),(1303,487326224818734696106135890901865453117541),(1305,316951037953259041289128001574),(1306,31435871794157193626296361),(1310,1144032512986611838),(1311,1139531116677685405),(1312,11437512784544503603238),(1313,11437553318590417379366),(1315,4722861935460082040873),(1316,1148538315932745878),(1317,115461676615252667590754366),(1320,16980385949),(1323,1108009217821139103),(1324,130857387729111),(1325,316932297389292598356305248276),(1326,130857454665901),(1327,9298230997419579539653),(1329,316950433490412286019061121056),(1332,1144014365272825887),(1334,139103590686896),(1338,17047142519),(1343,1108003719926767639),(1344,87971467542661),(1345,1878071421746716701),(1346,1044958819682156677),(1347,7674566190327676371077),(1348,3456759802610970310560007358970267057571020804),(1349,122060220809399),(1350,93696104744499372399837215),(1352,1035953269224841246),(1354,1135033565236396137),(1356,7084252354570109820981),(1358,1013431975908450337),(1359,8302025743298779676831),(1360,8302025743298712887456),(1362,14362787959),(1363,130857454641328),(1366,2150128559605231334346751075393563),(1368,108505778332911723763974206),(1369,9408852905719624155286),(1371,118210789040275),(1378,314470321470415540720478142508),(1379,127558449922184),(1380,123709957996637),(1381,127008962699430),(1384,11806488200064943972400),(1385,1013422629388877957),(1388,139103322087584),(1389,77077802695561171212624034),(1392,1013428127618302111),(1393,38388006873149807557607455),(1394,15503909011),(1395,123709488226464),(1396,1013430327111319709),(1397,101165808459909),(1400,101165808402565),(1403,1044962122244219013),(1406,38388006873149807557795872),(1409,140204511650014),(1411,122060220211335),(1417,1148541614467629206),(1418,4686036001856560750623),(1419,134155922612429),(1420,9371810785588952809630),(1427,8302034753246812422172),(1428,140203236532443),(1429,140203236565158),(1430,1148541614467727510),(1434,14020097521897586565180),(1438,127008694124680),(1439,8560302678328783331490),(1443,63477898218318878034925729630801870886),(1444,284377893893036945809181798646465561298794058120052742),(1445,115457138711705835902189630),(1447,9297978754048064987190),(1448,9408947485158747242658),(1449,9298194926832661831741),(1450,1148555360443547711),(1453,1035953270835454006),(1457,139103322169537),(1461,138003139313814),(1462,13208332683068297371689),(1463,125909182636167),(1464,15101296785),(1465,17047404663),(1466,1148557008100319422),(1468,1148539963052490914),(1470,15369609380),(1471,139104194724045),(1472,886400735277397602011667947561),(1474,981897982156210240),(1476,1144034165945630846),(1478,115457138711701986000461855),(1479,38690312250158638896160815),(1481,14020102025497213935675),(1483,115457138711704186634248239),(1487,122060220588179),(1488,96718788507646093580116000),(1489,933445176853336168330711982121),(1492,139103724937380),(1493,11363649242107862130708),(1496,1148545463832150192),(1497,13134568226422474448964),(1501,17047535735),(1502,140203236540631),(1504,9408974489713611079710),(1505,76774722528260949912895504),(1506,11437445232199360462895),(1507,999917325514866823),(1508,108312969494662),(1515,118203875909655),(1517,13135104154777997049892),(1518,9408884439714182652111),(1522,68010157747890537482051728),(1527,119861130412236),(1529,118211594346631),(1530,15503843494),(1533,9408839394919600980130),(1534,31133566412661804285370376),(1535,97021019962581091720347710),(1536,1387144422915194909),(1539,127008023117960),(1540,9408852908469007302810),(1544,115457138711704186097508407),(1548,108202698242201285109932073),(1551,127008492937366),(1552,1044960471164190852),(1553,552159947833511747395621675046),(1554,123705862897680),(1555,127557309087877),(1556,1044960471835836614),(1557,89464348038150891925479460),(1558,1396198901773951014),(1560,122060220588167),(1563,115457138711705835902189662),(1564,1013411083510341768),(1566,2941249),(1568,11363487112520941248532),(1569,1387190602537803812),(1570,114852675792889672121196597),(1583,140204712960220),(1584,139105000005852),(1587,1148548761964232863),(1588,1108009217821393055),(1590,125358687723561),(1591,13135149190774405242948),(1595,828750302903672965),(1597,116009349562505),(1600,138551351058559),(1602,101165808386183),(1603,631425288912419899384035377314),(1607,129757943177392),(1608,123709823836367),(1609,15101313184),(1610,10920936392637465042952),(1611,13909417057452846129197),(1612,981889732597473426),(1615,1139538264174674096),(1616,140202632143007),(1617,15369773189),(1618,4685941404820822024209),(1621,135255434215631),(1622,1148545463832297679),(1626,96718788228421267818274845),(1627,140202833797280),(1630,1013430876867518624),(1631,1148557008301646014),(1633,140202833731774),(1636,1013430876867133599),(1637,869295344135094420),(1638,1108003719927685270),(1639,302093036513242585241462652948),(1640,123709823385745),(1642,14093884498192558989367),(1652,1013431975707672733),(1653,1026944424730042468),(1656,126035018231857714196570165),(1658,11363487112521276694548),(1660,1044953324808372359),(1665,123709487833223),(1671,9076622340864584368191),(1672,1108007568822427798),(1673,981897982156128310),(1674,7600927857562304512143),(1675,1013411081765437588),(1677,7932955736241568268438),(1681,122060220711095),(1687,140203236565207),(1688,1144038015309430814),(1691,9261373532570748764310),(1702,1139537164662710374),(1708,123705863176220),(1711,981897982155915292),(1714,123705862881296),(1715,1144040764491153513),(1719,940927521867928835267089571890),(1720,9076843046387410395302),(1722,1062963875161702575),(1727,1013431426018943123),(1729,77078356160953570572337314),(1733,11474338740137988890665),(1735,968375087236694163),(1736,4828285576670432177932011346524413708424331270),(1740,609126650177158998776142250116),(1741,1035927981732978822),(1742,309517049787010571166598676524),(1744,129757943013552),(1746,7932955736241568268423),(1747,77078356160945324436144182),(1748,1144000075715223573),(1755,9408979018605227597986),(1757,15101190303),(1761,860284847150874779),(1762,77078356160943122526535734),(1764,6161955648646058254365),(1766,9335065932723052347456),(1768,9039904516195933970589),(1769,1044960472708284614),(1771,1044962122311065735),(1772,557140121105158535093331165341),(1775,1387144423049437213),(1776,11363757328498919055401),(1777,1004404982089474194),(1789,1035913683047718933),(1790,7084410015749359648926),(1792,126458870439977),(1804,1387141674538803220),(1807,628947897159989211547749826710),(1809,1139541561568633005),(1815,139103321989303),(1817,1035953271506542656),(1819,11806713414131508543543),(1820,96718788507646094452588591),(1823,127008023134391),(1830,8781690632659889864870),(1836,140203236565127),(1838,968374535534575763),(1842,1004372544281444414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x363c19482a30435 0x9a014c2ef0206 0x8a2013c8f700e6 0x90a039c0931b36) (w 0x28e192832b06b2 0x2392056c36b1c31 0x28c114410382e6 0xed43008b4a8147)) (q (w 0x30dc147851e820b 0x15a456286cd12aa 0x2ba0b3c68b0ce2 0x360a057c61d0d2e) (w 0x145c51f89d91ba2 0x2a2a0b5c6790a8a 0x11520bbc545099e 0x29245fd80530bda))) (q (q (w 0x344c480190a8a 0x5fe30c8617002a 0x3060e286070181 0x66e22282091ae1) (w 0x1a520d4c1c51b41 0x277c3e0875103fa 0x7400b41b58f6e 0x144c009c0130032)) (q (w 0x12ac4b1801d8a32 0x5a401381c18a76 0x252c1988a3c83ab 0x278c15086150dc2) (w 0x26fc2e38a6d1396 0x1ba40b480270982 0x10041e041eb83aa 0x1894162861483db)))) (q (q (q (w 0x18aa0d4c1c50352 0x7c630a8e23056e 0x29a460c8c3d07d9 0x2b4c19a84311182) (w 0xd4016803706ca 0xde3ff82bd011e 0x10a44c48a3d1351 0x216c35b8037091a)) (q (w 0x95c43d81450c3a 0x29445b881f1049a 0xc840c583eb068e 0x258c29e8841123e) (w 0x17bc0d4830f06c2 0x130464889cb1712 0x15a46b3802702d2 0x1ba40f58917123e))) (q (q (w 0x28d4080403783aa 0x43c08988c114d2 0x30a40e28d311a46 0x7440485551296) (w 0x247c6b380370a32 0xc842608917068e 0x7540b486e903d6 0x44c4d44037804e)) (q (w 0x10e41c688e91ba6 0x130419080370b82 0x9c37481d503d6 0x165c0da403782d2) (w 0x1f043a883c310e2 0x2dc443d81f0811f 0x13040d484c114a2 0x32445c285ef061e))))) (q (q (q (q (w 0x75401381691396 0x3c43c141eb806e 0xe343b889a900a6 0x17bc26085c10872) (w 0x14e4e58c91170a 0x6f63358ab10379 0x8ac0a681cd1559 0x20c3cd872b0e2e)) (q (w 0x15a421883cb1832 0x2f24183414d83fa 0x43c08a80fb08a6 0x18744fd89a90226) (w 0x11740998150839b 0x1e6c03386fd0e2e 0x8404180cb09b6 0xf2c0a68c1917fa))) (q (q (w 0xac40e684311312 0x17f42ff8b7f0c56 0x22b41e181fd037a 0x2dc442d87ed02b6) (w 0x230c2b2818b0a56 0x11cc46a882d119e 0x15a4719894f06c2 0x6a42a088cb119a)) (q (w 0x1cbc14388d10982 0xe6c4528145068e 0x1a244b1853d061e 0x14c0f5861d0d6e) (w 0x324401b8b850bde 0x75401381691396 0x14e013816916c6 0xf0c6518a351195)))) (q (q (q (w 0x16e445687830202 0x3c4089810f105a 0x36ec23883531a46 0x2b9c4a585390982) (w 0x741a38809004e 0xdc0ea88d502d2 0x71a033c053004e 0x2332041c5390c12)) (q (w 0x74041803700ce 0x2d8c013816900a6 0x5a01bc169004e 0x1ca029cca316de) (w 0x149c0bb8d11022a 0x26245638bc90852 0x71423880810876 0x130c26086790a76))) (q (q (w 0x3f44534067834e 0x1cf445f80cb93be 0x24542b4890b0aae 0x207c33680d10d0a) (w 0x69c375891d0112 0x6bc03384c300a6 0x32dc29d89631902 0x5360138037021a)) (q (w 0x155c39e80cb1159 0x7441be80d105f6 0x130c02988cb0ad2 0x22b4218895c8197) (w 0x43c08980fd0202 0x14ec3db89df114e 0x232c2b48cb70982 0x4020a8c4c300a6)))))) (q (q (q (q (q (w 0x306408781130862 0x406260853b114e 0x43e07081b7002d 0x197436e8dfd0611) (w 0x2cb430786550c8e 0x44e33c853b1242 0x454188847516a9 0xc4034411581ca)) (q (w 0x3a40f4860f0392 0x1e0c49a811301ce 0x261c5968b13007e 0x1e3413481d3022a) (w 0x1e6c3ca87510e56 0x69c45681fd0202 0x20b43a387ed119e 0x43c46585690b4a))) (q (q (w 0x14c65b8d590196 0xf0429d86790986 0x356433680cb021e 0x53471988d3119a) (w 0x130c0d7805300ce 0x258c65b86791902 0x9c01b810d0a76 0x240437588c68063)) (q (w 0x2402018c0370062 0x297464386d90a76 0xd1c26085c10abe 0x19dc30380270dd6) (w 0xfe01b810d0062 0x2ec4034ca5d190d 0x14ec46340cb8c0e 0x13042e080cb0db2)))) (q (q (q (w 0x181c33b803f10a2 0xdc013810d0062 0x1b7434e80128063 0xfe33c853b1986) (w 0x17f407289351565 0x25740da83110862 0x1f043a8853b03fa 0x2a9c25880128203)) (q (w 0x2ca422280631762 0x174559410d8c0e 0x24d433b83e10b62 0x14ec58186530c0e) (w 0x43e25d819680bb 0x17602e843f0026 0xdc48186e51201 0x4561e18a208227))) (q (q (w 0x24a448e88bf107e 0x5de5738012829b 0xdc45f86e51181 0x2ba40f28012832f) (w 0x5a20d7c1b315ce 0x4a0b4c027196e 0x2b9c2018565090e 0x18c6478113036b)) (q (w 0x9c2608031038a 0x24746c58914836f 0x155c48f41bd829a 0x6f43728da9122e) (w 0x120448987670b8e 0x100c2b280130a36 0x44c0ff8ae7036a 0xdc03681970982))))) (q (q (q (q (w 0x5a40db8031004e 0x87c1fe823c806f 0xfdc13e817f007e 0xd1c2cc853b17f6) (w 0x18b43078277191e 0x44e0e284c100c6 0x9c01881b3006d 0x5a018c0310022)) (q (w 0xbbc01bc06f00ee 0x3bc06c82fe82d3 0x82c085837281df 0x2bc009410b8666) (w 0xebc1018392815f 0x5fe3368031151a 0x20620cbc33b0ed9 0xd0402c41b79a9a))) (q (q (w 0x17c400e86bc837b 0xd5c4f441c78956 0x71c307801304be 0x32fc3c284ab061e) (w 0x1b7434e8bee838f 0x369c15c41cd9986 0x7561a38679117e 0x3024307835d07c9)) (q (w 0x14ec26785150a0e 0x133c09c41e58cf2 0x64c47241e98d3a 0x7c60d28a2283d7) (w 0x12ac0b584770025 0x720b5c6790d2e 0x19c2b142038956 0x14ec4b182030982)))) (q (q (q (w 0x55a033c039068e 0x23da056c0ad04da 0x69c409415780ce 0xcec575847e840b) (w 0x812104c1a70102 0x11c448081f301e6 0x7142608081009a 0x142c14c42058776)) (q (w 0xa740d3855b1026 0x2b1c0be81f30842 0x1304018808108e2 0x16d447c87451202) (w 0x55c47d82050b66 0x55e03388c700ce 0x1aba0f6c1ed0491 0x19e40f642058a22))) (q (q (w 0x4a0f6c3470a76 0xd1c28d851509ca 0x81210cc53b12c6 0x816018881307fe) (w 0x116210dc1a7131d 0x13040268ac7145e 0x2040de88f9038a 0x231c34387b713be)) (q (w 0x19c1dd88fb0062 0x23e210ec1570072 0x19c47d85b5037a 0x86a033c157043a) (w 0x1ca0abc0810682 0x22e2030c22900c2 0x32da10dc66d0cde 0xe402f806d0226))))))) (q (q (q (q (q (q (w 0x7cc052406780ce 0x71404083430366 0x11842158110814b 0x83c21c84450102) (w 0x25ec4c041139596 0x7ce30386771b6e 0x2f74107c4bb0025 0x14ec58186530196)) (q (w 0xb34087421d9652 0x194c36c823b053a 0x181c33b820d0b52 0x282c409410f888a) (w 0x20cc0c88703070a 0xf6c3f983a70a7e 0xac416a86db0db2 0x157c0658a5d0c4a))) (q (q (w 0x22cc30386770982 0x111401c821d021e 0x874463834700ce 0x19c1a384450072) (w 0x32c08680388197 0x5540e140cb80ce 0x50c0cd8cad04be 0x26c04b8665162e)) (q (w 0x111433b86c30ad6 0x20bc05740c18182 0x3061a380c0815f 0x12ec52f808108b5) (w 0x2bc06088430026 0xd1c30384451652 0xe406580670cee 0x10c469b86dc815f)))) (q (q (q (w 0x175c4ae83a701ca 0x19e43e087511442 0x195421880908183 0x24633c84f109de) (w 0x7dc1fc8109082d 0x7ec0188a8d075e 0x32e33782dd0ea2 0x8844058c770fd5)) (q (w 0xba41758de28213 0x7f46168090821b 0x19bc1d784091032 0xafc34f822a8123) (w 0xcb419380f903ea 0x1eb207cc2e7066a 0xde20a1c2e5099a 0x1f0438282dd0722))) (q (q (w 0x55633780310d0e 0x2c0e780231335 0x28842eb81fd01ce 0x19bc0fd87050e56) (w 0x122a005c75105ba 0x34bc45b419b95e2 0x11f400941c39172 0x8ee00888ac843f)) (q (w 0x76a11fc0fd0c25 0x74c0b841db86fe 0x2db42b481b9139e 0x1ee43c681fd0b5e) (w 0x2a2a0b8c7b713be 0x14ec36e88bf0caa 0xe9c0dcc679197e 0x13448042418072))))) (q (q (q (q (w 0x90601c82410493 0x1d8c1fa8a9d0d59 0x9463dc89330f82 0x2cb423e80fd116d) (w 0x4c32a86530c86 0x14ec33c86dd0d3a 0x95e1d380391986 0x20e212cca8b1171)) (q (w 0x291a12dcb531052 0x13b412c84310ad2 0x19542fe860704ae 0x19e429d86dd0dbe) (w 0xe9c01c80af0062 0x109c303800884af 0x171c26081cd0dbe 0x73613881ee8013))) (q (q (w 0x2414e8b7d10de 0x2bc47c8ca30582 0x2633d8039074e 0x62c003817b1331) (w 0xc434387d50f72 0x157c2e0806882f7 0x1a6260860708de 0xd841b8872b01f1)) (q (w 0xeec343817b0f82 0x22cc33d800900d2 0xd1c018824104ae 0x2601c80af074e) (w 0x3e645f806d11a5 0x291c2b481471195 0x13b412c847d0862 0x194c32a869d0026)))) (q (q (q (w 0x1b742fe86070c86 0x19e429d817b8dbe 0x2bc018800900ea 0x261d380391986) (w 0xc41368ac90d51 0x96a0f7c4bb08e6 0xc412881ef0b5e 0x1edc4ef87b91266)) (q (w 0x31a441f41ef8976 0x1a2434e801303de 0x1b742fe86070caa 0x19e465f853b0dbe) (w 0xc433786871986 0xabc48041ef815e 0x9454480d503b6 0x8ac023863b11f2))) (q (q (w 0x7f44ae859b0b5e 0x17f430388fb192a 0x23f4419854318ce 0xebc1d483ad03de) (w 0x1d441868005074e 0x277c3e087050e56 0xc433786870f6e 0x14c4654047815e)) (q (w 0x1a7400981470986 0x330c29d86790dba 0x16bc0a388cc83b7 0x19bc34387b713be) (w 0x181c2fe80af0062 0x1b7434e80130dbe 0x330c03a853b0cf2 0x24023807503b6)))))) (q (q (q (q (q (w 0x87a004c3a70072 0x237432186530d3a 0x19e429d821d0dba 0x16cc66180af068e) (w 0x11c03488fa808f 0x11e05783470b72 0x51e33c853b16a1 0x5820edc04d00e9)) (q (w 0x310428d808b018e 0x63c00387f31026 0xdd41fa859d0316 0x1d8c38281db1202) (w 0x17c03a80af0062 0x2de42a18833053a 0x11c0048261028e 0x5861a383a70072))) (q (q (w 0xc434380690775 0x4dc1024069868e 0x3540e5826b1202 0x16bc0fe88f90456) (w 0x32844b585fd11f6 0xebc419854318ce 0x58449989df1166 0x1f043dc87b70e56)) (q (w 0x51c03a805f00d2 0xe4023800904c2 0x260578347074e 0x234a09bcbc1117d) (w 0x11b20a3c8bf07a2 0x37820b0cb2b1cb2 0x1d1c3fe41cb85ba 0x71c09b895703b7)))) (q (q (q (w 0x207a09bc3ef06c2 0x30040e081ef8432 0x26f44e986870c66 0x6e409b875d0ebe) (w 0xe400483470062 0x7b40ea4137815e 0x9241f58039026e 0x18c46b741378072)) (q (w 0x24cc4e986870c66 0xfbc3ae875f137a 0x7920dcc03106e2 0x33a401f817703d2) (w 0xfbc0c58007169e 0xc43e0876307e6 0xfe29d86a507d6 0x1b7c32a860704b1))) (q (q (w 0x79629d86790dba 0x1a1c0f682ad0435 0x6e4018853b007e 0xfe0048039026e) (w 0x130430385c114b9 0x1a1c03483bb07b2 0x1c1f9875f13a6 0x4dc0dc803f1166)) (q (w 0xe400483470062 0xfcc0c58cb6807f 0x19bc34387c10ec6 0xc40048039007e) (w 0x266428d829c80d3 0x13448083ff1926 0xfcc1f7818b00d2 0x19bc34387c10ec6))))) (q (q (q (q (w 0x2401883eb007e 0x2dd407c403f8072 0x1a60e081470a76 0x5ea07cc1ed0475) (w 0x19e405780311986 0xe401f80750a76 0x51e6ac8cb6826f 0x1a4018817b9506)) (q (w 0x86c1e888cc83d3 0x1a1c15682058cda 0x4dc07c81e90f72 0xfc03a853b0062) (w 0x1dac0a341378072 0x7044668011123a 0x4043e08705055a 0x2bc33780310d0e))) (q (q (w 0x1d429d8009026e 0x7ca004c039007e 0x34bc48a8bbd0c8a 0x2bc2dd85b3068e) (w 0x4060b088b6807f 0x22e429d8b9f00a5 0x2bc2dc88fb11ba 0x2b6a09bc0390012)) (q (w 0x4dc30381010982 0x2bc2dd85b3068e 0x40601c8009008e 0x237409bc4c300a5) (w 0x2405785b911f6 0x58447c41478072 0x4041868147043a 0x16cc2dd8039008e)))) (q (q (q (w 0x2605783470012 0x11e45f816b1015 0x18ec16f84230f41 0x7443c682530fca) (w 0x51e26f82fa8203 0x232a0b0c66103e5 0x51c3f2416b8022 0x51e1b881d1081a)) (q (w 0x16ec2c6803f0385 0x58447c403f815e 0xd1c01f88b31202 0xfe05785bb0b66) (w 0x22fa0b0c3711451 0x14c48a41c39b8a 0x70c29d81c1173e 0x24020e1c0390cf2))) (q (q (w 0xe40e188f901aa 0x7540c680468387 0x11e3e0870507d6 0xd841b781c703dd) (w 0x1f0438282b30202 0x1d6404441018f72 0x2bc1a380470202 0xe429d81c30012)) (q (w 0x19b40e0891c808f 0xe401880470d0e 0x2401c82b10abe 0x1d2023c0390492) (w 0x317a034c03900d2 0x247447d89110406 0x11c2dc85bb007e 0xfe01c80af00d2)))))))) (q (q (q (q (q (q (q (w 0xaf401c81c103b5 0x31ba023c009015e 0x277c0b880b90846 0x1ee43db88fb0f1a) (w 0x23e426386870abe 0x24043f980d518da 0xaf4159804711fa 0x2415886c30062)) (q (w 0xfc33780af0072 0x7040608088808f 0x1a1c02380750a76 0xe4018803f0cde) (w 0x2ca402e4069815e 0x1a202ec24d0c0e 0x2fec02e891d0b72 0x1d429d81c111a6))) (q (q (w 0xd1c01f830d008e 0xe400482b1015e 0x11e2f68796807f 0x1fda034c7470fd5) (w 0x1a40ef80470e8e 0xaf401c82b1068e 0x79205cc009015e 0xfc434383a70cda)) (q (w 0xdc4206875d0f72 0x62c05c803f0062 0x2bc4b1850b196e 0x1a40f680390a76) (w 0xe400480af057a 0x244402381de80d3 0x16e42dd821d1172 0x2bc1a380690b66)))) (q (q (q (w 0x1a601c80090562 0x86465b80911849 0x14ec00482bd007e 0x1a1c3e087510f6e) (w 0xe401880690cde 0x35942b04091815e 0x18ac25a84870a22 0x16c421f80130976)) (q (w 0x1b7c32987290546 0x181c5948b0300ba 0x1a1c3dc89330122 0xfc15883470062) (w 0x19e400480af057a 0x19bc18680390a76 0x1d1c3fc405d80d2 0x1742d985b9043a))) (q (q (w 0x2bc15e8039068e 0x122414e405d8012 0x1fc5b881b10eca 0x1743f984c70562) (w 0xe400480af057a 0x19b410281e480bb 0x1a1c0bd87b880d3 0xfc01880f900d2)) (q (w 0xfe01c805d00ea 0x14ec060801102a1 0x1a40df88cc80d3 0xfc33786870a76) (w 0x17403a80af0062 0xac42af403f8072 0x2fea034c0390012 0x16e446e88cd008e))))) (q (q (q (q (w 0x1d429d8069007e 0x24158803900ba 0x2a62004c0af068e 0x72c005403986e2) (w 0x174460882148017 0x4d401b403f8baa 0x2a0400b4047830a 0x68c508405d8bd6)) (q (w 0x2460fe8a4280d3 0xfc2057cd4d120d 0x12f400940b997fe 0x25145a540c18966) (w 0x223c325813881f3 0x32440094101899e 0x1f209ac9ed1396 0xdec398407d8362))) (q (q (w 0x17d4009413986d6 0x252c447801282a3 0x5ee1a3825e82e3 0x1ea0c6c3470d65) (w 0xd1c4ee407b868e 0x7061a38a188347 0x1cba0e1c3470471 0xd1c59f41c7868e)) (q (w 0x7561a38c7a8397 0x370a0edc34704e5 0xd1c6cc41df868e 0x7a61a382c883cb) (w 0x37620f6c34711e9 0xd1c20041ef868e 0x80e1a383c883e7 0x2022102c3470425)))) (q (q (q (w 0xd1c4c44213868e 0x43e1a3810e8433 0x272c0dd81a3193d 0x87e16e8baa843b) (w 0xb7406480cf052d 0x17e40f385868193 0x2e7c00b86470cb2 0x1a0429c8353199a)) (q (w 0x972067c33b01fa 0x171c0be8b7d00f2 0x3f40438e3e83cf 0xda043c4390cfa) (w 0x8e6094812501ae 0x906257843508e1 0x92607480e70de9 0x1d446c880e90629))) (q (q (w 0xb743398b350fa2 0x30a2126c371075e 0x170422f85a1095e 0x7b60f684f284a3) (w 0x94e45c82471239 0x83419581690145 0x5a619d867f088a 0xa62023c0470245)) (q (w 0x6040cd42578a22 0xce41e78ccb1a2a 0x84442a418181ea 0x9664ad88c68337) (w 0x2e341de816f0699 0x1f04018836b05be 0x1a2c33587b7128a 0x96612c890082df)))))) (q (q (q (q (q (w 0x3ae01880eb05ed 0x247a12dc0091181 0x24494425d8012 0x986004884084bf) (w 0x243a132c00911a9 0x68407542698012 0x30c00b40eb86f6 0x261408182c68187)) (q (w 0x1f043a883b1052a 0xc434387b7128a 0x98c56841038cd6 0x40c15741a186da) (w 0x2452131c3710d16 0x2062135c9051c5e 0xbda136c91d015e 0x23da137c2df06d2))) (q (q (w 0x2448b425984b2 0x9ce29e8c9284e3 0x2d1a13bc0091205 0xc430081f9046a) (w 0x12420fcc5b90cda 0x30441d986d10c6a 0x208211ac3b1007e 0x1c1407542798012)) (q (w 0x3ae3dc89330f82 0x2eca0b3c1671195 0x231a13dc2310bc2 0xcdc466405f80be) (w 0x66a13ec5b90b76 0x2b20cdc66b06e2 0x1c143dc803101d6 0x2df40b840ad8f82)))) (q (q (q (w 0x24cc0d6841281d7 0x143426d852f137a 0x2b8c05c875d08f2 0x19ac0188a1f14c6) (w 0x51a05cc3b70d16 0x1a1c3e087b90e0a 0x255a0a3c0310b76 0x2a1415441ad876e)) (q (w 0x2041c080a3004e 0x16cc106c67f041a 0x108412b42818676 0x20456389771032) (w 0x241c2b68209014a 0xc342d980310502 0x5a465182a88507 0x22ec0094285804e))) (q (q (w 0x3f40678681111e 0x241c12e88fb0d86 0x33e2d98283050a 0x13040b885ef0351) (w 0x241c07e86810396 0xa0400488fb123a 0x8ca067c0cf0b66 0x15cc26c87550f9a)) (q (w 0xd5417a82f70ae2 0xb7434583710762 0x22cc481805f0397 0x2453a802711f2) (w 0xa061c680268467 0x33c04085b30466 0x240402682588467 0x8cc1408259804e))))) (q (q (q (q (w 0xd7a119c0810b66 0x874068836f0562 0x23340e58a9504da 0x244410d88b9014a) (w 0x8cc483825d11f6 0x72e06785b30062 0x136c091824d1291 0x204c17b83b9034e)) (q (w 0xec42f180b506aa 0xb743458371002e 0x240c4088ca300be 0x2401388b304b2) (w 0xcc01880810226 0x44e0e580cf0ade 0x8720c1c18313f9 0xd7c48e82338562))) (q (q (w 0x20646fd836f04ae 0x5c4299864b0306 0x233407880130842 0x9040be8ac708b2) (w 0x13040528b6f00a6 0x23ec45c80310102 0x72c089890704ba 0x1162067c0cf0b66)) (q (w 0x58a089c437095a 0x5a0e5c0d7027a 0x3c407d803703e2 0x102c13b41f18472) (w 0x8e64598aa50d0e 0x3d426583b71065 0xcc08781691206 0x8e41b888fb11fa)))) (q (q (q (w 0x96402f80330062 0xe3207ac0cf004e 0x33d2087c4450102 0x1c14019841d0192) (w 0x1d441d8804905ba 0x32601886870f82 0xc3c0dd83611c6d 0x24bc53f83f882d3)) (q (w 0xc4634882d0786 0x22fc5b188ac8377 0x93608780f48473 0xedc1948a571071) (w 0xa0634080fd074e 0xa34136836f03d5 0x3f403e87f90502 0xc434380330676))) (q (q (w 0x9b20f5c0091776 0x7ac45c82630192 0xc434387c10e0a 0x245dd825d019e) (w 0x33c05288cc819f 0x33e01380f5049a 0x3d60d2834303e1 0x5420d2c58d019d)) (q (w 0x211a0a8c0f709f6 0x285a081c0310206 0x1a2c0188161011a 0x28ca046c37105ba) (w 0x1574667852b0b1e 0x23428584db09ae 0x20426081c50206 0xc47b82b1034e))))))) (q (q (q (q (q (q (w 0xeec01983710762 0x178c40982dd11f6 0x19c481868b0062 0x1cd2081c075034a) (w 0x218c1cf816f04ce 0x1a2c0198031076e 0x24cc3e0876306e2 0x63c57141618f72)) (q (w 0x30e440988330a22 0xdc447b80810412 0xcec0d280671206 0x19e03a81031166) (w 0x19c480804d11ed 0x584311404d80ea 0xdc43568479076e 0x24cc018868b188a))) (q (q (w 0x35c10c40678f72 0x13044558a8108e2 0x40e026881f034e 0x7144e58b7f1abd) (w 0x8d42fe810314a2 0x68406489451296 0xb7410087050ec6 0xa5407287bf13be)) (q (w 0x1edc01387c10ea2 0x6940048bbb0d0e 0x58602680cf0062 0x5be20e8a511015) (w 0x5bc415819f04e5 0x58445f804d116a 0x256424181a882c3 0x13040e2824108b6)))) (q (q (q (w 0x83c2b2416f8102 0x356431f81a195ce 0x5ba0d4c8c91396 0x2446488d31396) (w 0x33220f5c1a5009a 0x5840f541f18426 0x6864e581a082c3 0x9e40f5c51d034e)) (q (w 0x99412f82691bbe 0x1f04382816104b6 0x6940048bbb0d0e 0x33220b0c04d0062) (w 0x3cc285882b056a 0x41445a8a2b00ce 0x1f04382826306e2 0x2eec34387b7128a))) (q (q (w 0x33c01881a50012 0x110c2c14105809a 0x19342ef88cb0392 0x1b1c0eb899b0c82) (w 0x367412481890376 0x33c41b581390992 0x14bc07385951692 0xc5452080491696)) (q (w 0x1d4401983c3162a 0x1edc4a287c10e0a 0xb743dc893307ce 0x245dd8687192e) (w 0xc45c781a5009a 0x4040f740498d16 0x4e612a80f70a7a 0x20346ac8049105a))))) (q (q (q (q (w 0x41445688c91506 0x24cc0b083e7019e 0x245dd86870f72 0x12601881a5009a) (w 0x6e443b824903b1 0xebc0bf831511c6 0x24cc3c687630066 0xb745e283710f72)) (q (w 0xabc06980cd0ea2 0x2eec34387c10e0a 0x33601881a50012 0x3dc29e83a7008d) (w 0x69c0668261058e 0x377c1578279018e 0x12412d826504d2 0x1d4438280cf02c2))) (q (q (w 0x2eec01886870f82 0x11e0d2804d0012 0x2a5408180f100a5 0x13402381a5121a) (w 0x272c0d184708093 0x294440b84c102fa 0x16d40408049004e 0x3360268047019e)) (q (w 0xdbc0c780d10821 0x312066c031019a 0x205441a817d147e 0x952062c5b31316) (w 0x314528880103e2 0x11c0d280810092 0x1352024c2b5009a 0xac41e980b303c2)))) (q (q (q (w 0x4c1af816d17ca 0x2b1c06880f7033e 0x14c5b784c10482 0x243454a883f1176) (w 0x16cc00481a50062 0x2041b7814b009a 0x344119835e8167 0x16cc01880b3004e)) (q (w 0x334024836f009a 0x272c45a4049808e 0x2040be82411a26 0x69402488bf16b6) (w 0x2322024c047009a 0x9040be80131396 0x1244698e330102 0x126023804d034a))) (q (q (w 0x7b40b888bb11e1 0x138c273819109d2 0x130423884330aba 0xdc40268009034a) (w 0x14cc2ae40b3834e 0x5f405c80130316 0x2cc40b82410982 0xc158808d0a16)) (q (w 0x16cc0198081004e 0x33c2da83b106e2 0x164407c40b3809a 0x2cc65a89670eb6) (w 0x6940048bbb0062 0x2ce06783b106e2 0x2a44299817d0025 0x6942608cc9164e)))))) (q (q (q (q (q (w 0x142c0268cbd0102 0xad400182b1011a 0x20406785b30066 0x1a2c01885e3004e) (w 0xe02480470166 0x95c32581831015 0x3c4238842109e2 0x2dbc2608ac70a66)) (q (w 0x344c26788b500a6 0x2d6c040817d0482 0x69402680310006 0xe02480470b66) (w 0x130429988ff0ab9 0x256440688c9134a 0x204120817d0bc6 0x1a2c00188ad1c66))) (q (q (w 0x1340d280310092 0x4d2001c0470b66 0x9e412b825f003a 0x1084278864b0306) (w 0x2b1c2998a3d08e2 0x328c0298b6f0982 0x90400984cf04d2 0x9946b3808102fa)) (q (w 0xc402385b30006 0xe0268009034a 0xd0c1e182451481 0x2eec34387c10ea2) (w 0x20401881a50012 0x12607a804c808f 0x11c4a980a51069 0x11e02683430102)))) (q (q (q (w 0x2040498dc90485 0x18e03185b30686 0x2052046c95302b9 0x23402480a500c6) (w 0xd0c0238081014a 0x2941344047809a 0x22d2023c003008e 0xe0018047014a)) (q (w 0x374389821908d1 0x204093830d01ae 0xc3a023c0fd0676 0x207c0b8886306c2) (w 0x3f43408815101a 0x11c04081970316 0x2322024c04d0006 0x1074464888f02de))) (q (q (w 0x3f400481a50092 0x12602680030d02 0x4c404288bb02cd 0x25140a781530266) (w 0x1fb4239871713be 0x6c40b887d10f8e 0x2034464851111d6 0x124345803910c6)) (q (w 0x69400480330062 0x62c340830d042a 0x20409380c7032e 0x11c06780fd0676) (w 0x4b201cc04d0006 0xe9c3e083290e0a 0x25841b788e50d0e 0x62c0638039056a))))) (q (q (q (q (w 0xc40408197024e 0xcec0d280091776 0x13400180fd0d02 0x31c39f88e48073) (w 0xc40cb81270316 0xcec0d280091776 0x13400180fd0d02 0xc1048268808f)) (q (w 0xbbc01b80468093 0x1a1c3e087050006 0xc40d280091776 0x1f43ff403786de) (w 0xe9c472819304d2 0x9e41b780370652 0xc401c82650092 0xcec0d280091776))) (q (q (w 0x13400180fd0d02 0x81c37089f6806f 0x130405189b908b6 0x240d2808102e2) (w 0x1a0407e85b30676 0xdc013804d0006 0x6cc0408196806f 0x9c01b8003009a)) (q (w 0x15b4331865e8007 0x20340488818806f 0x98201cc0031016 0xacc71c40478196) (w 0x2154024c0030062 0x1360018c410066 0x42441582bd1949 0x96a031c003052a)))) (q (q (q (w 0x840318925008e 0x3c407b8751002e 0x49464287c101ca 0xc453a82210d0e) (w 0x52c00480030066 0x13a010c027034e 0x5d40b98d230862 0xfbc4b482230a56)) (q (w 0xda023c3b710c6 0xde00186a303ce 0xbbc268813b14a2 0x1c4540871315ca) (w 0x223c186800902e2 0x1a0407e81a70246 0x11a010c0270042 0x13417d87b7128a))) (q (q (w 0x18e418682150ec6 0x1a1c3e0870505ee 0x11e01880030cd6 0x954550820f0ab9) (w 0x1e4c3fe404f8a7a 0xc01888bf107e 0x2c1c29980190926 0x69c110812900d6)) (q (w 0x1341b080fb0882 0x10c019803f0336 0x25143b18c41002e 0x1a1c3e087050f6e) (w 0x37401880030cd6 0x9c01080c701ae 0x5241768d1a80c7 0x59415282d103be))))))))) (q (q (q (q (q (q (q (q (w 0x30404580ab00a2 0x20fc1db89570ffa 0x146c0d380030062 0x3ec340888f0032) (w 0x47400c84930882 0x18c340849d111e 0xfc0cd804d06c2 0x1d8c38289451882)) (q (w 0x19ac34387c10f6e 0x69c00180330062 0x9c2208043018e 0x35c06e801701f6) (w 0x1ac3ff40438042 0x88412d81290f26 0x69c00480030062 0x37400b80fb004e))) (q (q (w 0x10c130802101ae 0x167423187d480c7 0xc01882bd0322 0x6e41768d0e80d7) (w 0x14415282b103d2 0x1ffc2d1808b0156 0x31c12f837100d6 0x47402182610012)) (q (w 0x223c00c81a7093a 0x110407d80630d02 0x35c06e8017004e 0x6428d81a10042) (w 0x69c0318681111e 0x5c07d80270882 0x10e01080d701ba 0x40400c851b009d)))) (q (q (q (w 0x5c22080fb0086 0x69c01080d701ba 0x19c40f4021804e 0x1d8c4268049083a) (w 0xc433586870f82 0x2004541883e8087 0xfc3dc80210086 0x19ac34387b7128a)) (q (w 0x310c09240438062 0x255c0658d65039e 0xcc20e83b71016 0x1a1c3e087050ec6) (w 0x12601880030cd6 0x19ac40080c91055 0x124253880a80a3 0x884028841d076e))) (q (q (w 0x251401f87c10ea2 0xc33586870f6e 0x3f450840498062 0x1a04187817080a3) (w 0x89c023406381fa 0x31c031836107de 0x255c6b287df00a2 0x1c143b1841d076e)) (q (w 0xc33586870f82 0x8402480430062 0xc43774043804e 0x72407540478006) (w 0x31c48582fb106e 0x11c61287e100a2 0x3f4021880106de 0x1f0438280490d02))))) (q (q (q (q (w 0xc018866b0d0e 0x1aa021c021004e 0x2413c836f1b52 0x2eec03f8c06808f) (w 0x11c3ff85a301e6 0x230407e8681111e 0x9e41b7803110ce 0x36a2023c00904c2)) (q (w 0x2b640b840498012 0x3f434081b100a3 0xdbc01888671182 0x1ac3ff800904c2) (w 0xdbc023825f0092 0x24021826104f2 0x22fa021c021004e 0x70c01c80c901e6))) (q (q (w 0x9c02180210442 0x19ac34387c10ea2 0x22ea023c0310006 0x34448589150872) (w 0x142c2938b35103e 0x11c340888f009e 0x9540108009109a 0x9c021819f01ee)) (q (w 0x1ee449987c10e0a 0xc4001866b0d0e 0x431d8464808f 0x310467a88b9016a) (w 0x32400b804d0556 0xe402b80c706de 0x70c4a8812515e2 0x3dc01080330442)))) (q (q (q (w 0x10c12a8431033e 0x1c143a88763004e 0x251401f89df0f82 0xc33586870f6e) (w 0x75409140018062 0x2a2c07b8b9f033e 0x128c02d40398a7a 0x28464c81871162)) (q (w 0x27400e4049973e 0x1240ac80c104ea 0xe443580e3005e 0x2e7c545888f0cba) (w 0x8402380010d02 0x14f40cf80f704aa 0x492000c0270086 0xc4110825b0e92))) (q (q (w 0x19b45e140478006 0x27400e825f0e02 0x5642d182750a16 0x124017803d014e) (w 0x1974063886b01c6 0x2e7c5458039111e 0x9e41b780470d02 0x3dc0cf853d0002)) (q (w 0xc4010804304aa 0x162a000c0270012 0x211c4cd852b0692 0x49457880c70382) (w 0x288407280e7119a 0xb741e181fb062a 0x233c0198221115a 0x25143e087050ea2)))))) (q (q (q (q (q (w 0x235433586870f6e 0xc400180090002 0x5241ab832e8043 0x23fc27981630cba) (w 0x54220805700aa 0x26940918681111e 0x2b9401b402f81fa 0xbbc268813b02e2)) (q (w 0x1a044478009002e 0xbc03c803781fa 0x8407e812306c2 0x401389a5105a) (w 0x19741d08da4807b 0xbc49b84f304fe 0x223c00a805700aa 0x8407e81230d02))) (q (q (w 0x142c01389a5105a 0x234c345803d0d5a 0x19ac34387b91266 0xc4004800111aa) (w 0x3c0168936802b 0x1ab42858015006e 0x24cc469868b007a 0x235433586870f72)) (q (w 0x48c44780310012 0x20b4010868101fa 0x29440138001134a 0xbe4270400f804e) (w 0x232c264842103a2 0x10ec5b78bf308a6 0x1dec3e087050982 0x19ac34387b90f1a)))) (q (q (q (w 0xc004800111aa 0x47406380270062 0x26944168021093a 0x37406b80170002) (w 0x6a4469400f801e 0x4e4000814b001e 0x3e0008027134a 0x162c34983690e59)) (q (w 0x7ec18a815501ce 0x1ee401982dd0786 0x19ac34387c10ea2 0x1ee200ac0310006) (w 0x235433586871506 0x3c40680310012 0x1a0402840218002 0x84469802701fa))) (q (q (w 0x54456802d8002 0x233c00488d5105a 0xbe000800f101a 0x130461885b717e5) (w 0x223c220801900e2 0x8446980fd0d02 0x232a00cc0270002 0x1e742f382370f96)) (q (w 0x10e446681f90df2 0x1ee43c6842915a6 0x9bc3db894513be 0x1a1c3e087050696) (w 0x7400180310cd6 0x11cc01088d31296 0x22b407e868102e2 0x2354007880d002a))))) (q (q (q (q (w 0x9c00088cf0012 0x1a6c63088ca806f 0x5c72e81450ea6 0x1ee44a5801d006e) (w 0xc4001866b0d0e 0x34407e8681111e 0x9c01088d30032 0x20344168015115a)) (q (w 0x233c00488d5001e 0x2b94014403d8002 0x1a040018079002e 0xbc00c803d023e) (w 0x20344168015115a 0x233c00488d5001e 0x3c43540198002 0x444014403d8032))) (q (q (w 0x1a04001803701c6 0x20344168015115a 0x233c00488d5001e 0x46c01e80c70002) (w 0xb2014c019005e 0x22b400c80290232 0x2354467882d002a 0x4007880d0012)) (q (w 0x288405d88e6802b 0x2bc44668057002e 0x22b40e18951024a 0x1a1c3e087510442) (w 0x2400088d50cd6 0x3dc12a80310006 0x9c00a853d033e 0x2a1c04e8dcc8033)))) (q (q (q (w 0x12401a81590182 0x21ac46980170cba 0x845cf8a8b111e 0x14f400c86810072) (w 0x5412a80f7033e 0x60138001001e 0x126470f867d120d 0x2421d84ef08b2)) (q (w 0x3ec00185b90b66 0x69c0ca800f80e2 0x1c4094812710d6 0x94c48f401581f6) (w 0x241200cc0030b72 0x10e4010c4570856 0x16e42dd85b3120e 0x2372014c0010006))) (q (q (w 0xc2d98af700a6 0x49c07880170052 0x40018221002a 0x5c5728906805b) (w 0xc2dc802f80f2 0xaf438181b6806b 0x1fe400c818b076e 0x49441c891f1172)) (q (w 0x1e400b80f115ca 0xc2dc800900fe 0x8840168015006a 0x5a016c0010006) (w 0xba01bc07915ca 0x3dc0938125033e 0x88400a85b9005a 0x442016c0010006))))))) (q (q (q (q (q (q (w 0x16e401a89070052 0x40018221002a 0xe657b81108053 0xb741b7818f14b5) (w 0x640578819076e 0xc441c891f1172 0xe201ec0030b72 0xa401e8039806e)) (q (w 0x88400a85b30012 0xb406380010006 0x10e44dc81508053 0x16e42d989070cfa) (w 0xc2dc802f0006 0x84c4cc4015802a 0x67c12a81c30032 0x40048029002a))) (q (q (w 0xa00ac0030442 0x126470f40199c02 0x6421c8c1f08b2 0x16cc004800f006a) (w 0x16cc0388cf8801f 0xa60f388dc8033 0x240b880190072 0x3f434080030b66)) (q (w 0xa60148002805b 0xa401b84391371 0xb400781510032 0x3f434085b30012) (w 0x2322007c0150002 0x3c001800104fa 0x22d408a88348003 0x1d440018269120e)))) (q (q (q (w 0x29d401886870f82 0x2964217400f8012 0x387c1ad84a50aa2 0x19f400680fb0382) (w 0x7445ed400d8872 0xf0c0fa88370b5a 0x10ac07283f90632 0x94422b8e1f0842)) (q (w 0x1f043a880030b82 0x10e433e87b90f1a 0x3401b8ae5002e 0x22d401886870012) (w 0x243c004800f14ea 0x1844058400f8012 0x6bc0df852b1332 0x29d434387b91266))) (q (q (w 0x3c0d980310012 0x53400ac68b0002 0x29d434387c10ea2 0x2d8c00180090062) (w 0x96a00cc001001e 0x2494130891f0016 0x1c143a8814d0032 0x2453a86870f82)) (q (w 0x3c5b180310006 0x1dc4127400b8002 0x2b9400081bf1022 0x3c00580198982) (w 0xa400a82388053 0x56007800107d6 0x2c00a801904b5 0x2a0c40a400b801e))))) (q (q (q (q (w 0x27c3dc8031121a 0x1a1c0058001093e 0x3e01880091776 0x3c00ac06d0001) (w 0x2c00a80870016 0xc700800b8012 0x5c01b8020801f 0x3c5728439001a)) (q (w 0x2c2dd85b30012 0x204401c400d8006 0x14e40da8767001f 0x340d981bf0982) (w 0x4004800b0b66 0x61410189528017 0x5c22481410896 0x151c01d810709de))) (q (q (w 0x54400986410c9a 0x2400181e70b8e 0x13ec000819d01ee 0x2dc482400d8016) (w 0x1f0400688b5120e 0x1edc4ef87b90f1a 0x2453a80030d0e 0x87c48240158062)) (q (w 0x31c3e087050006 0x16fc000819d0246 0x3dc4be81d51372 0x19f40a8843915ca) (w 0x1a1c00a88b50016 0x7fc018800914ea 0x237200ac0010016 0x26e2006c003001a)))) (q (q (q (w 0x10e44be815103aa 0x16cc006867d15ca 0x602006c00b01ee 0x3400a8339104a) (w 0x2c07b819d09f6 0x2e12c80018002 0x8440a384db0159 0x28ac28787c10ec6)) (q (w 0x1a1c3db894506e2 0x2c018800316e6 0x2448183bf118e 0x734536400d8002) (w 0x23ec0138ca31752 0x342dc80011202 0x91c02f40158006 0x5401388b31206))) (q (q (w 0xc00685b90002 0x342dd88f90012 0x284200ac0010006 0x64440987f301ae) (w 0xcc05c818b031e 0xdc400489030b76 0xaa4005806d118e 0x15ac6eb8ca3002e)) (q (w 0x401388fb002a 0x342d980030b72 0x191c58b8bee8033 0x32ac06b80ff10b2) (w 0x328c00b82a90cfe 0x23ec00a856b1bae 0x16cc00185b9004e 0x400c8833001a)))))) (q (q (q (q (q (w 0xe644b987f28033 0x2a0c12b875d0842 0x16cc01880191026 0x9c03688c70016) (w 0x4001800d002a 0x400685bb11f2 0x14ac05440018006 0x41c486c48007)) (q (w 0x3600081bc8017 0x2e84401833f19a9 0x2d3c50240158d16 0x86000829e8033) (w 0x8f411481db1039 0x110c000820b0666 0xb600083408053 0xbe00b807700e5))) (q (q (w 0x16e434380030c45 0x16e461540038762 0x7f461180a8806b 0xc4a01bc3b10b72) (w 0xe631c86d30d92 0x2b445f783610395 0x69c0fa822517ea 0x85c14d862c8077)) (q (w 0x1824258881117ea 0x10e0008308807b 0x362023c0010601 0x407040498002) (w 0x13e00082ea809b 0x1992028c0010c39 0x417340558002 0x16e000839a80af)))) (q (q (q (w 0x36a02fc0010319 0x403d40638002 0x1ae000880480cf 0x1bfa036c00110b5) (w 0x442f40718002 0x1de000887480e7 0x227a03cc0011119 0x40e3407b8002)) (q (w 0x1fe00080bc80fb 0xdca00dc0010035 0x404440858002 0x22600081f2810f) (w 0x26a045c001057d 0x419a408d8002 0x24e00080de8123 0xfea02cc00100b1))) (q (q (w 0x404b409b8002 0x460008010812f 0x78a04ec001025d 0x4003409f8002) (w 0x28600081dc800f 0x2fa051c00102b5 0x41e340a58002 0x1060008040814f)) (q (w 0x3ba054c00102ad 0x408540ab8002 0x2be000816a815b 0x8fa058c0010475) (w 0x408640b38002 0x12403f817a8003 0x14c00582a1009e 0x9c00fca6d003e))))) (q (q (q (q (w 0x16e401b868680ff 0x96205ac6750062 0x9a03fc08700fe 0xbc0378061131a) (w 0x163402a802d014a 0x1ffa017c443012e 0x18c03482610f26 0x1be01880f10092)) (q (w 0x219c3ff8c251421 0x1bc41083770732 0x1d8c0788049016a 0x19d401886870f82) (w 0x14ac58a406f8b72 0x35fc416855d016f 0x4413281a700c6 0x11642fe859e8173))) (q (q (w 0x8b415880650c52 0xd8402181c9006a 0x144420a86ad0bbe 0x99434580b9101a) (w 0x1cac49989df00de 0x1a1c3e087b90f6e 0x7f433a80310b72 0x12402784c10022)) (q (w 0x171c02980f11296 0x23a01ac055026e 0x1962dc8675016e 0x1bd4118802309c1) (w 0x2646ce873105b2 0x50c31e82e30096 0x164c50d831104ce 0x1cac3bd8933128a)))) (q (q (q (w 0x18042ff87630ea2 0x1f043dc87b71746 0x1a1c34583b10576 0x16e43868903118e) (w 0x7f433a80310012 0xd400280110047 0xbe03f802f004e 0x3b400b80490249)) (q (w 0x21a01ac53500d6 0x12e04380d5003e 0x25c01680a500a5 0xdd419e406b80aa) (w 0x132c311854f06ce 0x14ac3e9895680df 0x1a441c855d0ff2 0xc40d380631afe))) (q (q (w 0x1fe078894b0092 0xaf40c58a110ff1 0x2d4c288860315fa 0x124078807f1032) (w 0x1a944df84c100a6 0x12c03583b10d16 0x97203fc02f004e 0x9c017807f137e)) (q (w 0x1fc4df88cc80ff 0x1fe0138011005e 0x1cac11581c90085 0x1f0415981f706c2) (w 0xc4343806f0996 0x24c409f40438762 0x1d6c07289490a56 0x69c01d80710aba)))))))) (q (q (q (q (w 0x204c2698515027a 0x8945fa86030026 0x24481803103ea 0x22c2608011118e) (w 0x25a201dc811002e 0x39429583110e9a 0x2cf408981230306 0x23e0d388110762)) (q (w 0x1c409e803d17dd 0x192c327808f022e 0x231c00489030d16 0x204400b808b0022) (w 0x32ac2018012807b 0x15ac02c81a7007a 0x130402a8b170b7a 0x21943f9403d9946))) (q (q (w 0x2bf415882bd0316 0xffc04a85110c06 0x10c01d803d1026 0x13040458017009e) (w 0x1544088b171946 0x240c53a804b000a 0x23f400888c70012 0x1fc47d808d001a)) (q (w 0xd2002c02f004e 0x68c613400d833e 0x332467480170a2a 0x14f42e384c11a06) (w 0x21c2017c19900c6 0x2514367831117ae 0x1f043a881fd0072 0x22d201ac7b713be)))) (q (q (q (w 0x1faa01cc00500d6 0xbc034882b035a 0x1d8c02980f10092 0x22e42dc86870f82) (w 0xe43618a75137e 0xbe00288b50062 0x7e002801f1169 0x7c0438b4f0c19)) (q (w 0x1ee4499802f1016 0x26fc45c85b90d0e 0xe43618a750062 0x140588005116a) (w 0x1412d80051166 0x7e1b08866800b 0x15403b80a5002d 0xa4002833b012e))) (q (w 0xa600280a7012e 0x28c0f28b6b00cd 0x1dc04882a90156 0x14340805700aa) (w 0xb8016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,122607560278171),(1,4361035015823173188763322128195625),(2,1876150),(3,12281454625),(4,255),(5,139103590604992),(6,15101001887),(7,127558852813015),(8,193),(9,14631420108),(10,520004628371488272627040144805639343120416),(11,9798992004),(12,5111714444629465833558716698861622),(13,15504023735),(14,139103322218702),(15,57126467811684197215756317),(16,15369682998),(17,64684615462113548014379049),(19,224),(20,1876008),(21,62642465764267981188646744037108670486),(22,1515560),(24,129),(25,67),(26,62644230336379983425463203610921197609),(27,7647000773483884695490561416028201),(31,1720445434923409473),(32,103366442131496),(35,103366442385556),(36,1220755),(38,1220741),(40,2072821),(41,125909182636178),(42,2007269),(43,1499315),(45,16980091037),(46,7932820613957216796818),(47,16980091054),(48,574473698805677192465142054952),(49,118208171581587),(50,933471774070017014896267698207),(54,14429667475),(55,2576175536713955090868480648921134),(57,118209849327763),(58,1753152),(59,15369429125),(60,76775866442592694123544724),(61,139100570288285),(62,16980345006),(64,1122344),(65,127008694264015),(66,968375087236694166),(67,2064508),(68,135253286379669),(69,14362517638),(72,1515703),(73,1286293),(77,139100570402973),(78,134153036562579),(79,11074052136),(80,11611185192),(81,135254360121519),(84,15100780584),(85,9076897068139643592851),(86,118209782013992),(87,15301640256),(89,135254360178871),(90,7932671965476994605097),(97,70126220951342271513641092),(135,127008694263848),(154,1139534415682830551),(175,8486502191232848289833),(180,792358098261036674056595185719),(184,1108009217821343894),(187,1013429777355866272),(188,69521425950584441463431209),(189,12483674284),(213,1013431975707648145),(219,1139537164662259740),(226,1908776),(233,13134550210374361489413),(242,74356280539203979342659716),(245,139103322169501),(258,70126220901799928511520900),(262,1044962119492493352),(267,819750800901324841),(268,118210855846020),(269,15436529783),(270,1139538264174813360),(284,8302003207153063034934),(288,14430101544),(293,1769972931565568044),(298,123709488152735),(300,1753212),(301,12214845494),(304,10604232734),(306,12885934144),(308,1835134),(309,1026926830194491492),(312,15301853284),(315,1753214),(316,10470015004),(317,7708197101385844415038580700520525),(354,11879702568),(361,127008022847654),(364,519972726879302066632230407426301267116063),(391,139103322087612),(392,1396149973036613654),(413,12416639016),(511,963875883843559485),(516,37783285762968656699187229),(522,572025879401398364),(544,123709488226439),(546,15638257704),(568,13960265768),(583,80273543823400),(585,1139534414541717664),(587,7951590967785100356357357407158318),(679,572025879535616062),(785,572025879132880958),(889,19949305395189564647194628),(891,1026940575633997924),(906,262470492037476332793191841836),(917,3547433),(936,3547447),(945,3547457),(951,2878011867357325082628),(966,3416421),(1016,4685941404820822032415),(1025,11806488233050628382752),(1032,15503990919),(1060,1013428127350055047),(1075,38689463443202429996490781),(1118,114852675792889671651434541),(1132,1044960471164297352),(1134,126459138875433),(1138,38689980127679628580454432),(1142,316951037805730126345328132127),(1173,96718788228420168440864797),(1177,3416445),(1180,4686036001306804994089),(1184,1013428127551504567),(1186,3383679),(1195,96718788228421267012968465),(1197,16980385985),(1253,139103322202327),(1255,13909308957866978517030),(1263,3383655),(1270,139103322226893),(1286,316951036920110767672687640608),(1293,11437553318590417354790),(1294,38388006873149807692054560),(1317,115461676615252667590754366),(1338,17047142519),(1359,8302025743298779676831),(1371,118210789040275),(1392,1013428127618302111),(1395,123709488226464),(1400,101165808402565),(1403,1044962122244219013),(1420,9371810785588952809630),(1462,13208332683068297371689),(1464,15101296785),(1472,886400735277397602011667947561),(1481,14020102025497213935675),(1483,115457138711704186634248239),(1488,96718788507646093580116000),(1501,17047535735),(1507,999917325514866823),(1551,127008492937366),(1552,1044960471164190852),(1608,123709823836367),(1640,123709823385745),(1642,14093884498192558989367),(1653,1026944424730042468),(1675,1013411081765437588),(1681,122060220711095),(1714,123705862881296),(1722,1062963875161702575),(1830,8781690632659889864870),(1842,1004372544281444414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1dc04881e51a45 0xbe002868100ae 0x15402980910155 0xba01cc0050d02) (w 0x2cc05583a71cca 0x1434080550122 0xfac01c8026805f 0xe6002830d0042)) (q (w 0x2c2dc802f11a5 0x1400d8011119a 0xc3401080290072 0x441324005800a) (w 0x482002c0050072 0x24c0ca809f091e 0xb407b807b00c6 0x27410c8c208017))) (q (q (w 0x14040802d0082 0x24c02e401b838a 0x2362010c0f700c6 0x49c024804d0432) (w 0xa600281c50102 0x5a010c1950041 0x2040938049009a 0xbe056833b01fa)) (q (w 0x11c1ab80a102f5 0x10400b804900da 0x307c0bc80848073 0xee34080910146) (w 0x1e201ec09f002d 0x5a437b404381fa 0x1f0412081c50ec6 0xc433980b50d0e)))) (q (q (q (w 0x9c4e5895b1196 0xb1402f4047800a 0x16cc46e821d0036 0x16340288027008e) (w 0x6e00288f9000a 0xb4c1b081f51419 0x1f4187852b0316 0x7437b81350aca)) (q (w 0xc44e58ceb0106 0x14013895b1196 0x1447c801b1222 0xc3c42480168037) (w 0x28c021805f009a 0x14436180910156 0x72023c681004e 0x10c03e80891282))) (q (q (w 0x14436180910146 0x11a021c681004e 0x23e400d88b704d6 0xf200dc005122a) (w 0xa421d806101e2 0x130423881c50102 0x16340018029805a 0x6c3738673061a)) (q (w 0x14057802711f2 0x3e2e0800e807b 0x9c01e80479222 0x24e201ec00511f2) (w 0x3f4017803b0a56 0x12634080b3074e 0x22dc00d8027008e 0x6e00288f9007a))))) (q (q (q (q (w 0xf62da803104f5 0x69c09a800102c5 0x2c02d809b0126 0x5a000c02d0a3a) (w 0x10404e80130882 0x272c0168051061e 0x1f7c00e8cd08017 0x23940c5819115ce)) (q (w 0x1d8c00583611256 0x401886870f82 0x9c1868028802f 0x4a4578848e8083) (w 0xb40cf80f700e6 0x11140b48012808f 0x9c02089cb0106 0x19ac34387c10ec6))) (q (q (w 0x272c0bb40418062 0x10602080868097 0x2c02f82c50439 0x9c020804d8b66) (w 0x124c0254041810e 0x219c027c1b106c2 0x14e01881b70ff2 0x2dc4187801f0fbd)) (q (w 0x14c041801d0026 0x7ac4e5803112ae 0x20e40cf8ae0803f 0x1d8c00f84c1001e) (w 0xdc01886870f82 0x16ec34383b1004e 0x104018866b0036 0x23b200fc259010e)))) (q (q (q (w 0x202c4158361031e 0xc4021800b009a 0x9c02380010cd6 0x239402787ea8003) (w 0x1d8c1db8957031e 0xc433586870f82 0x9c0f580431016 0x67c4f6804a806f)) (q (w 0xdc41580418a7a 0x6c2dd80270086 0x21c12c801f0002 0x7e08780288003) (w 0x7a014c027061a 0x204a00fc027005e 0x19ac01384090152 0x34419402f8762))) (q (q (w 0xb4013802f006f 0x4ac0c58a1c805f 0x204c1ff808b0a22 0x23ec05480811022) (w 0x9c1d8802f0b6a 0xbe016801b07d6 0x14b4037803d0e29 0x153c3118b97092a)) (q (w 0x25143c683b70fe2 0x1f043b188030f6e 0x1a1c3dc8933117a 0x6c34580310cd6) (w 0x9c01bc037007b 0x12e00388fd005a 0x16cc2da820d11f5 0x7c01788b30096)))))) (q (q (q (q (q (w 0xb400080330036 0x9402286f2803f 0x5cc117822b1436 0x5401582b303ee) (w 0xc00accd500de 0x1d443b180330762 0x24cc45e87c10e56 0xfc000868b0f72)) (q (w 0x16ec34387b7128a 0xe018866b0036 0xa1c21f82171c99 0x178416c87151172) (w 0x145420a8b930026 0x6ac5e3855d0a16 0x14b43f58093098e 0x202c2fe852b092a))) (q (q (w 0x153c3118d65000e 0xedc4ab803d0812 0x1edc4a287c10ec6 0x1a1c3dc8933117a) (w 0x1a2c018866b0b76 0x62012c0270036 0x1a942608a9f0042 0x664158027033e)) (q (w 0x1bc295858d02bd 0x28c19583a70c46 0x3f40488ba10166 0x1d8c02b80070d02) (w 0x6c2dd86870f82 0x62010c0310cd6 0xcc0018021004a 0x1edc4a2803f0002)))) (q (q (q (w 0x6c00f85bb0d0e 0x52001c0310cd6 0xfac01983b10046 0x1f0439587510ec6) (w 0x1a2c3dc8933117a 0x1edc4a2803f0002 0x6c00f85bb0d0e 0x5600180310cd6)) (q (w 0x22cc0038091006d 0x251401f8003002a 0x7c2dd86870f6e 0x19ac0188033004e) (w 0x35d2000c0010036 0x17c00e86b50962 0x1e0498d168007 0x1b3c2f786890d6d))) (q (q (w 0x4d4648852b0026 0x1edc16289450006 0x134005868700be 0x272c028866b0062) (w 0x292c35b4003804e 0x4c09a85ef0a56 0x25144668083003a 0x16ec34387b7006a)) (q (w 0x8e441683c30006 0x14402180411396 0x443358031010e 0x3c4664003804e) (w 0xc01380650017 0x4401485bb0d0e 0x19ac00d800100ea 0x2e0400540138062))))) (q (q (q (q (w 0x4c41682550862 0x16ec34387b713be 0x6c33580310052 0x4008802700ea) (w 0x3c02488cc8017 0x44001800b115a 0x403a801b004e 0x2adc32c80c28003)) (q (w 0x170457b8439040a 0x2c6401c40038982 0x2b434080b30146 0x14138400b8022) (w 0x5c01340138002 0x4c2da8277010e 0x96c1d7858d0436 0x11c01340158002))) (q (q (w 0x2400a8841002f 0x125a00ac00104ee 0x3413040198002 0x2a413c837710ce) (w 0x9a40008031005a 0x4c00a85b504b6 0x92c00c400d8002 0x9dc00b800a8027)) (q (w 0x34000833b0012 0x247c08780268017 0x2400089030016 0x2c00888d48017) (w 0x4a005c0090002 0x243a006c3ad0752 0x3a43b740138002 0x954188884101ce)))) (q (q (q (w 0x74c4e78431001a 0x15a45b681fd1702 0x23cc492800f123e 0x1e343e08751122e) (w 0x43db89df0f72 0x96c13b80050016 0x16ec0188a750d0e 0x140058001122e)) (q (w 0x2eec2048928801b 0x245c2dd8003061e 0xd3c002800b0002 0x5c429e884107d2) (w 0xe9c05188d50076 0x1c13c86810166 0x2c000809101fa 0x4c13b88d5001a))) (w 0x880090002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h60 h76 h100 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3940,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,Z1646,Z2824⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4020,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u121 Z3041 121)⟩,⟨⟨Z551,(R Z4131 u43 43),Z551,Z551⟩,Z1335,(R u101 Z2311 101),Z3331⟩,⟨Z771,Z1527,Z2588,Z3715⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,Z989,Z1712,(R u120 Z2901 120)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z612 76),Z4158,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1375,(R Z2376 u106 106),Z3500⟩,⟨Z813,Z1548,Z2620,Z3817⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,Z1039,Z1809,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R u120 (R u100 Z2054 100) 120),(R Z3210 u128 128)⟩,⟨Z657,(R u76 Z1434 76),Z2417,Z3566⟩,⟨(R u85 (R u65 Z862 65) 85),Z1571,(R u120 (R u100 Z2679 100) 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u101 Z1890 101),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z499 76),Z4088,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u57 Z1245 57),(R (R u42 Z2142 42) u58 58),(R Z3262 u128 128)⟩,⟨Z719,Z1500,(R Z2485 u128 128),Z3617⟩,⟨Z922,Z1598,Z2770,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R Z1656 u128 128),(R u120 Z2838 120)⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z3105⟩,⟨⟨Z557,(R Z4135 u48 48),Z557,Z557⟩,Z1339,Z2325,Z3349⟩,⟨Z776,Z1533,Z2592,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3964,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u100 Z1751 100),(R u120 Z2908 120)⟩,⟨⟨Z384,Z4048,Z384,Z384⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R Z3179 u58 58)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4167,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1390,(R Z2381 u106 106),Z3512⟩,⟨Z817,Z1554,Z2642,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R u100 Z1847 100),(R u121 Z2934 121)⟩,⟨⟨Z465,(R Z4070 u48 48),Z465,Z465⟩,(R u120 Z1218 120),Z2064,Z3226⟩,⟨(R Z670 u69 69),(R u21 Z1449 21),Z2425,Z3572⟩,⟨Z883,Z1582,(R u120 Z2686 120),Z3874⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4004,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1081 21),(R u101 Z1895 101),Z2999⟩,⟨⟨Z529,Z4092,Z529,Z529⟩,(R u121 Z1268 121),Z2214,(R u60 Z3271 60)⟩,⟨Z723,Z1506,(R u57 Z2490 57),Z3644⟩,⟨Z926,Z1603,(R u120 Z2790 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,(R u37 (R u1 Z1666 1) 37),(R u120 Z2842 120)⟩,⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z594 76),Z4141,(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1362 u28 28),(R u42 Z2348 42),Z3425⟩,⟨Z785,Z1540,Z2601,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),Z1765,(R u57 Z2919 57)⟩,⟨⟨Z404,Z4052,Z404,Z404⟩,Z1182,(R u120 Z2045 120),Z3193⟩,⟨Z621,Z1421,(R (R Z2404 u43 43) u48 48),Z3521⟩,⟨(R u76 Z821 76),Z1560,Z2646,Z3837⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R (R u100 Z1865 100) u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u42 Z478 42),Z4074,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u120 Z1224 120),(R u121 Z2106 121),Z3235⟩,⟨Z695,(R u85 Z1478 85),Z2432,Z3579⟩,⟨Z898,Z1586,(R u37 (R u21 Z2716 21) 37),Z3879⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4008,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z542 76),Z4100,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u121 Z1280 121),(R Z2219 u108 108),Z3318⟩,⟨Z730,Z1513,Z2545,Z3661⟩,⟨Z932,(R Z1629 u28 28),(R u120 Z2794 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,(R u101 (R u65 Z1692 65) 101),(R u120 Z2888 120)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,Z1154,(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z602 76),Z4148,(R u76 Z602 76),(R u76 Z602 76)⟩,(R Z1366 u28 28),Z2369,Z3467⟩,⟨Z807,Z1544,Z2615,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1034,(R u100 Z1799 100),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u100 Z2050 100),(R Z3206 u128 128)⟩,⟨Z648,(R u76 Z1426 76),Z2413,Z3540⟩,⟨(R u21 (R u1 Z836 1) 21),Z1565,(R u60 Z2656 60),Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R (R u100 Z1869 100) u108 108),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z488 76),(R Z4084 u43 43),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1229,(R u44 (R u42 Z2121 42) 44),(R Z3258 u128 128)⟩,⟨Z712,(R u85 Z1488 85),Z2476,Z3598⟩,⟨Z906,Z1592,(R u101 (R u85 Z2742 85) 101),Z3883⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4016,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z546 76),(R Z4125 u43 43),(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3323⟩,⟨Z748,Z1517,(R Z2565 u58 58),Z3670⟩,⟨Z943,Z1635,Z2799,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z956,Z1649,(R Z2829 u56 56)⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u60 (R u44 Z3058 44) 60)⟩,⟨⟨Z554,(R Z4132 u43 43),Z554,Z554⟩,Z1336,(R u101 Z2313 101),Z3337⟩,⟨Z772,Z1529,Z2589,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u42 Z1729 42),(R u120 Z2904 120)⟩,⟨⟨(R Z350 u69 69),Z4043,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3155⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4159,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1384,(R Z2377 u106 106),Z3508⟩,⟨(R u76 Z814 76),Z1550,Z2630,Z3818⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,Z1040,Z1811,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1214,(R u100 Z2055 100),Z3211⟩,⟨(R Z666 u69 69),(R u76 Z1437 76),Z2418,Z3568⟩,⟨(R u85 (R u65 Z868 65) 85),Z1572,(R u120 Z2680 120),Z3866⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u121 Z2979 121)⟩,⟨⟨(R Z510 u106 106),Z4089,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u57 Z1248 57),Z2207,Z3263⟩,⟨Z720,Z1501,(R (R Z2486 u108 108) u128 128),Z3619⟩,⟨Z923,Z1599,Z2771,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R Z1657 u128 128),(R u120 Z2839 120)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨Z558,(R Z4136 u48 48),Z558,Z558⟩,Z1340,Z2329,Z3351⟩,⟨Z777,Z1536,Z2593,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3965,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R u100 Z1754 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z401,Z4049,Z401,Z401⟩,(R u85 Z1170 85),Z2009,(R Z3180 u58 58)⟩,⟨(R (R u76 Z617 76) u108 108),Z1391,Z2382,Z3515⟩,⟨Z818,Z1557,Z2643,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1848 100),(R u121 Z2935 121)⟩,⟨⟨(R u42 Z466 42),Z4071,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1219,(R u57 (R u42 Z2070 42) 57),Z3232⟩,⟨Z671,(R u21 Z1462 21),Z2426,Z3574⟩,⟨Z894,Z1583,(R u100 Z2689 100),Z3875⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4005,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4093,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,(R u121 Z1271 121),Z2216,(R u60 Z3277 60)⟩,⟨Z724,Z1507,(R u121 Z2516 121),Z3645⟩,⟨Z927,Z1606,(R u120 Z2791 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3951 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u37 (R u1 Z1672 1) 37),Z2849⟩,⟨⟨(R Z297 u69 69),Z4033,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z596 76),Z4143,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1363 u28 28),Z2358,Z3427⟩,⟨Z791,Z1541,Z2606,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3971 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,(R (R Z1787 u36 36) u43 43),(R u57 Z2922 57)⟩,⟨⟨Z405,(R Z4055 u43 43),Z405,Z405⟩,Z1187,Z2046,Z3202⟩,⟨Z622,Z1422,Z2409,Z3524⟩,⟨(R u76 Z822 76),Z1561,Z2647,Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3989,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R (R u100 Z1866 100) u108 108),(R u121 Z2939 121)⟩,⟨⟨(R u42 Z479 42),Z4077,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u120 Z1226 120),(R u121 Z2109 121),Z3236⟩,⟨Z697,(R u85 Z1481 85),Z2434,Z3589⟩,⟨Z899,Z1587,(R u37 (R u21 Z2719 21) 37),Z3880⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4013,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1104 85),Z1905,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z543 76),Z4101,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1288,(R Z2220 u108 108),Z3319⟩,⟨Z731,Z1514,Z2554,Z3663⟩,⟨Z933,(R Z1631 u28 28),(R u120 Z2795 120),(R Z3908 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z603 76),Z4149,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1369,Z2370,Z3488⟩,⟨(R u76 Z808 76),Z1545,Z2616,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u100 Z1800 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u120 Z2051 120),(R Z3207 u128 128)⟩,⟨Z650,(R u76 Z1428 76),Z2414,Z3547⟩,⟨(R u21 (R u1 Z842 1) 21),Z1566,(R u60 Z2662 60),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3997 u43 43),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R (R u100 Z1870 100) u108 108),(R u121 Z2943 121)⟩,⟨⟨Z491,(R Z4085 u48 48),Z491,Z491⟩,Z1235,(R u44 (R u42 Z2130 42) 44),(R Z3259 u128 128)⟩,⟨Z713,(R u85 Z1490 85),(R (R Z2482 u108 108) u128 128),Z3614⟩,⟨Z908,Z1595,(R u101 (R u85 Z2745 85) 101),Z3886⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4017,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z547 76),(R Z4126 u43 43),(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3325⟩,⟨Z755,Z1518,Z2583,Z3708⟩,⟨Z944,Z1637,Z2804,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3942,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,(R Z1654 u128 128),(R Z2830 u56 56)⟩,⟨⟨Z261,(R Z4024 u43 43),Z261,Z261⟩,Z1128,(R u101 Z1938 101),(R u60 (R u44 Z3069 44) 60)⟩,⟨⟨Z555,(R Z4133 u48 48),Z555,Z555⟩,Z1337,(R u101 Z2317 101),Z3339⟩,⟨Z773,Z1530,Z2590,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3962,(R u1 Z38 1),(R u1 Z38 1)⟩,Z996,(R u42 Z1732 42),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4044,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3158⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4160,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1388,(R Z2378 u106 106),Z3509⟩,⟨(R u76 Z815 76),Z1551,Z2639,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,Z1817,(R u121 Z2932 121)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R u120 Z1215 120),(R u120 (R u100 Z2056 100) 120),Z3215⟩,⟨(R Z668 u69 69),(R Z1442 u124 124),Z2420,Z3569⟩,⟨(R u85 (R u65 Z873 65) 85),Z1573,(R u100 Z2683 100),Z3868⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u121 Z2981 121)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R u57 Z1251 57),Z2211,(R u60 Z3265 60)⟩,⟨Z721,Z1503,(R (R Z2487 u108 108) u128 128),Z3620⟩,⟨Z924,Z1600,(R Z2776 u56 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R Z1658 u128 128),(R u120 Z2840 120)⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,(R u21 Z1133 21),Z1957,(R u57 Z3111 57)⟩,⟨⟨Z564,(R Z4139 u48 48),Z564,Z564⟩,Z1341,(R u42 Z2335 42),Z3412⟩,⟨Z779,Z1537,Z2594,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),Z1757,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z402,Z4050,Z402,Z402⟩,(R u85 Z1171 85),(R u100 Z2042 100),(R Z3181 u58 58)⟩,⟨Z618,Z1392,Z2398,Z3517⟩,⟨Z819,Z1558,Z2644,Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u100 Z1850 100),(R u121 Z2936 121)⟩,⟨⟨(R u42 Z469 42),Z4072,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u120 Z1221 120),(R u57 (R u42 Z2074 42) 57),Z3233⟩,⟨Z692,Z1470,Z2427,Z3575⟩,⟨Z896,Z1584,(R u120 (R u100 Z2692 100) 120),Z3876⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4006,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u76 Z539 76),Z4094,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u121 Z1274 121),(R Z2217 u108 108),(R (R Z3288 u48 48) u56 56)⟩,⟨Z725,Z1511,Z2537,Z3649⟩,⟨Z929,(R Z1627 u28 28),(R u120 Z2792 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3952 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u37 (R u1 Z1677 1) 37),Z2858⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z597 76),Z4146,(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1364 u28 28),Z2359,Z3456⟩,⟨(R u76 Z804 76),Z1542,Z2607,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3972 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1024,(R u100 Z1796 100),(R u57 Z2923 57)⟩,⟨⟨Z406,(R Z4056 u48 48),Z406,Z406⟩,Z1188,(R u100 Z2048 100),Z3204⟩,⟨Z645,(R u76 Z1423 76),Z2411,Z3525⟩,⟨Z827,Z1562,(R u60 Z2649 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u100 Z1867 100),(R u121 Z2940 121)⟩,⟨⟨(R Z480 u12 12),Z4078,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u120 Z1227 120),(R Z2112 u106 106),Z3237⟩,⟨Z704,(R u85 Z1482 85),Z2465,Z3591⟩,⟨Z901,Z1588,(R u37 (R u21 Z2720 21) 37),Z3881⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4014,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z544 76),Z4102,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1310 u28 28) u58 58),(R Z2221 u108 108),Z3321⟩,⟨Z733,Z1515,(R Z2562 u58 58),Z3665⟩,⟨Z936,(R Z1632 u28 28),Z2796,(R Z3909 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,Z986,(R u101 (R u65 Z1703 65) 101),(R u120 Z2892 120)⟩,⟨⟨Z335,(R Z4040 u43 43),Z335,Z335⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z605 76),Z4152,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1372,Z2371,Z3491⟩,⟨(R u76 Z809 76),Z1546,Z2618,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1037,(R u100 Z1801 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,Z2052,(R Z3208 u128 128)⟩,⟨Z651,Z1431,Z2415,Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),Z1569,(R u120 Z2674 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z496 76),(R Z4086 u48 48),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1239 57),(R u44 (R u42 Z2132 42) 44),(R Z3260 u128 128)⟩,⟨Z715,(R u85 Z1493 85),(R Z2483 u108 108),Z3615⟩,⟨Z920,Z1596,(R u101 (R u85 Z2746 85) 101),Z3887⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4018,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z548 76),(R Z4127 u43 43),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1325,Z2299,Z3327⟩,⟨Z760,Z1519,Z2586,Z3712⟩,⟨Z945,Z1638,Z2806,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z967,(R Z1655 u128 128),(R u120 Z2837 120)⟩,⟨⟨Z262,(R Z4025 u48 48),Z262,Z262⟩,Z1129,(R u101 Z1939 101),(R u60 (R (R Z3074 u28 28) u58 58) 60)⟩,⟨⟨Z556,(R Z4134 u48 48),Z556,Z556⟩,Z1338,(R u101 Z2320 101),Z3341⟩,⟨Z775,Z1532,Z2591,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3963,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u100 Z1750 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z3178⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4161,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1389,(R Z2380 u106 106),Z3510⟩,⟨(R u76 Z816 76),Z1553,Z2641,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u100 Z1845 100),(R u121 Z2933 121)⟩,⟨⟨Z459,(R Z4069 u43 43),Z459,Z459⟩,(R u120 Z1217 120),(R u120 Z2057 120),Z3220⟩,⟨(R Z669 u69 69),Z1447,Z2421,Z3570⟩,⟨(R u85 (R u65 Z875 65) 85),Z1580,(R u120 (R u100 Z2685 100) 120),Z3873⟩⟩,⟨⟨⟨Z147,Z4003,Z147,Z147⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,(R u121 Z1265 121),Z2213,Z3268⟩,⟨Z722,Z1504,Z2488,Z3642⟩,⟨Z925,Z1601,(R Z2777 u56 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,Z1659,(R u120 Z2841 120)⟩,⟨⟨(R Z294 u69 69),Z4029,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1140 21),Z1958,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z592 76),(R Z4140 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1352,(R u42 Z2346 42),Z3424⟩,⟨Z780,Z1539,Z2598,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),(R Z1763 u106 106),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z403,Z4051,Z403,Z403⟩,Z1180,(R u120 (R u100 Z2043 100) 120),(R Z3184 u58 58)⟩,⟨Z619,Z1393,Z2402,Z3519⟩,⟨(R u76 Z820 76),Z1559,Z2645,Z3835⟩⟩,⟨⟨⟨Z113,Z3987,Z113,Z113⟩,(R u85 Z1061 85),(R u100 Z1854 100),(R u121 Z2937 121)⟩,⟨⟨Z476,Z4073,Z476,Z476⟩,(R u120 Z1223 120),(R u121 Z2102 121),Z3234⟩,⟨Z694,(R u85 Z1475 85),Z2428,Z3577⟩,⟨Z897,Z1585,(R u37 (R u21 Z2710 21) 37),Z3878⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4007,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1102,(R u101 Z1901 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z541 76),Z4099,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u121 Z1277 121),(R Z2218 u108 108),Z3317⟩,⟨Z728,Z1512,Z2541,Z3651⟩,⟨Z930,(R Z1628 u28 28),(R u120 Z2793 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u37 (R u1 Z1678 1) 37),(R u120 Z2886 120)⟩,⟨⟨Z309,Z4035,Z309,Z309⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z599 76),Z4147,(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1365 u28 28),Z2365,Z3458⟩,⟨Z805,Z1543,Z2613,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1033,(R u100 Z1797 100),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u120 (R u100 Z2049 100) 120),(R Z3205 u128 128)⟩,⟨Z647,Z1425,Z2412,Z3528⟩,⟨Z830,Z1563,Z2651,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R (R u100 Z1868 100) u108 108),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z486 76),(R Z4083 u43 43),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u120 Z1228 120),(R u44 (R u42 Z2118 42) 44),Z3257⟩,⟨Z705,(R u85 Z1487 85),Z2470,Z3596⟩,⟨Z903,Z1591,(R u101 (R u85 Z2736 85) 101),Z3882⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4015,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z545 76),(R (R Z4124 u43 43) u48 48),(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1311 u28 28) u58 58),Z2222,Z3322⟩,⟨Z736,Z1516,(R Z2563 u58 58),Z3668⟩,⟨Z941,Z1634,Z2797,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3959,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,(R u101 (R u65 Z1704 65) 101),(R u120 Z2895 120)⟩,⟨⟨(R Z348 u69 69),(R Z4041 u48 48),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z608 76),Z4153,(R u76 Z608 76),(R u76 Z608 76)⟩,Z1373,Z2375,Z3495⟩,⟨(R u76 Z810 76),Z1547,Z2619,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,Z1808,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u56 56),(R u120 Z2053 120),Z3209⟩,⟨Z654,(R u76 Z1432 76),Z2416,Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),Z1570,(R u100 Z2676 100),Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3999 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z497 76),Z4087,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u57 Z1242 57),(R u42 Z2135 42),(R Z3261 u128 128)⟩,⟨Z718,Z1496,(R (R Z2484 u108 108) u128 128),Z3616⟩,⟨Z921,Z1597,Z2753,Z3896⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4019,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u121 Z3040 121)⟩,⟨⟨Z550,(R Z4128 u43 43),Z550,Z550⟩,Z1328,(R u101 Z2304 101),Z3328⟩,⟨Z770,Z1521,Z2587,Z3713⟩,⟨Z946,Z1640,Z2823,Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
