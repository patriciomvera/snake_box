import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2756097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 57349) (lf 57349)) (node (lf 811043) (lf 16913301604) (lf 811043) (lf 811043)) (lf 1646665) (lf 1013430876934635680)) (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 14966989007) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 134702322458773) (lf 12617996332616565440534) (lf 1007667)) (node (node (lf 1286173) (lf 12080472116) (lf 1286173) (lf 1286173)) (lf 12819341489) (lf 139103053766813) (lf 1139544861982818492))) (node (node (node (lf 2483200005) (lf 3408201) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 128107668906181) (lf 9003074085041039229092)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 12396576851988690042896) (lf 1639370194860736556)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 8120508441) (lf 123709622509769) (lf 2007157)) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 69825498701911) (lf 211114890608736))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (lf 15503515783) (lf 1925325) (lf 127008828350631)) (node (node (lf 927837190414786694) (lf 116557896908816) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941189333009) (lf 5839167571) (lf 13503584176538449985582)) (node (node (lf 10256524826167014998022) (lf 13422362659) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916399665309) (lf 9150593986187843240136) (lf 16443416757)) (node (node (lf 18144022470681) (lf 15772221512) (lf 18144022470681) (lf 18144022470681)) (lf 125908377215173) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 15906513101) (lf 57731139051561)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 12544308434414017740820) (lf 130857723298000)) (node (node (lf 118757994471560) (lf 123156577386536) (lf 118757994471560) (lf 118757994471560)) (lf 69823216607263) (lf 16846119067) (lf 8523833435)) (node (node (lf 123705863954585) (lf 14362173526) (lf 123705863954585) (lf 123705863954585)) (lf 56630687948871) (lf 12987084341976450695248) (lf 3326235)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211577) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969221) (lf 136354877866086) (lf 55528088969221) (lf 55528088969221)) (lf 57729796874249) (lf 1053968771944571074)) (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234829) (lf 16040714439) (lf 136904835670185)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 1098977826827436180) (lf 122610110882003) (lf 111830139851395718072385586)) (node (node (lf 88521223397525) (lf 139650057355316) (lf 88521223397525) (lf 88521223397525)) (lf 104466222547104) (lf 123709890863261) (lf 115457138711704186634747966))) (node (node (node (lf 10000343173) (lf 3539273) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 7969930299079227113608) (lf 9003074085041038983332)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 14027448465) (lf 16980484301)) (node (node (lf 6641530511650192507012) (lf 123155906297886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 94905178124558541550665754) (lf 119311441666201) (lf 7852564565)) (node (node (lf 86441664234464075638292494) (lf 16643981379) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 46734412161093) (lf 69825498701855) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (lf 22542605918217) (lf 1794243) (lf 1044962122311188646)) (node (node (lf 82209907429036952849072136) (lf 9664552976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702697) (lf 5839151123) (lf 17114718415)) (node (node (lf 1677910025) (lf 15301640227) (lf 1677910025) (lf 1677910025)) (lf 12685058205) (lf 9150593986187843141784) (lf 8523800679)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 125907840311429) (lf 140202699579551) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 792726454291169416) (lf 13758931085) (lf 128108608659657)) (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 11289668610479358230546) (lf 121510599237781) (lf 130857454665904)) (node (node (lf 50029859676187) (lf 15771959336) (lf 50029859676187) (lf 50029859676187)) (lf 17114325179) (lf 53332555816989) (lf 16980598971)) (node (node (lf 10805813401) (lf 139652339056726) (lf 10805813401) (lf 10805813401)) (lf 118211393167559) (lf 12987084341976450596896) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 16644923512) (lf 95119098552453) (lf 95119098552453)) (lf 12101532530700077023240) (lf 107598678058756990325784612)) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 16040714383) (lf 909419)) (node (node (lf 117108525670547) (lf 15771861020) (lf 117108525670547) (lf 117108525670547)) (lf 12752142502) (lf 122060287959250) (lf 2007219)) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (lf 12752126112) (lf 139103053717661) (lf 115457101795695841518534718))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (lf 11745435815) (lf 8560262142083443753096) (lf 108203214782563847118798918)) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 7822230220957885309060) (lf 15771877406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16845889723) (lf 123709622493337) (lf 16712114405)) (node (node (lf 122606352326811) (lf 17046683715) (lf 122606352326811) (lf 122606352326811)) (lf 55530236715013) (lf 123710025195735) (lf 3318163))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (lf 2751766537) (lf 5436448837) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 139647641436176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 88520954912905) (lf 2064419) (lf 88520954912905) (lf 88520954912905)) (lf 16980091037) (lf 104576584825608357357961242) (lf 8658034793)) (node (node (lf 53328528777233) (lf 14227955796) (lf 53328528777233) (lf 53328528777233)) (lf 8412670170696942895236) (lf 9371954918371161129118) (lf 3277079))) (node (node (node (lf 92919001325703) (lf 3359079) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 5436465223) (lf 15638257833)) (node (node (lf 46730922074131) (lf 136349643374616) (lf 46730922074131) (lf 46730922074131)) (lf 1532083) (lf 9003002018649834406084) (lf 958563)) (node (node (lf 120407194837147) (lf 12080144436) (lf 120407194837147) (lf 120407194837147)) (lf 12819226783) (lf 53332555702301) (lf 9372081034554964132026)) (node (node (lf 10805780625) (lf 15772418144) (lf 10805780625) (lf 10805780625)) (lf 118210990497927) (lf 123709890961617) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 17047576702) (lf 125905424130181) (lf 125905424130181)) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (lf 12684992653) (lf 53331750412305) (lf 1958123)) (node (node (lf 117108525703317) (lf 10603487262) (lf 117108525703317) (lf 117108525703317)) (lf 12752142502) (lf 123709622509781) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 581699) (lf 1826911) (lf 140204511576254))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (lf 15503532199) (lf 12175328519692063703106) (lf 108203214782563297027211302)) (node (node (lf 113811198713999) (lf 98965710602256) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 14027399313) (lf 69826438291535)) (node (node (lf 47830836387863) (lf 11274616867) (lf 47830836387863) (lf 47830836387863)) (lf 33538661785629) (lf 136904298930377) (lf 16980549845)) (node (node (lf 999903581619609754) (lf 123158724870216) (lf 999903581619609754) (lf 999903581619609754)) (lf 97926681115943859833552900) (lf 123710025162911) (lf 3522821))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 40133315338247) (lf 40133315338247)) (lf 92919941079177) (lf 7315497029) (lf 66527500754985)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 1450157) (lf 1744981) (lf 16040927409)) (node (node (lf 87971199090824) (lf 13087604776) (lf 87971199090824) (lf 87971199090824)) (lf 139100905906333) (lf 14832853147) (lf 16712106200)) (node (node (lf 88521357631633) (lf 139652204838996) (lf 88521357631633) (lf 88521357631633)) (lf 56630151028807) (lf 53332690051153) (lf 3408153))) (node (node (node (lf 92918464454789) (lf 3506535) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 5302181903) (lf 16712016101)) (node (node (lf 46730922074117) (lf 10469269532) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 9003002017000365523092) (lf 974931)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819226783) (lf 123709890978005) (lf 1139548161054703804)) (node (node (lf 8264866511433774596240) (lf 126459138850916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127008023044231) (lf 1013431976714764496) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 6913040483)) (node (node (lf 110511187435657) (lf 3260783) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 16040730831) (lf 16712016073)) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (lf 846776247694688404) (lf 12618104422856248672278) (lf 811091)) (node (node (lf 51131384569883) (lf 15772057652) (lf 51131384569883) (lf 51131384569883)) (lf 12819341473) (lf 123709890928845) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 119310502109321) (lf 8707908163813707907236)) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 123709085573321) (lf 16980484325)) (node (node (lf 117108525670533) (lf 109961766567966) (lf 117108525670533) (lf 117108525670533)) (lf 171527303921688) (lf 136904298930391) (lf 8121131109)) (node (node (lf 34636831121431) (lf 1925187) (lf 34636831121431) (lf 34636831121431)) (lf 1728707) (lf 53332690001951) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487942) (lf 1695939) (lf 131407143297191)) (node (node (lf 927837191354310790) (lf 117657408552976) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 6107603027) (lf 17114718439)) (node (node (lf 1253401) (lf 14227767331) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 8265118743802991411352) (lf 8523817079)) (node (node (lf 18144022470673) (lf 136352864600136) (lf 18144022470673) (lf 18144022470673)) (lf 117111478853765) (lf 140202699612319) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289445) (lf 14027432077) (lf 66527500509225)) (node (node (lf 82814444134824463330082835) (lf 116558433779736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450129) (lf 12544308438262509764628) (lf 130857723297968)) (node (node (lf 972865490711117960) (lf 125355600674856) (lf 972865490711117960) (lf 972865490711117960)) (lf 1432179320012783646) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 10805829777) (lf 15772336214) (lf 10805829777) (lf 10805829777)) (lf 56630687883271) (lf 12986944728738600452128) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 16913317990) (lf 55528894341157) (lf 55528894341157)) (lf 12101532530700077023300) (lf 1876069)) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 13893165199) (lf 9150634525732254580904)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 9002857884217955877012) (lf 122610110881991) (lf 2056437)) (node (node (lf 103914654638235) (lf 13422362691) (lf 103914654638235) (lf 103914654638235)) (lf 12752224432) (lf 139103322218653) (lf 115457138711704186634616894))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (lf 11879702695) (lf 123709085556937) (lf 16980484269)) (node (node (lf 7822122132367603810436) (lf 125354929586206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819341499) (lf 136903762043033) (lf 7852564533)) (node (node (lf 86441664369572614550798358) (lf 16644595832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 69825364451359) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 1925339) (lf 1071984270166769830)) (node (node (lf 114909770817673) (lf 15771762704) (lf 114909770817673) (lf 114909770817673)) (lf 11879702673) (lf 14430150867) (lf 17114718383)) (node (node (lf 2214797333) (lf 15435874339) (lf 2214797333) (lf 2214797333)) (lf 16980091061) (lf 9150593986187708924056) (lf 8523800663)) (node (node (lf 53328528793617) (lf 123159530176596) (lf 53328528793617) (lf 53328528793617)) (lf 125908377182341) (lf 140202699514015) (lf 3162391))) (node (node (node (lf 84122371432583) (lf 3391845) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915957412) (lf 15906611405) (lf 128108608659625)) (node (node (lf 945853788618653843) (lf 126454038577176) (lf 945853788618653843) (lf 945853788618653843)) (lf 1482931) (lf 134704738771141) (lf 129757943038128)) (node (node (lf 10404369013426366930962) (lf 136350717116456) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1564847) (lf 51133398294557) (lf 17114816731)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 127007486189767) (lf 12987084341976316379168) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 2064491) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077006856) (lf 107598678076773038304034852)) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 8781650092566125265038) (lf 876643)) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (lf 1556658) (lf 118761685926086) (lf 2056419)) (node (node (lf 121506840682637) (lf 14362001475) (lf 121506840682637) (lf 121506840682637)) (lf 12617908384) (lf 139103053652125) (lf 140204578693311))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 745549) (lf 108203214782563847118798886)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 14027432081) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 136350046027806) (lf 17044108140563) (lf 17044108140563)) (lf 9224227824150620029082) (lf 136903762026697) (lf 16712114389)) (node (node (lf 122608365609119) (lf 17047249022) (lf 122608365609119) (lf 122608365609119)) (lf 55531042086981) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 6241787981) (lf 57731273498697)) (node (node (lf 7674638256168252850316) (lf 85772107743256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 14430134419) (lf 16040960233)) (node (node (lf 119307817394325) (lf 17046683683) (lf 119307817394325) (lf 119307817394325)) (lf 103915996946589) (lf 14967087323) (lf 13872528070710259515496)) (node (node (lf 53328528744465) (lf 15772319828) (lf 53328528744465) (lf 53328528744465)) (lf 8412670172895966150788) (lf 9371954918370892693662) (lf 3293463))) (node (node (node (lf 110511187370119) (lf 3408231) (lf 110511187370119) (lf 110511187370119)) (lf 368675) (lf 7449747535) (lf 136904835915977)) (node (node (lf 46732801122323) (lf 16912678936) (lf 46732801122323) (lf 46732801122323)) (lf 1466515) (lf 8117540287063797563540) (lf 958547)) (node (node (lf 120407060603027) (lf 13087703092) (lf 120407060603027) (lf 120407060603027)) (lf 17114325167) (lf 51132995575837) (lf 139105067180253)) (node (node (lf 123705863905425) (lf 136354475212896) (lf 123705863905425) (lf 123705863905425)) (lf 127007083520135) (lf 123709890961569) (lf 3506473)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 16913465464) (lf 99517413499013) (lf 99517413499013)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (lf 15906349229) (lf 53331750395977) (lf 1925347)) (node (node (lf 99516071190661) (lf 92369580261406) (lf 99516071190661) (lf 99516071190661)) (lf 3557105689) (lf 119311441764553) (lf 1859763)) (node (node (lf 8117414157133615939724) (lf 15301640259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 680003) (lf 53332690034775) (lf 140203706269886))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 1695949) (lf 128108608643239)) (node (node (lf 96217938911367) (lf 9664225296) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 15101206673) (lf 69826438291503)) (node (node (lf 47830433718279) (lf 12080021539) (lf 47830433718279) (lf 47830433718279)) (lf 12685107381) (lf 123709622395033) (lf 16980549813)) (node (node (lf 999903581619609742) (lf 125357748158536) (lf 999903581619609742) (lf 999903581619609742)) (lf 117111747322053) (lf 140202833862863) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 40133852209159) (lf 40133852209159)) (lf 128104447402149) (lf 7315628109) (lf 57731273269289)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 12544308438262509879364) (lf 15906709713)) (node (node (lf 972865490711117960) (lf 109962437656616) (lf 972865490711117960) (lf 972865490711117960)) (lf 9298010295745849426076) (lf 14967070931) (lf 136905574121688)) (node (node (lf 10805829789) (lf 123159664394326) (lf 10805829789) (lf 10805829789)) (lf 56630687899719) (lf 53332690051105) (lf 3473689))) (node (node (node (lf 92919001325701) (lf 3539303) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 7449862223) (lf 15638241481)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 3557072917) (lf 9003002018649834291348) (lf 974899)) (node (node (lf 981886983952629915) (lf 123157382692916) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325167) (lf 139103322218715) (lf 1139548161054572732)) (node (node (lf 303139) (lf 15301697636) (lf 303139) (lf 303139)) (lf 7896134315035445444742) (lf 1013431976714764448) (lf 3309867))))) (node (node (node (node (node (lf 548871) (lf 3506485) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 15435915366) (lf 55528357437477) (lf 55528357437477)) (lf 57729796874311) (lf 106993846205060452603936802)) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 14027448463) (lf 16712016041)) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1098981675319574692) (lf 12618104419007622332438) (lf 811059)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819243169) (lf 139103322218709) (lf 70927023726655))) (node (node (node (lf 78582687194285503361908741) (lf 3457353) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284316102788) (lf 119311039013001) (lf 9003056068993060733092)) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (lf 7449485359) (lf 14027448521) (lf 15906676941)) (node (node (lf 117110136348821) (lf 116558836432926) (lf 117110136348821) (lf 117110136348821)) (lf 171531867422760) (lf 123709622509721) (lf 8121131093)) (node (node (lf 34636696870935) (lf 1597547) (lf 34636696870935) (lf 34636696870935)) (lf 1859779) (lf 69825498701903) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1794255) (lf 1071984270166999238)) (node (node (lf 82208726765350394861289480) (lf 123154966773776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702697) (lf 5704933395) (lf 16040911055)) (node (node (lf 18143619768341) (lf 14362001443) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021021) (lf 9150593986187843240088) (lf 8121147495)) (node (node (lf 53328528793629) (lf 16913072200) (lf 53328528793629) (lf 53328528793629)) (lf 125907571875973) (lf 140202699579599) (lf 3522835))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 14832738501) (lf 15638257893)) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 117112149942421) (lf 1071986469257216176)) (node (node (lf 17044376608787) (lf 126455112319016) (lf 17044376608787) (lf 17044376608787)) (lf 1564859) (lf 1810525) (lf 17114833147)) (node (node (lf 15100813471) (lf 136353804124246) (lf 15100813471) (lf 15100813471)) (lf 98531217785703672605851654) (lf 12987084341976450695200) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 12101424440460528091144) (lf 107598678076773038304280644)) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 16040845519) (lf 1925227)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 1098981675319459988) (lf 122609976631495) (lf 2007267)) (node (node (lf 121506840682651) (lf 13423370312) (lf 121506840682651) (lf 121506840682651)) (lf 12752224416) (lf 139103053717709) (lf 115457138711704186097745982))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 8560262138234951729288) (lf 61029942616135)) (node (node (lf 9961593105863934074886) (lf 3342721) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 14027432137) (lf 15906480301)) (node (node (lf 7822230220957885309074) (lf 126454441230366) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685107379) (lf 123709622493385) (lf 7852433461)) (node (node (lf 86441664369572614550798350) (lf 2064451) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 55531042054213) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 1053962173398220994) (lf 1071983720075411622)) (node (node (lf 6493974569610265067656) (lf 136349106503696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450159) (lf 14698586323) (lf 16040714415)) (node (node (lf 1677893641) (lf 1925155) (lf 1677893641) (lf 1677893641)) (lf 12684992669) (lf 1794139) (lf 7986798679)) (node (node (lf 18143888220177) (lf 125358553464916) (lf 18143888220177) (lf 18143888220177)) (lf 7822338331541218279556) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 92918464454791) (lf 3457381) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 14832738445) (lf 16712016103)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 121510330671253) (lf 974965)) (node (node (lf 87421711769747) (lf 16912810024) (lf 87421711769747) (lf 87421711769747)) (lf 1564831) (lf 53332555767885) (lf 17114816699)) (node (node (lf 10805813393) (lf 126458870415456) (lf 10805813393) (lf 10805813393)) (lf 113812943986823) (lf 123710025212065) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 2064619) (lf 99517145063557) (lf 99517145063557)) (lf 119310502125765) (lf 128108474425509)) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 1712209) (lf 1007723)) (node (node (lf 86321931657349) (lf 16912711708) (lf 86321931657349) (lf 86321931657349)) (lf 1458342) (lf 122060287959238) (lf 2056403)) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (lf 1597507) (lf 8265136760400524181660) (lf 140204511707358))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 647235) (lf 108203214755541699262988326)) (node (node (lf 96217938927759) (lf 9663963152) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 15101206729) (lf 9298226494919463764140)) (node (node (lf 47830433718291) (lf 16912728094) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 119311307448473) (lf 16712114357)) (node (node (lf 855771900802187406) (lf 116561655005256) (lf 855771900802187406) (lf 855771900802187406)) (lf 55531042021381) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 89464347790445215167578120) (lf 7315529805) (lf 57731273498665)) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 14698569875) (lf 16040960209)) (node (node (lf 119307280490633) (lf 98967321215016) (lf 119307280490633) (lf 119307280490633)) (lf 139100905971885) (lf 14832853203) (lf 136905574121688)) (node (node (lf 10625473221738958618640) (lf 136353669906516) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1630279) (lf 9371950412022486253726) (lf 3326231))) (node (node (node (lf 110512261111943) (lf 3424615) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 6375989319) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 9003002018649834406036) (lf 1007735)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 17114325151) (lf 12839366271999406604316) (lf 139104127525053)) (node (node (lf 15100813465) (lf 16913268832) (lf 15100813465) (lf 15100813465)) (lf 127008023109831) (lf 123709890896033) (lf 3522857)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 53331750395921) (lf 2056427)) (node (node (lf 117108257235077) (lf 98966650126366) (lf 117108257235077) (lf 117108257235077)) (lf 8120606761) (lf 136903762043093) (lf 1728691)) (node (node (lf 8117414155484147122316) (lf 15302418532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 811075) (lf 69825498701915) (lf 1148555359906676926))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 11745419399) (lf 1679555) (lf 131407277777063)) (node (node (lf 113811198697607) (lf 13087408144) (lf 113811198697607) (lf 113811198697607)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 69826438094895)) (node (node (lf 47830836371475) (lf 548899) (lf 47830836371475) (lf 47830836371475)) (lf 12685107357) (lf 136904298930329) (lf 16443547861)) (node (node (lf 999903581552459918) (lf 126457259802696) (lf 999903581552459918) (lf 999903581552459918)) (lf 125907840344261) (lf 140202833862815) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 14027432133) (lf 66527500738633)) (node (node (lf 1812111379) (lf 10201096216) (lf 1812111379) (lf 1812111379)) (lf 11879653521) (lf 12544200348022960848916) (lf 15906709681)) (node (node (lf 118757994471572) (lf 116559507521576) (lf 118757994471572) (lf 118757994471572)) (lf 1564735) (lf 16846151899) (lf 16712007896)) (node (node (lf 88521357598865) (lf 125358687682646) (lf 88521357598865) (lf 88521357598865)) (lf 47833655336967) (lf 53332689952801) (lf 3522841))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 7449731087) (lf 15638241449)) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025196665124454420) (lf 1761367) (lf 1007715)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325151) (lf 139103053766869) (lf 1139548160517701820)) (node (node (lf 319523) (lf 15772450916) (lf 319523) (lf 319523)) (lf 8486430125394151096454) (lf 1013431976714698912) (lf 3326251))))) (node (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 15772467302) (lf 55528894308389) (lf 55528894308389)) (lf 44535120437257) (lf 15504023779)) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 14966972615) (lf 15638012073)) (node (node (lf 83418980840616371454885892) (lf 117658213859356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1098981675319574676) (lf 12618104422856248573974) (lf 679987)) (node (node (lf 85837127663781805736230924) (lf 16912908340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685025441) (lf 139103322218701) (lf 115457138711704186634747998))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (lf 1026919682362613892) (lf 8560262142083443769540) (lf 9003074083391570215076)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 15101206735) (lf 15906676909)) (node (node (lf 117110136283269) (lf 117658348077086) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 136903762043081) (lf 8121131061)) (node (node (lf 34636696838159) (lf 1925315) (lf 34636696838159) (lf 34636696838159)) (lf 1613893) (lf 53332689936415) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (lf 2751782949) (lf 1925327) (lf 1071984270166999206)) (node (node (lf 82209907429028706310520840) (lf 126453501706256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318524493969) (lf 6107619411) (lf 16040911023)) (node (node (lf 1677910037) (lf 15033172003) (lf 1677910037) (lf 1677910037)) (lf 12685058221) (lf 9150562459341049888920) (lf 8121147479)) (node (node (lf 18144022437905) (lf 139651399532616) (lf 18144022437905) (lf 18144022437905)) (lf 125908377247941) (lf 122609976598687) (lf 3178773))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289417) (lf 15906480325) (lf 136904835916005)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 121510599237829) (lf 130857723101360)) (node (node (lf 32437673631771) (lf 11275165736) (lf 32437673631771) (lf 32437673631771)) (lf 12819325087) (lf 53332555817045) (lf 16980599003)) (node (node (lf 88521223381137) (lf 16913186902) (lf 88521223381137) (lf 88521223381137)) (lf 98531217821735768159698950) (lf 106390194929471084095471648) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 16643981419) (lf 99517413531813) (lf 99517413531813)) (lf 12101532526851584983048) (lf 107598678076773038304280612)) (node (node (lf 15944059559941) (lf 3375481) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 14966972559) (lf 893035)) (node (node (lf 99516339626131) (lf 10469859356) (lf 99516339626131) (lf 99516339626131)) (lf 12819259559) (lf 999917878962176198) (lf 2007251)) (node (node (lf 121508719730843) (lf 14227767363) (lf 121508719730843) (lf 121508719730843)) (lf 104466222547104) (lf 121510330736797) (lf 115457138711701987074490430))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 15101206733) (lf 139104127590605)) (node (node (lf 7822230220957683957892) (lf 10604077086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685107355) (lf 136904298930389) (lf 16980582645)) (node (node (lf 86441664369572614550765582) (lf 2064579) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 46734143692805) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 3288670245) (lf 1679437) (lf 1908841)) (node (node (lf 7674566190327676371080) (lf 16912613392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 14295916691) (lf 140203773452463)) (node (node (lf 10330320810210796666888) (lf 16643981347) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091053) (lf 6107586587) (lf 2039929)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (lf 8412634141899923931268) (lf 9371954918371161194654) (lf 3227927))) (node (node (node (lf 110510650499207) (lf 3506533) (lf 110510650499207) (lf 110510650499207)) (lf 1044931881915957384) (lf 1695823) (lf 15638257865)) (node (node (lf 15944596496403) (lf 15771828248) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 134704470204565) (lf 1007733)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 2089151) (lf 53332555767837) (lf 16846119099)) (node (node (lf 15100813469) (lf 15033262176) (lf 15100813469) (lf 15100813469)) (lf 127008023060679) (lf 123710025179297) (lf 3408169)))) (node (node (node (node (lf 106662426886276) (lf 3227973) (lf 106662426886276) (lf 106662426886276)) (node (lf 125906229469349) (lf 17046683755) (lf 125906229469349) (lf 125906229469349)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 53331750412361) (lf 1941739)) (node (node (lf 99516339658901) (lf 139648446742556) (lf 99516339658901) (lf 99516339658901)) (lf 1556646) (lf 122060220809414) (lf 2056371)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 565315) (lf 9298167940976811278492) (lf 140204511707326))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (lf 11342766215) (lf 745551) (lf 108203214782563847118569510)) (node (node (lf 113810124972175) (lf 92368640737296) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 123709085524113) (lf 1957999)) (node (node (lf 17044108140551) (lf 139648580960286) (lf 17044108140551) (lf 17044108140551)) (lf 33539064504349) (lf 136903762026649) (lf 16980549861)) (node (node (lf 999887088878043278) (lf 117661166649416) (lf 999887088878043278) (lf 999887088878043278)) (lf 97926681079912863791333380) (lf 140202833862871) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (lf 97318121824421) (lf 6241755205) (lf 66527500755017)) (node (node (lf 7674638256168252833928) (lf 10200834072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 8043744303020015894674) (lf 16040960177)) (node (node (lf 119307817394313) (lf 11274838056) (lf 119307817394313) (lf 119307817394313)) (lf 139100905971869) (lf 16846135515) (lf 16712106216)) (node (node (lf 88521357631641) (lf 16913170516) (lf 88521357631641) (lf 88521357631641)) (lf 47834058006599) (lf 1843297) (lf 3375385))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 7449731143) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (lf 3557187605) (lf 9002984002601856041108) (lf 974947)) (node (node (lf 837756402579759250) (lf 116560312827956) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 12839352759550854397980) (lf 1139548161054703836)) (node (node (lf 15100813457) (lf 139653010145376) (lf 15100813457) (lf 15100813457)) (lf 118211393151111) (lf 123709622460577) (lf 3162411)))) (node (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 17047715966) (lf 125905692565637) (lf 125905692565637)) (lf 119311039013061) (lf 9003074085041039229124)) (node (node (lf 918820095555379332) (lf 3219847) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 53331750363153) (lf 1941613)) (node (node (lf 117110136316053) (lf 10603749406) (lf 117110136316053) (lf 117110136316053)) (lf 8120606745) (lf 119311441764505) (lf 1126034062429536434)) (node (node (lf 8117414157133615890572) (lf 15435874371) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1614019) (lf 53332690001999) (lf 70927023808609))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (lf 15503581351) (lf 1794253) (lf 128108608413863)) (node (node (lf 927828394321764486) (lf 109960827043856) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450033) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 47830836371463) (lf 1597475) (lf 47830836371463) (lf 47830836371463)) (lf 16980091067) (lf 136903761928345) (lf 16443547829)) (node (node (lf 1318945) (lf 13422649416) (lf 1318945) (lf 1318945)) (lf 112713432342661) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 22541129293829) (lf 22541129293829)) (lf 128104984289447) (lf 14832771277) (lf 66527500738601)) (node (node (lf 3422724115) (lf 13087473688) (lf 3422724115) (lf 3422724115)) (lf 1450153) (lf 12544308438262509879316) (lf 15906513073)) (node (node (lf 118757524668552) (lf 117659019165736) (lf 118757524668552) (lf 118757524668552)) (lf 69823216705567) (lf 14967070875) (lf 2056315)) (node (node (lf 10805829785) (lf 126458199326806) (lf 10805829785) (lf 10805829785)) (lf 56629748359175) (lf 70925010313297) (lf 3277083))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 14027448519) (lf 136904835899593)) (node (node (lf 46731190509573) (lf 10469531676) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 12618104422856248672326) (lf 1007699)) (node (node (lf 981886983952621714) (lf 126455917625396) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551768223) (lf 121510733455517) (lf 9335178535360133824700)) (node (node (lf 417827) (lf 136354743648356) (lf 417827) (lf 417827)) (lf 8486466157489704943750) (lf 1013431976446263456) (lf 3522861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa510c3db09fd 0xc32511c3e10b3e 0xc4a181c3030e22 0x8541814a2585d6) (w 0x13042814a278242 0xa4c14a81969453 0xda41b982809457 0x1be437f878a86d3)) (q (w 0x28be450886a945b 0x140628386f90a01 0x141e3c0870b0ef9 0xc1a3bec5a30a01) (w 0x171428747818692 0x28ce45288449463 0x103c2808a35903e 0xc6251bc3db0cb6))) (q (q (w 0xdec3cb8a39856a 0x188c38686289477 0x97612e83888c47 0x1e52314c71b0c8d) (w 0xdc1e74a3d8e2a 0x1ddc27884f50d46 0x28fe26687390ece 0x624520c0e502ed)) (q (w 0x290e51987d68313 0x13ce27d870f09e5 0x1ce427dc7650eed 0x291e26084de948b) (w 0x1452524c8a51145 0x13da525c5b507d2 0x1df2526c1270786 0x1cbc27d477d8272)))) (q (q (q (w 0x26144c3898909f7 0x261c351897c949f 0x275c35189cc94a3 0x1cd439d8a1a94a7) (w 0x27d40f2893494ab 0xd9c1b8828094af 0x29660ef816086cf 0x26d252dc6030c61)) (q (w 0x275252ec5370a7e 0x297e52e89c30a6a 0x23c4470853311c5 0x14f44dc4a6194be) (w 0x14ec4e14a638a7e 0x239a531ca6313e6 0x298c47888e10a72 0x299e3b2877a94cb))) (q (q (w 0x29a642288a51075 0x29ae4f981e51265 0x29b60fa81df1251 0x29be1a5873b14cd) (w 0x228c538c8a510b1 0x29d653484e094e7 0x29de260872509fe 0x1ef63de88890e11)) (q (w 0x212a444c7330eb5 0x1e5a53cc877110e 0x1d941b78a7b8d86 0x29fe1be831694fb) (w 0x1842540c6890eb9 0xdf41894a838e06 0x2a1e450883c950b 0x178c26e8a8990b6))))) (q (q (q (q (w 0x21642f14a8b8982 0x2a3e351861e951b 0x2112548c6810c3d 0x2a4e27f8a7194e2) (w 0x218254ac2390c91 0xfbc289486190c6 0x2a663978758952f 0x178a54dc6ff0f0d)) (q (w 0x1c942718a9d9512 0x2a861dd84f0953f 0x1452551c7650ef1 0x1d1c53b4aa587e2) (w 0x2a9e32889ea94ef 0x502554c1e911ed 0x75c0da47cd8f9a 0x2ab6341875c9557))) (q (q (w 0x2abe47e811f1209 0x2612558c2d10501 0x13ca559c9750a7e 0xb7c1c94ab58776) (w 0x2ae625a8600956f 0x255204ec09d0335 0x25d255dc95d023e 0x261a55ec9b5023e)) (q (w 0x141a55fc7350e5e 0x1ec43e94ac18d46 0x1f4e38b87788f63 0x1ce44ea4ac38e22) (w 0x1ce44bb4ac58e5e 0x262408f89d8958f 0x2b1e39d8ac69593 0x20ca565c21704e1)))) (q (q (q (w 0x9d421c87fb10ae 0x1a643658280959b 0x1de4371833f069e 0x1cec3978984959f) (w 0x2b4e11b831495a3 0x44c56ac2ef060d 0x2b66089801695af 0x5a56dc2df0715)) (q (w 0x83c1814add87e2 0x2b8636586e295bf 0xd2c3bd4ae38d46 0x1bcc2714ae58e76) (w 0xdd41c844dd89ba 0x1ed43fe44e383be 0x1c3c28947fd84ea 0x2ba626584f495cf))) (q (q (w 0xc5a575c36f0625 0x2bbe1b68aed846e 0x1dea578c2f30625 0xa02579c3570e76) (w 0x1d2c50e4af58d56 0x2be63b4828095ef 0x25da3e7c88d0f9d 0x2abe55781170232)) (q (w 0x13d257dc7110629 0xc1a57ec5910e72 0x11742174aff85d6 0x1ed43ea4b01885a) (w 0x2c0e14682808fab 0x141a582c9ab002d 0x2012583c5930d52 0x2792402c84110c6)))))) (q (q (q (q (q (w 0x26da584c5290a7e 0x2c2658489c30a56 0x2c2e4368887107d 0x17aa586c61109c2) (w 0x4442794b0f9512 0x5a588c3bb0b1e 0xd5c1834b1385e6 0x2c5e1188316962b)) (q (w 0x25ea420c8631081 0xe8456e4b1983ea 0x2c6e16f827095bb 0x224a58ec69f0a0d) (w 0x2a1c4484893912a 0x2c864528870963f 0x1d843c54b2390d2 0x2c9e38e8314964b))) (q (q (w 0x1b8a594c7670ac5 0x1fec13a4b2b8d46 0x19dc11d826e8ff7 0x2cbe24486d0965b) (w 0x8e41f98b130629 0x2cc638887769627 0x5ce26a81730ac5 0x9c226ac2d504e1)) (q (w 0xe42599c2d1041e 0xb543754b3585be 0x1c2c3cc4b378d56 0x7a408b81629673) (w 0x248649080169677 0x1a1c13882970dc5 0xbac39d8b14967b 0x2cfe16f826e962b)))) (q (q (q (w 0xd441c94b418d0e 0x49c56c4b4383d2 0x2ad62c78ab495b3 0x5825a2c08302b5) (w 0x3b40af4b478106 0x2d2e1e086249693 0x10c23b7c76f0e3d 0x1d6a5a6c3bb095a)) (q (w 0x2d463998b4f8a66 0x2174411c8951045 0x2d562f48b538822 0x22ba5abc7650f29) (w 0x22343d44b5980ce 0xa025adc0090ff2 0x1dc25aec34306aa 0xbcc38f83130662))) (q (q (w 0x2d8631f875696bf 0xc225b1c7170f39 0x168427f4b6585d6 0x20825b4c74b16cf) (w 0x158a5b5c83d1142 0x187a5b6c1710b02 0xd641404b6f8d5e 0x29cc3c54345868a)) (q (w 0x1ece3da87b286b3 0x18323dac2ef01d5 0x20f443584db0e06 0x218c42647b78f6e) (w 0x2b560878ad4909b 0x1e2a5b8c10f1629 0xa025b9c35d0ebe 0x48458a4b7585e2))))) (q (q (q (q (w 0x15bc08084de96ef 0x1a7c3704b798e5a 0x2df639788f296f7 0x1cd43ab4b7f96c2) (w 0x81c33086109703 0x2e161b2838c9707 0x1c2c3ca850b0eb9 0xdbc3cb4b878eae)) (q (w 0x2d845c5c70b1713 0x1cbc3ab4b618c86 0x2a4e54985e4971b 0x187a5c7ca890bc9) (w 0x1ab42264b918d4a 0xe8437486e308fe 0x1ba414886e09727 0x2e5e53885e4972b))) (q (q (w 0x1d525cacb950501 0xa025ccc7330a3a 0x218c4134b9b8eda 0x1f723f9c7f3173b) (w 0xd341b347dd8f76 0x2e7e0ed83930722 0x23f25d0c3ad09b5 0x1ea40044ba381ee)) (q (w 0x1cc430f47a98f56 0x137c5348b668f57 0xe2a5b3c4c10e96 0x1b825d2c2b10556) (w 0x118435a4ba7897a 0x26225d4c6e30dd2 0x13443b74bab9702 0x25d41d6897c8edf)))) (q (q (q (w 0x8fc5ba8312975b 0x2ec601c83d0975f 0x1c7a5d9c2eb0609 0x2ebc1788bb58662) (w 0x260a5dbc23f0502 0x1eec3fa4bb985d6 0x2eee11a82808feb 0x9d23ddc7bb100d)) (q (w 0x8745d9480796b6 0x1fe63fc827496b7 0xa02417c82f0871 0x80c1814bbd8676) (w 0xd041404bbf8c22 0x1c0c5df434186a6 0x2f0631f8b8c977f 0xc1a5e1ca2f1041))) (q (q (w 0xa4c1834bc5806a 0x20964438824978f 0x18825d1c0fb1745 0x1c043c54bc98d62) (w 0x1f6654387d89797 0x225e6c56d09b5 0x25b23d1c7a50f46 0x1d5c55f831b0472)) (q (w 0x81c50047a58c7e 0x1e925e7c731157e 0x137a3d2cb7f1782 0x221c3f84b7f8ade) (w 0x15bc2f24bc18fb6 0x2f4e1ae8a2497a3 0x137a5cdc69d1735 0x78c1c447d98fb2))))))) (q (q (q (q (q (q (w 0x2f5e1be8a2497ab 0x2dc65b88b77002d 0x2dde2d08b9716d1 0x2da25cbc7650f2d) (w 0xf2c3124bd98982 0x2f761be879c97b7 0x17a25efc7110625 0x13ca5f0c50114e2)) (q (w 0x16844b74be38796 0xbcc38f4be592be 0x15bc5b34be7899e 0x21a45bd861297d3) (w 0x19845ec8845114a 0x280450f8bcf075a 0x275c4f389c512da 0x1c8439787310f2a))) (q (q (w 0x1cb45f44b7b8e16 0x11fc5bd875697d3 0xe841ea83fb090e 0x14ac3ae4b7b80a6) (w 0x18fc3218b7b17d7 0x1c7a5bdc7a50472 0x4045f44bed89ae 0x222629b888897d3)) (q (w 0x18fc3d2853f0eb9 0x1e9431f888916f6 0x2dee04080d48f4b 0x6d25f7c59109e9) (w 0x2c3c5bc416d82da 0x5820dac4c10ade 0x2c2c26f4b0f83ba 0x7a40ae4bf18c1e)))) (q (q (q (w 0x2fd6265851097e7 0x102a5fbc2b30181 0x2d8c5424bf9903e 0x1cd43ad4b6386fa) (w 0x2ef61a38bbc97f7 0x1d725bdc2e116f5 0x2ffe4fb8bfd8a7a 0x14fc3ca848707f5)) (q (w 0x1d5c3ae8b870e16 0x2e1e0298bff0742 0x8e44b7831b1755 0x18fc5c38b6111ea) (w 0x103a5b0c7a50c86 0x132c27b47f38fe6 0x1ba423086e2970f 0x2ffe15980c29757))) (q (q (w 0x484600c28d0449 0xd2418383050726 0x1a0c3ad4c0383de 0x301e29c8aac980b) (w 0x21e430882470c69 0x1ca4413886310de 0x2eb44be840f0c06 0x19e4413c9750cb6)) (q (w 0x25dc3a6886387b6 0x1d5c291852f12f2 0x25fc4ba80690eb2 0x16bc2804c098636) (w 0xbac18a4c0b87b6 0x301c57d8c09181b 0xe341658bbc95f7 0x1cd43ac4c0f8722))))) (q (q (q (q (w 0x304e33c87569823 0xc1260ac5230eb1 0xa443bc8717051a 0x290e521814e982f) (w 0xdc460cc2cd0721 0x1f5c076814e9837 0x307e05a80d4983b 0x342610c2eb0621)) (q (w 0x2944e188cd096e 0x6bc02a806900c6 0x22543eb87e5029e 0x2964228849114a) (w 0x1e4435b84b50dcd 0x12dc21447e58dfe 0x15403183a7119a 0x1f5c434814f0c22))) (q (q (w 0x14b43f288a3114a 0x302c28189c30de6 0x16bc09c874d014a 0x2b3225bc6550c06) (w 0x27fa3f2c16702d2 0xa3410e8295096e 0xdbc1408a1d052e 0x28441ae836506d6)) (q (w 0x3b45d982031412 0xc1c09289130382 0xc6c4c2874105d6 0x30344c248458642) (w 0xc8457d831b1093 0x2bee44a88a89147 0x1d62052c0a51451 0x1d5a611c7330a5e)))) (q (q (q (w 0x309e39a8c258cda 0x104a614c7110621 0x19b43244b6b96d6 0x228c4248c250e1a) (w 0x144a424c3210636 0x1c3c39a89790a46 0x30ae60a89789147 0xe4c2f9850713cd)) (q (w 0xa045d98297051a 0x28941588365177a 0x30b660a875913c6 0x2eca617c7f504a9) (w 0x30c61758bc5978a 0xc6c4518c2d1855 0xac418948a39092 0xc1c61acbbd1867))) (q (q (w 0x143a61bc2eb1422 0x12ac22684d10b62 0x30e629084290946 0x284401a8c351765) (w 0x30d64c28c3705d6 0x27261dc4d30a25 0x113414081ef0b12 0x16e41b2812b02fe)) (q (w 0x292c5de84e509a2 0x30e42898515144a 0x30ec582804b047a 0x2764d58a110a42) (w 0x11340f785890335 0x13442da812b02fe 0x30ec28985150996 0xeb454184e08337)))))) (q (q (q (q (q (w 0x14644ea84e58e52 0x228441f886b0336 0x9543f887ef110e 0xa5410189ff0cc2) (w 0x2ef41408bb3043a 0x2894158836d06ca 0x3b44d58a110456 0x270c034809d1386)) (q (w 0x50c61b8c35013a 0x18f43754589930a 0x16dc3cc47ef8dce 0x17bc2894c3586de) (w 0x29542c445ef8a2e 0xc6c451898513ca 0x2b622c4c8490642 0xc1c4d588450482))) (q (q (w 0xbac1b6893314aa 0xc6c4c282b1177a 0xe4a422c3211422 0x21144ea80a5037e) (w 0xc1c14a828d01da 0x1d2c2d78a551766 0x24cc50e82810272 0xdb41b78365177a)) (q (w 0xbac508835d0562 0x2116190831b130a 0x13c2451c5af1439 0x29a426f4c37878e) (w 0x21145124c399452 0x2124190831b130a 0x18c45f48458b12 0xbac6194c3d80d2)))) (q (q (q (w 0x1c7c07484d69867 0x2ef434e844b134e 0xbac39a8bb316ca 0xd2c50a8bbc89af) (w 0x310609c8934987f 0x6fc2f9814f0a0e 0xa5c512839306da 0x30fc6188225051a)) (q (w 0x310e39a875901ee 0x2ef427080ed060d 0x242c4888729075a 0x221c41f87db1886) (w 0x8ac03482550fe2 0xbac3338c030c9e 0x90c31d84d70406 0x14bc6198b81048a))) (q (q (w 0x130427e87350eb2 0x9545e0814e9887 0x7dc4918c3d0272 0x28941c9836d037e) (w 0x3dc6188225051a 0x310c4e08903177a 0x300c29c864f0456 0x135c10182eb0cce)) (q (w 0x2e0412282430c76 0x1cd43ac852f1866 0x4e44924bc189fa 0x1f6c1b681bf029e) (w 0xa344438a250726 0x95411280ed0fe2 0x2ef40348c31060e 0x80c5e089d3136a))))) (q (q (q (q (w 0x90c31d866709ae 0x13f411582451866 0x14bc5c0864f05d6 0x135e39a87590a72) (w 0xa0434e844b17d9 0x4ac601821d0c2a 0x2e041758bb3060e 0x185639a87590a5e)) (q (w 0x1a74225869b17d9 0x28941b28615177a 0x440058013047a 0xbac3ac852f09ae) (w 0x13f40a182450e6a 0x25d4034886289af 0x1d64297853912ee 0xd3414046158eae))) (q (q (w 0x1f740a7463b867a 0x1fc61d386268fb7 0x1852431c2d90501 0x25fc55f874d0636) (w 0xb641c946158636 0x2fb655f8c249783 0x18523ecc7d9029d 0xc6c26b861597da)) (q (w 0x310e39484e09867 0x2112622c67f0eb5 0x162642485891866 0x9e417682250609) (w 0x21261b78a24908b 0x1c2c61a4c47943a 0xc5a624c9791856 0x26241b78c491866)))) (q (q (q (w 0x30ce190831b130a 0x1cd460684d71859 0xc846198c4709af 0x30ce4508872985b) (w 0x19841d687f304a9 0xa044ea821d13fe 0xc1c1b2820315b2 0x8fc5de8a25060a)) (q (w 0xf54606822b00a6 0x135c50882eb0742 0x14c18a47f380d2 0x1fce52a87f29897) (w 0x90c626c36b1449 0x1fcc1758c4b181a 0x2f0c20747f3848a 0x1fce19087f29787))) (q (q (w 0x313e35c86bb1599 0x292628c7030c69 0x16bc0e08295051a 0x24cc140874b0272) (w 0xd741b6836513ca 0x90c51289d507de 0x2e9448980ed15b2 0xd2c5b883071766)) (q (w 0x270c6068a1b14aa 0xe841228c4b0fe6 0x30b426b8a1105d6 0x89226bc3210b12) (w 0x209c4bb47f38072 0xc844c287310e66 0x302418d897500d2 0xf544bf8749180e)))))))) (q (q (q (q (q (q (q (w 0x135c4c28589185a 0x1d722c4c3210636 0x148c3ae4b718cda 0x26145f685889813) (w 0x135e190831b09ae 0x1d6a2c4ca35081d 0xac41214a358ce6 0x2c9c616c31317db)) (q (w 0x312c5f64c538e3a 0x2fb628983150626 0x5840af81eb025d 0x90c008800b0096) (w 0x7ae18a83130562 0x21cc207824d0c69 0x2e0c43588a11042 0x236c126c603075a))) (q (q (w 0x1c84398873511d2 0x196c1ed874d0eae 0x14bc53288e511c6 0x175c3ae853d0a46) (w 0x1d34126486b8e9e 0x315635b8b88849b 0xe441c9836b0c75 0xa0431d8b8498af)) (q (w 0x316662b82d9059a 0x21a420782510c21 0x94643888a5103e 0x236c606822b0c6a) (w 0x180c39483ad049a 0x23a2126c74d07b6 0x21ac327824d0cf2 0x23942eb874f14ca)))) (q (q (q (w 0x1d6429788e3182a 0xd1c5e0424d96fa 0x21c634189c090d7 0x1de25e0cb0b0c19) (w 0x2bec43a4c5b8d3e 0x31763188afb8f22 0x20f243bc88710ed 0x31244c4483d9866)) (q (w 0x17fa619c74d0e92 0x7aa624c4a70b6a 0x1cd43998711048a 0x93462fc53d0eb2) (w 0x1a0c4da424d89ae 0x29c054880698c3 0x6ac0d7816702ca 0x1ccc3ac40a98386))) (q (q (w 0x318e5ef8758900f 0x135c1268c5f11d5 0x1adc1ea864c849b 0x287c2d7893498bf) (w 0x18fc18a4c6593ce 0x8ac18a4c678a26 0x21b6443886c98d3 0x221e0b0802902b9)) (q (w 0x1d6a635c56509e5 0x14f45b84c6d8e62 0xaac1c84c6f849a 0xd1c5de836718e3) (w 0xe4c16b836698e7 0x2d415e4c75871a 0x2ef463983670596 0xc1a05acc75068e))))) (q (q (q (q (w 0x31de3bd8c738e2e 0x136c270856501da 0x1c5c62d861298f3 0x316e18683070406) (w 0xe4c1b2836b10c5 0x2df46124863871a 0x93626b824d18de 0x23bc637cc4d1779)) (q (w 0x31ee478831d11b6 0x1d4c2818a33111d 0x2e941884c7d8982 0xc7446d82eb06d6) (w 0x32061b2828098ff 0x303446d4c83843a 0xdbc1884c85863a 0x322639d88f2990f))) (q (q (w 0x5a645c5f30a21 0x144428a80e91896 0x443f78242991b 0x16142fa8c8f8256) (w 0x23cc2838c030726 0x87414682970436 0xbac1228bb3060e 0x90a10dc8ef0502)) (q (w 0x86a601cc4b07de 0xc7446d83651912 0x23c463d8c8518fe 0xa401583028437) (w 0xc7451288da98f7 0x93426b821b11e2 0x1d4c58f84de8437 0x198c32c89bc963f)))) (q (q (q (w 0x321639289d698ff 0x2852644c6a30ef1 0x324634e86970ef2 0x2ecc1c9828d0502) (w 0xd940fa8c93987e 0x32566068a250562 0x1922581c2ad1605 0xbb45814c97809a)) (q (w 0xc361c98307061a 0x32661b583651925 0x13da63ec74718f9 0xda460c4c9b823e) (w 0x1c3438d8304993b 0x32863618794993f 0x328e3a084cb1935 0xda41c882af0f2d))) (q (q (w 0x1ece3d98008994b 0x6140c380910fc9 0x16dc28a41c38386 0x181c3328648994f) (w 0x32ae14886269953 0xc42656c0670825 0x218a638c36b18e2 0xbac6388caf977a)) (q (w 0x32ce1b28b029963 0x29541a58c990719 0x12c18a4c999436 0xc5265bc161196b) (w 0x28546574cb98482 0xbac64a873b18e2 0xdac5de4c9583ea 0x2852657c3930722)))))) (q (q (q (q (q (w 0xf6c31b4cbb8696 0x32f636182428c6f 0xc2265fc02b0449 0x1e5a660c73f0442) (w 0x1d9451d4cc38d6e 0x331662682809477 0x3312663c3550686 0x180c3194cc98ed2)) (q (w 0x2f1e5e383089997 0x3336115835d062d 0xde418b82b30375 0x33461b48a24999f) (w 0xf6c669c6030c69 0x323c18a4cd58e9a 0xa5c28385850bea 0xd41b2836b0502))) (q (q (w 0xc1c182838b03de 0x91439d834b195e 0x323e17588ef057e 0x23ca66bc2bf0715) (w 0x212447a4c8f991e 0x86c1908c8e99b3 0x28ec5ae4c8f992a 0x2e6c3cb4cdb85d6)) (q (w 0x13dc1e0822499bb 0x3a438f4cdf8612 0x338e5088c6e99c3 0x1d2c05281bf1931) (w 0xa5418380ed0b5e 0xbac09c8a55060a 0x28240e084b6814b 0x49462582411226)))) (q (q (q (w 0x27fc05289d515b2 0x3b414a8297043a 0xafc52a8307060a 0x24cc1ae89ab05d6) (w 0xdac1b2828106da 0x272052ca1119ae 0x1c3c1838305006a 0xc542908c030a26)) (q (w 0x161c283409d85d6 0xff4582864116be 0x16d4625850d089a 0x2844646819b0b62) (w 0x141a0cdc3151356 0x66c64c8a1b0be6 0xc1401a8295052e 0xd94140836d060e))) (q (q (w 0xdac04e82eb1422 0x279452a824519ae 0x23c41758315014a 0x212450e8ce30f06) (w 0x446128242813b 0xc1c1c981ef0256 0x31342978c3f1862 0x27439a8c0d1822)) (q (w 0x93c15f824505d6 0x2766478c950436 0x794052c3670721 0xeb439482508337) (w 0x23a41ed860319aa 0x193c612867911d6 0x44005812a8383 0x93e44a88748437))))) (q (q (q (q (w 0x13d2128c72518f9 0xdac60c44b78b0a 0xd3c19f82810a1b 0x260c2eb8b190c83) (w 0x2744c3809d063a 0xcfc1404875863a 0x2c644314895869e 0x27418e89830bae)) (q (w 0x9f41ad487590ea 0xabc5cb49ab84ee 0x1c5c3cb42af912a 0xd9414d828095b3) (w 0x300e303864496bf 0x143450888951435 0x30e260cc87503ea 0x30644314c398982))) (q (q (w 0x21d643a81f51422 0x225260cc6b70c99 0xb427b4c7d859a 0x323e1b68316991b) (w 0x1c443998b7103d5 0x14f404e82450eb2 0x204c3f341eb90ea 0x21d66338bec8fcf)) (q (w 0x319e46d83211309 0x325618e831b11e1 0x185446d4c6798ce 0x185604e81eb18ce) (w 0x30cc41383d50a25 0x94c6038b7112fe 0x148c611897709ae 0x14c1214253813a)))) (q (q (q (w 0x1cc412944d78a26 0x18544bc8c2b0e1e 0x2740f58c6711b6 0x92c0e0875684a7) (w 0x238c60388e1049a 0xc6c04e8c671846 0x319c5be81eb04a6 0x7ac129831b013a)) (q (w 0x23945be8c148383 0x319c129831b0382 0x2bda04ec09d03d6 0x1b2c5cd41c18e8e) (w 0x189a0f5c79b0f32 0xddc3cc424b8e26 0x1de2126cb9b0502 0xc1c18687170d2e))) (q (q (w 0x2802129c34b071a 0x892186c9c5075a 0x2ffa1bbc031052a 0x13c5fb4615809e) (w 0x1dc634e8770904f 0xffa368c6990da1 0xe841fe43ff8742 0x18261d2860887fb)) (q (w 0xf4a1fdc3a107f5 0xe7c1e643d3873e 0xf3e1cf83ce879b 0x292a1e8c39f07a1) (w 0x1a5c35a4a4b8a42 0x2bde34c8b2e8d6b 0x2ec2597c7351765 0x1cbc5e74b7d873e))))))) (q (q (q (q (q (q (w 0x2d9639a8b649737 0x1e025d8c51f1945 0x1a3c3504781822e 0x8be0fe822e8d43) (w 0xee2174c1ff05d1 0xe5c1db43b9872e 0xf9e1cc83e6876f 0x1b021f2c39907c9)) (q (w 0x1a4435f46c18d22 0x181634986048d7f 0x2d2a596c0751659 0x1cdc5e44b4b8e7a) (w 0x2f3e39e8bda9793 0x33525edc7411935 0x1d345104bf78ca6 0x288e3a68a229443))) (q (q (w 0x302a5c1c72b1705 0xd5460b4bff8272 0x2cf616a8b3c980f 0x31d25c9c27b1725) (w 0x112451f4c0b83c6 0x2c4e1d08b12947f 0x2d260bc691189d 0x1cec63c40b583c6)) (q (w 0x30ce39d8c5a9857 0x223d7c7af0011 0x1eb400447a78f4e 0x963dc80248013) (w 0x9d2071c7c501c5 0x1ffc14542758fee 0xba640082e88517 0x10e2194c80d0651)))) (q (q (q (w 0x20b421c47ad9056 0x1f1641884388f73 0x10e23fbc8330871 0x21442a84439906a) (w 0x154642985508fff 0x1c22302c8670c09 0x229419447099116 0x1ffe45287fe8653)) (q (w 0x1c222a8c8a10aa1 0x204c3f147099142 0x1f0e40987c28fc7 0x38a012c8130049) (w 0x204c14540e39026 0x1f2e44e87ca8517 0x1eb213ac89d04e9 0x227c3d347ad913a))) (q (q (w 0xba644f82e88f4f 0x1faa3dcc89f0f71 0x223440b47eb911a 0x2036446881a9003) (w 0x22409c8851105 0x22143e24009910a 0x1efe42b87be8f8b 0x1fda3d7c8570f5d)) (q (w 0x20443e047f790ae 0x1f8640887e08f83 0x5a408c9a7002d 0xe8c00b44438886) (w 0xe7e1cf80168747 0x5a40bc93f002d 0xe5400b481b934a 0xe861d08016872b))))) (q (q (q (q (w 0x5a1d2c3a5002d 0x112400b443d887a 0x20ae4ac80168893 0x5a416c99d002d) (w 0x264400b4831931a 0x20d64d780169067 0x5a428c9b3002d 0x268400b4853932a)) (q (w 0x219e46f801690af 0x5a441c999002d 0x22f400b488592e6 0x5e48080169117) (w 0x113200ac0150899 0x4c226400f801e 0x113639a8c308027 0x301a302c2010c09))) (q (q (w 0x2ebc18b488d8e76 0x227e21f8a3e913b 0x184a157c381055d 0x197c4dd48a1840e) (w 0xf0421848a58cc6 0x237e25a88bd8cf6 0x24061848bc7197d 0x3c00980151609)) (q (w 0xa6c3bd493f9422 0x85c177830892b3 0x26361b4831292e7 0x2646086811d1055) (w 0x265625a8687085d 0x266639287231399 0x26764ba83db12fd 0x140426483dd0f51)))) (q (q (q (w 0x85418449a18a06 0x273432e89b4934b 0x26be3a38a28934f 0x26ce59382370745) (w 0x25f251fc7231401 0x25f25d7c7230e4e 0x2712603c9750cba 0x191a618ca010cba)) (q (w 0xdcc1c84c4f8472 0xabe44a82af18b7 0xe3416582d71901 0xdac1c84c758726) (w 0x31d444a82cb18f3 0x32661d384f898eb 0x332157c2af0719 0xc1264dc2ad056e))) (q (q (w 0x211642282ed006a 0xe3444682ad0502 0x67a651c2530726 0x137265fc30306ee) (w 0x3b45df4cd581ee 0x28bc39484dd09b6 0x166428b4bbf950e 0x1dec1488af899af)) (q (w 0x14743ac4af98a0e 0x1d943cc4ce38e66 0xd2c39d8ca299cb 0xd414b82249947) (w 0x1dec38b8305060e 0x21141834ce78a0e 0xb2c140484585da 0x16745924ce985ae)))))) (q (q (q (q (q (w 0x33ae38a8512964b 0x33b635b85990f29 0x1d9c2e084d116d9 0xbbc26980ea96db) (w 0x2c9453985e499df 0xc4a678c5670b3a 0x33d61758cf386da 0x179267bc56709b5)) (q (w 0x33ee2b38cf98b3a 0x33f61b6836f126d 0x2a1c5248a2d09bd 0x33fe2f2885b10b2) (w 0x3392680c7690ef5 0x34162e48d0386ea 0x33e23e4c0090f91 0xb5c0514cf98ad2))) (q (q (w 0x11a405142d788d2 0x34261f48a309a0f 0x1dec235857d127d 0x2a82235c7651546) (w 0x4c4284aa18b1a 0x1e2a685ca19001e 0x183c4a44d0d86be 0x1e72687c1fb0402)) (q (w 0x146c27a4d1186de 0x29363a08a4c9a27 0x34561cd839709b5 0xa8e15182a50f1d) (w 0x1a8268bc6b70dcd 0x346634787ad10fa 0x144268dc3ef0a1d 0x183a68ec4cb0a36)))) (q (q (q (w 0xd1c0f54d1f8d26 0x41a690c36f0716 0x11c31a41078f92 0x11d423d86308f93) (w 0xd2c1a4891488f7 0x1cec1a58afe9a47 0x11602287c89a4b 0x18323e4c6c30dd1)) (q (w 0x125c4174d278c06 0x1cec1a58bb29a53 0x34b64248a1e9a57 0x10ce21b84330941) (w 0x26b44d88a7d133d 0x34be1b7838a886f 0x215407880ef0aed 0x3be41787c50f52))) (q (q (w 0x1dea2bbc4cb1a25 0x1e1a689c30b0e2e 0xc0a698c6950d22 0x116c3064d339a46) (w 0x344e39d8d1288b7 0x34d63a286030089 0x334a69bc4cb09f1 0x1a7c3bb4cd38e8a)) (q (w 0x34ee03484109a73 0xe7a68fc68f1a3d 0x127c2094d3d8072 0x141c35582249a7f) (w 0x35066958d25006a 0x20b26a1c03907a5 0x351600780150026 0x20d26a3c7451995))))) (q (q (q (q (w 0x2e7444c4d49824e 0x3536361864a9a97 0x14526a7c35d0f15 0x80c3094d518b32) (w 0x114422a87b69aa7 0x1a3c349860c88ab 0x13dc23285968f6f 0x225e43b88969aab)) (q (w 0xd546abc6ab1545 0x21141404d598e76 0x357600a83a09ab7 0x357e363823f0c8d) (w 0xdbc69082d903d5 0x3c00988529a43 0x3526b0c9e3002a 0xdac1c54d6385c6))) (q (q (w 0x359e1b6838a9acb 0xbbc0898bc719bd 0x144a66fca4d0e82 0x2d4c2f54d6987e2) (w 0x356e5ae8d5a9ad7 0x1bd63c786f50f19 0x7aa3c6c7690efd 0xda466e478f86d2)) (q (w 0x103a66ec2d9059a 0x1b0c5d54d6d8762 0x35be3618cdd0cde 0x346e28d84cb1a35) (w 0x192432282b50501 0x1dec35587130ed2 0xd741c54d718a0e 0x19bc1f7842e9ae7)))) (q (q (q (w 0x1294256893e9aeb 0x132c28e85109aef 0x13dc23283ce9af3 0x340898d7b89ea) (w 0x35fe3b487789afb 0x360649a85a9143d 0x1cd45d9844d0449 0x3616363864a9b07)) (q (w 0x2d746c3c6ab0ef1 0x1e4c38f4d898502 0x19b42848609144a 0xbac39a8b810eb2) (w 0x1a6c284871e8f27 0x1cd43c987590d3a 0x4c69e450985d6 0x7ae1bf81ea8f27))) (q (q (w 0x362e2d2859d0fed 0x36362d2859d105d 0x342a67bc4c319ed 0x13d2685ca19002a) (w 0x178a6c7c4cb0a3a 0xae45de4d9190be 0x78c60580b5181e 0xb641668280816b)) (q (w 0x1a743ca8a18981f 0x35641b44d938d32 0x365e38b83089b2b 0xe2a6ccc1910255) (w 0xf5428b4d9b981e 0x367e1fc85129b3b 0xe4a6d0c85b0bc5 0xfc46ae4da385c6))))))))) (q (q (q (q (q (q (q (q (w 0xa5c35a4d5d87d2 0x369e2658a4c9b4b 0x10b26d4c3bf0861 0x1822580cb0107a6) (w 0xb421346098d36 0xf4c2134dab885e 0x36be08984f69b5b 0x36c62f28a8909bd)) (q (w 0xe8a6d9c8610bc9 0x29cc3c34db589a6 0x1b2c3cb4a738bca 0x1aa42c68a449b6f) (w 0x2d463418b509b73 0x150a6cdc8451b35 0x19469f4dbb8d06 0x102c23a85e89a7f))) (q (q (w 0x34544c74475892e 0x36fe23383ce9b7b 0x18c223dc47b0bd1 0x11ec6e0c47308e2) (w 0xe5c205898a88f7 0x169c2f44dc38732 0x371611883108b4f 0x19126e3c5bf0a1d)) (q (w 0x30e26e4c6c30cde 0x224c3a94dcb8e4a 0x19145b086469b9b 0x14ac3ac4b618f06) (w 0x374643088989b9f 0x47c1834dd38bca 0x375e08b8b149bab 0x37660e9849f0bd1)))) (q (q (q (w 0xffa6edc22b062d 0x1ccc27b4ddd890e 0x37862608b1e9bbf 0x94a6f1c3ef1875) (w 0x31f41c842538e76 0x17b43bd4c7d871a 0x379e32b87529bcb 0x2a626f4c04b1055)) (q (w 0x1a8c3bb4deb8a7a 0x1d9c6f7c7371bdb 0x31f61b68c7c9be3 0x2642157c36f055d) (w 0x5740b08513009a 0x19044314df38996 0x25a46fac1f50c83 0x37e633689649bef))) (q (q (w 0xc4a6fdc6c319b9 0xdbc1c8432d865a 0x37fe0fa81609bfb 0x103a6fbcdf712d9) (w 0x1341fe4e01875a 0x380e28885130b6a 0xc4c18b82f31bd1 0x12c64b4de9910e)) (q (w 0x381635286ea992f 0x305a703c7310eb1 0x32dc4c84e098936 0x259460c86f4996f) (w 0x2d5442c83db1492 0x25aa60cc5a10bd2 0x306660c879f0eb2 0x306660c836f12dd))))) (q (q (q (q (w 0x22dc1ae81d1093e 0x1ac026895b062e 0x1c6c02a80730096 0x37cc65b895f02c2) (w 0x23ec4c88df712c2 0x32da705c64f0232 0x3062705ce0b0e22 0x257c65b87110e36)) (q (w 0xd7402680551be6 0x23ec0e8804b062e 0x1ac45b849f0232 0x26440b0807312b6) (w 0x325a60ccdf712c2 0x19744b289630c0e 0x22244b54cb78cae 0x1cc4ad8c19196e))) (q (q (w 0x5744c88e0b02c2 0xc54025815e9833 0x179453885029be7 0x3836341895a9c17) (w 0x183423d820b1a31 0x28bc59088610c22 0x1d4c448888f1132 0x258c4b287470c06)) (q (w 0x35a41e0866f12be 0xe9c327872712ae 0xf54289895e9c1f 0x208c3a9840b0e8e) (w 0x127c2f4885d1126 0x26441d38e0f12b6 0x15c42b484f509e2 0x193c39381bf0aca)))) (q (q (q (w 0x25bc53e896c9c1f 0x1d4c3a2874312ca 0x1c9c2f2885d1126 0x168c288895e9c23) (w 0x383c7084e138b32 0x7c445b864f1c26 0x246c0df81e911f6 0x22543bc4e0f83be)) (q (w 0xdbc5cb86cb0da6 0x1e7c4b7896d0eca 0xe0c3bd4e1392d2 0x17942b2831312da) (w 0x168c3a9889910c2 0x1c74265895f0e8e 0x193c7098e0f0e2a 0x6fc39381df1236))) (q (q (w 0x384e39c896c9c1f 0x383a70ac71d0625 0x361c4b64e0f9c26 0xe0c15883650502) (w 0x1c544b48313164e 0x2a8a709c71d0e1e 0x1b2c44a838b0dae 0x385e5cb87390daf)) (q (w 0x1e7c4b7896d06de 0x1b5c5cb4e1992d2 0x386e5ef896d0daf 0x14c18b4e1d92d2) (w 0x13dc0a88991085a 0x2594120882a9c3f 0xc4c18b865105e6 0x387c1e183c112c6)))))) (q (q (q (q (q (w 0x1adc16c86e29c3f 0x18843c383cb0446 0x181c3518a490c3e 0x17a44b2896310b2) (w 0x256c24f86570cba 0x7c445b81bf1c3e 0x77c48d85a90e86 0x12541788b949c43)) (q (w 0xc4c18b823d0d6e 0x21844c887870bd2 0x223c44c84f51492 0x388470887530aca) (w 0x1d0c39382f512d2 0x38744b7896d0b52 0x246c0df8e0f1c26 0x8f418b4b9583be))) (q (q (w 0x1dec4c888951c43 0x88a4c8c96909ea 0x1de41e58e23869e 0x181c351861f0c42) (w 0x195c32e896512c6 0x15947088e1f12b6 0x25b45ca875f1322 0x38744b785a905ea)) (q (w 0x246c0df8e0f1c26 0x1baa4c8cbdf03be 0x361a5cac4950d56 0x2164524878b0ebe) (w 0x179e3a1896d0bce 0x15946c3c6ab0a0d 0x25b439c8b950bce 0xdbc140896f0b52)))) (q (q (q (w 0xe0c1c2836b06ca 0x383c4b4899106ba 0x25ac0ef891b1c32 0x258460c81bf100e) (w 0x37443a945e79bee 0x2e566f481609323 0x246c2d48ce512dd 0x30662cc8b9503be)) (q (w 0x14c15a86430485 0x24c60b89649bd3 0xd3c0c3889d0122 0x255c49c8969066a) (w 0x29cc2a9835f0ef6 0x2e5c4b785d1145a 0x121c38b87111bd2 0x144c18983170a22))) (q (q (w 0x12fc26084c312be 0x29245bc86f90dfe 0x216c42c87e3150e 0x4042b78bd110ca) (w 0x7a40ef88fb1236 0x25b432089611832 0x179c4ae8df712d2 0x22dc0f88b9494e7)) (q (w 0x6fc5ca4a7394e6 0x30665ef86d6972b 0x29cc3cf8e1b12dd 0x37dc4b08b9512d2) (w 0x2e56631896a94e7 0x2a644b64a7394e6 0x383e4b4864098c7 0x23ec080856f19fd))))) (q (q (q (q (w 0x384e39681bf03d2 0x25ac3cf896d1c1e 0x25bc48d85a918c6 0x29cc1ae836f06da) (w 0x179c4ae8df712c2 0x29ce59385128bcf 0x318e1a68ca50c75 0x31b2652c0730745)) (q (w 0x45c5f94c6d8cfe 0xff25f9c5e712aa 0x38662888e0f890e 0x7740ae4e1b8a26) (w 0x2c3e0358b0e9c3b 0x387408d810b1055 0x1a8c6cd4b0f961e 0x1cec1a58d951546))) (q (q (w 0x38763cf896f12da 0x387e4b48c1112d6 0x389643583690719 0x22da713c99117a1) (w 0x7140e8891b161e 0x179c4248954961f 0x256c32b89649c53 0x38b61a5896c9c57)) (q (w 0x38be08d8c7b02bd 0xc1c718c73b12d9 0x38bc415810b05de 0x193c65b4e2f9c5a) (w 0x17ac42e88930ea6 0x1cc45b895b093e 0x1d0c392815f00d6 0x1c945e98cfe996f)))) (q (q (q (w 0x2c3c7178cb701da 0x2962587c56f1c3e 0x2f9428a891b009a 0x38bc58785990b52) (w 0x23ec4ae8e2912de 0x25842f3895517e6 0x30444b54b0f9bee 0x2c3e2f38955161e)) (q (w 0x179c4aa8969198d 0xa5c30e87f297e7 0x1c5c38e877917b6 0x47c5f983070606) (w 0x179c4aa8b0f0e82 0x187608f8afe8bcf 0xf6c5108ced0c61 0x179e2f3896c8fe7))) (q (q (w 0x3872587c07d02b1 0x1cc0ac4bf392d2 0x1e8c40a83b6996f 0x20565e38224876f) (w 0x33a663cd2512d9 0x10ac05780d505ae 0x71424a88b71236 0x17942f083d503a2)) (q (w 0xe3216bc8fb09fe 0xdd40dd80bb177a 0x16645f285a31236 0x2a1c519885b05ae) (w 0x378426f864f1076 0x42c47d882b0ade 0x54c0aa811b022e 0x25a45f98cc701da))))))) (q (q (q (q (q (q (w 0x13043928df712c2 0x257c3a3853512ba 0x179c29f896b0a52 0xacc65e879c97e7) (w 0x29fc0dd8717009e 0x33f448d81df150a 0x16642d08be50b46 0x14a44af8961197b)) (q (w 0x714679891a998f 0x20ac08480e711f6 0x5bc607838899db 0x13c11e8aab0c76) (w 0x2aae4b4836d062e 0xa04674809701ad 0x13c058831706ca 0x246c0e588b71ac6))) (q (q (w 0xdc67682d71556 0x17841ea84950856 0x28cc42d84ff0bca 0x137c327883b150e) (w 0x25a407681551bc2 0x14d44ae84c10e4a 0x25ac294895f0e8e 0x11dc1f2404f8a7e)) (q (w 0x29243d386f51032 0x33fc02388590206 0x72c5bb8e0b0bca 0xdb41b7891b12de) (w 0x24e4315831306ba 0x30b20aac4c112ae 0x1d4a16bc82b05e6 0x292444986f50c5a)))) (q (q (q (w 0x1794549885910ba 0xdb44b7891b0396 0xb5c18b8c8706ba 0x20c45b815512ca) (w 0x20ac0ac80d905e6 0x1d1c26087250802 0x257c0278cb712aa 0x257429f896b0a52)) (q (w 0x13e0278b0f0a6a 0x23ec42d8a8716f1 0x13c0df81e90bca 0x257c2608961198e) (w 0x255429a895d0a52 0x5561b78c18809f 0x1e7c4b782d792da 0x1ac43bf462d92d2))) (q (q (w 0x23ec0f486409557 0x18b4027856f12da 0x14fc4ae896b17e6 0x37dc4b089690a6a) (w 0x2aec692404f8bce 0x199c3ab4abb92aa 0x2fce65e895e961f 0x127c4b183ad1515)) (q (w 0x19e44aa856f0202 0x1d5c69288fb116e 0x6fc0a981e903e2 0x2fcc4b686410e5e) (w 0x14ac29b895f12ba 0x388c2834a8b92d2 0x187c31084e70796 0x258c4b286a30c0e))))) (q (q (q (q (w 0x1d4c327865d0cae 0x127c2f4885d1126 0x7c417a8727116e 0x190439c8abb037e) (w 0x2a2c4b5862d12d2 0x1d1c2a0896d09b2 0x256c545896b12be 0x37dc4b085e7009e)) (q (w 0x2aee3a0830689cf 0xc425f9c34d0711 0x31445104c198c52 0x1c4438d8a8e985b) (w 0x19741d3831312c6 0x384454f835d0c9e 0x15bc080849f1c26 0x349447d88b712aa))) (q (q (w 0x6fc0a981e903e2 0x25ac31689690c82 0x147c4ae896d1516 0xb5e4b482d68c5b) (w 0x139c16b862d12dd 0x25842f3804f12b6 0x19044b6404f9bee 0x25a42d4891b03be)) (q (w 0x179e38b831289cf 0x25bc316c36f0f32 0x13c2cc84e71517 0x1882027cdf712c2) (w 0x28a2273c6a7043a 0x1b4c3ca4c519466 0x138417d8610996f 0x19143d2864685f7)))) (q (q (q (w 0x2a1c51782fa997b 0x1ca45d042fb8e52 0x29a65108a691743 0x1882663cdd30ea5) (w 0x181c3d54ced8c0e 0xae451c46678cce 0x358e26585129473 0x1b5a6fbc74d1451)) (q (w 0x12543734e1186de 0x33561d68cd49c27 0x8fc3678ad9190d 0x38763888aea95b3) (w 0x33a45cf4e1f8eae 0x1cc4609433d867a 0xd442c88a669c47 0x38be39d8e109c53))) (q (q (w 0x1d7c719c3590bc9 0xa5c28387790aca 0xd9448d82810392 0x25a41ae836d06d6) (w 0x25bc3cf87430626 0xbac39d8d2b05ae 0x13c46c831f12aa 0x2554716896b12da)) (q (w 0x13c46c896b063e 0x38de3978c129c6b 0x14cc4ad8ddb17ed 0x28b4260835d12ba) (w 0x38e45108e0c9c73 0x383616b896f1c6a 0xd7407d8d9b12a9 0x23ec51684dd06a2)))))) (q (q (q (q (q (w 0x256c66a8ba1075a 0x257c671852712ba 0x13c46c89691c1a 0x38d471b89630e5e) (w 0x1d5c6fc82d712de 0x29244b6872f1532 0x21645438a331642 0x366e71a85e510b6)) (q (w 0xe2c71cc36b0501 0x1b7435587691c77 0xd4471ec5070ef6 0x15bc4b688fb0e5e) (w 0x38fe71a856512d2 0xe0c1b58af50a0d 0x1b741c54af586ca 0x3832721c5071c83))) (q (q (w 0x38365198b211492 0x1844722c2851a31 0x11d4724c60d1c8f 0x383440f885910d2) (w 0xd4447d85690ae2 0x19043ac8af51c86 0x15944ab89690e56 0x1ccc33689650c06)) (q (w 0x38fc4ae8ce312be 0x11d671a864f1b36 0x11d44aa834b19cd 0x38fc4ae87330aca) (w 0x11d671a8d9b0c16 0x383445b88591bb1 0x25a462c875903da 0x19b44b2804f11b2)))) (q (q (q (w 0x11d44b64e439c6a 0xc9407a814e88eb 0x1ee448d88090272 0x101c24b88b703c6) (w 0x25b42f48dd90c82 0x38342b487d710b2 0x25a4721875911f6 0x13c46c896712ae)) (q (w 0x1ccc6cd84570e9e 0x257471a8ce312be 0x1eca192c475075a 0x10e44d081350276) (w 0xc946fc4407905e 0x1ccc2a143259c6a 0x18c223ac7570eba 0x25b26cdc50114f2))) (q (q (w 0xc9671a8325171a 0x38d41928e2312c5 0x1cbc3418756864b 0xc944ad8e351c1b) (w 0x25a471e432592da 0x10440a485009c7b 0x18d2721cb9d109a 0xdac72188791bb6)) (q (w 0x257c1ed8e3d112a 0x177c71f895d19c6 0x13c46c89690aca 0x180c341895b0c9e) (w 0x25943a48c1312c6 0x25b439787570cda 0x177e16b896f1c6a 0x126c24b854f080d))))) (q (q (q (q (w 0x213472181851442 0x21ec43c80190fc6 0x8ac11e86351056 0xdac18982f3062e) (w 0x22544aa88fb01ea 0x38f419a834b06a2 0x259c4ab893912d2 0x258c301864f11b2)) (q (w 0x13c2ef87491826 0x19b44b2895f07b6 0x1cbc3ab868312b6 0xb5c4b7832512da) (w 0x1254721454f9c6a 0xad431a86e710f2 0x384a71ec3db0456 0x38f418b4e3f8d6e))) (q (q (w 0x303c1c588950eea 0x382271ec31305e2 0x18c42f1816702d2 0x1f9c43b88590356) (w 0x4e4427884b1466 0xa0448d828317fe 0xd741b2836b06da 0x255c49c89691c7a)) (q (w 0x258c301864f11b2 0xf6c2ef87491826 0x256c336896512be 0x150c2a7859111f6) (w 0x1d642eb87570d06 0x25b40278e350e5e 0x153e16b896f064a 0xadc1128c7b01a1)))) (q (q (q (w 0x7b421d85949c13 0x127c37388b70da2 0x255271ec5d7092a 0x2a1c5df84dd01f6) (w 0x1d9c71e85e310b6 0x2bd414086ab0ef2 0xd941c1838506d6 0x19b4327804f11b2)) (q (w 0x338c4ae83ad0bbe 0x1d5c341895b0a9e 0x38d43978c1312c6 0xb5c192896d0c82) (w 0x53420942d792d2 0x2174543882309ba 0x1f920a6c5e310b6 0x61c0c2860d0512))) (q (q (w 0x210c41f87e310da 0x225407b8cd50542 0xe2c47d891b066a 0x22dc17181ed03c6) (w 0x53424f849b092e 0x1ca41d6864105ae 0x177c2a78ce312ba 0x258c4b2895b0c06)) (q (w 0x304c327866d0d06 0x255c49c89690eae 0x1cbc02788d912ce 0x53671a832512da) (w 0x30e20c2c4cb09e1 0x149c3ad42898e96 0xcf460542d78cfe 0x74c45b81cf11f6)))))))) (q (q (q (q (q (q (q (w 0x23640a681c91236 0x90a0a6c969009e 0x149c51a43258c7a 0x153e1d68b0c867b) (w 0x177e39486030ca6 0x18f60f18ce90711 0x246a3f2c2cd0715 0x28d64b785a919ea)) (q (w 0x14c28b879917c9 0xc4c18b87170e3a 0x16a448d4e358b32 0x38f61b7836d12de) (w 0x1c5c51c8325190d 0xc963ab87990f36 0x6f40dd81db02f9 0xff415984451c87))) (q (q (w 0x14443d285270486 0x1c7417882f30a2e 0xc92159c313062e 0xacc48d43259672) (w 0xc944b78be50b52 0x5342cc8e3d1c6a 0x25546908a348567 0x1664159896b063e)) (q (w 0x53602788d9029a 0xace29683c109e1 0x23ec03280f7029d 0x6fc0fb81ef116e) (w 0x5344b0804f11b2 0x1f5c2d78c50864b 0x25840f283251236 0x3312192c74b029a)))) (q (q (q (w 0x1dec2838769052e 0xa5c3f747a59766 0xd941c282430502 0xbac5128c4d062a) (w 0x38c471685f71766 0x17de0a6896112d2 0x257c09c85af1871 0x4ac00885f6916f)) (q (w 0x2f140a6896103de 0x38c40278aff05d6 0x32cc65745f79c5a 0x2ecc4b485f7071a) (w 0x22da2fbce311c5a 0x141c2b285ed0a22 0x7bc09580e912da 0xa0448d8393052e))) (q (q (w 0xdac1b683651606 0xbac5e28bb312d2 0x38b47188aff01da 0x2574392804f11b2) (w 0x2584608896b0e86 0x21244b785f7029a 0x207c20845f7944a 0x28d62c28506916f)) (q (w 0x35a259cc4b50dd5 0x28d44b64be58996 0xdac1b28281052e 0x38b471889691766) (w 0x28940a689610bee 0x159457c83928bef 0x257c09c8289064a 0x225429c852312b6))))) (q (q (q (q (w 0x1cb44b48a990e5e 0x2584611895d01f6 0xdac18f896b029a 0xdb448d836f12de) (w 0x13c46c85f712aa 0x1c3c288432592da 0x257c2918c15146b 0x258419285990b5e)) (q (w 0x25bc18f896b029a 0x25541b6891b06de 0xc9602788d90bee 0x2e5248dcbc109c1) (w 0x23642fb8955063e 0x14125cac325009e 0x2084423840f0292 0x180c3a683db05f6))) (q (q (w 0x19b44b18965075a 0x14e44ad864f0cf2 0x2574291895f0982 0x25ac0a689611846) (w 0x23642fb8955063e 0x2f7c3ab4149809e 0xc7c4b583250292 0x13c46c85f712aa)) (q (w 0x7dc63a404f972a 0x5361a98b5a8293 0x382a192c3ad09b9 0x8e418a4353898e) (w 0xe2c6b28c808bef 0x2f06303871e972b 0x2f7e278803709e9 0xb7445d4c158e66)))) (q (q (q (w 0x1a2433a83fc98a3 0xc1c1778d3c98eb 0x15bc26e4c818606 0x1b2c3cd4caf81ee) (w 0x48c1e184f29967 0x38c61f586449c5b 0xc0a71ac65f0c21 0x352c2074e3d842e)) (q (w 0x5400783949a97 0x322639b8c889c97 0x5e60f481df02f1 0xe741cb82071c69) (w 0xa5c1114e358e4e 0x393e35189ac9c9b 0x2d0a728c3510a0d 0xb7c2714e5385be))) (q (q (w 0x395e0ef815c9cab 0x36f272cc08702bd 0x7a44cb88ff0ade 0x1dea72dc98f03ea) (w 0x3b453b4e5d86a2 0x39861e084f69cbf 0x398e1f784b51b55 0x1e6a732ccd3133d)) (q (w 0x262a733c6c90b96 0x36b2734c99f152e 0x14843548dad9b56 0x1de2735cb39096a) (w 0x1cdc3b28e6d869e 0x1ce425b4e6f8d62 0x14442438512896f 0x144c24385d09ce3)))))) (q (q (q (q (q (w 0x39d604081589ce7 0x39de27a846509ed 0xc1a6aacd5509e9 0x2744ab4e798e6a) (w 0x39f633687549cf7 0x1d520d6c1bf0359 0x12bc3004e7f8e5e 0x1c343618b609d03)) (q (w 0x1dda5b0c66d0eae 0x9ba741c3cf08ce 0x1cf47304e8580e2 0x3a1e39c8aa09cc3) (w 0x5f2744c4cb0a36 0x2fba2b0c7690ac2 0x132c28f87390232 0x3a2e252843097df))) (q (q (w 0x3a362b281bf0bc9 0x22ea747c1c90bc9 0x7d42fd4e91893e 0x3a5616f86ea9d27) (w 0x13ca74bc34b156d 0x33ba74cc11f0782 0x133c27a4cef8216 0x392e0098e4a9d37)) (q (w 0x392a6bfc6a31afd 0xab43734e4b9346 0x3a7e2678e609d3b 0xe5c1cc8d4b0ea5) (w 0x38a639c8e289a97 0x118427887150eed 0x1802750c73908ba 0x1a143ae4ea383ea)))) (q (q (q (w 0x3a9e26885109d4b 0x1d62754c10d0729 0x2c8431a4eab8a4e 0x3aa608e8ea89d5b) (w 0x1b8a757c4a50dd1 0x109a758c6eb0906 0xfa4252867b0782 0x3ad636686e29d67)) (q (w 0x3ade038807b0729 0x3a6275cc5a30bc9 0x147c5744e998a6a 0xf040c24ae9823e) (w 0x26a471b89ac830b 0x393e727861e9d77 0x127c47f81e71175 0x2e74430840b17a2))) (q (q (w 0xe5c1cc87531132 0x2c0a0f3c1bf0e4a 0x9bc18a831705e2 0x255c11c8ebd84da) (w 0x268c32b8663133e 0x13c42c689ac9d7f 0x187a760c4cb0e7a 0x1cdc36b4ec38e32)) (q (w 0x26c44d68ec586de 0x1cdc4d64ec78f3e 0x2a1c5a484e09d93 0x3b2e60689709693) (w 0x209445d849f0815 0x3b4270883f03e2 0xe6c1cc816102be 0x3b364c78725072e))))) (q (q (q (q (w 0xc4a763c9a31d8d 0x1c4c38d8c890706 0x268c32086a30c3e 0x255a767c9ad0e6e) (w 0x25c4179831d1d6e 0x25ca768ca250626 0xc524b9c73f0216 0x8e475b8ed385e6)) (q (w 0x195c331899f12ae 0x1894726861e9dab 0x247a76bc70f0e32 0x247a76cc9970b46) (w 0x16842d189b117ae 0x3b7618e89569db7 0x26b276fc23904d9 0x7d4770c9a30c82))) (q (q (w 0x3a7e0868e9e9dc7 0x3b3a772c07302c1 0x1c943a94ee78cf2 0x224402a8b489dd3) (w 0xe5c1cd8ee91a96 0x121c7254b498e4a 0x13c428985110aa6 0x265a760c4cb1d82)) (q (w 0x3bb67638eeb813a 0x255c4cf87451692 0x3b044c7867d0cca 0x3b9c4d48ecf0c9e) (w 0x3b0433d898a9d83 0x19ec7674ec19d9e 0x2c9c0258c529ddf 0x3bc608f8bdb02be)))) (q (q (q (w 0x7cc0ee8ed909fd 0x223c0b088bb1466 0x352c3a9805500ce 0x263c77889710e4e) (w 0x1d1c1cd83991692 0x19944ab8eed12ae 0x262c767864f0cfa 0x264c77389a91dde)) (q (w 0x19f44ab41f39d82 0x7cc39f8971063a 0x7ce7678ee71352 0x267a45dc665133d) (w 0x14ac4c9874d161e 0x2272587c1f30e62 0x25c25a4c9a306d2 0x84c10e8957063a))) (q (q (w 0x3b3e35386229d83 0x1d0c4d88b491d82 0x2c3c4d48745133e 0x26a43a2899f0cca) (w 0x1cdc5474b0f961e 0x3afe76a8ebe951f 0x199476486071c9d 0x3b472d81589c9f)) (q (w 0x154760ca8709c2 0xe6c7748d4b1122 0x1c9426c8657072e 0x265c6fa89ac9d93) (w 0x3b264d18ec91d8e 0x37b276acee3132d 0x3b2a6f6c7370eca 0x18d43a9822b0e4e))))))) (q (q (q (q (q (q (w 0x212c5198877111e 0x1b02765c39d0732 0x2c8431a8631054e 0x1f443a98813111e) (w 0x168c4b881410e4e 0x3b2c28284ff1db6 0x141cd84350732 0x195c0a1839d000e)) (q (w 0x1bbc6a78316800b 0x22ac31a87530456 0x28cc4268877111e 0x145b485a11096) (w 0x147c4cb89931d8e 0x195c764898f0a62 0x161ce839b0732 0x1d943ce837d123d))) (q (q (w 0x26c42cc85a30d6e 0x2da427f8631135a 0x223c003ca331642 0xe741cd83990ea6) (w 0x1c5c3cc44358e4a 0x247c1bec37d150a 0x13fc4d885990b46 0x1b061cd839916d2)) (q (w 0x21c3608ec1108d 0x1c9421a865912ae 0x265c4c9898f1d8e 0x262c29d85290a6a) (w 0x7cc1cb839b000a 0x3aec727899f161e 0x8ac11c8e6483e7 0x247c3618b62886b)))) (q (q (q (w 0x16642d085a31362 0x10de3cf84368d83 0x3af23e8c2f10629 0x262c4ab8239010e) (w 0x1d4c327865d0cbe 0x13fc519888f086e 0x268c1cc899f0d82 0x1b0639187470736)) (q (w 0x168c1158a7f123d 0x2da427f8cd31362 0xe6c1cc8a331642 0x396a409c6510e8e) (w 0x26c41b78ee11c2e 0x223c3a9879f135a 0x1b0432888131076 0x1b064d187470e46))) (q (q (w 0x1ccc409c5370eb1 0x18342b28d389157 0x1d943948d1514ff 0x22ac4c789ad0e5e) (w 0x21a441d839d072e 0x1d7c17c8708950b 0x2d94397877712e2 0x3b44d6869f0406)) (q (w 0x138430686110aca 0x22ac4c787291a2a 0x211c1ce83970736 0x21a454289b116d2) (w 0x1d341cd83991076 0xe741cd8399000e 0x14fc54040078e9a 0x19544c58957150b))))) (q (q (q (q (w 0x267a003c0070ca6 0x2e344d64b0f96e2 0x26a4003899f0cda 0x2d8e0f9899b0d82) (w 0x132c27b87391359 0x34565b189930a3e 0x6cc2a9836f0ba1 0x1c4418b816109e2)) (q (w 0x3aa46258053009a 0x144428984871a2a 0x264c2eb851f0996 0xdbc18b41b396c6) (w 0x267c69cc2391a2b 0x1d4c3a187451362 0x19743288e689c2f 0xdbc7688ecc9c9f))) (q (q (w 0x26c44cf83ef1316 0x39963a987430e8a 0x1d14318876518a9 0x1e7c21b89ad1362) (w 0x2a1c59088911cca 0x31561ce83991076 0x13840768e5b02b9 0xe6c2898e4f18aa)) (q (w 0x31564c78723072e 0x1a7c3bf834511fd 0x18342b2856f135a 0x268c5438a2f1b7a) (w 0x393e4c7839d072e 0x1d0c732c36f1361 0x393c44887531cd3 0x8e44ab4ebb8e46)))) (q (q (q (w 0x3af6328865f133e 0x3aec4398cd3086d 0x8ac1588ebd1c9e 0x1c3c38e8b270626) (w 0x1c8c1cc8c550e2a 0x39a67348ee898ab 0x26b44b88b1511fd 0x138471a856f01da)) (q (w 0x22445438a2f1b7a 0x1c8c1cb839b1cd2 0x1d4a58ac65d131e 0x1d146698dbd912e) (w 0x2c544ab8239133e 0x8ac32e87230732 0x39a63cf8e649c6b 0x25c470b82fb1121))) (q (q (w 0x38d44ab831505d6 0xe5c1cd8e69162a 0x19744c78723073a 0x385c7278890962b) (w 0x385e76e87230462 0x1e7c4d686d71361 0x1c5c38889711c2e 0x2c5418b8313144a)) (q (w 0x3154294898b0cba 0x2d8c4c989a30366 0x26b20d9c1f31336 0x26a40f9c52b1532) (w 0x6ce5b189930366 0x3b525b1cdeb1359 0x1ce427841b38366 0x1d041844e358b0a)))))) (q (q (q (q (w 0xdc0af4e4f823e 0x11747514ebb805a 0x1345394ec188ca 0x10fc2e84ec98096) (w 0x10d61cc84349d97 0x3afa360c6c11325 0x47c6924ebf8c9e 0x121c2be8e4a9d9b)) (q (w 0x144428984f51cee 0x26b439c851f0996 0x247c0fa8c7c9c97 0x13fc5b485af132e) (w 0x247e1cd89a30732 0x31f6771879f132d 0x370c0f88e91132d 0xfc40b08dff1316))) (q (q (w 0x144c7258ea91d92 0x247c4c9851f0996 0x223c44c8a33173a 0x1c9c3a18c7d0ea6) (w 0x247e4d68ecd12e2 0x268c48f8e111361 0x2a6248fc9ad0e72 0x247c4d48c7d8a6e)) (q (w 0x2c4c324491f935a 0xc544cf89570e36 0x266c75e86510cbe 0x3afc4c583c10786) (w 0x193c0d988891352 0x381c1e8491f923e 0x247c0d98dff9d76 0x19b4003899e9c0f)))) (q (q (q (w 0x1cbc6098b8d1336 0x381c29e8997135a 0x392e3368b8c9c0f 0x37fa003c0071335) (w 0x6cc70389930a56 0x1c4c94dff923e 0x1e5b1899703e6 0x2c3a0f9c53f18d9)) (q (w 0x37fc29f81f3000e 0xbc415c8280800f 0x8e41098315062e 0x79c0ac41f39346) (w 0x136c6e180ed0bb2 0x1545438b9d09c2 0x1d4c6a588911132 0x263c39283970736))) (q (q (w 0x26a44c58ebf123e 0x320c51241e7800e 0x268c18e89710d8e 0x397a587c0071352) (w 0x105c4c9815f0b42 0x1d0c0f3841507de 0x263c0d983970732 0x399400389a9123e)) (w 0x9041ca82f30626 0x3b1c58786450c8e 0x3bac30380071352 0x82b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,567042127863666946524660179011),(3,16711360579),(4,14794586003383372529668),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,130868728892618215167950853),(34,108203214755541699262603271),(39,1376296),(78,1843241),(82,1053939081371975839),(84,3189150858733221330172583010611119795462086660),(90,128655008456849),(113,130869245464505973024653331),(119,144295177675538914102297893818098975293444),(131,1703885830509216145507382959587332),(164,139103926231185),(166,1099004215307903133),(170,17114833130),(182,7010483411371720597646),(185,9224371956933029240979),(188,981873239855931538),(194,73752924596188818339176649),(196,837758051981418645),(205,1053966019675390111),(214,86444136377410172380987406),(217,13154590787),(218,316941969718299323909473042461),(224,139654620700759),(225,25942836127355921462632720756362311845709443399697),(243,7379386750603472150595),(245,1148539962515619999),(249,8818584124652512387139),(269,954848893111279751),(279,1324083581899038726),(293,9261364533069014925476),(294,9408893441962145054879),(295,3449191),(296,38690090808160015434293270),(297,139100368928916),(302,7010609517659516305545),(314,14352044302795457003554),(324,314471832295657678928018063380),(325,130870204740245898366582796),(337,115457138711701986000379951),(343,140204713001120),(345,73752924618709015365042377),(363,1121530463003533513),(372,1769946542883889170),(381,1032473428562000832011971362869),(385,103366241058964),(390,1135032463845400645),(402,12544240884268099248148),(404,124826092160020613624643610),(406,12752232635),(414,1121530463137751241),(416,1053946228801650845),(418,1139539361270186141),(425,2596440612436604691931938576138262),(428,106692426519498125117997118),(435,128655679651999),(436,140203437580460),(443,125355601207437),(446,17114579103),(458,80273342496835),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(475,2028429149014349121198275170451460),(476,11953940565911115702276),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(498,12027736546106405347334),(499,12027736550504854511622),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(515,31240913386210107012429784649009799789119212298244),(522,574474002143851156207022137385),(537,1513259508011958288),(538,108205096607173890169151555),(539,581030879230173251),(540,15053020595190753755202),(542,112709740839044),(545,113809252466820),(548,120406322233476),(550,136901815607429),(554,1032477055450153654989127032909),(557,881448370657337264750505599044),(565,631425893744318621474683846776),(570,9187523506980571906200),(573,59490092536503787906557269290613596192),(603,9335065929974743187604),(618,1044930232648499336),(619,69521204589670400355795111),(622,1531274456545656852),(625,140199545004185),(626,881516070503235676836121051156),(627,9003056068993060610221),(633,990910679573102740),(637,1148557009912430812),(640,1540282755446259734),(643,139104060407996),(644,9408960999258379182261),(646,1433760),(679,2353017036080758018233947102937108),(680,126035018123768025208995866),(688,1139548704904274066),(699,9003002018100078518420),(708,12654934849062871531528),(723,106390194929463386641268767),(751,31133566480230643780583444),(755,2056382),(759,1013428127752831137),(763,15503605929),(770,1837524729771876418),(772,15436906723),(778,113260906135695),(782,1098995419684708505),(785,1062977070777794724),(788,1071984270166614182),(790,2089182),(795,886400735498763035596462563366),(797,128655545450653),(798,8633932013791847112849),(800,16980459680),(819,1121526065091354820),(848,200118431744044),(858,1135037413527748780),(863,1648378493358686254),(864,7895895580817908047939),(872,1144045712428351662),(875,1148557009576870078),(890,14093889002892771967038),(900,126035018231867610875183154),(951,9003029041897000100018),(952,1144052860663316666),(958,12618009843414641926169),(960,1098977826827378841),(966,9335151509363249086651),(967,140203437834412),(969,70730204155725630730969234),(977,14351864145614343290884),(978,9335151508263737458869),(979,14499438098204019703812),(980,14647012050793696116740),(981,9187541525778134745284),(982,14352044320389790793794),(983,14942159955973048942596),(984,3318039),(985,15089733908562725355524),(986,945855437886095507),(987,13134604256868827963460),(988,14499618272979467206722),(989,3547445),(990,124826092412252981700476978),(991,3318031),(992,3350799),(993,3547409),(994,14794766178158820032578),(996,1148545463832150192),(997,3186967),(998,14462382474972792766470),(999,3252503),(1000,1532070),(1001,1139544861982556339),(1002,3350807),(1004,2352987320683521356116354364768264),(1005,15975024496765919461384),(1006,3547417),(1008,3350811),(1009,3547421),(1010,12752224431),(1011,3547423),(1013,3252519),(1015,1062976519612530855),(1016,9003074083391569952837),(1017,487341179100237139451086789161653472215113),(1018,3547433),(1019,14942340130748496445506),(1020,14610298719827390726178),(1021,14905446625006743552034),(1022,15089914065743839068194),(1023,124826092304153396034289690),(1024,3252549),(1026,2793781),(1027,16711876821),(1030,3252551),(1032,129202415255684),(1033,136905573965977),(1034,604183654621506695800311414916),(1035,80273342496803),(1037,80273342496875),(1041,3449161),(1042,3481929),(1043,113260906021007),(1045,756685010740740136),(1046,1026900988382969956),(1047,14610298737421724516418),(1048,900800198816596040),(1049,954843394345042004),(1050,138548264091780),(1054,2941269),(1056,3514709),(1058,9003038032051945513128),(1060,2089141),(1062,3514711),(1064,1143994578694602878),(1065,963850593599782998),(1067,1035908187637710950),(1072,3514721),(1073,15705014432),(1075,684627416702812184),(1077,12148121760),(1078,3481957),(1080,136904970149960),(1082,8597155634079757385896),(1083,3481959),(1089,1008886589873487968),(1090,810728206269186100),(1091,118757994471557),(1092,136904768659609),(1093,657604719426961424),(1094,139100369068205),(1097,3449209),(1098,139103925936302),(1099,3088743),(1102,128658364154028),(1103,9335043413626075128008),(1104,881448370804924729786653646889),(1105,9372062948129113825311),(1106,1026930674324283433),(1109,16711852185),(1115,15200585535083281694728),(1117,128108473401411),(1118,8449581680390435315848),(1135,8449622214436684636296),(1152,73752887527039391577047177),(1165,2353026940507877405000005461770260),(1167,14295441475),(1168,711649014467035166),(1183,1117012568181407864),(1196,9335178535360200933549),(1209,1031423831812808851),(1222,140203437473964),(1224,13023977843319620141160),(1226,8302007721203017785480),(1228,125358553636981),(1230,8486403092793753395252),(1232,65969876167093161302309371872576454660),(1234,9002826357370692731013),(1235,8412670170691841892436),(1237,1135011022027219100),(1239,12618117933655130808342),(1241,116009819324548),(1296,12618036868861838114889),(1297,12618036870511105556559),(1298,1556661),(1299,846776247090651269),(1300,12618104422856248696854),(1301,6383316631413488566420),(1302,14093889002891698135102),(1303,3416421),(1304,9408812373322977894598),(1305,3383639),(1306,134705074340055),(1307,255044061059611549399232200712),(1308,16040476847),(1309,140204712542383),(1310,140203706269907),(1311,138553766912117),(1312,837756402579759253),(1313,12654610563498200170504),(1314,1148557009039884501),(1315,12544308438262644121620),(1316,3383679),(1317,123709488226505),(1318,7969952822025367494789),(1319,8707854093673433071668),(1320,130304208306228),(1321,130306355789908),(1322,16443154552),(1323,138549270413342),(1324,118757927362696),(1325,108203214782563847118823494),(1326,1121515614495211592),(1327,977365239832674376),(1328,977347095474798616),(1329,977365239832772680),(1330,977347096280104984),(1331,1148557009576755388),(1332,255046176938135870873455444041),(1333,1116981226327769118),(1334,88520954478622),(1335,140204712886453),(1336,2892119),(1337,118761685827750),(1338,12654988898856275050516),(1339,36573474423088291454156820),(1340,2941271),(1341,140204511649982),(1342,17114833127),(1343,59155777881102248614636357660047024196),(1344,136903694819497),(1345,107598678058756989319151652),(1346,136902687924377),(1347,3416405),(1348,2892117),(1349,122057066004520),(1350,15200554017583746646048),(1351,1139538264443338948),(1352,73753182891143743537709225),(1353,2596440612436604691929739217649696),(1354,1044962122311188649),(1355,1040450275608510665),(1356,16980582616),(1357,115457138711701987074490451),(1358,12581116359116990316576),(1359,2454411750822624829774249354067988),(1360,76473561074627897156280521),(1361,1148557009576886460),(1362,999917878962102407),(1363,8412724170455587283040),(1364,725166411693146140),(1365,76473782561666368001245357),(1366,16711876809),(1367,689132662241525788),(1368,1053944579265773737),(1369,8006697660043565269044),(1370,7969952819276588228756),(1371,12617851040),(1372,1013430876934578336),(1373,959370086871089300),(1374,7379386762146062336052),(1375,16712114228),(1376,139103590645948),(1377,139104060145843),(1378,139104663568468),(1379,139104663273524),(1380,9371635122109512581172),(1381,8560320674033514651784),(1382,2150158270771006118241827568320546),(1383,77078356178967970021441712),(1384,139104663568436),(1385,11946762375),(1386,1098981675319402643),(1387,1098995419684708499),(1388,140203236245679),(1389,12752224425),(1390,968384434159108228),(1391,846776247359185044),(1392,1148547662922252463),(1393,9408979015856314253487),(1394,139104999932085),(1395,134704671678662),(1396,9003002018100078354585),(1397,2089138),(1398,12752068743),(1399,11342700679),(1400,1556627),(1401,1139548159443640477),(1402,1139539363350700193),(1403,1144045712428294318),(1404,76473561155696537263022254),(1405,108505778332911723763974206),(1406,9335025395928627650708),(1407,134153036538004),(1408,574473094970082794893887996036),(1409,1053947328648847525),(1410,1116972980930379896),(1411,139101979771037),(1412,977365239832690760),(1413,2924885),(1414,2353017036080758018233946767392788),(1416,7969952819276588228755),(1417,1040442028197224580),(1418,64080115640802590067335235),(1419,12752117929),(1420,810736453881167924),(1421,127554691563656),(1422,139102986403949),(1423,2596448046424512667973379508813844),(1424,3383655),(1425,2941285),(1426,115457138711701986202050622),(1427,1728678),(1428,9335052421375286984858),(1429,1139541563179573424),(1430,1040442026653720711),(1431,136901815607460),(1432,1139548160517701811),(1433,1044934630963486856),(1434,12752068768),(1435,1139538263033618601),(1436,1062977070509400240),(1437,972877035851686024),(1438,1071967223843987592),(1439,127554691580040),(1440,110512261349512),(1441,139100033360025),(1442,7969898751338826858641),(1443,972888031169290385),(1444,140203236098115),(1445,8560320698775009566884),(1446,8560262144832491298952),(1447,1121530463204843721),(1448,16711852233),(1449,13023869734385554604040),(1450,2596405950115504647231149126713352),(1451,140204713033950),(1452,5608458756888971116553),(1453,1099004215777730733),(1454,1139539361270243502),(1455,1067481767366598830),(1456,17114800359),(1458,136901345706132),(1459,314471832406338143370275766292),(1460,12618144956902162448454),(1461,12581147876616525348872),(1462,1139531116677685405),(1463,76473561146694288360972484),(1464,16711999704),(1465,115461676898979994475085918),(1466,128654874362028),(1467,316951037030912844150103130144),(1468,12544222866021097578525),(1469,7674606730971398152334),(1470,1026937276696404133),(1471,102762974748764479068282900),(1472,16712007861),(1473,107598124629397786098835497),(1474,12617998496),(1475,9002984003701568995476),(1476,17114808558),(1477,17114767598),(1478,16980582632),(1479,12581255972354840559648),(1480,9003056068993060806852),(1481,8781695134059420057773),(1482,128655478358188),(1483,140204713033918),(1484,136904768676053),(1485,136905639665701),(1486,3514697),(1487,128654672912541),(1488,12544240884268099321929),(1489,810733700538114069),(1490,12617900199),(1491,589330793883496443754443243664),(1492,76171108339870595208839340),(1493,130857454641328),(1494,8412616116498780954676),(1495,125356406153333),(1496,968391031027835033),(1497,134153036538020),(1498,9003029036947587162290),(1499,73753109113174648558026919),(1500,15772049460),(1501,8634116660276118233255),(1502,128655545508014),(1503,1032498818955718821412696924228),(1504,9224471042172816867506),(1505,13171443683126738976776),(1506,1098981675319574661),(1507,1098977826827509908),(1508,9335097462319832473764),(1509,115457138711701986000486451),(1510,102762974748764479068676164),(1511,8560320698775009263749),(1512,106390194929471083625316381),(1513,1482815),(1514,855787295105867921),(1515,17114243231),(1516,12618144956902162473030),(1517,7969952822025031950489),(1518,1148555359906676895),(1519,9003002018649834406021),(1520,316941969976562748141802356758),(1521,8449599696438547349637),(1522,972895731307847815),(1523,1126034062429560979),(1524,38386973832974677473402909),(1525,136904768675993),(1526,8486475169637500076200),(1527,1139528917520195737),(1528,19275996696640531701791571590420660244),(1529,855780697834782877),(1530,122060287959253),(1531,13208332683068834390054),(1532,15200585535083281694788),(1533,136904768684213),(1534,136904768757913),(1535,103367843513964111937658905),(1536,1026918033095172228),(1537,1071984270167023814),(1538,136905573990601),(1539,8412616116501197168692),(1540,136904768757975),(1541,128655478218897),(1542,1482918),(1543,15704998065),(1544,16711876789),(1545,16712106213),(1546,9187469459386929922181),(1547,2576140873485644109582156943425570),(1548,1071984270166704294),(1549,11745362079),(1550,15200788170675012681736),(1551,62870636662092569238446216),(1552,12752167078),(1553,16711950549),(1554,16712106215),(1555,16711999669),(1556,16443228326),(1557,841875698208940199251429441604),(1558,59489889687644719326842746525016703014),(1559,130870057112246264401264648),(1560,1135032463845695593),(1561,7221164273386064983183097988948036),(1562,140204511600855),(1563,73752924596188818204934349),(1564,292188911588520833979833827348),(1565,118761685827731),(1566,900799093062967305),(1567,12685058222),(1568,1134993973354635287),(1569,12544240880419607183380),(1570,1121530463003541705),(1571,136351589580920),(1572,1013428677844263072),(1573,13356122247),(1574,1482927),(1575,1071984270166999209),(1576,97318121005072),(1577,126457998540934),(1578,534855084556197169597631963203),(1579,128654672920733),(1580,15704785053),(1581,140199545135264),(1582,21103969179244283554915497800689565758),(1583,1040455769877504071),(1584,1121524414547656776),(1585,9408965506154259284125),(1586,1144052858179797087),(1587,136351522684969),(1588,1458215),(1589,972894630654935133),(1591,15705022645),(1592,11946811552),(1593,1130537659506532500),(1594,9187528000683587739782),(1595,9335151500565008523412),(1596,11812593824),(1597,103366240837765),(1598,139104932765849),(1599,1035937873579024425),(1600,9002898420463094104198),(1602,138552693170293),(1603,17114218662),(1604,139105000005820),(1605,8302034753797039472801),(1606,73752444949314401467441285),(1607,1360031),(1608,16376488124),(1609,1098980575807914144),(1610,136349642825769),(1611,1044962122310688903),(1612,9003002017000365129797),(1613,7047444454062500708488),(1614,1148546559585386656),(1615,124807187701924),(1616,140204511650014),(1617,9335106468966311461024),(1618,7785431306752970793092),(1619,1148541614534877382),(1620,127008962560166),(1621,73752924623199418436657316),(1622,99135754491495030840434705),(1623,12544222866020157857817),(1624,15704957088),(1625,140202632265903),(1626,11946500231),(1627,1148555359839658206),(1628,15503605895),(1629,15772131509),(1630,9187550532977523703905),(1631,564567155771003225575670390932),(1632,1031423832416747653),(1633,140204511314031),(1634,128655344181420),(1635,2596448046424512667976128891944992),(1636,1139548710138978476),(1637,108203214782563847118823462),(1638,516135),(1639,122057536045215),(1640,140203437498540),(1641,108203325436006141721624614),(1642,102762421323924269040902169),(1643,118211594469471),(1644,99516003893272),(1645,1148557008905412789),(1646,140203706368177),(1647,65289853518031810517598355),(1648,9224471039420614746259),(1649,16711868629),(1650,140204712902846),(1651,76473561128674939498832040),(1652,128655344148625),(1653,138003206561990),(1654,9003074085041173471396),(1655,968373436022988947),(1656,316951037805698615443265667104),(1657,1458335),(1658,1482911),(1659,12544308441011691626564),(1660,106390195064580722116526109),(1661,106390195064580722116960288),(1662,12818825246),(1663,21270224085809726762340896556001263636),(1664,1139544860908814523),(1665,140204712902815),(1666,140204712845471),(1667,887303695062114436),(1668,9408812373322977894601),(1669,1144034165945630846),(1670,945824880326280696910781571103),(1671,13135108664975164244003),(1672,140204511707358),(1673,9335043396581295685780),(1674,2089126),(1675,129756332163183),(1676,4021795574921199894572),(1677,1040453574143418569),(1678,122060220833993),(1679,13134604256868827963428),(1680,17114579125),(1681,12685058076),(1682,16980025492),(1683,107598678076773038438522948),(1684,980480551227314684194674253890),(1685,16980025508),(1686,16912916606),(1687,17114300592),(1688,14093889002893308944478),(1689,99516809379868),(1690,108203325436006141721239559),(1691,9003002018100078477460),(1692,17114652841),(1693,99135754491495030974652441),(1694,108312969494662),(1695,99135754568056224505602065),(1696,9335079442970970595496),(1697,1026937276964839589),(1698,8634103167071704154212),(1699,108203325463028289376133158),(1700,9298118379386046660742),(1702,1148545463832068262),(1703,115459463005963822713192542),(1704,118761685827679),(1705,107600485893723258083909700),(1706,5111771402567281864138860839272596),(1707,1148557009576493229),(1708,140204712566957),(1709,626471412987502058207205228712),(1710,70730204196258027646017668),(1711,127558852821167),(1712,981902380337037398),(1713,118761685950662),(1714,12617908399),(1715,12617908383),(1716,972895731106521223),(1717,2596405950115430860254854288506888),(1718,99135754586070623149162501),(1719,1148546563343753417),(1720,626471412987520100096592625852),(1721,12617908287),(1722,8523368657784785150088),(1723,1117012568382709880),(1724,136904097587413),(1725,604183655912936430039030988932),(1726,604183655912936430039031259283),(1727,1139544861512794299),(1728,1144052854421200991),(1729,9187505472788638302376),(1730,1044962120431952038),(1731,139102986404013),(1732,76473782561669114498556078),(1733,122408425186410819356295234),(1734,119688342092277903713206338),(1735,9187577547977144311956),(1736,15643275875352775884832),(1737,15772401790),(1738,1148557008905429173),(1739,1130537659036631188),(1740,66800973678358627643179140),(1741,2393596711475411674350242536931350),(1742,122060220809287),(1743,1040450275608510599),(1744,15348127970173423058976),(1745,12617777297),(1746,1135037413527748773),(1747,7969961830873889677445),(1748,70125667467949770584162437),(1749,8560262142083443769477),(1750,574473094970082798742581878982),(1751,73752444949314404689027219),(1752,2596435660676447550407540109213716),(1753,15827882929327721644064),(1754,118211661054084),(1755,140204511314095),(1756,140204712829133),(1757,75264229462674642682151064),(1758,13245338772204134760552),(1759,1067478469435760772),(1760,108203214755541699263078479),(1761,1477290635920277571),(1762,104465551450281),(1763,9408825884671951388870),(1764,1148544913740734662),(1765,299617156287142922943815925780),(1766,15532735037344119160936),(1767,136905573982361),(1768,3088737),(1769,13909421545661928276000),(1770,9002970478057132277913),(1771,139100368904345),(1772,106390194929471082819952657),(1773,1556519),(1774,1035950524204638342),(1775,9187451443338951557268),(1776,2596448046424512667973379643056148),(1777,1040450275608436883),(1778,76473782561664169179316385),(1779,113643749955258445950935113),(1780,131404995559591),(1781,139104932864153),(1782,140204712960220),(1783,139105000005852),(1784,139103590645979),(1785,972875386315767943),(1786,139103926231193),(1787,12618036868861838139414),(1788,1121524411595014184),(1789,140203437908145),(1790,17114202272),(1792,99135754586077220420763656),(1793,69521536635570077950345353),(1794,1044961021591658672),(1796,2542568099300901199494519804879232591740412044),(1797,2596440612436604691929739217338390),(1798,16980582601),(1799,1035950523265114246),(1800,140204713083114),(1801,130857722839121),(1802,1728702),(1803,340322912675094250034864428599604738023477),(1804,69521204589670402100879494),(1805,8486475169637500256390),(1806,2089205),(1807,17114800360),(1808,12752117895),(1809,2040037),(1810,1148546560457875616),(1811,21270102396309607776060447882343612445),(1812,140204712829085),(1813,8486403086198965608488),(1814,8117540287063193264261),(1815,140204713001141),(1816,8781695141208057831625),(1817,2596462902913983667603504900849696),(1818,9335065929974743187652),(1819,16980582629),(1820,128655679766700),(1821,1053945679381397676),(1822,1031427680908943508),(1823,129754184147025),(1824,130307765813436),(1825,67103426624814251013980302),(1826,4021795574921199894565),(1827,484581366512395422107198893967327657230402),(1828,59152998829464837102260163928893456450),(1829,16980582631),(1830,1067452079008948356),(1831,959366238378950809),(1832,139104060407965),(1833,139099563597977),(1834,140199075242137),(1835,118757927362708),(1836,972888031773270164),(1837,12544740821764452286531),(1838,1139548161054572701),(1840,8449581680390569533588),(1841,70126220946839223790018693),(1843,140201625632927),(1844,860258455448723523),(1845,5132024102819174754963721633185968),(1846,1139548161054703789),(1847,140204712960173),(1848,118761685926095),(1849,628941248031101359237451366558),(1850,761196308224704657),(1851,9002984002601856114836),(1852,1121499673456427156),(1853,15100870723),(1854,136905574113496),(1855,139104932921560),(1856,1013430876934611104),(1857,626473226745166383067380097156),(1858,8560081976655523029127),(1859,9335025395928628043977),(1860,1139528917520589001),(1861,8560262141533687939208),(1862,12987503211928449982558),(1863,106390194929471084095070233),(1865,1013431976714764441),(1866,129757943038121),(1867,139100369002656),(1868,8449599694788474871961),(1869,9003002018649833898131),(1870,1071986467646464175),(1871,8449581680389965160595),(1872,9335043411976606326989),(1873,1013430876934635673),(1874,16711876777),(1875,122060489294039),(1877,136905573982409),(1878,124825944775242850415198246),(1879,1071984268556181680),(1880,129757943029936),(1881,8449581681490282537161),(1882,1062977069301235887),(1883,761192459464155203),(1884,106390194929469984247906335),(1885,118760477499525),(1888,1013428677173092505),(1889,9003074085041039106244),(1890,140204713001189),(1891,1031395241288802371),(1892,118761685328007),(1893,9371954918370355814558),(1894,139102516584601),(1895,1044961020786090148),(1897,1360019),(1898,10268442691),(1899,70126147096801536703266948),(1903,1044962118485704840),(1905,15100747843),(1906,972888031169290375),(1908,13872528070710259417173),(1910,1031395241288556585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756097,get4 s2756097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c439f8c6f1765 0x26a44d18415063a 0x3adc1364415800e 0x191c18a81f305e6) (w 0x181c20a89570472 0xe476f8e7a83e7 0x10560d981f3005a 0x26c45a48bc91359)) (q (w 0x265c76381e70e86 0x26a41e28607082a 0x6cc0f98039000e 0xbac39f830883e7) (w 0x14211898a882b 0x1d140d9815d02b2 0x1d4a002c0071352 0x247c4c787251dda))) (q (q (w 0x3b472d8004882f 0x105c4488a8709c2 0x1c941cb839b0cb2 0x26a43a2891f131e) (w 0x42c1844417800e 0x12211c73f042e 0x29dc47f80ed03d2 0x26344d885a117d2)) (q (w 0x25c416f82710426 0x8dc1ca82f30846 0xe5c4d183991682 0x6cc1e2891f131e) (w 0x1d1476381e7010e 0x105c4ab80071352 0x2f42002c1f3133e 0x42428888ff0b32)))) (q (q (q (w 0x2d0411b839509a6 0x6fc2708a8710b6 0x14a40af816101da 0xf1404380051326) (w 0xe5c1cd8ec703ce 0x247c4c787250366 0x255c00389a90e8a 0x160f9899f082e)) (q (w 0x14ec0f3c08702c1 0x3b521cac1f503e7 0x108e33e8005800a 0x108c4ab84171175) (w 0x10dc70b4005800a 0xc5c4b887170e22 0x265c58a8a250626 0x19741e88ebb0a4a))) (q (q (w 0x266c48f81b30802 0x1d1c4c98745000a 0x265a20bc0071352 0x14a41f78c55194e) (w 0x26c44cf84171316 0x1d1c3a187451326 0x266c00389a9123e 0x14a462a4417800a)) (q (w 0x266c00389a9123e 0x1c4d486c1000a 0xf4a211c0051336 0x265c29d8ebb1d82) (w 0x1448f81b30846 0xc2439d89ac8847 0x127c62846c185d6 0x2e7421a8dc304d2))))) (q (q (q (q (w 0x197444788991642 0x1adc5cb44359316 0x26c44d688730c62 0x1e7c73482fb086e) (w 0xc744ab84351dd2 0xe741cb839b0732 0x19745be8417131e 0x266c00389a91316)) (q (w 0x1421183d1005a 0x3b8c4cb81b3123e 0x1c3608970800f 0x108c1e88b7d006e) (w 0x1648f81b3000a 0x1052003c6a70c41 0x119c1e9402d842e 0x20ca0d9c4271b56))) (q (q (w 0x274c009800f002a 0x42c08d883285f7 0x14441fc8db487a3 0xbb418244158a2a) (w 0xb145584417842e 0x8d4164826e8847 0x122402683fe8593 0xf4a21ac4270862)) (q (w 0x2e3a1e9c03709da 0x10de2b78b79038a 0x2fdc1ed8249081d 0x1b0601c82228493) (w 0x18c431a82a7045d 0x23fe3038a949177 0x1e3614083450f19 0x247e07981030f65)))) (q (q (q (w 0x3c009801510cd 0x44c3da495791de 0x2d7c3bb498b899e 0x209c18b49938ef6) (w 0xc40138268904f 0xd401482688063 0x61639e81849337 0x58a4cfc4d11b8d)) (q (w 0x17a2558c0870a6a 0x145a587c49f0396 0x123e06083f5091e 0x5640ae80830a81) (w 0x23fe33588fe962b 0x1c3438983510ef1 0x318c38b8c709693 0x2d7e1b7838d0c76))) (q (q (w 0xf6c5fb8a790a01 0x1da414b8e3a94f3 0x1dec2838ce704c6 0x2e046958a9909d2) (w 0x1cd44a68d250696 0x18241988ce096c7 0x8dc11c8281102e 0x1cd4175894d041e)) (q (w 0x2df4613824296fb 0xc1c2268305062a 0xbac4a68c4d16ba 0x54c6cc4b8f8e6a) (w 0x2a645b183930f4a 0xbac183844d129a 0xa345c780110e6a 0x113418a8b7d1ab6)))))) (q (q (q (q (q (w 0x31345ae8305060e 0x304c1758735129a 0x37125b1ca250e6a 0x25345de4b7d86d6) (w 0x16a42f24b8f989a 0x2d8e5b189509827 0x7f43a683db0c69 0x27449c4c518402)) (q (w 0x1d0409389a498ab 0x318e19088d6934b 0x1842636c51b1b4d 0x8040fd8c6f875a) (w 0x83c1318b9498e3 0x25444a6834b1a56 0xd742d48a2c84c7 0x137c67a8a251232))) (q (q (w 0x1e0407688f90ade 0x223c5438a491a4a 0xbac39287531122 0x235c4a8873b0c9e) (w 0x2d8c4a7879f0e86 0x2e547668942972b 0x356a5cac8d712a2 0x336c51d8d591912)) (q (w 0x1d9439d82eb129a 0x25445ca8a3b92a6 0x98c49c832104c6 0x31525cacb63129e) (w 0x98e5ca894704c6 0x2e56085811b102d 0x85c14086091769 0x2ed64a68301041e)))) (q (q (q (w 0xc1262ac73b12a1 0x3a45da8c55177a 0x8e45128c4d129a 0x2f125dac2eb062a) (w 0xd94140828f18aa 0x205c10a802904e2 0x31345128237176a 0x98c175894d062a)) (q (w 0x2ed61b58b1684c7 0x289262ac05504e1 0xc0c107828106ca 0x2df4131894d177a) (w 0x12d4372426385d6 0x15bc0e28cfe9907 0x3b44a188f90e4a 0x1cec6928ecd0f02))) (q (q (w 0xdb448c85a912a2 0x21244a98a2506ba 0xc8404e88d7128e 0x24e45b1894f05d6) (w 0x2a6c2814ca784c6 0x33443cf89529537 0x1de404e8297128e 0x137c41d87bd0ebe)) (q (w 0x1e9439284c10aca 0xc14076811f1286 0x7fc4a8873b060e 0x24e41758201129a) (w 0x1d1c5c78ca704c6 0x28ea3d2cb63129e 0x98c5b1894f0f3e 0x318c49c4a3b994e))))) (q (q (q (q (w 0x2e3e5b1894f04c6 0x98c49c87a518c5 0x582131cb63129e 0x2d8e29287a59d92) (w 0x34944a381f5172a 0x25144a88a3b171e 0x1aa4551426384c6 0x2e3e38e83089477)) (q (w 0x3c0098015102d 0x318e0ef838c972b 0x329e265851b1cc1 0x373a668c6c3172d) (w 0x1a143ab4cdb8e6a 0x339e23383cc99c3 0x1d6a6a5c6851271 0xf5466b4d598d0a))) (q (q (w 0x356e0fa839099af 0x188431286a50799 0x8d611a8d849b4f 0x2ac60fa811f1561) (w 0x105a66fc4cf19bd 0x17826c2c73f0676 0x32745de44038806 0x2cd264ece2510d6)) (q (w 0x370e0fa8db586de 0x3716323848907f5 0x205a6e3c07102b1 0x37fe18a807b05e6) (w 0x381e16f867104dd 0x314632b8dbd18a1 0x253a6decdc51529 0x72475c4e17863e)))) (q (q (q (w 0x38ee3648eae9c4b 0x9c272dc31f11ad 0xa0403d8e5f8422 0x8dc1188423102e) (w 0xc4c18b82f305e2 0x24ea732c36f129a 0x31c2734c2630636 0x25244a58bf71646)) (q (w 0x1a0c33c866d1282 0x1d520fec64f03fa 0xc7c49d4b238a72 0x7a41c64e7b84c6) (w 0x2e165c284229d23 0x3aa64a68b4303d2 0x19025c2cb850725 0x2de447c4eaf929a))) (q (q (w 0x3abc0fa81e9128e 0x2ae275bc2631276 0x3adc4a84ab98a76 0x39ee73d88d70982) (w 0x3aa275bc33505f9 0x24ec18e893906a2 0x21c2a04ea984c6 0x24e275cc15d02b2)) (q (w 0x39ec4a74ebb863a 0xb7c19a838a9cf7 0x4044a982fd06de 0x7a44a388f90f3e) (w 0x3abc49c88d703ea 0x7ec0ff831d063e 0x3abe131893b0e5a 0x251c48c85a317a1))))))) (q (q (q (q (q (q (w 0x2e140df81f503be 0x24e44a68ea911f2 0x24ec18f88d7063a 0x40417e4b8584c6) (w 0x3aa45c288f9066a 0x216c757831f11ae 0x39ec4218a870f76 0x25440fd81ff129e)) (q (w 0x7fe131893b0e5a 0x1d5a5c2cb0b1741 0x98c49d872d03fa 0x7f64a881ff0e5e) (w 0x1d5a0ffc58b0ef5 0x25440fe89430e72 0x7f463e89429cf7 0xc6c6a54eaf92a2))) (q (q (w 0x98c49d8eaf11ae 0x1b2c44a4d4b9cf6 0xb1e1638c1e9cf7 0x25343cf8e1112a5) (w 0x37d64a68df4983f 0x180625a852d0c01 0x4c4d9857d09e1 0x10c423f83ff0016)) (q (w 0xf0474f8681085a 0x31444a08535010e 0x1ce427e894d0c56 0x1c9c4a881fd1286) (w 0xc7c46b831d1272 0x98c49d8d4b129e 0x2d2c10c88169c23 0x181c29a8e9f07e6)))) (q (q (q (w 0xbc421148178cd6 0x205c1fd8c4b1d0a 0x8e433586470912 0x19ae4a688ff0c0e) (w 0x14d43408ec31541 0x31441e386af1282 0x13f4335894b1c22 0x25440fe89430e72)) (q (w 0x235c18e89390e4e 0x24ec6a5894f063e 0x3a146ff466b84c6 0xb7c338823904de) (w 0x11642b48d18902f 0x343c308847b0bca 0x22645178b2110c2 0x19443a98891111e))) (q (q (w 0x25242d188171296 0x77c47c866b1232 0x19047548c1f037e 0x24e446b8df5128e) (w 0x253c393831d063e 0x7f44a187391a96 0x8040fd894d12a2 0x98c49d893d04e6)) (q (w 0x1d345b0894a83f7 0x1d1c4a7874b12a6 0x2e344a841fb83f6 0x2fb2100c68503fb) (w 0x373c139c70f0e22 0x19b473488d70a56 0x24e40fd894503fa 0x25345ca41fd8402))))) (q (q (q (q (w 0x1c9c32e8c708403 0x98c49d81fd129e 0x19ae2b2850688b3 0x1b8c37584830da1) (w 0xd9414086ab1233 0x225249ec94d06d6 0x2a861c583170462 0x399416f8817127a)) (q (w 0x24ec4a6831d1272 0x205e0fe894f04c6 0x385a49ec0390799 0x2e56131893b03fa) (w 0x307e35484af0dd5 0x7f44a788171cb5 0x2a5a40bc2631276 0x134c4d94c518a52))) (q (q (w 0x7d4288888718e3 0x343e0fd89450a4a 0xe0c2ca86a90ef1 0x19041898af503d2) (w 0x1c7426584d1129a 0x251428887150e1e 0x2c2c1924d4b83f6 0x4042b7894908b2)) (q (w 0x3aa449c88f90cfa 0x14a44a18941063a 0x24ec4a38d4b0a3e 0x253c0fd894504c6) (w 0x24e222cc81703fa 0x98c49d831d1a1e 0x396c22c81fd129e 0x98c49d81fd129e)))) (q (q (q (w 0x252c3388eba88b3 0x24ec0fe894f0e8a 0x2c1a47cc81704c6 0x1b2c5cb494386a2) (w 0x1e7c4c885e29293 0xdbc57a89530aca 0x7f44a78727129a 0x205c32782631276)) (q (w 0x6fc47c84590b32 0x7c445a849f1542 0x1a1c16f86411282 0x24ec4a6831d1272) (w 0x205c0fe894f04c6 0x7f64a88b9511ae 0x8042c384af1d45 0x251c29285b50b62))) (q (q (w 0x11645ca88d703fa 0x7ee0fd894512a2 0x1812002c00511b9 0x11941e941fd873a) (w 0x98e3978aa28403 0xf421cec7331b1d 0x146c0c243d1823e 0xf4e29a8e9e830b)) (q (w 0x378a22cc74115d1 0x14b446f46058a52 0x22d63288cd2902f 0x34d246bc6511a8d) (w 0xc7c00248dd8ca2 0x53639f814c91bf 0x3a82159c73d0565 0x1cdc6bf48f988be)))))) (q (q (q (q (q (w 0xb2633882c89273 0x105a49dc51b1d65 0x19c411a44178e7e 0x227e2be889e846b) (w 0x35f2450c72b1141 0x1ce423549418e82 0x1156394845488d7 0x372a4a2c7471bc1)) (q (w 0x7a45af49478e8e 0x253639d8d889297 0x4c24a7c74b1535 0x174a096c12d001a) (w 0x2502098c5cf088a 0x11046b745cf899e 0x115622984548ba7 0x2b624a0c7251289))) (q (q (w 0xdc580494586f6 0x197c4fc4951885a 0x26cc28949538cb2 0x83c6954a9b9876) (w 0x2c0088d989543 0x159c2b6843895b3 0x81c395861095d3 0x543c94af58c06)) (q (w 0xd5c6398af28f27 0xd5e39c8591024a 0x2382583cc7f1c55 0x1fca5accc3d16b2) (w 0x1fce43988470e16 0x13041d68b6b09b5 0xede0fd83b696bf 0xb6e35582db0dd5)))) (q (q (q (w 0x2bce3b3858115e5 0x1c7a5b5c6851719 0x9243084b958c12 0x2c84412886d0493) (w 0x13045d0883b107e 0x141a61ec7290c06 0x119449e4c7388ce 0x17f425a854698ff)) (q (w 0x186c1e745478bf6 0xe8a30dce770072 0x1c74015890100e2 0x1d1c3a68a089203) (w 0x18c61ed863099a7 0x1e7c5014d0f8c06 0x3b344744d3593d6 0x27f46a24d478642))) (q (q (w 0x1aac1aa85069a8b 0x1bc437b8b1e9a97 0x2f5c49a46f18e06 0x9b237bc987143e) (w 0x25ba58fc071046e 0x37442f54bd78cbe 0x100c31a4d6f8ea6 0x150428b86f10b32)) (q (w 0x223c590874f0802 0x2a1c26e889910c2 0x100e39287531122 0x35f6008800b025d) (w 0x35fe3a683db0a09 0x5f26c4c4d10a2d 0x5f60dd81bd03ae 0x7ec3d187c70209))))) (q (q (q (q (w 0x1e8e085815c83af 0x47c3a088151c9d 0x269617589a4902b 0x363e29881f502c5) (w 0x108c6e5c2b504d1 0x13e26e8c699177a 0x10f4224839f0b2e 0x378e1e784f89bc3)) (q (w 0x37d62d485a313d1 0x37d449385a1126d 0x9a41198c3e9beb 0x37840388159070e) (w 0x25cc10b83090e3a 0xd2c4d2811f0e82 0x12f43734dff8692 0x2ef422084470d2e))) (q (q (w 0x7c41c382690466 0x378403881591ba2 0x1d04184871d05de 0xd2c29a89a5023e) (w 0xc5a6e8c3490676 0x1d044d98de10466 0x32ec5de83490696 0x47c0ac8383134a)) (q (w 0x10fc2ac8de2977b 0x10fe267898b02f6 0x1d040ac81df177a 0xcec29a89a5023e) (w 0x10fa5decdff0692 0x24046f0443f8e82 0x10fa480c11f0e82 0x55c0388901014a)))) (q (q (q (w 0x374465d8423177a 0xd2c19d83491bfe 0x14d44d2811f068e 0x29608f874115fe) (w 0x57a21fc23304d1 0x2ef6052811f00e2 0x26941378e851201 0x240610b83490696)) (q (w 0x32ee1c3826102c5 0x9bc48080870b9d 0x47c0528cbb042e 0x108c21f82809203) (w 0x35546f0844b00e2 0xcec1a4871d05de 0xc0c18483470696 0x2944d2811f0e82))) (q (q (w 0x10fe1d18de08613 0x47c184825902bd 0x1c45a04cbb814a 0x39dc27b839f079e) (w 0x1d04183871d05de 0x85c05289a5023e 0x173a6aaccbb0612 0x9945de843f1682)) (q (w 0x35541a583491202 0x29418482171976 0x29608f8741134a 0x99645981d111ed) (w 0x9940e281cb1161 0xc2638885f684cb 0x184430682850d41 0x222a21fc7030de6)))))))) (q (q (q (q (q (q (q (w 0x232c009800f002a 0x240628c8e349117 0xf925dec04d0a29 0x79c027481d903a) (w 0x179265dc53b013a 0x2a2229c5e908a6 0x7ec0e140a983f6 0x305e0fd8c168387)) (q (w 0x1e9a004c1fb0011 0x7ec3d947a783f6 0x1ea60fd87a88f67 0x1fea3d7c1fb0f5d) (w 0x7ec3fe47fb83f6 0x1fe60fd87f88ffb 0x268213ac1fb04e9 0x7ec56649a183f6))) (q (q (w 0x3be0fd80ee959b 0x101a083c1fb020d 0x7ec48f440783f6 0x247e2a985cc83f7) (w 0x2f2a6aac4950dd5 0x147c4f24bcb8df6 0x14dc4724dd191e2 0x9ba6e8cdd10a3a)) (q (w 0x378e0388de1846e 0x37fe4e4852b11c5 0xc52708c685009d 0x154c2e84e178c52) (w 0x38d62be8e729c57 0x37606d80dd0355 0x37fa72dcb8d11e5 0x35626ffc74f1ba2)))) (q (q (q (w 0x127c4674d598e66 0x7ec21c4e65938a 0x1e3438b8b7c9cd3 0x8c4140478d8efe) (w 0x39ce38b8769062a 0x3a7e14b828d0dc9 0x2a62750c73119c1 0x180c2a74ea38a46)) (q (w 0x3c00988828a9f 0x1b82754c9f1002a 0x10e2757c6a9095a 0x16044ab4eb38f66) (w 0xf5c2054ebb8b26 0x7b41c74ebd892e 0x21743798dcc9d7f 0x373626985108de7))) (q (q (w 0x12d4760c6a30dd5 0x1e7c47988e71d8f 0x15943bf88f29da3 0x31ce2328c729dab) (w 0x1de428387670b29 0x39ee73d8b969db3 0x219a76dc45f0851 0x19dc596826f00fe)) (q (w 0x9bc015826a9dbb 0x2cc638b8b309dbf 0x192a770cc67009d 0x2f0c3064ee39776) (w 0x10541fe85149787 0x16b41eb84fe9dcf 0x7ec0fe45ad8e86 0x1f320fec3db07ba))))) (q (q (q (q (w 0xfe432447cd8f4e 0x14a45a2423b8476 0x167c2cd882e968b 0x3bb63a58b249dd7) (w 0x2dd2152c2a50d7d 0xc5c1898b758462 0xc5c5ba898c9ddf 0x3bc61d48eb296eb)) (q (w 0xf0c08e853509e5 0x16bc09c85029de7 0xdb450c89310e96 0x3bd641d8a3306de) (w 0xe9c1d6866713f9 0x255c07d8ef509c2 0x110429c853d1382 0x1cb434b844b088e))) (q (q (w 0x19b465e46678982 0x278a77ac69b0d32 0x3bd44f885230cce 0x3bd63998c248ccf) (w 0x309c4c1866713a6 0x8e4326466796e2 0x3bde16f896896e3 0x3bee5088ef9863a)) (q (w 0xc744b446678cce 0x1a7439b87789dfb 0x24f43104eff8d2e 0x1a6c34b84410c3e) (w 0x3c0e1b78a189e03 0x1a5c2b285071429 0x1a7439c87789e0b 0x1341fd4f078d2e)))) (q (q (q (w 0xc8430e88ee9e13 0x191230ec7411422 0x1a6c34c864700a6 0x904625864c9e17) (w 0x2042786c69b0d32 0xc1c38f8f0f81d2 0x3c4634d869d178a 0x2852789c09d13e1)) (q (w 0xe047868f110e76 0x2ee2786c6671306 0x1de2333cf0d0cce 0x3c3634b869d0e76) (w 0x364e6c983750b99 0x3c4622584471432 0x3c561c08f0d1429 0x260a783cf071429))) (q (q (w 0x90a77ccf151df2 0x58418a804b04ce 0x28443ae87590e22 0x199c1c2827f1df2) (w 0x3c5e18e8a1084cf 0x39a278cc72f0ef1 0x3c445ec8eed07c6 0x136c5118d450766)) (q (w 0x2a1c5198a491dfe 0x2504448888f142a 0xd744d1868d0ea6 0x130427e87270e8a) (w 0x11042238ea91e0a 0x1e7c788468d8896 0x111c2208ea90d1a 0x141a346c4fd0896)))))) (q (q (q (q (q (w 0x1a6450a86e10be2 0x3c1c4e9868d0d2e 0x1a641718ba68d1b 0x268e34b84470882) (w 0x1a346b085250a52 0xe0422584470882 0x3c544c18667140e 0x14f44d1468d84ce)) (q (w 0x3bda5d3c2670a7e 0x2e9c508868d0cb2 0x2d7a333c667140e 0x35143968f05093e) (w 0x274c75489e300ce 0x14f429588710cf2 0x25a477e8a110a6e 0x110417182df1116))) (q (q (w 0x260c1c0844b088e 0x199c32782671e2a 0x199e387851684cf 0x25a2346c32112ad) (w 0x1a7478c4ba78642 0xc6c4c14d458d2e 0x25a4305827b1b06 0x112c133895705be)) (q (w 0x3be45088441088e 0x14bc78042678702 0x1eac20f84bd04f7 0xb8c33c86e10eba) (w 0x284413389fd0e62 0x111c22086991df2 0x268a133c69b0d2e 0x1b843ae841f04f6)))) (q (q (q (w 0x1a6439886790f56 0x285213dc69b0d2e 0x1a5c34e85950eee 0x260a1c0c44b0882) (w 0x32441a4841f863a 0x30fc30e43818702 0x284418e898304fe 0x25a404e8a110702)) (q (w 0x1cfc20f438184f6 0x25a413d8a110702 0xb5e39882d684f7 0x1e5a13dc27b13f9) (w 0xe0634e869904ce 0x90a30ec10d02b9 0x18ac13f83171d92 0x268e78389d28dc3))) (q (q (w 0x24c448885a917a2 0x29640df81e9070e 0x218413386e102c2 0x1c8c3a487531132) (w 0x28643cf827b0caa 0x260a370c9690702 0xeb45c18c91944a 0x147c29489d31382)) (q (w 0x1d4c4488a2f0dc2 0x25a432a860304ce 0x1e7c13d87230e92 0x25a434683811432) (w 0x1104223844b1ac2 0xc5a1c0c9691e26 0x23bc2958e1509ae 0x32444b4827f0636))))) (q (q (q (q (w 0x11046b083811422 0x18ac133844b088e 0x285461f8d448703 0x99c51244d784fe) (w 0x1b8677e89828d1b 0x4746c74e698d1a 0x21ec0338c2e9ddb 0x21c41718bf71116)) (q (w 0x112c2238441057e 0xe044b4827b0caa 0x1c4418b822b0eae 0x99c7348a110626) (w 0x25a43468983040e 0x2ac4052427b84f6 0x9ee16f827a857f 0x9ec50386730eb9))) (q (q (w 0x21c65dc83108703 0x222e13d866d140d 0x32f41fd8c0913e1 0x1a6444586451e16) (w 0x9ec503869b088e 0x27c429c83809563 0x1a645588673197a 0xe0613d8a070d36)) (q (w 0x28443238239174d 0x281c34c869b0702 0x111c225895704f6 0x1ecc40e4ab18882) (w 0x284412f8ba6903b 0xc7c4384ba78702 0x28441338ab1174e 0x111c22589570702)))) (q (q (q (w 0xdc1e642678882 0x2ff465e8ea88703 0x25a418e8c9090e3 0x2e9e17988109563) (w 0x285413f8c3f1e19 0x1884360861e9773 0x99c4388efa97fb 0x112c34d827b140e)) (q (w 0x99e34c8441088e 0x3c5a13dcaf11021 0xb7c13389691116 0x99c346898284cf) (w 0x1a3604e804e84cf 0xe82438c10d02bd 0x2052445c03701ca 0x1ce43bb481585d6))) (q (q (w 0x313a604c6970d3a 0x2402617c69b0d32 0x2c9c28849018996 0x1a6c34c8b70964f) (w 0x313e1d68af496e3 0x2042616c3db1859 0x14c2894c918212 0x39a61fe8512997b)) (q (w 0x30b65198b211859 0x270277bc05307f9 0x149429d89e307b6 0x3bee32d8c3c9df3) (w 0x99c34b86990dc5 0x3bfe101826a9dfb 0x1fb2780c20304e1 0x3bfc3074f058f5e))))))) (q (q (q (q (q (q (w 0xc6c45588ee9dff 0x1ddc1a889830b2a 0x285426b872f1a8a 0x1a5c22584410d3a) (w 0x3bf4342868d12d2 0x135e0f88dfc8883 0x5726a2c5a10bc1 0x1ac0b04f078232)) (q (w 0x3b41d38c6a9e17 0x3c3625f84de98d7 0x3c46220831f1421 0x2e2634c869d1711) (w 0x23bc5dc8f111305 0x169435c878691df 0x9d613a887c9e23 0x82610483b50c21))) (q (q (w 0x104a2bbc7390aed 0xd443bf4f1580d2 0x4ec3d94f179222 0x1614604413b826a) (w 0x3c662fb83fc9813 0x3c6e34c869d0f2d 0x1a6434e8d930f2d 0x364e50c844b088e)) (q (w 0x281a78ec56d0bd5 0xdb41c84f1f96e2 0x1a6434e8d109e43 0x3c8e13383909a23) (w 0x5747648f0f1c05 0x23bc2928161110e 0x3c962c58e509e1f 0x1dda5f1c12317c5)))) (q (q (q (w 0x27f452387370aca 0x29dc42383ad150e 0x284434b869d09fe 0x3c7a523c4c10882) (w 0x3be647783d51df2 0x24c408085af148d 0x1a5c7928f211222 0x2844393874304ce)) (q (w 0x14ec4e081f50882 0x3be4477853113a6 0x27f2523c983142a 0x270402a867d16be) (w 0x125465d81610dc6 0x175474985ff0aca 0x1a646048f2113a6 0x99c34b844b088e))) (q (q (w 0x23bc0fa87270f06 0x28444c18a4709fa 0x28543468bb90882 0x3b245d385f68bab) (w 0x32ec44381611e1e 0x7d42ea89e30a4a 0x17564f888ef0d1a 0x1754523cb891431)) (q (w 0x265604389948bab 0x27025afc4bb0dcd 0x1a5c34c86571906 0x27c42208a1104ce) (w 0x281a4f8c5d50c9e 0x3c4c4b489f1185e 0x1b8a2eac5d50c9e 0x281c51089c10d0e))))) (q (q (q (q (w 0x28b45b483d516e2 0x6fc70985e893e3 0x99c34b86991e46 0x1d4c44c88610b42) (w 0x1d1c5dc89830e4e 0x28442ea8a190f3e 0xd744f84b718882 0x223c5198a4916e2)) (q (w 0x1c9c18e875312d2 0x1a5c34c8bb91306 0x28443cf874704ce 0x175450c85a10882) (w 0x13f42eb8d928d33 0x1a6634c87830baa 0x291a4f8c11d02bd 0x17542208a110f3e))) (q (q (w 0x24c40b68910948f 0x744060881102db 0x232c039807d0396 0x9fc2948b4502b6) (w 0x6fc2ea88ef088e 0x1e7c78d8a18968b 0x2dc62ea84411422 0xd742208ab11421)) (q (w 0x404587816c9563 0x274c46580c11022 0x147c03d808100e2 0x2d140ae81591382) (w 0x23bc223827f037e 0x3962060c0ed0baa 0x7c473a416d8a52 0x270424f827f9196)))) (q (q (q (w 0x175406085e902da 0x30607688ef16e2 0x144c4fe83d51169 0x110450885290d02) (w 0x3c5c50a4b4591de 0x274c20185650ade 0x270477b85130a3e 0xbf41018271168a)) (q (w 0x1eec59088610182 0x1d4c44d888f1132 0x99c34b84470d3a 0x1c9c5b885d50bae) (w 0x1c44172822b1c2a 0x8dc13d807b0626 0xc5c11c8a070e8a 0x23bc1ae869913c6))) (q (q (w 0x28445588bd31306 0x2f4448844038882 0x175447781bf03d2 0x2dc639b89fc9563) (w 0x11045088bb90dc1 0x2f2c78183128dc3 0x2c3c13f4b8985ca 0xdb44e0827f9262)) (q (w 0x175407680c102da 0xc944e040c191de 0x274c5a289fd0ade 0x47413886271222) (w 0x281c03d8037022a 0x8dc11c871104f6 0xc5c1898e150456 0x1754133869b0d2e)))))) (q (q (q (q (q (w 0x2c844488a8711de 0x2ac44e9469b911e 0x21c68e816113fb 0x31c25a2c8ef0a52) (w 0x3bdc0668517005e 0x20413482390c2a 0x270458788cb03e2 0xdb42e88931168a)) (q (w 0x112c223869b06de 0x23bc2ea85d704ce 0x27f230ac89910c2 0x1ec28981590a3e) (w 0x8dc11c827b1dee 0x5b422383171c2a 0xdb413f427b91de 0x18540b689c104f6))) (q (q (w 0x175406082fd0406 0x23bc2208a110e4e 0x2264430889b0f76 0x278c4478a491712) (w 0x2ee44c184030d32 0x34e4503427b8dc2 0x28443a187451432 0x110450887530882)) (q (w 0x260c393827b04ff 0x1b842208a111772 0x19f4114427b948e 0xeb45b8877e8807) (w 0x137c27089c10aca 0x17445168b45142a 0xd741b7836d1432 0x21840608ab10712)))) (q (q (q (w 0x223c44c8a871492 0x1a74523827f1122 0x99c34b844b088e 0xcd434c89e30bae) (w 0x2ee44c1872704f6 0x17542208a110dc2 0x79e29481e68183 0x268a133c1e91e0d)) (q (w 0x30613d83350182 0x2a0a13dc5a91431 0x1c7428b444b875a 0x23bc08a8c908c2b) (w 0x9ee13d89308d2f 0x3042ea8cf51092 0x1104508841f0d37 0x2bbc13d441f92d2))) (q (q (w 0x9ee2cc85d51a22 0x145a34bc0c10d2e 0x204426982f31e32 0x1a5c0ac807b00e2) (w 0x278c22381e903ce 0x23bc06085990d32 0x79c1fe4697883e 0xc5c0ef85170472)) (q (w 0x2de449884bf06da 0x224450c8a870b52 0x111c523827f1a22 0x3042cc869913c6) (w 0x17542208a110e4a 0x1a5c488841f11de 0x30413d869b1306 0x147c5fa41e7883e))))) (q (q (q (q (w 0x23bc0f389d304f7 0x3042cc869913c6 0x79e08187a88183 0x306060864f1df9) (w 0x9fe1d9845b09b5 0x107e3e288550ae9 0x10b421584b50a89 0x111e42489168883)) (q (w 0x4aa22dccf51269 0x15d66928d2b006a 0x151a2eac34b1a81 0x13a2a3c1ef0b16) (w 0xd2c1c946978642 0x76c0f789288d33 0x1a766928a008d37 0x2f14120810b1105))) (q (q (w 0x1b861758aff062a 0x32fa408c5d513e9 0x1baa42ac1170692 0x3aca465c6a30cf6) (w 0x2b02477c3af07ae 0x182c6a049118696 0x159446d88f31a46 0x336446d49318ade)) (q (w 0x21560f4885492d3 0x260e6918d41122a 0x215448a8a6f122d 0x1e0617587809347) (w 0x27060f481f11161 0x26e2408c5651021 0x1aac2a78ed91db6 0x54c0a8822513da)))) (q (q (q (w 0x2f1437082030402 0x34ac6928d411946 0x27d439d8dd70696 0x20ec51984ff07aa) (w 0x1364305881109be 0x239c26087470e4a 0x1b8606082eb0d2e 0x34ac49c821d1989)) (q (w 0x1b844f589f50696 0x24c2370c0c112f6 0x15bc2b2860b1306 0x4f43d98ae89023) (w 0xdb437a891d08ee 0x7a41c6804706ba 0x3b844c388fd06a2 0x13fc69883b51022))) (q (q (w 0x2a1c5198a4909c2 0x1d4c1288891111e 0x1d1c392874f0f3e 0x15bc34b80050982) (w 0x25a2408c09d0dc2 0xd4474849319346 0x262447e898386de 0x20444988ee1130e)) (q (w 0x1a5c3a785650ade 0x2046305809d0dc2 0x271c0a981510851 0x80424f88491a4a) (w 0x12544248d2511a2 0x328c0df81f10bc6 0x34b41a580c11a82 0x5544c4493192d2))))))))) (q (q (q (q (q (q (q (q (w 0x13fc1ea8931130e 0x20ec5438a3310b6 0x20444a084df0f3e 0x13043a387250c16) (w 0x30404e86e10d2e 0x268e0608cc89023 0x3b524e9c2410c91 0x1cfc0a689a30d46)) (q (w 0x348c47488f311a6 0x2154485414d8ade 0x1cfc3c0891493c7 0x1a5c0a689e31222) (w 0x1b84408856f0aca 0x2dcc1c6414d813a 0x353c18947818ef6 0xd9471c49118ebe))) (q (q (w 0x1e024f1c0c10626 0x1e7c3a9888f1492 0xd440f48a671312 0x261c4be88fd0e6e) (w 0x15942b7814d1dc2 0x1b843a387250e9e 0x32220a6c811013a 0x2ecc3c0c21d1346)) (q (w 0x281e1a5873b13fb 0x2622498cd2d1262 0x24c44c3897d1d8a 0x28cc42d84ff07aa) (w 0x137c3cf883b150e 0x1b84408814d1282 0x13043a38725013a 0x354a0a6c0c10d2e)))) (q (q (q (w 0x1b862838d130d3e 0x204634a86930f79 0x2bfa498c66f1a99 0x348c48a88550e7e) (w 0xb0616087f890ab 0x27d234cc1f50d31 0x3b404e87f99a4a 0x3432508c2f5029a)) (q (w 0x1d8421c4a158ec6 0x286637a878b08ee 0x1ef2523c6c70c99 0xea447781fd0ec2) (w 0x7f607984c1075a 0xe323dec0c110c5 0x304320486386da 0x25ea541c1f50c83))) (q (q (w 0x2846508809d063a 0x2f4407f81c50f99 0x236a558c0db000a 0x68c2f44b459a4a) (w 0x12825b8ca1908e2 0x2ba2250c47108a2 0x2dc6698856d16e2 0x50423b87d515d1)) (q (w 0x143b18a150f0e 0x31a5b9c0471a62 0x1fa41b181d50546 0x17a43d887cf101e) (w 0x286423884790282 0x34c40028ae916e2 0x31e5b9856d008e 0x2d1458a8d251171))))) (q (q (q (q (w 0x261c42a88f283ab 0xa8c153825486c7 0x2b40d681d48547 0xf943178254835b) (w 0x1fec0d68b0f0586 0x34c42eb86f50546 0x2d144e081d4835b 0x1fec16180c483ab)) (q (w 0x6b41b081a3034e 0x143fb87b91032 0x17a2062c0471a62 0x75406281cb08e2) (w 0x1f540b5814106c6 0x2dcc06387c10fc2 0x136c67b85650ada 0x6c011801f0042))) (q (q (w 0x2ac407680db03ae 0x13fc023831d029a 0x2a1c5198a4910c2 0x22643fa87e70f86) (w 0x94444d8891111e 0x28442eb879f0ea6 0x13f439284d90e9e 0x1a5c00284c10e8e)) (q (w 0x8655c89c4803f 0xb02062c0c106d1 0x19ec31140c78586 0x22b43d041a38d46) (w 0x21244bd41a78f66 0x37b44c341ad93ee 0x75e22388fc83ab 0xa8e0608ec512f9)))) (q (q (q (w 0x261a160cd251311 0x30fc18143639a5a 0xb061608a1e86d3 0x5560608155130d) (w 0xb040aa8e2f1a59 0x30471743e58182 0x3b400f83e4888f 0x23ba00fc31d029a)) (q (w 0x33920a6c3a907ba 0x252c48a43e586de 0x11e60608a1f11e6 0x25ea317c36f0f31) (w 0x1e023d0c9f51a56 0x27ac4bd87a10696 0x1e0604e831d13ea 0x37d2151c2a31311))) (q (q (w 0xd2c1c681df1092 0x1bdc4b48cfd0546 0x13f43c085a30b42 0xa8e18e801f0d2e) (w 0x187a3c0c3e51311 0x34944bd47b18e26 0x199430f47c193ea 0x8c0a6881c8f9f)) (q (w 0x1f5635882228047 0xa023e7c6070f9d 0x3041b342818182 0x1f86060889c86cf) (w 0x2e7a3f4c0c1176d 0x3045d4480f8182 0xd1606083449033 0x18ea1a0c0c10681)))))) (q (q (q (q (q (w 0x30462b463b8182 0x22760608cb090ab 0x302a456c0c11605 0x3040cd48ef8182) (w 0x225606088948337 0x9324a5c0c116b9 0x3044c6424d8182 0x3e060800e931b)) (q (w 0x2be24e0c0c11945 0x3046744a118182 0x4e06080129563 0x35c200ac0c10029) (w 0x30466e4ab98182 0x2536060894c95d3 0x1b5a3c7c0c10f1d 0x30405a46d78182))) (q (q (w 0x2be60608c0e816b 0x3652581c0c11939 0x3046fd4b158182 0xabe06082ae96bb) (w 0x35725b9c0c118b1 0x30431e4b898182 0x52606081488c7b 0x108a4c9c0c11325)) (q (w 0x3043c944238182 0x2e7e0608eee8f27 0x3b8a3c6c0c10f19 0x3045dd4ba78182) (w 0x2ede0608e7a9753 0x39ca5bac0c116e9 0x2f1c4f140c18182 0x1406d87cc9773)))) (q (q (q (w 0x239c0f288d49777 0xd2457f4bc794da 0x7a40fa89089797 0x2f2e5e5890897a7) (w 0x30264bd8d2113ed 0xa8a605c00f1109 0x33946fa42a3848a 0x25a41a5838d03be)) (q (w 0x168437b878119fa 0x303e2cc84fd0b46 0x303a617c5af13ed 0x91400f831d0d2e) (w 0x2a8c6178a6c981f 0x89413b82971926 0xd2c1808035108a 0x1e84473897b0f82))) (q (q (w 0x1a5c04e8c0f13ea 0x182c122831d003e 0x1e044c3401f8546 0xc0644a838c8547) (w 0x5441a450d8a1a 0x12ac2518d0a8f43 0x7c34b88d88957 0x30be3658c3e981f)) (q (w 0x79462bc2df1e41 0x38e0b280e298b3 0x10ac59984670d69 0xb7c25a86870dd6) (w 0x23cc18f898682cb 0x23d2638cd2d08cf 0x32464c48c83863e 0x24d2649c2c50c75))))) (q (q (q (q (w 0x31c400f896d1caa 0xb7c435819a993b 0x24dc0ef8c5690d7 0x31c400f8c9d12de) (w 0x328e00f804e993b 0x31440c8c2f0715 0xb7c04386871666 0xbd40fa8c08985f)) (q (w 0xd1c0624c099606 0xe32658c3910726 0xb4461f8cbb818a 0xd6a658ccb1058a) (w 0xe441c6876d05a2 0x11e41b7862f0302 0x328c0a189f503ea 0x32742d185991812))) (q (q (w 0x23da23cca1f18e2 0x302634d890903ca 0x2ecc638c231187d 0x1cfc33e842304d6) (w 0x302a64ecd85042e 0x312605c0150026 0x32fe1c6839305a2 0x19f4003c213000d)) (q (w 0x2c640808bd2998b 0x19f41098ece9993 0x3376076802c99b3 0x33a61e6807b04e1) (w 0x11e4686c59907c9 0x344e21183889a23 0xb7c6b34d3986ce 0x245a6a6c4fd1bea)))) (q (q (q (w 0x23d426c80f70a8e 0x33f40f2838c9a9f 0x12ac2fe4d53926e 0x12ae2c581ef15e6) (w 0x12ac2ba80d9034d 0x10402e8065138e 0x4e40e387d90a0a 0x28cc0a488d11aa6)) (q (w 0x353c26f89411076 0x32441a58d4d13ee 0x136468888f51362 0x1c943a784c109fa) (w 0x303c23c85990e8e 0x69e19f84228083 0x24740ef84e3197e 0xd2c58a8ada838f))) (q (q (w 0x31421183908957 0x141665f834f067e 0x77c55445fd83ea 0x2aa60ef86408fb3) (w 0x31e2579c4fd1bea 0x31e619f88950846 0x35360fa8cbf956e 0x25bc5798d4f93ee)) (q (w 0x11e400f80411a22 0xdfe1bf8cb28083 0x22ea23cc6030c1d 0x4c3d04045808a) (w 0x3ec4bd47a1801e 0x14ec4ca4af391ce 0x265630186108a77 0x236a1bcc379062d))))))) (q (q (q (q (q (q (w 0x2e8e5d188d30202 0x9ba659c6871671 0x2dd26a9c2e10d0e 0xd0456f4d5d818a) (w 0x1fca1a0c37b018a 0xc7c473437b950e 0x1cfc10b8bb295bf 0x364e10789e29ae3)) (q (w 0x22ea6cac2eb0bed 0x23fc50648bb8c06 0x2a840608ae49bdb 0x287c2b289891bf7) (w 0x7bc1a88ab69c5f 0x69e0d38f209c73 0x25bc020831f1c5d 0x38be68888f5003e))) (q (q (w 0x6e41a8816f1a25 0x15bc67e81df122e 0x166427e85a31bea 0x25bc0208e2f1a9e) (w 0x1066888a1f003e 0x6e660784ab1a59 0xdbc18987110dad 0x6e60dc81549a23)) (q (w 0x24541a08d2315b5 0x14144c343419a4a 0xb445f94d139606 0xe2c1688b7497e7) (w 0xd3c5ba4d4f86de 0x39561b78e2f9a9e 0x6e4607831f11e6 0x303e0818bba8373)))) (q (q (q (w 0x39664c38e5311f9 0x12ac0e343418682 0xb461746f78dee 0x7c472a89871cca) (w 0x7142f18d13185f 0x3b442c83410dee 0x1d1c51489471466 0x202c19149479946)) (q (w 0x3b41a080ff0012 0x50c651801f000a 0x3fe0f481d68013 0x12ac09780e715d5) (w 0x7a42f18c2f06c6 0x641b18505037e 0x216c19188090f4e 0x4f400484df150e))) (q (q (w 0x13644a386f7027e 0x7c00287250982 0xd8a004cca30286 0x242b780ff0a0a) (w 0x395448a40099946 0x75e0f48b7281ff 0x6fc75c40ff81fe 0x3b443085e50647)) (q (w 0x13643a989411132 0x1d1c392874f09fa 0xa4c5ba43418bae 0xdbc043838b04e2) (w 0x344473282df0d0e 0x36d40df81f10bc6 0x3fc5bc8a8710b6 0x12342e643638982))))) (q (q (q (q (w 0x328a2e6cce5172e 0x260c47d436386c6 0x7a45f946f792da 0x1bda404c36f1aba) (w 0xd8c2b7801f01fe 0x260dc80410012 0x1aac13882930a0d 0x219a07fc68705aa)) (q (w 0xd8e469810f0242 0x1ba2405c2eb15a5 0x27aa4a3c4b50d0e 0x38a4c1c9ed11fe) (w 0x22541c540e385ce 0x27d41a7838a85cf 0x25841b78d5d05a2 0xc4a004c009003e))) (q (q (w 0x17da5bac13919fa 0x370c0274bf385e6 0x260dc8009003e 0x19c436182d50dc5) (w 0x7ce0f989c48373 0x3594617c3650501 0xd2c16f8d138716 0x25bc50f8e739542)) (q (w 0x97c2164e75803e 0x324212ec38904ba 0x1892648c0091cea 0x262212bc25f04ae) (w 0x15bc48b425f9cea 0x97e004825e9ceb 0x10ac35186a91a85 0x21c34386eb04e2)))) (q (q (q (w 0xf5424a849f138e 0x216c27f85e305be 0x2de441d8a871466 0x7c448b88d10ade) (w 0x130426c81bf03d2 0x7c4b78a1f0e8e 0x39ee1da8eb29a87 0x27dc6a18641143d)) (q (w 0x3244004804104be 0x1c6c3388a948083 0x32fc50f425f8bee 0x25bc648804103ea) (w 0x2a52004c009003e 0x10633b85f70e36 0x10e2648cb4511e5 0x33ec229813b08e2))) (q (q (w 0x16840a280f90bd2 0x9440768c910732 0x2da444c88610b42 0x1e7c3a9888f1466) (w 0x130400487470e4a 0x80c34f860e8277 0x34ac550878d0c06 0x234c47588e90e76)) (q (w 0x348c6b88d9511e6 0x4e4572845a828b 0x241758911028a 0x29244488a2f04a2) (w 0x1d1c3928753111e 0x137c2b785650b42 0x224454384c10276 0x1c94004879f0ea6)))))) (q (q (q (q (q (w 0x25d20a2cca30e8e 0xdb40ed8c8f04ba 0x4d41a8891d029a 0x236c4c388fd0272) (w 0x175c2a28ca3028a 0x94426c874f09fa 0x2da41ea83990b42 0x13841d3888f1466)) (q (w 0x4ec26f856f0ace 0x1d4c4488a870982 0x1d1c39280090f3e 0x4ee0b78d38826b) (w 0x2a540a2c71b0621 0x6620b7c36d0472 0xb7405041998276 0x6640cb838908da))) (q (q (w 0x3192050c13b06ce 0x166405089290a8e 0x28412989148143 0x3024181820f042a) (w 0x2f1c12940a19a46 0x136405080f711e6 0xbac4f140a181da 0x308209dc303041e)) (q (w 0x66661f836b0462 0x8c4140413b8276 0x9761b38c8f0666 0xb7c3438435128d) (w 0x17cc1008923086b 0x24b4572854f0bea 0x30412e89291256 0x35c410180e51b2a)))) (q (q (q (w 0xbac6958aa10aea 0x1c9426084fd09b2 0x227452b834b0d36 0x1e0c05080e58276) (w 0x242d784fd0e9e 0xde2050cca3026a 0x69c55b425d8462 0x261c48e837983ca)) (q (w 0x4d465180a112f6 0x2452050c0090b5e 0x3b409d445b9a4a 0x151e03a8b408277) (w 0x39209dc13b1945 0x39609d8ca3026a 0x15d639d834b18ed 0x1a6e118823915ed))) (q (q (w 0xb7c4a38b4102ca 0x159434f8bf082cb 0x23ac57287790c06 0x80c4748d950182) (w 0xd2c6958aa11ae2 0x592060c8f30e76 0x1944e286871596 0x7dc0a788cf00aa)) (q (w 0x27d416f889d037e 0x213c2b287dd1bf6 0x30409c8a290512 0x1d1c39284c101ca) (w 0x4d465180090f06 0x23a2060c0a10276 0x108c13740e59cf6 0x2e8c71c89868277))))) (q (q (q (q (w 0x2d0434d844082cb 0xe9c4ba8687128e 0x53c270805500ca 0x211c3ee8a8705be) (w 0x247409c8a29109e 0x22e447e81cd06f2 0x5944c381491c72 0x284060897b11b6)) (q (w 0x130427e84d9026a 0x1e0c3a387250e9e 0x3192050cca30012 0x24a2060ce9710d6) (w 0x16842d78a6d10c6 0x13f406041358012 0x16842d78a6d0f06 0xd2c09a40c18012))) (q (q (w 0x242d080c113ea 0xd9a060c0a11946 0x4d6631839305a2 0xd3c19f84230335) (w 0x24744c38165826a 0x16bc060897b1632 0x28465180090b42 0xd042b7845a8183)) (q (w 0x7d43fc81e90f3e 0x240c11b8b408337 0x22c400b8861161e 0x1d4c2b788990fb2) (w 0x1d1c392879f0682 0x30ba0e6c1e903e2 0x2a84576844186d6 0x5440e6888313ea)))) (q (q (q (w 0x7d40cd810b0236 0x3040508ca30012 0x1c4134419b913a 0x15bc1a041cd8466) (w 0x1a7c5e1445b8f3e 0x7a422d88fc8d37 0x136475c445b9632 0x32fc4c3478d89fa)) (q (w 0x328c05080c108b6 0x9ba050c19b0012 0x1b8a060c2690806 0x66e4be8a510cfa) (w 0x3bc2201c641130d 0x3e43d9445b875e 0x237445d40f181e2 0x23a207cc8e911d6))) (q (q (w 0x1afa3fcc8eb11fe 0x180c13f42a98552 0x190235fca2f150e 0x237649a886b94da) (w 0x1c1468c833905f9 0x210c3dd8b0d0c26 0xce6270883f10da 0x323a309c6411401)) (q (w 0x21ac4fa4a6d8472 0x2b2e1bc88f290d7 0x315a5e1c8e711aa 0xbc409d41e183c2) (w 0x8e402085f7083a 0x168446e4bc78d0e 0x7860f080090b5e 0x242d085af10d5)))))))) (q (q (q (q (q (q (q (w 0xc7c05041e183c2 0x2fc618f886691bb 0x239a604c1ef16e5 0x23745e14c2f9596) (w 0x78400485af0b42 0x7ca0f0c01f009e 0x162427f41f39506 0x23765b989148b13)) (q (w 0xf6c2c44bc3997e 0x4040fa8bc28b13 0x97c5054bc38142 0x318e1ea83db1a9a) (w 0x7ce63181f503e5 0x2f0e0f08bc314ee 0x2dc4631c1e91211 0x11c75c87cd0f66))) (q (q (w 0x3b407981010206 0x292443084e109fe 0x223c44c8a871466 0x13643a982511122) (w 0x1c943a784c109fa 0x78405080090e8e 0x31965e18143000a 0x225419c8ac11a69)) (q (w 0x2d0413882310406 0xf844dc80870d0e 0xf5412f89ed07b6 0x2f4c53b85730ad6) (w 0x27d432082df1992 0x13045e18c650f3e 0xbd400487830e4a 0x142b281e10142)))) (q (q (q (w 0x38e44794bc38286 0x1384632c0fb1746 0x13043a98891150e 0x28417a87470e4a) (w 0xbd46324c779786 0x23a4106833898cb 0x20bc34387a91da2 0xf842b9856b11c2)) (q (w 0x23ac469813d07b6 0x97c71c82df11aa 0xc7c02388f31596 0xe641ea8a33135e) (w 0x31942708a771076 0x2439284c118ee 0x29de5e181e10142 0x11c3e687b316e1))) (q (q (w 0x13fc07d80f30206 0x28cc524886109c2 0x22444478899150e 0x1e7c3a988df04a2) (w 0x243a387250982 0x2b7a081c1e10142 0x2845e1810314ee 0x237632088dc8207)) (q (w 0x19f435187370f61 0xd941ad47b19bde 0x31e416f8cd90722 0x184c55b88dd0302) (w 0xd6e1d383ad03ea 0xd6c0fa86410041 0x40c2b280a105ea 0x1a8c1f080e48043))))) (q (q (q (q (w 0x235459c88eb027a 0x30bc16f825f0d0e 0x175c1cb88f311c2 0x315a072c04707aa) (w 0xd6e2eb893514ae 0x184e4798e3911a5 0x237e47987b111d1 0x159405083ad063e)) (q (w 0x235c4754a57874e 0x9aa53bc22b0472 0x29dc565cedf0452 0x251c3058b370d6e) (w 0x21dc16f8687096a 0x212c47988e111be 0xbd43a38a29063e 0x2c4e589804096e3))) (q (q (w 0x29dc07c8bc39dbe 0x13fc3f6884b10ee 0x4fc07287af0d6e 0x182c1da8947027a) (w 0xb7c34388d50ad6 0x2384617861311be 0xe5c00f87470982 0xe9c5b885d708ae)) (q (w 0x8452b80a10aca 0x28418f81e10206 0x20b447f88568043 0x364443816100e2) (w 0x4f40a187cd0fb2 0x260c2b3856f029a 0xebc1d683db0a82 0x1d3c27e84d90802)))) (q (q (q (w 0xf540108103072e 0x223c51984ff008e 0x13043a387250ea6 0x26f206cc1e104a2) (w 0x7a432040e584be 0x282c0a6c90d01f3 0x240a072c0e50082 0x20d22a0c9c51ca6)) (q (w 0x190401a89150212 0x12542f481bf1d72 0x1a1c1388de30856 0x107e20f808705be) (w 0x159c4fa8bd30c81 0x3941f08541083e 0xe9c3a784fd09b2 0x3961ea8457072e))) (q (q (w 0x2cf456080190451 0x10e436888950f66 0x9bc1f084a50462 0x21c13889ed0856) (w 0x4f416f825f0d0e 0x15ac4fa886b1372 0x1e0c26080e516f2 0xe5c1d3856505ea)) (q (w 0x36402383d508ae 0x2a1c519886109fe 0x944448888f1132 0x1d1c39284c10ea6) (w 0x40c0f080a10012 0xa5c14040d98042 0x22541c5850706ca 0x1a1c5a082710462)))))) (q (q (q (q (q (w 0x34d41d689b9010e 0x1e7c4fa82df0f62 0x1594004878301b2 0x3660108103074e) (w 0x260c2b384070ff1 0x13fc2d683d507b6 0x239a072c7470982 0x1d4c203c31f0f3e)) (q (w 0xebc1d680e4883f 0x2b6a072c457072e 0x24a41b68b17112a 0x184e47389f50272) (w 0x4e416f880f1245 0x17a23e6c8e11206 0x1a8c0d981bf092a 0x234c72886870c82))) (q (q (w 0x1f342b2831f11e6 0x13fc1ea86130ade 0x218407289af0982 0x107c4478a331132) (w 0x151439287470012 0x8426c874f09fa 0x2840f0810301b2 0x2401080d9080e)) (q (w 0x1fac41740218142 0x28cc0f984fe81b3 0x7843a384c11076 0x1c040d287fe81cb) (w 0x16b40fe845b1432 0x292407984db0752 0x28cc27f804703f6 0x130439284df0e8e)))) (q (q (q (w 0x4040fa88dc8207 0x8439280e509be 0x3ae2072c4c10142 0xd04076810118c6) (w 0x1d3c27e84d91282 0x129436841a58142 0xa0459b8b3d03e7 0x8c444a838b06ca)) (q (w 0x26e4043868704de 0xf5412f89ed07b6 0x137c41d8a3309fe 0x27d416f86411992) (w 0x130407281a50f3e 0x243c187470e4a 0x840f080a105ea 0x17840e584a081cb))) (q (q (w 0x40c63288e70bca 0x11c0fd8c0f1072 0x28cc43084db09fe 0x22444478899150e) (w 0x1c943a982511282 0xc7c00281e10012 0x13043a380a10042 0x180c77f410381ca)) (q (w 0x1adc474869f14ee 0x1a1c4a38ed11672 0x97c47583db11c2 0x2c8443684ff07aa) (w 0x137c41d883f1466 0x1e7c47382df18ca 0x2439280e50206 0x284010831f03c2))))) (q (q (q (q (w 0x7c02784c10e8e 0x8657c838e8013 0x7c4b38e731425 0x2812050c0091302) (w 0x1a4411582390c66 0xb9418a40e58d26 0x1a54448870901ca 0x223c59086930982)) (q (w 0x7c4b387250ea6 0x23b2072c7470012 0x324c42a4103863e 0x7860f481a5956e) (w 0x27bc32081f50205 0x284a0fdc79f1426 0x7ec50b836f1c5e 0x284072801f12ce))) (q (q (w 0x371432440098012 0x2dac4c3401f8cea 0x39629c8a808143 0x2ee20fdc37b1741) (w 0x7bc0d241fd85d6 0xd0655f875684a3 0x2eca1bdc441162d 0x240cc8a551b26)) (q (w 0x3c24137438f85d6 0xa0416a8bc7080f 0x2a543ad82b90912 0x1c6c18b86750c52) (w 0x2612250c31505e2 0x30e22d6c00919c2 0x2afc2d646138ade 0xe3e1c78009130a)))) (q (q (q (w 0x10aa2d6c6750ead 0x84c5e4470187fe 0x1fe60428d528f9b 0x1b9a41cc055081d) (w 0x1c458248578d9a 0x1a8c33e862090d7 0x237e358828091bb 0x3a5a47fcbc90501)) (q (w 0x327c47f494183ea 0x9c4155894b082e 0x14f4752441784da 0x1ec03888348a7b) (w 0x30cc5858c2a91ff 0x85c20b49838e52 0x246e394891a882f 0x1894310803719cd))) (q (q (w 0xbb41078280935f 0x8a250cc3070606 0x9bc146801f0016 0x136a52ac70d04da) (w 0x23f252bc72914fe 0x7ac1264a7786a2 0x936355826283d7 0x7ee30184c103f5)) (q (w 0x270a131c73519c1 0x29fe47889f3072a 0x237403d80710749 0x85c4b9867d082e) (w 0x1a941de862296e3 0x2f1e2a985949773 0x2f2639483ad1855 0x2f4e71e8c9f135d))))))) (q (q (q (w 0x2f244ff82170cfa 0x303e1a584d91386 0x3a92617c6890a85 0x1b2c40c4c338a86) (w 0x302a62bc63b069a 0x1842631c57b0b0e 0x28bc38484e105f2 0x101a17cc72d150e)) (q (w 0xbc431484890846 0x101e11c85f704be 0x3b448d4c659412 0x10c423f83fe98ef) (w 0x8e42504c79885a 0xf1431144a18612 0x7a311c6810432 0xd9c5cf401f8472))) (q (q (w 0x324e62583a09923 0x2d9a534c4c114d1 0x28824a8c95107aa 0x29d626083ad14ea) (w 0xdf264fc4a11415 0x1224784437d8b7a 0x2de424f8a9c8b7b 0x7a40f88913119a)) (w 0x77c7904a9d837e 0x339e0048a1a9947 0x28a269cc4ad0dd5 0xd43909a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(3,9003056068993060544681),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,75264155684703896891367558),(16,104466222629024),(17,1182078345683406502083690742530483288358928390),(18,130868728892618215167950853),(22,125906229469332),(24,792726454290980997),(32,127007083511977),(34,7261830582517546880698291272876055),(39,1376296),(78,1843241),(80,136901278638132),(82,1008923426667438233),(84,389300641935207681905832873525591345864708),(90,12148007057),(96,54408155911284314405404804),(98,17114325164),(99,14610298719827592028177),(108,10884056434532395089986),(110,86441664369572614550757395),(113,1072080858955935917306779172883),(114,136904298799273),(119,17614157431096058850378155918396276740),(120,15089819494548301324294),(124,16979828889),(127,9335043403727584436360),(129,83571004760117),(131,207993875794555023565875363844),(150,954862087519273109),(152,1144037465621446814),(154,846769649416921241),(157,1044937379474096264),(162,15235268774),(164,16980385937),(166,1139537159830421532),(170,17114234932),(178,9335065904132662747289),(182,968384432145899668),(183,1044962120431902879),(185,9224371956933029240979),(188,981873239855931538),(190,549711270910478344306996428942),(194,1031445275377049801),(196,837758051981418645),(204,12685058217),(205,8781460923787038720052),(209,1139536613296603300),(210,11342708893),(211,1139514620916269215),(214,123153758814260),(217,586853704731496090487578239174),(218,316941969718299323909473042461),(220,1148547662855119017),(224,139654620700759),(225,3166850113202627131669033295454382120826470417),(227,77078355863674758847954974),(230,6494042136800291659911),(234,1148543813826281524),(235,1286297),(240,11342684313),(243,119989023840511190087385094),(245,140202632118431),(249,9372022476213258363054),(253,42374111848182373251206635687642832969),(254,16376045716),(255,9335178535359395365021),(256,125359158239381),(260,881448370657337264749968433157),(269,954848893111279751),(279,1324083581899038726),(282,127006881996969),(285,8560329705974398263431),(292,3992318007128177802925101536968184266880483369),(293,9261364533069014925476),(294,1148557009912037549),(295,3449191),(296,15100879005),(297,139100368928916),(299,73752924623199418436624551),(302,11745435807),(303,15503769769),(305,16711590057),(306,711654512695975969),(307,118761551274137),(313,1103508367040241832),(314,1643872141999194156),(317,122060220833945),(319,7221379653189394876021174654615629),(320,12483674284),(324,314471832295657678928018063380),(325,130870204740245898366582796),(337,122057871310900),(338,1648378493358686257),(340,1648378493358686271),(343,17114833056),(345,8449622216635707965641),(351,959377233696596121),(352,139647909871668),(355,62870599741582824055120008),(356,127005338443912),(363,136904567349449),(365,1139538263033618577),(371,139100973039790),(372,1769946542883889170),(380,69288484026445670448246092204064931893),(381,981901280825409620),(384,139100973023392),(385,103366241058964),(388,16443564201),(390,1135032463845400645),(401,614085967227608355171441213473),(402,12544240884268099248148),(404,124826092160020613624643610),(406,12752232635),(412,86811006131309785289520385974347539294625869808771092),(414,1121530463137751241),(416,16712007732),(418,139100905914525),(425,2596440612436604691931938576138262),(427,139102516584605),(428,106692426519498125117997118),(429,138553565978654),(433,6678405983748827086872),(435,12819202207),(436,99517480599700),(443,125355601207437),(444,139103321792671),(445,11745460393),(446,17114603679),(447,140202632143007),(448,954875284611965077),(455,761165517469425716),(458,123708548391065),(462,1121517267924459668),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(475,247610980104290664207699984388),(476,11953940565911115702276),(486,954875284611965060),(487,1026932878649892996),(488,815235655193903188),(489,1031441426146336915),(498,17114833118),(499,12027736550504854511622),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(513,12080906292),(515,1044962121505898665),(522,1040453574210543748),(523,9335097462316812542088),(527,7626740654054495093118386039488565),(529,12483698857),(537,1513259508011958288),(538,569520428118585573870157725865),(539,316941969976553742040918384669),(540,15053020595190753755202),(542,112709740839044),(543,110025384135141628253405252),(544,1564844),(545,113809252466820),(547,17114833077),(548,120406322233476),(549,881448370657337257603008897060),(550,136901815607429),(553,12987084341976450572320),(554,15385052987366054699085),(556,990910129817165977),(557,2150158272886700121074969509773318),(563,138550545940601),(565,77078356169943726322843768),(570,9187523506980571906200),(572,107598678076773038438522916),(573,59490092536503787906557269290613596192),(583,69823399128548118870745222),(592,136904701558953),(597,140204712566953),(603,9335065929974743187604),(618,1044930232648499336),(619,140199544955025),(622,1531274456545656852),(625,140199545004185),(626,881516070503235676836121051156),(627,9003056068993060610221),(633,990910679573102740),(637,1148557009912430812),(640,1540282755446259734),(642,140204712468640),(643,139104060407996),(644,9408960999258379182261),(646,16980099232),(669,1013420430365892761),(670,136904298537113),(672,900812844474892316),(675,110512261349511),(679,2353017036685331608505703947599892),(680,126035018123768025208995866),(688,1139548704904274066),(698,139102986346644),(699,9335043411426850447508),(708,2393581855892376703943765771452424),(723,106390194929463386641268767),(726,136905574113449),(734,1076477972109123721),(742,77078356061860084581908638),(743,8412688192242479177875),(745,140203236368585),(746,1139536064815734952),(751,31133566480230643780583444),(755,2056382),(759,1013428127752831137),(763,15503605929),(766,1148557008301269145),(768,1013430876733251744),(770,1040449724912705683),(772,15436906723),(777,2393611564639930823650065902649364),(778,122060220711091),(781,4949484888639168088682494141178004),(782,972894628239057043),(785,1062975419631083653),(788,1071984270166614182),(790,2089182),(791,17114808542),(792,886400735498763035597200875593),(795,886400735498763035596462563366),(797,12685000861),(798,855787295776956561),(800,2072736),(819,134705074331846),(821,139104060145757),(838,1843368),(843,11275280409),(844,1139534412931006617),(845,4807218309590358092375423378292744),(846,125356473483364),(848,200118431744044),(858,1135037413527748780),(863,1032477055450162667136184107085),(864,887308094182588581),(872,1144045712428351662),(875,140204713083070),(880,59155777806808923694313832570239623236),(888,38690090808162764548907028),(889,13023977843319620042835),(890,14093889002892771967038),(891,1148510274224193564),(896,4706088545150464936051577227116678),(900,126035018231867610875183154),(951,9003029041897000100018),(952,1144052860663316666),(958,12618009843414641926169),(960,1139532763596046388),(966,614085965567167192560529236053),(967,17114579116),(969,981897982156251301),(976,138553096519884),(977,972877036053012627),(978,972895727750684807),(979,1769950938648330244),(980,1787965337157812228),(981,9187541525778134745284),(982,14352044320389790793794),(983,1823994134176776196),(984,1139536614571671721),(985,1842008532686258180),(986,945855437886095507),(987,13134604256868827963460),(988,14499618272979467206722),(989,3547445),(990,1540256),(991,3318031),(992,123155235209268),(993,3547409),(994,14794766178158820032578),(996,1148545463832150192),(997,3186967),(998,9335097462319832473769),(999,1099008066954502340),(1000,1532070),(1001,1139544861982556339),(1002,76473302878739515617616004),(1004,88520953937948),(1005,15975024496765919461384),(1006,3547417),(1008,15503704236),(1009,3547421),(1010,12752224431),(1011,3547423),(1012,9003051563743091982503),(1013,3252519),(1015,1062976519612530855),(1016,9003074083391569952837),(1017,69125028401890842965857731919995355209),(1018,3547433),(1019,14942340130748496445506),(1020,110512261349521),(1021,1819512527466643500),(1022,1842030525603495980),(1023,124826092304153396034289690),(1024,3252549),(1026,2793781),(1027,16711876821),(1028,140199075225753),(1029,12148088967),(1030,3252551),(1031,11812462749),(1032,15237542093418975084594),(1033,136905573965977),(1034,8412674663849263308932),(1035,1031448024021803144),(1036,9298230997419579277484),(1037,80273342496875),(1038,252563344724350999821138575364),(1041,3449161),(1042,3481929),(1043,113262449524879),(1045,756685010740740136),(1046,1026900988382969956),(1047,14610298737421724516418),(1048,900800198816596040),(1049,954843394345042004),(1050,138548264091780),(1052,12101681162681919782980),(1054,2941269),(1056,3514709),(1058,9003038032051945513128),(1060,2089141),(1062,3514711),(1064,1143994578694602878),(1065,963850593599782998),(1066,11812470941),(1067,1062963875161702575),(1072,3514721),(1073,12617777311),(1075,684627416702812184),(1077,74959636504734939191738488),(1078,3481957),(1080,972894627769245832),(1082,8597155634079757385896),(1083,3481959),(1089,1008886589873487968),(1090,810728206269186100),(1091,118757994471557),(1092,136904768659609),(1093,896324638145159302),(1094,139100369068205),(1097,3449209),(1098,16980091054),(1099,3088743),(1102,1482912),(1103,1139531116745236680),(1104,107598382910851808959569961),(1105,9372062948129113825311),(1106,1026930674324283433),(1109,16711852185),(1110,105015844151461),(1114,13208413748962578186278),(1115,15200585535083281694728),(1117,7261830582517546880699940540317702),(1118,8449581680390435315848),(1125,1139536613766406320),(1131,13208413752811003355174),(1134,9335151505515360886948),(1135,1139541013222080686),(1143,12617769105),(1148,1139529467276435661),(1151,1135000025098764425),(1152,1139534415213011140),(1160,115461676840433199319269470),(1164,9372008966515296960686),(1165,267426484283635822124312592404),(1167,8265145769249180598430),(1168,711649014467035166),(1176,1148544912062988454),(1180,139103590383803),(1181,1031442526463713481),(1182,954875284611965093),(1183,1117012568181407864),(1184,1139534412930949273),(1185,16980222109),(1186,17114652847),(1187,1071980419862626473),(1188,140204712640687),(1189,139100905971886),(1190,1139548157161939118),(1191,945889557894546081319138025494),(1192,173623839295815011890822966666145450432010197001740308),(1193,1035953266741813289),(1195,981897982155882520),(1196,9335178535360200933549),(1204,83571339853848),(1209,1031423831812808851),(1217,5131915149887997962479697117462596),(1221,117110136324243),(1222,17114218668),(1224,13023977843319620141160),(1225,9335178535359059845294),(1226,107598678058758090038738980),(1228,125358553636981),(1229,792726454291046533),(1230,8486403092793753395252),(1231,1148538315999994054),(1232,8052963399303364416785811996065796),(1233,139105066721452),(1234,117110136447109),(1235,8412670170691841892436),(1237,1135011022027219100),(1239,604184865318429938479321612437),(1241,116009819324548),(1248,1139536062198382752),(1257,1044962122311188615),(1265,1458348),(1272,972894627769155717),(1278,1139544861512794293),(1283,16980418741),(1288,9335151500565008490670),(1290,115457138711701986000461855),(1292,9002857884217687482516),(1296,12618036868861838114889),(1297,12618036870511105556559),(1298,1556661),(1299,846776247090651269),(1300,12618104422856248696854),(1301,6383316631413488566420),(1302,14093889002891698135102),(1303,3416421),(1304,9408812373322977894598),(1305,3383639),(1306,134705074340055),(1307,255044061059611549399232200712),(1308,16040476847),(1309,1148557009576632508),(1310,140203706269907),(1311,138553766912117),(1312,837756402579759253),(1313,12654610563498200170504),(1314,1148557009039884501),(1315,1040455772025512102),(1316,3383679),(1317,123709488226505),(1318,7969952822025367494789),(1319,8707854093673433071668),(1320,130304208306228),(1321,130306355789908),(1322,338961949766716647920133997452331427610760),(1323,484618587817305904388271534356159368151108),(1324,118757927362696),(1325,108203214782563847118823494),(1326,1121515614495211592),(1327,977365239832674376),(1328,977347095474798616),(1329,977365239832772680),(1330,977347096280104984),(1331,1148557009576755388),(1332,31133566520768538924982345),(1333,1116981226327769118),(1334,15503532191),(1335,140204712886453),(1336,2892119),(1337,118761685827750),(1338,287233222680728989566608416788),(1339,1139514621653581852),(1340,31133566520765789206003734),(1341,140204511649982),(1342,17114833127),(1343,9150346234874103922712),(1344,136903694819497),(1345,16980385945),(1346,136902687924377),(1347,3416405),(1348,2892117),(1349,122057066004520),(1350,15200554017583746646048),(1351,1139538264443338948),(1352,73753182891143743537709225),(1353,2596440612436604691929739217649696),(1354,1044962122311188649),(1355,1040450275608510665),(1356,16980582616),(1357,972895730300952708),(1358,337586861802491931475663393737822792392757),(1359,2454411750822624829774249354067988),(1360,139100369035433),(1361,1148557009576886460),(1362,999917878962102407),(1363,8412724170455587283040),(1364,16979845273),(1365,76473782561666368001245357),(1366,16711876809),(1367,689132662241525788),(1368,12483698833),(1369,8006697660043565269044),(1370,7969952819276588228756),(1371,12617851040),(1372,76473561146695387469889724),(1373,959370086871089300),(1374,7379386762146062336052),(1375,16712114228),(1376,139103590645948),(1377,139104060145843),(1378,139104663568468),(1379,139104663273524),(1380,9371635122109512581172),(1381,70126110063690805182537894),(1382,262470492037476332793191841836),(1383,77078356178967970021441712),(1384,139104663568436),(1385,11946762375),(1386,1098981675319402643),(1387,1098995419684708499),(1388,8154415732221512163463),(1389,12752224425),(1390,968384434159108228),(1391,1008889887535661109),(1392,1148547662922252463),(1393,9408979015856314253487),(1394,139104999932085),(1395,134704671678662),(1396,17114710193),(1397,2089138),(1398,12752068743),(1399,11342700679),(1400,1556627),(1401,8264952076524132671509),(1402,107598235332395619655786537),(1403,1144045712428294318),(1404,1523889),(1405,108505778332911723763974206),(1406,9335025395928627650708),(1407,134153036538004),(1408,574473094970082794893887996036),(1409,17114243232),(1410,1116972980930379896),(1411,1035937876733272169),(1412,977365239832690760),(1413,2924885),(1414,2353017036080758018233946767392788),(1415,106390194929471082820001809),(1416,7969952819276588228755),(1417,127007083274372),(1418,140204712648885),(1419,12752117929),(1420,810736453881167924),(1421,127554691563656),(1422,139102986403949),(1423,1044928033289609351),(1424,3383655),(1425,1121530463204942025),(1426,115457138711701986202050622),(1427,122060287959206),(1428,9335052421375286984858),(1429,1139541563179573424),(1430,1040442026653720711),(1431,136901815607460),(1432,139104060407987),(1433,1044934630963486856),(1434,12752068768),(1435,1139538263033618601),(1436,1062977070509400240),(1437,972877035851686024),(1438,1071967223843987592),(1439,127554691580040),(1440,110512261349512),(1441,139100033360025),(1442,1139494278540984344),(1443,972888031169290385),(1444,139104060465309),(1445,8560320698775009566884),(1446,8560262144832491298952),(1447,1121530463204843721),(1448,16711852233),(1449,13023869734385554604040),(1450,2596405950115504647231149126713352),(1451,140204713033950),(1452,900803498021822473),(1453,1099004215777730733),(1454,17114652849),(1455,1071986468787191953),(1456,17114800359),(1457,1013428124397019271),(1458,136901345706132),(1459,314471832406338143370275766292),(1460,12618144956902162448454),(1461,16980582569),(1462,1139531116677685405),(1463,76473561146694288360972484),(1464,9335151505512340988057),(1465,1310877),(1466,801710008743174167),(1467,316951037030912844150103130144),(1468,12544222866021097578525),(1469,7674606730971398152334),(1470,11946811561),(1471,102762974748764479068282900),(1472,16712007861),(1473,107598124629397786098835497),(1474,13171430182774224076873),(1475,9002984003701568995476),(1476,8043748802220925706372),(1477,17114767598),(1478,16980582632),(1479,1098994319703179412),(1480,9003056068993060806852),(1481,8781695134059420057773),(1482,9224471041622993944754),(1483,140204713033918),(1484,136904768676053),(1485,136905639665701),(1486,3514697),(1487,12752093353),(1488,12544240884268099321929),(1489,810733705034899477),(1490,12617900199),(1491,71939646596761015184359593),(1492,1040433780048076967),(1493,130857454641328),(1494,8412616116498780954676),(1495,125356406153333),(1496,968391031027835033),(1497,134153036538020),(1498,1433769),(1499,140204712640701),(1500,1044961021390299300),(1501,1106912743459423043588),(1502,999917878961578119),(1503,1032498818955718821412696924228),(1504,9224471042172816867506),(1505,8560329692227885670566),(1506,1098981675319574661),(1507,8265145769249046364316),(1508,841875698208940191005092233289),(1509,9003020013802527391772),(1510,102762974748764479068676164),(1511,8560320698775009263749),(1512,106390194929471083625316381),(1513,4949482416688061493138747324440740),(1514,855787295105867921),(1515,9371702663459204046949),(1516,12618144956902162473030),(1517,7969952822025031950489),(1518,1148555359906676895),(1519,9003002018649834406021),(1520,316941969976562748141802356758),(1521,8449599696438547423365),(1522,972895731307847815),(1523,1126034062429560979),(1524,38386973832974677473402909),(1525,136904768675993),(1526,8486475169637500076200),(1527,1139528917520195737),(1528,5608467797629438206005),(1529,15503532179),(1530,122060287959253),(1531,13208332683068834390054),(1532,15200585535083281694788),(1533,136904768684213),(1534,604186074354943536044875022504),(1535,103367843513964111937658905),(1536,1026918033095172228),(1537,1071984270167023814),(1538,136905573990601),(1539,8412616116501197168692),(1540,1843357),(1541,981897982156111924),(1542,1482918),(1543,56497321884580659811087041379273711698),(1544,16711876789),(1545,106390195064580722183634975),(1546,9187469459386929922181),(1547,314470321470415540720478142508),(1548,1071984270166704294),(1549,11745362079),(1550,15200788170675012681736),(1551,1139538264174731440),(1552,12752167078),(1553,16711950549),(1554,16712106215),(1555,16711999669),(1556,16443228326),(1557,841875698208940199251429441604),(1558,1022574139598789428403421913126),(1559,616564567758230672852181655704),(1560,1135032463845695593),(1561,75263897376242569917571224),(1562,140204511600855),(1563,73752924596188818204934349),(1564,292188911588520833979833827348),(1565,118761685827731),(1566,2109625644956638050465994297081897),(1567,12685058222),(1568,1134993973354635287),(1569,12544240880419607183380),(1570,1121530463003541705),(1571,136351589580920),(1572,1013428677844263072),(1573,13356122247),(1574,1482927),(1575,881444743842984925567394422825),(1576,1040449725517078681),(1577,126457998540934),(1578,1044931881915940873),(1579,77078319204406230062071965),(1580,15100879007),(1581,140199545135264),(1582,21103969179244283554915497800689565758),(1583,1040455769877504071),(1584,1121524414547656776),(1585,9335065932723052249140),(1586,74961961069237492826177638),(1587,136351522684969),(1588,1458215),(1589,972894623742074901),(1590,968391031363379333),(1591,881448370657337264749968695332),(1592,103915996913831),(1593,139101979844796),(1594,9187528000683587739782),(1595,368938776541550601683381928004),(1596,574473699433001609407595872390),(1597,103366240837765),(1598,139104932765849),(1599,995412079304810661),(1600,9002898420463094104198),(1601,1143997876692525109),(1602,138552693170293),(1603,17114218662),(1604,139105000005820),(1605,8302034753797039472801),(1606,73752444949314401467441285),(1607,1360031),(1608,11544109215),(1609,109413353537668),(1610,136349642825769),(1611,1044962122310688903),(1612,9003002017000365129797),(1613,7047444454062500708488),(1614,15369412777),(1615,1135044009657704550),(1616,140204511650014),(1617,11812462745),(1618,7785431306752970793092),(1619,1031442526463664276),(1620,127008962560166),(1621,73752924623199418436657316),(1622,99135754491495030840434705),(1623,12544222866020157857817),(1624,140199880630432),(1625,1062973220607885481),(1626,11946500231),(1627,1148555359839658206),(1628,15503605895),(1629,140200350417056),(1630,972895731106242695),(1631,16979927200),(1632,1031423832416747653),(1633,140204511314031),(1634,1099004218327802025),(1635,2596448046424512667976128891944992),(1636,6641553030194527903765),(1637,108203214782563847118823462),(1638,516135),(1639,122057536045215),(1640,140204712976574),(1641,136354877857879),(1642,102762421323924269040902169),(1643,118211593625671),(1644,125907236135081),(1645,136903627546777),(1646,125906229469205),(1647,7969952817076222886035),(1648,16712106153),(1649,16711868629),(1650,140204712902846),(1651,1135043452519243861),(1652,4706043976286440924873786215661721),(1653,138003206561990),(1654,9003074085041173471396),(1655,968373436022988947),(1656,316951037805698615443265667104),(1657,1458335),(1658,1482911),(1659,12544308441011691626564),(1660,106390195064580722116526109),(1661,106390195064580722116960288),(1662,12818825246),(1663,21270224085809726762340896556001263636),(1664,1139544860908814523),(1665,140204712902815),(1666,140204712845471),(1667,887303695062114436),(1668,9408812373322977894601),(1669,1144034165945630846),(1670,17114832991),(1671,886400735498763035597402202185),(1672,2089213),(1673,12617908396),(1674,2089126),(1675,129756332163183),(1676,4021795574921199894572),(1677,1040453574143418569),(1678,122060220833993),(1679,13134604256868827963428),(1680,17114579125),(1681,12685058076),(1682,16980025492),(1683,107598678076773038438522948),(1684,980480551227314684194674253890),(1685,16980025508),(1686,16912916606),(1687,17114300592),(1688,14093889002893308944478),(1689,99516809379868),(1690,9371972933313453039716),(1691,9003002018100078477460),(1692,1062977069167222960),(1693,99135754491495030974652441),(1694,108312969494662),(1695,99135754568056224505602065),(1696,9335079442970970595496),(1697,15827837891681710678038),(1698,106390195064580722184085584),(1699,76472970765289141408923689),(1700,9298118379386046660742),(1701,139102986346669),(1702,139103321792665),(1703,17114300585),(1704,118761685827679),(1706,129757942775889),(1707,1148557009576493229),(1708,136903694917801),(1709,123707810250905),(1710,17114169513),(1711,127558852821167),(1712,981902380337037398),(1713,118761685950662),(1714,12617908399),(1715,12617908383),(1716,972895731106521223),(1717,2596405950115430860254854288506888),(1718,99135754586070623149162501),(1719,2596448046424512667976128757628960),(1720,125906699329705),(1721,12617908287),(1722,8523368657784785150088),(1723,1117012568382709880),(1724,136904097587413),(1725,604183655912936430039030988932),(1726,954862087519248519),(1727,12618036865013211799574),(1728,1144052854421200991),(1729,9187505472788638302376),(1730,125906632220841),(1731,139102986404013),(1732,122060489285830),(1733,122408425186410819356295234),(1734,119688342092277903713206338),(1735,1013427024415588488),(1736,15643275875352775884832),(1737,99517749076133),(1738,15503630505),(1739,1130537659036631188),(1740,66800973678358627643179140),(1741,2393596711475411674350242536931350),(1742,122060220809287),(1743,1040450275608510599),(1744,15348127970173423058976),(1745,12617777297),(1746,1135037413527748773),(1747,604184865318429938479321612420),(1748,70125667467949770584162437),(1749,8560262142083443769477),(1750,574473094970082798742581878982),(1751,73752444949314404689027219),(1752,2596435660676447550407540109213716),(1753,15827882929327721644064),(1754,17114144928),(1755,140204511314095),(1756,140204712829133),(1757,75264229462674642682151064),(1758,574474002033391393987513073798),(1759,1067478469435760772),(1760,108203214755541699263078479),(1761,140202833420441),(1763,761196308224704647),(1764,1148544913740734662),(1765,8818336396986193051784),(1766,122060287959187),(1767,136905573982361),(1768,977398225181523992),(1769,13909421545661928276000),(1770,9002970478057132277913),(1771,139100368904345),(1772,106390194929471082819952657),(1773,1556519),(1774,1035950524204638342),(1775,9187451443338951557268),(1776,1044931881915711623),(1777,1044931881915850887),(1778,76473782561664169179316385),(1779,113643749955258445950935113),(1780,131404995559591),(1781,139104932864153),(1782,9371977422622113644646),(1783,139105000005852),(1784,139103590645979),(1785,972875386315767943),(1786,1144031963700273247),(1787,12618036868861838139414),(1788,1121524411595014184),(1790,17114202272),(1791,1121515609998917656),(1792,99135754586077220420763656),(1793,69521536635570077950345353),(1794,1044961021591658672),(1795,127004935766152),(1796,2542568099300901199494519804879232591740412044),(1797,2596440612436604691929739217338390),(1798,16980582601),(1799,1035950523265114246),(1800,16712015912),(1801,130857722839121),(1802,1728702),(1803,130857454854310),(1804,69521204589670402100879494),(1805,8486475169637500256390),(1806,2089205),(1807,17114800360),(1808,12752117895),(1809,2040037),(1810,106390194929469984247898137),(1811,21270102396309607776060447882343612445),(1812,140204712829085),(1813,9371954918371362455710),(1814,8117540287063193264261),(1816,8781695141208057831625),(1817,2596462902913983667603504900849696),(1818,42208120870465346206040787860703559838),(1819,16980582629),(1820,139103321792669),(1821,1148545462221480112),(1823,129754184147025),(1824,130307765813436),(1825,67103426624814251013980302),(1826,4021795574921199894565),(1827,484581366512395422107198893967327657230402),(1828,59152998829464837102260163928893456450),(1829,16980582631),(1830,1067452079008948356),(1831,959366238378950809),(1832,139104060407965),(1834,17114833065),(1835,118757927362708),(1836,810740851927318556),(1837,136904768159768),(1838,1139548161054572701),(1839,8560081978854747472005),(1840,8449581680390569533588),(1841,70126220946839223790018693),(1842,1135017066924613713),(1843,140201625632927),(1844,69521204589670402503540870),(1845,5132024102819174754963721633185968),(1846,1139548161054703789),(1847,140204712960173),(1848,118761685926095),(1849,16980025513),(1850,9371648620262064889941),(1851,9002984002601856114836),(1852,1121499673456427156),(1854,136905574113496),(1855,139104932921560),(1856,1013430876934611104),(1857,626473226745166383067380097156),(1858,8560081976655523029127),(1859,9335025395928628043977),(1860,1139528917520589001),(1861,8560262141533687939208),(1862,12987503211928449982558),(1863,106390194929471084095070233),(1865,1013431976714764441),(1866,129757943038121),(1867,139100369002656),(1868,8449599694788474871961),(1869,9003002018649833898131),(1870,1071986467646464175),(1871,1071984268623061157),(1872,16711983273),(1873,139104932864215),(1874,16711876777),(1875,122060489294039),(1876,1008926177124515936),(1877,136905573982409),(1878,124825944775242850415198246),(1879,1139541563179376841),(1880,129757943029936),(1881,262470492037476332790507159556),(1882,1062977069301235887),(1883,93094261502033005851738132),(1884,614085967227608355171911016596),(1885,9335047910074916995096),(1886,99135754568063921825587268),(1887,855787295105851537),(1888,1139538264443191472),(1889,9003074085041039106244),(1891,9335097462319765594288),(1892,118761685328007),(1893,9371954918370355814558),(1894,139102516584601),(1896,4706086065340196616688798272528408),(1897,1360019),(1899,70126147096801536703266948),(1900,626471413061271037147977580700),(1902,571989053166296435671879008280),(1903,1044931881915957381),(1904,136351522816152),(1906,972888031169290375),(1907,67103352950438944727679108),(1908,13872528070710259417173),(1909,119687567288493311217205314),(1910,1013427024415490181),(1913,990909029500002437),(1914,16711999701),(1915,1035941177416278183),(1917,255046176864326375480163336233),(1920,1044931881915711525),(1922,1328598175166021636),(1924,963883583378350217),(1925,972865490711093383),(1926,12544736293421719396372),(1928,945824880326280696911385862223),(1930,99135754491495030840434713),(1932,7600959387707163091078),(1934,106390194929466135487815712),(1936,11812470943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e400f8c9714a9 0x3a8433a85ad0e1a 0x7a431d8392803f 0x325e34f8d5494ab) (w 0x1ba440c84251679 0x2a5420e826e9033 0x3694135441d8472 0x10ec252822b0dd6)) (q (w 0x283436886030c66 0x1adc16f860b15d6 0x3c0417e4d539472 0x353c0a7833500aa) (w 0x28346da8b75037e 0x10746a986fb0e9a 0x2c8442187bb0fba 0x130407d84df1076))) (q (q (w 0x182c16f88190e5a 0x2fa40f089148df7 0x13f400f8a0b07b6 0x27d454289c505ea) (w 0x339c1c788f30a7a 0x282c5ff835a96eb 0x3944e284fd003e 0x354e17a883b1466)) (q (w 0x354c2708ea10619 0x339c39684c101ca 0x354e1c78b7501f6 0x13f426c84011865) (w 0x21e409c8d429867 0x8ac1b68ccb126a 0xa5c14d826b0716 0x10ec25286eb0d6a)))) (q (q (q (w 0x1adc51c86d11416 0x182c16f8819083a 0x1e0c3ab870d0e22 0x2a0434485a10e96) (w 0x30cc4e28ea11402 0x2dd40a18d5313ea 0x7ec670481999ce 0x1d340f089150ade)) (q (w 0xbd427e801f1416 0x370c4fa8a85138a 0xd6c09c8d7e83f7 0x130427e801f1416) (w 0x20ec51980e5138a 0x1304072830d09c2 0x23cc07d872d05ea 0x287c7508a0103f6))) (q (q (w 0xd6e1c78ce71032 0xe2c2b7863b1229 0x2e2c16f86fb1472 0x28040fd88f306de) (w 0x1c443868a811d42 0x1bee50f86890eae 0x168c3cc83751269 0x1bec4e24a398b32)) (q (w 0x7ec1ad89f51866 0x206450f8ea11402 0x3aca0fdcce7071e 0x1e2a1adc3e307c2) (w 0x1abc49f43e38dfa 0x206633884068df7 0x1cb4586870505f9 0x14144518932950b))))) (q (q (q (q (w 0x59647881f502ca 0x201627088051509 0x27ca3e8c7d10845 0x59600481fb02ca) (w 0x228e2d08d031439 0x16642d1893303f6 0xa020b2c1650012 0x2e2e2838b758d56)) (q (w 0x23c40fd8d4d13e5 0x20f46654c338012 0x159435b822b09be 0x1a1c07f8b3d04de) (w 0x282453a89c3010e 0x1aac16a81b919a6 0x3fe00484c11aba 0x40475c81e91225))) (q (q (w 0x28220dcc4d901da 0x8e40e086b71996 0x3fc34386e90456 0x21c24a82df1682) (w 0x2c8442d89c30bc6 0x15bc41d8a87153a 0x32fc48981bf16f2 0x6e439684c103c2)) (q (w 0x3fe27e80090bae 0x4d60ef81a70269 0xe3c0b280ff1865 0x3fe00488f103f6) (w 0x1ddc2dd85b30df5 0xd441628a1082cb 0x2cdc6ae41a79686 0xb7c76041b9892a)))) (q (q (q (w 0x216c2f184950cfa 0x15bc4998a870b46 0x244c0df81df16f2 0xb5626081e1197e) (w 0x23c407f89ff1866 0x3fe00481fb071e 0x28722d9c5991145 0x16642d785bb87ca)) (q (w 0x141c1c38cb28df7 0xbf4382860f0d3e 0xd840c187fb0416 0x2ac0d781a906be) (w 0x1ecc3d789c30872 0x53c02b805d00ca 0x1f9c3dd80e3145e 0x15ac42788470fba))) (q (q (w 0x1d2c1448a290ae6 0x3ec4d4872d0982 0x233471c8913071e 0x4e465f81bf0292) (w 0xde449986fb01fe 0x28720c1c00903f6 0x7ec00481831caa 0x17403283b68307)) (q (w 0x2a1c0a784e100ae 0x213c42387dd01c6 0x1d2c1448a290ae6 0x4e407d872d0982) (w 0x1d940b283e480af 0x27fc39b8057143a 0x3fc4d4838f0306 0x5244668e391226)))))) (q (q (q (q (q (w 0x24cc37d8cbf037e 0x17600481fb06f2 0x15942f682890b75 0x4e437d805d01c7) (w 0x1cb41bc8cbf1266 0xe3c07f80fb03f6 0x17600489f30012 0x5962d185b31265)) (q (w 0x6cc36686c707fd 0xe2c37486a3112a 0x270c16f86870dd6 0x216c2f18495093e) (w 0x244c5bc856f150e 0xdb40f181db119a 0x130427e84d915de 0x60e0b28cbf037e))) (q (q (w 0x6ce16f86ab1a25 0xd862b2820b8a0e 0xd446a781c11872 0x251444a43b782ca) (w 0x334c2ddcd4f0b67 0x15bc1448c39143a 0x24cc09c83b71226 0x3ec39681650306)) (q (w 0x50c27e85d70a8a 0x3fc02e818389b2 0x1760fd838f0012 0x3fe02e8b6b03f5) (w 0x295a0fdcdeb13d9 0x2a1c51782f90ebe 0x208441c815885f3 0x130430183ad05f2)))) (q (q (q (w 0xeb417c43b787b6 0xae444a42f98c06 0x12541c983910dd2 0x15166d885e1037e) (w 0x7fc1c987690845 0x7fe397835103de 0x175c3ab8c2f0eb1 0x136427e872f0286)) (q (w 0x20e629f8aac8f5f 0x20f61c682ad1421 0x1cbc3ab866d11d5 0x13642eb8dba9147) (w 0x215252bc4fd128b 0x2bcc0f7858b107a 0xbd45d1835114ae 0x162e39787571532))) (q (q (w 0x1cbc3ab89451531 0x81c2a7483d89fa 0x38dc474454f8e5a 0x162c41e8a650a9e) (w 0x130446c8a991146 0x19b40a6458b8e9e 0x4040a6c72f0eae 0x26f241ecb6b0b16)) (q (w 0x1d5c54c853f0cda 0x127c65649458e5e 0x5a43e5814094af 0x1a843ff887d01c2) (w 0x60476c844f0672 0xcd42838565029a 0x2a1434f82870dfa 0x136410388a11706))))) (q (q (q (q (w 0x1eec2eb80050e5e 0x20fc436883b1086 0x37e439683ad09c2 0x2da42818ebd07ba) (w 0x20ec41f8a33104a 0x1cb426083ad09c2 0x168439787570e96 0x19e44fc40e1928a)) (q (w 0x1d5c07081418cda 0x19b40fd40e18e5e 0x1cbc3ab883d01c2 0x240a070cb6b0b16) (w 0x53654c853f01f2 0x53451082f9108d 0x7ee080872f0982 0x1d5c33c80f91215))) (q (q (w 0x1cbc2d081fb050f 0x3845b5858b0e96 0x1fc42c441fb8202 0x1ac403385af1692) (w 0x110446288ad1252 0xe346d1836506da 0xedc1a88b4313d6 0x37ac53189611212)) (q (w 0x4040fd8cc91532 0x1cbc3a784c101da 0x2dac2c5874b05ea 0x5a43ff41fb81c2) (w 0xce609e835b0ec2 0x19041d981df1246 0x14fc4ad8af50412 0x20ec41f886d1532)))) (q (q (q (w 0x15bc5bc8be91872 0x2dac2608603029a 0x5362d0874b0e5a 0x2a6429f86791375) (w 0x5363978757029a 0xf6c53a8be9050d 0x1439785a1029a 0x3845b5858b0e5a)) (q (w 0x299454c414d83f6 0x19e44f542098e9e 0x37ac4b087570a9e 0x3840fd814d0412) (w 0x2dac39784c10b16 0x53670688e081c3 0x1e640fdce6f0189 0xa1e1a88a668413))) (q (q (w 0x10043ac809d0a85 0x13f426c88d9029a 0x2ba21adcb6b0e5e 0x271c4818b430db2) (w 0x1cbc54c87570a7e 0x162671b8a028a07 0x19b4506874d076e 0x140c076891703d2)) (q (w 0x162e39787570202 0x1a7c2b28b851141 0x1b661d68aa314ce 0x225406286cf0f2d) (w 0xd3c1a8890d0d9f 0x2d844b247cb8eca 0x1fc436c81408fe3 0x1cbc3ab87cb0e5e))))))) (q (q (q (q (q (q (w 0x208452b88b08f97 0x1bdc66481e903e2 0x13041db83ad05f2 0x40407682f50e5e) (w 0x1b745a142f98e9a 0x32ea36ec90b076f 0x154c67246f783d2 0x39bc37b8595018a)) (q (w 0x2a8c51d8a670dba 0x1b766f5872f0eae 0x1b741a88e371215 0x13642c587cb05f2) (w 0x2dac08085030982 0x16542a98cb685f3 0x1cbc5518a3b14ce 0x31436b458b8eca))) (q (q (w 0x162c37bc34f0dbb 0x1d5c6f5853f138e 0x60439784d91532 0x153c2c445038a06) (w 0x13044b7866d141a 0x140e39787570a06 0x20122a7c4d90b15 0x162639683ad040e)) (q (w 0x1fc639781410ead 0x1fc42c486cf12c9 0x6042a78335069e 0x1cbc3ab84c10f96) (w 0x162a2a7c7651bd6 0x1cbc3ab8aa3076e 0x1cbc36e43b79bd6 0x140c26c83b7069e)))) (q (q (q (w 0x3841ad8b6b05f2 0x1e5c2468ce481c3 0x3144a442f98eca 0x2a646928ab286b7) (w 0x38dc4e045038e9e 0x2a642818ab302a6 0x3845b5814d0e9e 0x2a642f98542829b)) (q (w 0x140e46d82530aea 0x25fc2c4c3ad1305 0x9220a0c66d0282 0x212c517882510ee) (w 0x2da43948603108e 0x25544bd897d175a 0x9261ed84010982 0x50412485890d39))) (q (q (w 0x37ac39787570982 0x39e430c87d28283 0x5022c5c72f0606 0x162c50141419c6e) (w 0x13040a089890b12 0x25fa0a0c72f0eae 0x38dc124c2490cda 0x37ac0a0834b1312)) (q (w 0x1364281872f0eae 0x35020a0c40109fa 0x38dc1a589c10be6 0x100427e8a990a86) (w 0x9244c4450391b6 0x1cbc3ab8e371382 0x140c54c8deb02a6 0x2dac26c814d0282))))) (q (q (q (q (w 0x13641db414181c2 0x5043c189690dee 0x13a070c0e10e5e 0x36ec3ab41418636) (w 0x1cbc27e84d90eb2 0x5362eb80e10286 0x9dc124c2430629 0x27046c18d4115b2)) (q (w 0xede1a582eb1a4a 0x2ac2281c6731645 0x78c6d18391067e 0xe5c22d458b86da) (w 0x140c5c0897a872f 0x19fc1db445b8ce6 0x1d644bd854308b6 0x504346872f0eae))) (q (q (w 0x2dac27e84d9029a 0x150a070c0e10286 0xdbc36b414d8cfe 0x2e040a68c1088b7) (w 0xe3414880c4829b 0xd440f48b431546 0x18661d6891a8a07 0x27ec2c483ad18ed)) (q (w 0x1a4c34784c11c6e 0x153c3a686308b13 0x2c8430c89fb1d42 0x243c0808b791076) (w 0x2a6429f8503137e 0x1a44347872f0982 0x502281c0e10d26 0x2044434454f8f5e)))) (q (q (q (w 0xeb430c87b705ee 0x285c71b874b13f6 0x23b429f8503137e 0x1a3c260872d0a9e) (w 0xbde0708a990d26 0x2a6429f8589137d 0x38417b89810696 0x1a2433983b68a07)) (q (w 0x26042818543029a 0x13f426c85d705ee 0x38439787571532 0x27ec07b8618829b) (w 0x3a8447689bf121e 0x1a346f5853903fe 0x130454c814d13de 0x38607086930d1e))) (q (q (w 0x2e320a6c6ab0189 0x1dea070c0e10c9e 0x1aac1b341ff8ece 0xede3bc838b05ef) (w 0x2a8a281c2450281 0x1ba229fccd1029a 0x35dc57c854f8d8a 0x39b43b38769127e)) (q (w 0x187c31083bd0d82 0x19a430387370d46 0xf341a78c728b13 0x187c31080390d82) (w 0x181c39b86a30cca 0x18c60ef88628c33 0xed4047805f0049 0x7c423888cd103a)))))) (q (q (q (q (q (w 0x216c09e86410bc6 0x210c5438c39008e 0x4045bc856f17d2 0x3e44998913038a) (w 0x81c39484c10c62 0x1f82012c74b02ca 0x23e1a7805f8882 0x2872012ca09004a)) (q (w 0x23c4002802514fa 0x2402e896b1412 0x904582447181c2 0xbac08d810b062a) (w 0x23c423889851a4a 0x11c607080091412 0x2a740f4856f1225 0x13040b286410ce7))) (q (q (w 0x209452b467f8012 0x2f240f8883f119a 0x19fc4c2834b1382 0x23c42608471075a) (w 0x384004805d12d6 0x2744f944718c16 0x1744b584710cff 0x1622238c0e10012)) (q (w 0x27fc4e1805d05ea 0x3840048a0908e2 0x223449c82808d1f 0xd2c1c68393055a) (w 0x187c1de8ed88d9f 0x375c36ec6a30e6e 0x19a434789850696 0x181c47884d91386)))) (q (q (q (w 0x384504847113fe 0x1862347c5d70012 0x1bde26c840105ea 0x26123d7c21d13c5) (w 0x17434786f7140e 0x24504847113fe 0x1744b5867f01c2 0x1892238c0e10012)) (q (w 0x9ba33fc61f0faa 0x25ac16f80870472 0x11c43278005004a 0x3844e18a0911e2) (w 0x27fc16a8588804b 0xbd450488f1004a 0x19fa012c0e11386 0x29fc34642d58e6e))) (q (q (w 0x384012858993e6 0x33440a686e2804b 0x287433fcb5d0d86 0x11c432780250d1f) (w 0x27fa012c0e11412 0x32fc4b586f70cc2 0x1bde26085a10ce6 0x27cc0708a8311e1)) (q (w 0x1a3c07088f10dee 0x2824238864f004a 0x1b3c4e0402581c2 0x54c0a889508d1f) (w 0x1ca4367cd2501da 0x244c2b784d913fe 0x181c36e46f79bae 0x1b7437b868e8dbb))))) (q (q (q (q (w 0x13641a58dd70bae 0xb7c5998d128d1f 0x16241a5868f010e 0x1a3e32789c311e2) (w 0x1a3e34784471439 0xf161e282210c49 0x2614504868f08e1 0xf32347c0e1004a)) (q (w 0x1f2e11086f798e6 0x181c35186210c3e 0x1004327866113fe 0x233424f85e28fa7) (w 0x2adc54381f110b6 0x37d42b781c5181e 0x250409a89f31266 0x375c48987d312d6))) (q (q (w 0xd2c26084fd09b2 0x2614347867f0802 0x23c4504802515a2 0x96238864f01c2) (w 0x1b8c3b386c50f25 0x1b041a782d91912 0x1a8c310861f077a 0x197c47487370c0e)) (q (w 0x3b72347c64f11b2 0x1a3c16f823917e6 0x9417a88eb11c2 0x1294375468f88e2) (w 0x1d9c57c83bd0f26 0x2292360c6210c3e 0x27aa3e9c95b0c32 0x13a3eac9610cbe)))) (q (q (q (w 0x1b743ea47f1863a 0x193c1c98b4303ea 0x1f563f880248dbb 0x8e41378087080d) (w 0x1ffe16f84fd080f 0x1a3c238864f0faa 0x24e438986c08fab 0x1b0635187371912)) (q (w 0x24344f6879f086d 0x16bc65f81e103ea 0x1f543f88135125a 0x78634780250982) (w 0x19fc3eacbd71405 0x1f4e32787d30d82 0x197c37186a31405 0x19fc44a896f0d8e))) (q (q (w 0x1f4c19f864f15f2 0x1ffe32787fe8fa7 0x201617a84d90fa6 0xcfc44a8af915c1) (w 0x193c4a986a31912 0x6e42f148118eca 0x2de42d18a8710b6 0x7d449689ed0ade)) (q (w 0x141409a890d037e 0x283440889651012 0x130434781e1100a 0x6e601284710c9e) (w 0x2364360865f11d1 0x25520f0c64f11c2 0x8a282c97d0cbe 0x1bd46788c2b08ee)))))))) (q (q (q (q (q (q (q (w 0x11c06d8a871492 0x2ddc6d8885b10b2 0x16843cf8e0b0bca 0x8e39287470982) (w 0x8c0fa86dd1371 0x2be42b2838b06ba 0x27044228d41037e 0x11e26c85050e76)) (q (w 0x188430f87cb12e9 0x1cdc30386a30d82 0x1426c81e1008e 0x6e401284710c9e) (w 0x2be436386e2808f 0x141444a80db8d46 0x193c023833f0696 0x11e0dc802508e2))) (q (q (w 0xb7c27e840711b5 0x15bc1b1857483c3 0xd8e00280230aca 0x255c3b4857b15c9) (w 0x2cdc36286c70502 0x239c25a8c1f128e 0x6fc4708b2d06c6 0xb7c1c5835d156e)) (q (w 0x193c27e81e1080e 0xb7c0dc802508e2 0x3b434e41e1808e 0x25d4043813a86c7) (w 0xcfc1a58ba911b6 0x193c02381e1069e 0x254a023c1b908e2 0x8a0f0c64f0d82)))) (q (q (q (w 0x15bc0e282df1ae6 0x250409a89ed125a 0xd2c48681e112ca 0x23ac4de897f1bae) (w 0x942388005008e 0x197c50140238372 0x19fc4e3896f0d82 0x20444b240478c9e)) (q (w 0xd2c02341e1941a 0x25fa347c1e10fa6 0x1a3c3ff8a0d0956 0x13640dc802312d2) (w 0x1f2a011c02508e2 0x1864310861f0696 0x258c39b86070d46 0x187a0dcc64f160e))) (q (q (w 0x237435182190dee 0x23a230cc7370c0e 0x136416f8619080e 0x12f2347c64f09fa) (w 0x7d40f8845f0906 0x2b041c986eb0dc6 0x23ac4fc82df0d46 0x19740dc864f0d1e)) (q (w 0x1a3e26c84010cc6 0x11fc4748e8507f5 0x1ba43718ba70d46 0x2ea416f88950d8e) (w 0x1a7627e833f069e 0x1b8c15a82b9062d 0x27e416f88950d46 0x19740dc868f0d3a))))) (q (q (q (q (w 0x136401184010cc6 0x8e01284710c9e 0x27ea012cba90275 0x11c6327865f0d82) (w 0x21c347c2391681 0x23b423889670dbb 0x3845078009140a 0x92238c023137e)) (q (w 0x36c4fd4025810e 0x225401289670cbe 0x26fc238834f067e 0x243278a0511da) (w 0x960708023141e 0x259c4fd869d0c31 0x9420086630cba 0x283c50280090c9e))) (q (q (w 0x8e07084d90046 0xecc31883391265 0x2c3441d8289076a 0x4045bc8be90ade) (w 0x16242d080f91226 0x23c400284c1040e 0x1ca4507805d12d6 0x1b3c4f940258c06)) (q (w 0x27046a081f50aca 0x23c426c8025130a 0x27fc3948a0f00ba 0x287206dc9c30d82) (w 0x36e06d80f99a22 0x19ec4ff802501f1 0x10a2012c9c301b6 0x2d9c3b383d51aee)))) (q (q (q (w 0x54c0a88201129a 0x28746928d6501da 0x7d4223856513e6 0x21144e08d4115f2) (w 0x1ca40128ad1130a 0x23c406d867b13fe 0x96507805d1386 0x193c32a86c113fd)) (q (w 0x178c0d98d5481b7 0x13045bc8a8710b6 0x6fc09a89330b46 0x2d0c489856f0726) (w 0x2ccc22040f985be 0xb7c1c580f9130a 0x23c44e1808714fe 0x9432780db12d6))) (q (q (w 0x9607089c30046 0x36e47086c111d1 0x3e64ad86c112c5 0x54649186c11255) (w 0x2b0476c845f0dd5 0x25f219cc7370d46 0x15bc21b8db106c6 0xce448589eb1a6a)) (q (w 0x6fc0fa81510b5e 0x136416f8b430726 0x2432787250982 0x280a0a8c783026a) (w 0xe2c0fa833906de 0x136416f8b430726 0x193c06d80f902a2 0x2432c86510012)))))) (q (q (q (q (q (w 0x70a012c023004a 0x178c4668933093a 0x19040df81f103be 0x2a1c1f087e310b6) (w 0x15bc5bc8be91086 0x1426085890b42 0xa84507810111e2 0x36c1ad8a1c81b7)) (q (w 0x22541a783350046 0xd2c4c283511226 0x4ea06dc0e1004a 0x12540da41518462) (w 0x2ce437581bf11ce 0x108c3518ed10c82 0x238446c88e911a6 0x1b8a0dac0090c9e))) (q (q (w 0x1a8c19cc13b056a 0x242c2118087112a 0xd4419f88fb0a82 0x2de4544854486b7) (w 0x13043cf85a10ade 0x404004864f0e4a 0x258c763896086c7 0x1a8c4f543b592b6)) (q (w 0x4ec15a89470dc6 0x35344dc43e1810e 0x2be41b183b507c2 0xcfc44a80090c9e) (w 0xd4419f81b506b6 0x194432c864f004a 0x6d601180db0012 0x23a444a842315c5)))) (q (q (q (w 0xd8e19f88d911ea 0xed64b18ae312dd 0x248c0c380930385 0x21c13288bf137e) (w 0x28cc51181510102 0x2de4421883b0fc6 0x2432784c10ade 0x271a049c2a10202)) (q (w 0x24c1f089b90bfa 0x193c57c83b5026a 0x225400486510cb2 0xd6c1a8833f066a) (w 0x9400281b506c6 0x2432886590c9e 0xce2049c02301b6 0x294404388950846))) (q (q (w 0x24c4ba88db12aa 0x193c012834b067e 0x36c00486510cb2 0x168433940258046) (w 0x1ef426081f513e6 0x1b6451787f28127 0x1d342608603189e 0x168c33940db8cb6)) (q (w 0x7d40ef89f31266 0x7ec4ff41518982 0x24c50e80db071a 0x2adc4b5409382a2) (w 0x9401181510126 0x30f2049c0e111e2 0x182c1d68d410aca 0x27fa06dc65b048a))))) (q (q (q (q (w 0x27fa06dc0db13fa 0x25ac1c7865316e2 0x24c568898501b6 0x38447880250046) (w 0x2fa434689f28127 0x287206dc24507b6 0x26140a880db055e 0x27fc15c8b2a81b7)) (q (w 0x108c32786530722 0x54406d896b00ba 0xd2c44a8913130a 0x8c049833f06a2) (w 0x3844788a0f004a 0x24c32b80088127 0x82a011c023004a 0x29ac09c85af01c6))) (q (q (w 0x3840c18cbf13e6 0x9601180fb0e5a 0x29aa049cd4f1439 0x349206dc5a10b5e) (w 0xdb449940e381da 0x359c09c893282a3 0x15944468289030f 0x27fc6a082250e52)) (q (w 0x110418841b59a56 0xbac11c8aa10387 0xce639b89fe8513 0x8c1adc14318cd) (w 0x1b021dac0e106c7 0x2f140da83e18cf6 0x38c4f982eb0b42 0x38412280230d1a)))) (q (q (q (w 0xed462383b50e76 0x2a84220447181c2 0xb7c2a0c38b093b 0x25ac01289850a8b) (w 0x25ac04980e108e2 0x3844e180e108e2 0x24e25a88ca804b 0x384012834b06c5)) (q (w 0xd8c1bd896a86c7 0x3840128895069e 0x861b38020804b 0x51c0a583611c15) (w 0x1d1c26080fb12aa 0x19ac6d841478f3e 0xb7c1c981bf0366 0x1e7c0a3831f12aa))) (q (q (w 0x20c20a3c7250982 0x52e00a800f0026 0x25ec16f81b31671 0x51c18f895512ea) (w 0x51e19080090c9e 0x51e0a385450d2d 0x3e4023865103c1 0x19fc4c440478c9e)) (q (w 0x193c328831f12fe 0xf844e340f98012 0x3e46a781e19406 0x11c07cc2df0a82) (w 0x11e19081470012 0x1bac1b685f51251 0x6cc3de838b0a0e 0x24327804f05be))))))) (q (q (q (q (q (q (w 0x11c2d085af0642 0x16641908a8a828f 0x8c0128147008e 0x940a380f8808f) (w 0x2b2a023c0470046 0xae458b40f98462 0x193c07c86a30dc6 0x225402784230012)) (q (w 0xc841a5833f069e 0x960118025008e 0x100427e865318c9 0x11e507805d0c9e) (w 0x244c46686fb00ad 0x9440a481bf14d6 0x11c0c189f3197e 0x26a44c283b512d6))) (q (q (w 0x11e012802301c2 0x15e37186c71129 0x25fc52882df0c32 0x6e418f864f180e) (w 0x24331865d0cae 0x8c26c8047028f 0x2be2023c0250802 0x36c0da41499272)) (q (w 0x38c5e28a071382 0x1cec011824505d6 0x36e07080470696 0x28220c1c21717a5) (w 0x60c4ff86530512 0x36c4b5805d0c9e 0x1cec012840109b2 0x38450780470696)))) (q (q (q (w 0x60c14489f880bb 0x1cec20084d90372 0x193c32e86630696 0x11c02e80090cae) (w 0xdbc5db4047804a 0xd6c72a896a80bb 0x8c0708a1d1092 0x10040a380db808e)) (q (w 0x8e01184d9004a 0xd2c0c184ab1405 0x193c0dc80230e76 0x36c00486630cba) (w 0x13640128401008e 0x961de8b6e8047 0x2ae2023c4a50a9d 0x1d9c3b9893f07d6))) (q (q (w 0x1da46af8b8a81b7 0x38c2070c77b0e26 0xaac37141478d8a 0x6d632a84788307) (w 0x18820c1c2b50305 0x1dfa0dccbfd051a 0xa02144c7670b02 0x1a344bd42ab9abe)) (q (w 0x1884639893c86b7 0x1cbc64487130f56 0x33b21b0c6790d46 0xa740cb43638cca) (w 0xdee3b488de853b 0xed63bb871317f9 0xd143bd837b0a0d 0xa04359850686f7))))) (q (q (q (q (w 0x157c0bf4471868a 0xce0198d0688f3 0x3622255c72f1475 0x6043ec45418b7e) (w 0x162633d8bb88a9f 0x21c22fec65515e9 0x1cfc1e246198a3e 0x51e3378146878b)) (q (w 0x313a335c74d1a1d 0x1d2478846738cc2 0xdee39b837a8cff 0x107234ec74d1859) (w 0x24c735441d8cee 0x19de3a68d9a8127 0x9fa360c7171221 0x1c9c20f427f8e52))) (q (q (w 0x19ae329866a883f 0x3bea367c73716e1 0x1d0c20f46d9875a 0x1bde1a88c56883f) (w 0x92237dc3ad1885 0x360c09582770022 0x926175844d060e 0x1de23b9c22b0d39)) (q (w 0x1da45ba477f852e 0xd143dec77b0a0e 0x129436686e8868b 0x1f4e32980fe8f97) (w 0x200a3ecce4b12fd 0x27447347e39d5a 0x1ffe2a18a988fe7 0xd0e39d83431089)))) (q (q (q (w 0x25d2167c2cf01a9 0x3a401c9030202 0x1c6c18946b38d66 0xd8c1498bfc900b) (w 0xfcc1d048098c0e 0x280c3288a0c9023 0x25f4328897e903b 0x21c655389ec907b)) (q (w 0x1adc18c835d0de9 0xf54324864b0e36 0x16845198a4916d2 0x135604384d49143) (w 0x2296474865111d5 0x1cec4a58d010501 0x197432889bc9197 0x26ec32b89f891b3))) (q (q (w 0x3c245d348d991b2 0x9f613e86c70592 0x4c00a800f0749 0x1c4c386877a8593) (w 0x2554330897c91bb 0x23ee3b3877691bf 0x242608884cf15f9 0x25ea485c36f05f1)) (q (w 0x23d2486c9771846 0x24462cc85a107ca 0x22bc1a881d111a5 0x6fc1b6858b071a) (w 0x22bc1a88da2871b 0x23540e281cb11a6 0x1fb21c6c1bf071a 0x164472847bf8f7e)))))) (q (q (q (q (q (w 0x24ae0f688549237 0x13ca496c6c70dd1 0x24f61e58bcf006a 0x38444a83871259) (w 0x161425a86010cde 0x18067258ee081c3 0x1ce43b289591489 0x250655880d2925b)) (q (w 0xbea4a2c0b70375 0x2d2a2c3c57b0b0e 0x13d24a4c6070cd2 0x13345f38bdf0252) (w 0x8a24a8c7390ece 0x254e1358edf052e 0x25662be858d127d 0x253a156c2ad0501))) (q (q (w 0x192c5198a490d6e 0x2f842f483d510b2 0x8e46de464b8b42 0xb7c0d986ea929f) (w 0x2874325849512cb 0x2b142d682391a9e 0x181c4a7464b8046 0x4ec07c808500da)) (q (w 0xcfc44a838703f2 0x32fc3258351069e 0x16b453689f30472 0x19c427e8023158a) (w 0x29b449981390392 0x8c56285ad13e6 0x38607088188277 0x13f42d689d50276)))) (q (q (q (w 0x4ee3008023158a 0x16b63038219179d 0x1e1c1ae86b71831 0x168445086ff145a) (w 0xe8454a464b9492 0xa4c14048a1874a 0x25dc56380e0929f 0x38601184fd063e)) (q (w 0x181c3e68441062d 0xb7c5e149838472 0x1d4a4fcc239180e 0x223c4c189f9175e) (w 0xc7c4bd89890c96 0x8e433880e10b76 0x38609d87470c02 0xbcc2118edd1031))) (q (q (w 0x13f418b831506ca 0x38630080e10472 0x14fa09dc1111109 0x154c17d453f8b66) (w 0x4c00a839e8b77 0x2472300c3cb078e 0xe6c5b4464b8392 0x14bc73e43998732)) (q (w 0xc7c4ea439b8e5e 0x27e62b28e249307 0x27f62be858d1815 0x26863d4813f1341) (w 0x114c2f48cf91a51 0x1bd462f84fe9447 0x2bc0674a45945a 0x21ae03d886a819f))))) (q (q (q (q (w 0x101e33882df080d 0x141c3b486ab0041 0x1cdc1b140218ef6 0xe4c158889486c7) (w 0x1f2c4ac4a638722 0xf841a783b494cb 0x225439c8a650d46 0x19ec1f0833f15f2)) (q (w 0x299608684f4876b 0x3882535cb0518a6 0x278a53ac8950706 0x29f63bd86ab0e2e) (w 0x29ac53a8a7f8a0e 0x29ae32087391de6 0x22543ba838710ad 0x2a263558440950b))) (q (q (w 0xc5a545c38b0dd6 0xccc0bc80110486 0x2be41c2876905e2 0xa2a0bcc641059a) (w 0x3b0c73040918122 0x1ce435183c10cf6 0x16cc485846a8517 0x15f426684f08667)) (q (w 0x1ce422d446b8e72 0x255c2be8a668b67 0x1ce436586c9112a 0x2a8c0a6838a953b) (w 0x1fc402e82df029b 0x384c2f14aa18e72 0x13d2553c5650eea 0x1d9c26685631482)))) (q (q (q (w 0x2c5c44a4a418e72 0x2ade1a784411567 0x270a55cc2f51dc1 0x216432782bd0ee6) (w 0x2a9c3718485094a 0x25643ba86cd150a 0x1dce19f8af9112a 0x2a9e40f8ddb0d39)) (q (w 0x196c033849f0822 0x1dcc53589c307b6 0x2ae432081f1119a 0x11040e28ab712d6) (w 0x16841a8834f1226 0x19aa3b9c9331412 0x270c4ff88a9049e 0x1adc343867d0f22))) (q (q (w 0x1a72535c6e7166e 0x1b8c42c864f18d2 0x129424185e31386 0xd742208a6b092a) (w 0x15944ac87170ebe 0x141c3bc81bf0716 0x1ce416f81b3197e 0x35dc2494a6b8b42)) (q (w 0x36fc36680bd07da 0x13c45ef893f073e 0x1dec56087150ece 0x250c7288909068a) (w 0x284205ec7390b22 0x1ce416681790afa 0x127c34e8a8c82f3 0xed430f89c30c9e))))))))) (q (q (q (q (q (q (q (q (w 0x27c276829f044e 0x8ac121800b1be6 0x16343898717062a 0x1aac28387790aca) (w 0x5e41c5836b0882 0x2ae432081f1119a 0x29ac05e8913038a 0x13f409889330ee6)) (q (w 0x70417a85d70e72 0x5e65048a1d0b42 0x97655c825d1129 0x29ac77043b59552) (w 0x28240bc8aa9076a 0x16cc50e81c105ea 0x11fc520893e876b 0x1ba45d38bab0eea))) (q (q (w 0x1932249c6710dc6 0x7c438d88270916 0x8fc3208311057a 0x4c42498ab90882) (w 0xd441a785d709fa 0x2254363833f15f2 0x1b1e5368ab88927 0x1dce35186651011)) (q (w 0x124c363caa90d8d 0x7e4065826e8927 0x175c11c8cbf12ca 0x2f4203867105be) (w 0x124c2eb84fd0262 0x2a409e87a68197 0xa941d883dd1102 0x9543c88a570822)))) (q (q (q (w 0x1fd43f38a491046 0x216442e822b040e 0x178c32689ff10ca 0x11fc327866500ce) (w 0x1b9c37189c3092a 0x1d7c23786c5028e 0x1de42b289590e26 0x110414186ab0a0e)) (q (w 0x71439c838b06ba 0x26a450785a10c56 0x2a416c805e8153 0x2ae432081f1119a) (w 0x2f448980cb12d6 0x175c27e81311266 0x2f62498a1d0382 0x1ce42c881db0041))) (q (q (w 0xed436380bc8197 0x195c0f042558b66 0x1a1c4e341e18ca2 0xb7c24a849f1516) (w 0x1a1c2528964854b 0x8ac34e89c7076b 0xa942f18859062a 0x15f42c687171a16)) (q (w 0x6cc28387790aca 0x23d41c981f111a2 0x37d439c81c5063e 0x78416f893709fa) (w 0x16440d38c8283c3 0x1ce455b81e1122e 0x1e7c0d3ca0d0fe2 0xc7c20388f483c3))))) (q (q (q (q (w 0x784152c7f109fa 0x4d464141e18f3e 0x784249c7f107bb 0x7862d982550f3e) (w 0x956463849f1379 0x16cc3cf8493034d 0x16cc3cf82a4834f 0xe0c6c341a7834e)) (q (w 0x178c18b85650882 0x209434e885f0456 0x127c0338411103e 0x19040df81f1119a) (w 0x8c52f83db0cb6 0x168417a896b1dc2 0xa9455b8a6a854b 0x124e3fc81f8854b))) (q (q (w 0xd4444a8cbf0462 0x23c504464d8bae 0xb641c287e0811f 0x7c448988cd0152) (w 0x23c504864103d2 0x25aa047c933054a 0x282427e808f080e 0x23e0e08a1d054a)) (q (w 0x141c3bd86a901b5 0xb7c326804712b2 0x23c2a4866f1572 0x1ce427e82a51412) (w 0x23e50e81c10bae 0x29ac50440a99552 0x2a412e8ab914da 0x7040d38a1d011e)))) (q (q (q (w 0x1732047c1e10b66 0x174533857d06de 0x36e2eb873909fa 0x352c46e8a471195) (w 0xc844b741a78696 0x23d4171838b093a 0xd2c44e8ecd03f2 0x175c06d898906ae)) (q (w 0xdfa0f0c79f011e 0xcfc60582810b86 0xdd4733834b069e 0x15f44248c0a84bb) (w 0x36e4733825d14ce 0xc1212ec3750e72 0xd9c38b82a5841e 0xd2c16f8adb076e))) (q (q (w 0x22340a4822486ff 0x34ac6b381270b87 0x26241a5837f0582 0x1e7c047873904ba) (w 0x1944e141e183c2 0x1bc34542c1919a 0x12a40598a8b01a2 0x352c10e829512b2)) (q (w 0x2c14171838b0882 0x2274089812703f2 0xd5c3158d251a56 0x1b1437340b38696) (w 0x11044ac86ab0952 0x904625838b034e 0x49c0fc8b0505c6 0x3494175889d0226)))))) (q (q (q (q (q (w 0x175c76680b31412 0x1514059c34b06ae 0x23c0f089850696 0x77c08f8252834f) (w 0x359c5e285c284a7 0xd2c1bf8d2b05d6 0x7844c281a70a8b 0x312047c739011e)) (q (w 0x1df20d3c05d049a 0xdd436b41e194e2 0x1b245ab424d8e72 0x93612680da8b87) (w 0x4c1d1812909f1 0x1abc3008015001e 0x39043bc44f98e72 0x255c2548a848b9b))) (q (q (w 0x3172315c57d0b1a 0x255c25486e70d6e 0x1de42be858d0ebe 0xd7422086ab0a0e) (w 0x8ac15e464d8716 0x255c43480b90d3a 0x1a7c35486d3036a 0x1c5c3278b310ac6)) (q (w 0xbcc0bb862b0e3a 0xcfc44a83830626 0x175c32081f905c6 0xf6c0fc82e30c9a) (w 0x190439582070c06 0x23d447488e10c9e 0x1d340a08e0d0eae 0x13f40988df50e72)))) (q (q (q (w 0x228a05cc04f0bae 0x2d3a05cc0b90282 0x29f472841318d06 0x1ce405c859106a2) (w 0x2eea05ccc7d1c6e 0xbf4280822d01fa 0x207c3dd8a330d3a 0x173420883351052)) (q (w 0x2d641728717093e 0x162c1ed8313115e 0x1684395820706da 0x23a445188e10c9e) (w 0x2d4472d88f511a6 0x68439c804f0282 0x76c1a8802081fb 0x2e439c80fd0b22))) (q (q (w 0x23a010ce3718fa 0x5a475940b998fa 0x53c0d580dd020e 0xeac1d887dd0fce) (w 0x213c11687850d72 0x2ffc53c8677146e 0x2674301865500d2 0x392c5a887d912ea)) (q (w 0x23c01181390392 0x26242d089711302 0x2a9c69d40fd849a 0x267432a88b9093e) (w 0x1f641b6858b12ea 0x3f448e8e4b16a2 0x26242d080b911b6 0x38dc010895512fa))))) (q (q (q (q (w 0x397205cc24d011e 0x338207ec7390b22 0x2e604780b90e72 0x37bc3d887670c01) (w 0x5de2998a80820f 0x1aac36d8e0903f1 0xddc3bc83b7129a 0xe2c73c83030e2e)) (q (w 0x35045c08af909d2 0x22ac1ab89c10686 0x38dc39c834b0eb2 0x2e404785d70357) (w 0x2582047c08f16d6 0x2e64bd89f3063a 0x2e2126c7f11311 0x1b9a1a1c68d011e))) (q (q (w 0x2be442b4377891a 0x24219fc33f112a 0x2f1411240918586 0xb0e1a582eb1a56) (w 0xd0c1908ecd11cd 0xd0e047896113e6 0x1c5c6ea832111cd 0xede39c834b1912)) (q (w 0xd2c39c8c990dc1 0xd0a2e6cae50e2a 0x22543de43438d1a 0x1ce4326cbb50c57) (w 0xaf42428a848d5f 0x32fc118844115b6 0x3aa4366827705be 0x26e2363c58d0afa)))) (q (q (q (w 0x193c32e8871008e 0x31a45fb404793d6 0x131c51046e19642 0x21e43d9884d0872) (w 0x8ac53c88b5027a 0xec41d58059062a 0x207c1ed840b0822 0x2bec33547758dc2)) (q (w 0x1dd424a86e70d6e 0xed44dc85af0e8e 0x1de44f687170ebe 0x265c27e81b3080e) (w 0x4d4494846f13de 0x5344fb8adb06ba 0xe4c0f888c50e72 0x27ac363889505be))) (q (q (w 0x16342be8ea9008e 0x25ec56f804785be 0xd0c3578e73011e 0x3aa20a6c08f13e6) (w 0x16be083857d0b1a 0x1f342118eb50501 0x19f435187130ed2 0xb7c75a88948d8f)) (q (w 0x19f42d786c71912 0x23c0a685af8d46 0x1614326414d8686 0xd0c0a6864d8e72) (w 0xd0e3638106829b 0x299a363c5351d0d 0x8c444a477580ba 0x239c18d897a8f0b))))))) (q (q (q (q (q (q (w 0x338440989610356 0x23c0a687a78e72 0x1ec636886e6811f 0x23e0a68c23011d) (w 0x8c3f8884912ed 0x1e7c4ec8e55011e 0x16ea0a6c023011e 0x339417c8a670956)) (q (w 0x275456281a700ba 0x1ae44d0882e8b77 0xeac1d884c70992 0x2c842fe8a210cd6) (w 0x208440f8a2f1466 0x127c03389770822 0x54c49288c11a4a 0x1d643208aa903e2))) (q (q (w 0x392c4e783db0ffe 0x16ec4ec874b0b42 0x2b144e8898f09fa 0x5344ae866113aa) (w 0x23c4da89cd1396 0x2b144ea8ce10046 0x23c01189cb029a 0x25da1d5c68d029b)) (q (w 0x2a0c471831f1ce6 0x27541d58023011e 0x5360a68023011e 0x5360a68b6b0755) (w 0x32241a5831d12ed 0x5343cf89d90eca 0x5321d5c023011e 0x25741d589d51c6e)))) (q (q (q (w 0xeae011808f1396 0xb7c3b2867d159d 0x182c3cf89d914a6 0x38dc4ea44c98e6e) (w 0x8c04789cb0992 0x1a341d5c3ab029a 0x161c47d82fa8993 0xb7c60f86eb094e)) (q (w 0x8c39b86a30cfa 0x23c26483ab029a 0x1e7c68889d8829b 0xeae011808f1396) (w 0x5341d58e0d13a9 0x1a341d5c08f0046 0x161e18f88e28993 0x161c4bb834b1515))) (q (q (w 0xe5416f8687096a 0x23c0a683ab0992 0xc7c4bb46b98046 0x1ae407289d48f67) (w 0xeac0a6808f0046 0x97406d408f8992 0x32e1a880ca81b7 0x25a20a6c1f10c81)) (q (w 0x3b346a5893713f2 0x226443082c30a8a 0x23c3ea89890ea6 0x270212ec7470e72) (w 0xeae08f85cd1d1a 0x179471281c511a5 0x126c2b885ea8993 0x1fc406d825c8ae3))))) (q (q (q (q (w 0x6fc32040db8e46 0x24741d588d484bb 0x77c60d862a8b9b 0x81404846b98e72) (w 0x1ddc67c8acd0d3e 0x1b0447e8499066a 0xdac0f488b90716 0x19040a682a1059a)) (q (w 0xeac2e68a150c56 0x114c69887390286 0x1ae42f285650bd2 0x3b82048c5e50aca) (w 0x17942b280910baa 0x16841cc87f104ba 0x28cc524886101b6 0x22444478899145e))) (q (q (w 0x13c32f87531136 0x1d1c3a7808f0e46 0x1fc46a3897c8123 0x25ea048c09112c6) (w 0xc843f888e71d9a 0x302a048c09112c2 0x278a06dc34b067e 0x1a8c5608b31069e)) (q (w 0x26740338d6a8733 0x6fc45c865912ea 0x19040a6897f094a 0x125477087731816) (w 0x1d3c04780db0696 0x36e02787f10d46 0xd621d5ca071311 0x6fc1c585e506ba)))) (q (q (q (w 0xeac2d0864115f2 0x322449c8aa30ebe 0x1d1c39c808f01b6 0x16342be85650d46) (w 0x2a4a06dc7f10732 0xd663a385e50de6 0x2e206dc0db0121 0x2584048874f076e)) (q (w 0x744457409181b6 0xd2c53b40b991a6 0xe660f8839081b7 0xeae1e0853509e1) (w 0x39821dbc2410621 0x47c0fe44998a6a 0x175613c863c8b9b 0x1e1a31ecd31142d))) (q (q (w 0x17543f042a98552 0x11428045d586da 0x1ae651083db0e06 0x242379ca2d1441) (w 0xadc44a47738bae 0x7c406a83930722 0x1f560df8cbe8f7b 0x131c3f5867f105d)) (q (w 0x28cc51086b90dfe 0x19fe5248d311642 0x2dec16380b70da1 0xb1e37281dd0102) (w 0x10c235cc8191419 0xf0429a80870d02 0x20260528bae8feb 0x101c468867f04a9)))))) (q (q (q (q (q (w 0x23c27e845b029a 0x10040a18005048a 0x1d4c4478739093e 0x1d1c2eb87731012) (w 0x21842f48453011e 0x23c40487531132 0x9563b985d70e8e 0x95612a87d50ee5)) (q (w 0x16346b787271815 0x120c08385650afa 0xb7c74a86e3092a 0x1b3c413c6a30cfa) (w 0x9543b98747011e 0x28cc52486f284ab 0x215e34e8ccd0de7 0x952163c2e1058d))) (q (q (w 0x25d212ac7730faa 0x1abc3b94869814a 0x226443085e50aca 0x1aba438c7270ea6) (w 0x218404785e50aca 0x23c40487531132 0x22363b985d70e8e 0x15943638ef31365)) (q (w 0xf5423f83591816 0x1a04235842d082e 0x22343fa83c107a6 0x23c4348535010e) (w 0x21c412a87730bae 0x392212ac08f0e8e 0x9521acc4f1074e 0x262212ac7730faa)))) (q (q (q (w 0xee20e3c0a5038e 0x76208840b003a 0x8ac11c8bf71419 0xf945018cfd062e) (w 0x20243a9888f1642 0x1dcc2eb8747011e 0x9542d185a10b32 0x744008eea8773)) (q (w 0x95200ec40b08ae 0x746b744179a1a 0x1d1c3a98899173a 0x127c16388d0803b) (w 0x1ae41ed801d092a 0x8c33e86a31032 0x10040a18005011e 0x37d42d08a170c16))) (q (q (w 0xf6c6f6401d89fa 0x2b2401642c787aa 0x105c00e87271312 0x16843b980230772) (w 0xe9c12b401d84aa 0x225420588050712 0xee41638cfd191e 0x2e742ee85a30e72)) (q (w 0x1d1c39387531132 0x37d42cc8ccf011e 0x9542d08aa109fa 0x71c00e81bf0ee6) (w 0x168c2d087730bae 0x1c64012401d84aa 0x21c29a8a58805b 0x7420b8df5138e))))) (q (q (q (q (w 0x1dcc27e82550b42 0x71e1ee8772803b 0x9563c18aa112d1 0x1a1c3158b3701f1) (w 0x3e639c882705be 0x12542b2867f11c2 0x21842f485e508a6 0x384447889911d6)) (q (w 0x1d1c04782f5083e 0x23d448880050bae 0x743b9824504aa 0x44c576886684ab) (w 0x236c5a2849d134a 0x95212bc01d0ee6 0x10aa12ac25704ba 0x95212bc6810782))) (q (q (w 0x39543b94255863e 0x19fc07c8974858f 0x179422984950aca 0x223c44c88610bd2) (w 0x23c4138baf0ea6 0x25c43b982450e8e 0x3e616382551312 0x23c070825512fd)) (q (w 0x37d200ec0f9003a 0x13f41518aa1038e 0x39cc00e85a10b32 0x10b200ec25d0ee6) (w 0x21c1e983c11022 0x299207cc5ad0a6a 0x117430f41c7899e 0xb4363425588c2)))) (q (q (q (w 0x10b423f83ff0026 0x14d404387f508d6 0x1b8a016c3c10e72 0x22540d983b50da2) (w 0x2d0416f82c70462 0x7432788d9010e 0x163425e425d8ee6 0x5343718483020e)) (q (w 0xb435182df1d2a 0x1dcc2eb84fd04ba 0x20f2016c01d0c9e 0x1dcc4528e73063e) (w 0x187a12ec02d003a 0x18040078013074a 0x227c47c8483002a 0x1ce416f8e950dc6))) (q (q (w 0x1d3c2a482c78d46 0x1e141f043b58c9e 0x187c38d84410622 0x1a8c1da83c119b2) (w 0x1ce427e802d04ba 0x7432787730bae 0x101c6ca80e0803b 0x1dcc00e808f09fa)) (q (w 0x25fc32b8974803b 0x23ac32b88e0805b 0x246346809084bb 0x109a1dac11d1dad) (w 0x1aba1dcc431009a 0x74473801d008e 0x193404840478122 0x25ea023c04707bb)))))))) (q (q (q (q (q (w 0x11c0488e73063e 0x3a023c3dd003a 0x35b21eec4a5095a 0xd0c6f7406180c2) (w 0x742d743438b0a 0x7604880470686 0x2f52023c5991441 0x8e4610409185ba)) (q (w 0x2a455481788687 0x261400e873908b6 0x5e600e888913e6 0x1a2a20bc5651b65) (w 0x5e639c81791026 0x2e5a24ec1a70dad 0x846dc8a9d034e 0x3b84027831b11ce))) (q (q (w 0x33e4077402182f2 0x8b41d8814f0992 0x29e451b87dd10b2 0x1df409c884f1466) (w 0x162c495891d11fa 0x126c24f88b905c6 0x26242d08b55092e 0x1a432081bf093a)) (q (w 0x25c44ba899d0cb6 0x25f446d897b1302 0x13c770802112fe 0x1a340bc8739011e) (w 0x7412980b28043 0x7401089f311e2 0xb0a077c0210356 0x125424f88cd05b6)))) (q (q (q (w 0x1a40e7816516aa 0x25ac34589130caa 0x1ce404789f313fe 0x841ab83db003a) (w 0x3be01081ab01de 0x8400e81ab1411 0x6ac4e140ef81de 0x1a340778021003a)) (q (w 0xccc05480bc8043 0x23c07089851552 0x2ca054c01d0042 0x7439c80a90a8a) (w 0x84725801d13e6 0x2a41cd80208153 0x2a634680a88043 0x357c3228b930501))) (q (q (w 0x1e5c389876b0eda 0x2ce1b786c316ba 0x1d6205ec63b0715 0xc5a077caeb0e22) (w 0x1f44f841659dee 0x6ae34183fc82f3 0x8b61b785e71869 0x349a129c45b142d)) (q (w 0x2dac50942c39616 0x285c70e82528667 0xd5e3978dce84a7 0x1fc2129c2531425) (w 0x289418b89810472 0x1114245817c8737 0x16a4497839b1dee 0x145c292852913de))))) (q (q (q (q (w 0x1c7418b85990a22 0x5f618982f105e6 0x235c1cdc7cd13f5 0x8e458b8a050502) (w 0x93c3a987f10c9e 0x5f431e88a91126 0x2604178822b0e4e 0x28941898317100a)) (q (w 0x284c3a187830d22 0x2a6c01b842c82fb 0x26fc294816d010e 0x193c32c865712ce) (w 0x1a4431c863307aa 0xe6c22043b18d26 0x1d4c3f8864f0ca2 0x1c6c17589810e4e))) (q (q (w 0xe6e1d8822b062a 0x8ec2118edf1141 0x1c9c3a987f10c9e 0xbac17982f11302) (w 0x3a1d8c3150e36 0x94268881b028e 0x314430286070e6e 0x198c32f89bf13f6)) (q (w 0x3b344c040258c9e 0x1d4c392872713a2 0x8e41208967004a 0x93c1cd8a050762) (w 0xd743c488a91126 0x1d0c348869502fa 0x2a0c4f740259426 0x9650980250f3e)))) (q (q (q (w 0x32f4243863f0355 0x1c743ad85110a26 0x5f629583130e22 0x144c65e848718e9) (w 0x1d7438788750a22 0x14ac0be830f1b9e 0xc543888dce82fb 0x134c701417d82fa)) (q (w 0x5f40128a0e8357 0x23240f6890e804b 0x2e744208d3f195e 0x1ca41d687b710de) (w 0x27ec4df864f13a2 0x38345c6864119c6 0x5f675189ef1c6e 0xe6e2918ea50d19))) (q (q (w 0x5f6476817d1425 0xc7c3468e731301 0x1e7c50989ef0763 0x5f6476817d141e) (w 0x23b2264c6870d19 0x278412980250762 0xec64f08ea3141e 0x284a2a2c6c51805)) (q (w 0x36ac1cf43b18762 0x19442fb8a048b0b 0x1c8c45488930ea6 0x35c42d489fb1a62) (w 0x259c67a8199125e 0x16be17587430642 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(3,9003056068993060544681),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,139102516093015),(15,9187518997882446708905),(16,76473745596111829108850775),(17,16979255381),(18,118207768682603),(22,8486403092796035375156),(24,792726454290980997),(25,108313439338637),(32,127007083511977),(34,7261830582517546880698291272876055),(35,12618577305764924899401),(39,1376296),(43,9335115478367945072816),(46,17114833085),(47,1892524),(48,99135754586070623149301765),(71,16979599447),(72,855787294636105873),(73,626467785877943291241995747504),(78,1843241),(80,136901278638132),(82,1008923426667438233),(84,9335079439123485098071),(89,17114661095),(90,12148007057),(92,5756068777312087449624),(94,104465417224349),(96,54408155911284314405404804),(98,17114325164),(99,14610298719827592028177),(101,139102516404381),(103,62870046294216368882516103),(108,10884056434532395089986),(109,139100904914972),(110,86441664369572614550757395),(112,9335092931777203798103),(113,16980025365),(114,136904298799273),(119,17114800344),(120,15089819494548301324294),(124,70126220964851972092272793),(126,139104999874717),(127,761166618121920597),(129,83571004760117),(131,9335083946572275892393),(150,954862087519273109),(152,136905573966025),(154,139099563614361),(157,64381941429492603098791988),(160,11274723353),(162,15235268774),(163,127008761307337),(164,139103590383793),(165,981897982156275784),(166,16979796113),(168,136352260620318),(170,17114234932),(178,1035941177416278206),(182,968384432145899668),(183,1044962120431902879),(185,9224371956933029240979),(187,136903493492905),(188,972894630990520453),(190,968357491426451563),(193,129757942767783),(194,1031445275377049801),(195,74960337584578234576740375),(196,837758051981418645),(204,12685058217),(205,8781460923787038720052),(209,1139536613296603300),(210,11342708893),(211,140204713124031),(213,69521536635570077278822537),(214,123153758814260),(217,139104127254697),(218,107598678076772488547999780),(220,604186074354943536044875063464),(224,139654620700759),(225,11946786982),(227,9003002018649833939091),(230,6494042136800291659911),(234,1148543813826281524),(235,1286297),(240,13023838213036252061721),(243,119989023840511190087385094),(245,140202632118431),(249,9372022476213258363054),(253,140204712960191),(254,16376045716),(255,1139544860909068476),(256,125359158239381),(260,1148557009979482334),(261,139102986404009),(269,954848893111279751),(278,17114603735),(279,1324083581899038726),(282,127006881996969),(285,8560329705974398263431),(292,41377170846270132216973661696968327320),(293,9261364533069014925476),(294,1144013272673927289),(295,3449191),(296,15100879005),(297,1032299),(298,9003056068993060839629),(299,69218862422772157221511304),(302,8486403077402872586264),(303,15503769769),(305,16711590057),(306,711654512695975969),(307,118761551274137),(313,1103508367040241832),(314,1643872141999194156),(317,122060220833945),(318,574474001590633507421867573417),(319,881516070503235683983752314957),(320,12483674284),(323,1148557009576755357),(324,9335151509363181977757),(325,9335083944373252595860),(334,71635791567149200395419796),(337,122057871310900),(338,9002857884217955950761),(340,63478060477595707395899101495392059455),(341,1044962122311090348),(342,105015844151468),(343,17114833056),(345,8449622216635707965641),(351,959377233696596121),(352,9150485859658302169097),(353,103065206253218179033374788),(355,76473118411318572751585449),(356,124809201172684),(359,7674633752568625479816),(362,626467786025566774630070681732),(363,136904567349449),(365,1139538263033618577),(371,139100973039790),(372,1769946542883889170),(379,139104127279263),(380,140204712779966),(381,981901280825409620),(384,139100973023392),(385,103366241058964),(388,16443564201),(390,1135032463845400645),(401,614085967227608355171441213473),(402,12544240884268099248148),(404,124826092160020613624643610),(406,12752232635),(409,16711491691),(412,1139547061609234532),(414,1121530463137751241),(415,1139540462057152701),(416,16712007732),(417,127006345175209),(418,1139544860908699805),(425,2596440612436604691931938576138262),(427,139104932782233),(428,266413116792923644174667865447599506581717876780662850),(429,98967321575476),(432,9335174023512558469308),(433,1139540463600836772),(435,12819202207),(436,99517480599700),(443,1062972121566273712),(444,139103321792671),(445,1139536614571491485),(446,17114603679),(447,1139544858291413151),(448,954875284611965077),(454,1139494275118276632),(455,761165517469425716),(458,123708548391065),(459,262470492295739760873408970758),(460,104465417052305),(461,16711950551),(462,1121517267924459668),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(469,73752924596187168736092313),(472,15100371030),(474,4706086068968265545804269367795861),(475,127006345150599),(476,8560262142083443753095),(482,8560320698774204096645),(486,954875284611965060),(487,1026932878649892996),(488,815235655193903188),(489,1031441426146336915),(494,119860794826885),(496,139103590490300),(497,115457138711701986336292926),(498,17114833118),(499,12027736550504854511622),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(513,12080906292),(515,127007955689625),(522,1040453574210543748),(523,15828301781135698673696),(526,8523413694880100516009),(527,113647291869737134771208245),(529,12483698857),(537,1513259508011958288),(538,569520428118585573870157725865),(539,316941969976553742040918384669),(540,15053020595190753755202),(542,112709740839044),(543,110025384135141628253405252),(544,1564844),(545,113809252466820),(547,17114833077),(548,120406322233476),(549,881448370657337257603008897060),(550,136901815607429),(553,12987084341976450572320),(554,15385052987366054699085),(556,990910129817165977),(557,17114833140),(563,138550545940601),(565,1139531116745236676),(568,9335043405927480148125),(570,9187523506980571906200),(572,1004404982089474194),(573,59490092536503787906557269290613596192),(583,69823399128548118870745222),(585,554657892358033181244099100824),(588,8449568167941815607444),(590,140204713124084),(592,136904701558953),(597,1148557009912176828),(603,9335065929974743187604),(612,15638208713),(618,8560194568845431963801),(619,140199544955025),(622,1531274456545656852),(625,140199545004185),(626,881516070503235676836121051156),(627,9003056068993060610221),(633,990910679573102740),(636,42041642864817066882996140408101372056),(637,1148557009912430812),(640,1540282755446259734),(641,3557105689),(642,8412526037911579992116),(643,139104060407996),(644,9408960999258379182261),(646,16980099232),(669,1013420430365892761),(670,136904298537113),(671,140204713083111),(672,140202431144134),(674,1044962122512588998),(675,110512261349511),(679,88521223381022),(680,126035018123768025208995866),(688,1139548704904274066),(696,106390194929461736971173917),(698,139102986346644),(699,9335043411426850447508),(706,574469467897426504581775507590),(707,954846692007116853),(708,125907840344228),(709,16979845265),(723,106390194929463386641268767),(726,8560329707623531487365),(727,54708616276068520111644697),(729,17114833109),(733,1148557007428452436),(734,1076477972109123721),(737,140204712902863),(742,134154714259609),(743,8412688192242479177875),(745,140203236368585),(746,127006210777233),(751,31133566480230643780583444),(759,1013428127752831137),(763,15503605929),(766,13134545706772720951337),(768,1031444175731146949),(770,1040449724912705683),(772,15436906723),(777,2393611564639930823650065902649364),(778,122060220711091),(780,968391028141875336),(781,4949484888639168088682494141178004),(782,972894628239057043),(785,1062975419631083653),(788,1071984270166614182),(789,139104597278894),(790,2089182),(791,17114808542),(792,12617769113),(795,886400735498763035596462563366),(797,12685000861),(800,2072736),(805,6641539488606366998553),(806,139103322153129),(819,134705074331846),(821,13208364209366677250121),(825,107598198429891477224464425),(827,272378244514564324466885181462),(838,1843368),(839,127007083274376),(843,11275280409),(844,1139534412931006617),(845,4807218309590358092375423378292744),(846,124825428261900238379884582),(848,200118431744044),(857,9335119974269313196165),(858,1135037413527748780),(863,1032477055450162667136184107085),(864,14094442946197835399262),(871,1139536611954204825),(872,1144045712428351662),(876,31133566511758590756855849),(878,127007083274393),(880,15237812302249389121609),(888,38690090808162764548907028),(889,1022577162761888692366998052926),(890,14093889002892771967038),(891,9408884438062431862941),(893,12544240880419607224340),(896,4706088545150464936051577227116678),(900,126035018231867610875183154),(951,9003029041897000100018),(952,1144052860663316666),(954,140204713083100),(958,12618009843414641926169),(959,9335178535356912214181),(960,1139532763596046388),(966,614085965567167192560529236053),(967,17114579116),(969,981897982156251301),(976,138553096519884),(977,972877036053012627),(978,972895727750684807),(979,1139547609956524128),(980,1787965337157812228),(981,9187541525778134745284),(982,14352044320389790793794),(983,125906229543077),(984,76775497444674020832575662),(985,954862085169905689),(986,945855437886095507),(988,14499618272979467206722),(989,3547445),(990,9334989346786818269320),(991,2416911),(992,123155235209268),(993,3547409),(994,14794766178158820032578),(996,1148545463832150192),(997,1044948926493753519),(999,1099008066954502340),(1000,11879653542),(1001,51081027052388001851809865),(1004,1139547607002824756),(1005,15975024496765919461384),(1006,3547417),(1008,15503704236),(1009,93393873465262491872837670),(1010,12752224431),(1011,3547423),(1012,9003051563743091982503),(1013,3252519),(1015,1062976519612530855),(1016,11275280437),(1017,83569326497816),(1019,14942340130748496445506),(1020,110512261349521),(1021,1819512527466643500),(1022,1842030525603495980),(1023,76473745578097981160751256),(1025,7379508363184359145493),(1026,1859774),(1027,16711876821),(1029,12148088967),(1030,3252551),(1031,11812462749),(1034,8412674663849263308932),(1035,1031448024021803144),(1038,9371981942711529709673),(1041,3449161),(1042,3481929),(1045,756685010740740136),(1046,1026900988382969956),(1047,14610298737421724516418),(1048,900800198816596040),(1049,954843394345042004),(1050,138548264091780),(1052,16711753881),(1054,8486529193585601749044),(1056,3514709),(1058,9003038032051945513128),(1060,2089141),(1062,3514711),(1064,1143994578694602878),(1065,963850593599782998),(1066,11812470941),(1067,1022577162761893200914897625161),(1072,3514721),(1073,12617777311),(1075,684627416702812184),(1077,9150346253019401756792),(1078,3481957),(1082,8597155634079757385896),(1083,3481959),(1089,1008886589873487968),(1090,810728206269186100),(1091,118757994471557),(1092,136904768659609),(1093,896324638145159302),(1097,3449209),(1098,16980091054),(1099,3088743),(1102,1482912),(1103,1139531116745236680),(1104,8560329674633686073476),(1109,16711852185),(1110,105015844151461),(1114,13208413748962578186278),(1115,15200585535083281694728),(1117,7261830582517546880699940540317702),(1118,8449581680390435315848),(1131,13208413752811003355174),(1132,1035953272043544681),(1135,8412526037910505988148),(1143,12617769105),(1149,1139544861982818523),(1151,1135000025098764425),(1152,1139534415213011140),(1157,17114833103),(1158,1121495269704892468),(1164,9372008966515296960686),(1165,139104060350621),(1167,8265145769249180598430),(1168,711649014467035166),(1174,1148557007966085293),(1176,1148544912062988454),(1181,1031442526463713481),(1182,70126147164368727669645445),(1183,1117012568181407864),(1184,7674683292164526555276),(1185,16980222109),(1186,8191286718314249969809),(1187,1071980419862626473),(1188,1040457422299799716),(1189,139100905971886),(1190,1139548157161939118),(1191,103916332499109),(1192,5132009245120630334746427953217688),(1193,71637415128336662732808358),(1195,981897982155882520),(1196,9335169515514951745656),(1202,1139538263033741481),(1204,83571339853848),(1209,1031423831812808851),(1217,1117009261458006041),(1221,117110136324243),(1222,17114218668),(1224,13023977843319620141160),(1225,9335178535359059845294),(1226,107598678058758090038738980),(1228,125358553636981),(1229,792726454291046533),(1230,8486403092793753395252),(1231,1148538315999994054),(1233,139105066721452),(1235,8412670170691841892436),(1237,1135011022027219100),(1239,604184865318429938479321612437),(1257,1044962122311188615),(1265,1458348),(1278,9335047913926496256052),(1290,115457138711701986000461855),(1292,9002857884217687482516),(1296,12618036868861838114889),(1297,539065757831043960501898758054120083685405),(1298,1556661),(1299,846776247090651269),(1300,12618104422856248696854),(1301,6383316631413488566420),(1302,14093889002891698135102),(1303,3416421),(1304,9408812373322977894598),(1305,3383639),(1306,134705074340055),(1308,9408974522143432499287),(1309,1148557009576632508),(1310,140203706269907),(1311,138553766912117),(1313,12654610563498200170504),(1314,520008285837809994842040350235648829612094),(1316,3383679),(1317,123709488226505),(1318,7969952822025367494789),(1319,8707854093673433071668),(1320,130304208306228),(1322,96768701472921),(1323,99135754568056224505733137),(1324,118757927362696),(1325,108203214782563847118823494),(1326,1121515614495211592),(1327,977365239832674376),(1328,977347095474798616),(1329,139100033441952),(1332,31133566520768538924982345),(1335,140204712886453),(1337,118761685827750),(1338,139100905808007),(1340,31133566520765789206003734),(1341,140204511649982),(1343,139104597278908),(1344,136903694819497),(1345,16980385945),(1347,3416405),(1348,16980484287),(1351,1139538264443338948),(1352,73753182891143743537709225),(1354,1044962122311188649),(1355,1040450275608510665),(1356,16980582616),(1357,972895730300952708),(1359,2454411750822624829774249354067988),(1362,999917878962102407),(1364,16979845273),(1365,76473782561666368001245357),(1366,16711876809),(1367,689132662241525788),(1368,12483698833),(1369,139100973146281),(1370,7969952819276588228756),(1371,16980091049),(1372,136350717378613),(1373,959370086871089300),(1374,7379386762146062336052),(1375,16712114228),(1376,139103590645948),(1377,139104060145843),(1378,139104663568468),(1379,139104663273524),(1385,11946762375),(1386,1098981675319402643),(1387,1098995419684708499),(1389,12752224425),(1390,968384434159108228),(1394,139104999932085),(1395,134704671678662),(1397,2089138),(1398,12752068743),(1399,11342700679),(1400,1556627),(1403,1144045712428294318),(1404,1523889),(1407,134153036538004),(1408,574473094970082794893887996036),(1409,17114243232),(1410,1116972980930379896),(1412,977365239832690760),(1415,106390194929471082820001809),(1416,7969952819276588228755),(1417,127007083274372),(1418,140204712648885),(1419,12752117929),(1420,810736453881167924),(1421,127554691563656),(1422,139102986403949),(1423,1044928033289609351),(1424,3383655),(1426,115457138711701986202050622),(1427,122060287959206),(1428,9335052421375286984858),(1431,136901815607460),(1432,139104060407987),(1434,12752068768),(1436,1062977070509400240),(1437,972877035851686024),(1438,1071967223843987592),(1439,127554691580040),(1440,110512261349512),(1441,139100033360025),(1443,972888031169290385),(1444,139104060465309),(1445,8560320698775009566884),(1446,8560262144832491298952),(1448,16711852233),(1449,13023869734385554604040),(1450,2596405950115504647231149126713352),(1451,140204713033950),(1453,1099004215777730733),(1455,1071986468787191953),(1456,17114800359),(1457,1013428124397019271),(1458,136901345706132),(1461,16980582569),(1462,1139531116677685405),(1465,1310877),(1468,12544222866021097578525),(1470,11946811561),(1471,102762974748764479068282900),(1472,16712007861),(1473,107598124629397786098835497),(1475,9002984003701568995476),(1476,8043748802220925706372),(1478,16980582632),(1479,1098994319703179412),(1480,9003056068993060806852),(1482,9224471041622993944754),(1483,140204713033918),(1484,136904768676053),(1485,136905639665701),(1486,3514697),(1487,12752093353),(1488,12544240884268099321929),(1489,810733705034899477),(1490,12617900199),(1492,1040433780048076967),(1493,130857454641328),(1494,8412616116498780954676),(1495,125356406153333),(1496,968391031027835033),(1497,134153036538020),(1498,1433769),(1502,999917878961578119),(1503,1032498818955718821412696924228),(1504,9224471042172816867506),(1506,1098981675319574661),(1507,8265145769249046364316),(1509,9003020013802527391772),(1510,102762974748764479068676164),(1511,8560320698775009263749),(1512,106390194929471083625316381),(1516,12618144956902162473030),(1517,7969952822025031950489),(1518,1148555359906676895),(1519,9003002018649834406021),(1520,316941969976562748141802356758),(1521,8449599696438547423365),(1522,972895731307847815),(1523,1126034062429560979),(1525,136904768675993),(1526,8486475169637500076200),(1527,1139528917520195737),(1528,5608467797629438206005),(1529,15503532179),(1530,122060287959253),(1531,13208332683068834390054),(1532,15200585535083281694788),(1533,136904768684213),(1535,103367843513964111937658905),(1536,1026918033095172228),(1537,1071984270167023814),(1538,136905573990601),(1539,8412616116501197168692),(1540,1843357),(1541,981897982156111924),(1542,1482918),(1544,16711876789),(1545,106390195064580722183634975),(1546,9187469459386929922181),(1547,314470321470415540720478142508),(1550,15200788170675012681736),(1553,16711950549),(1554,16712106215),(1555,16711999669),(1556,16443228326),(1557,841875698208940199251429441604),(1560,1135032463845695593),(1563,73752924596188818204934349),(1564,292188911588520833979833827348),(1565,118761685827731),(1567,12685058222),(1568,1134993973354635287),(1570,1121530463003541705),(1572,1013428677844263072),(1573,13356122247),(1574,1482927),(1576,1040449725517078681),(1578,1044931881915940873),(1580,15100879007),(1581,140199545135264),(1584,1121524414547656776),(1585,9335065932723052249140),(1589,972894623742074901),(1590,968391031363379333),(1591,881448370657337264749968695332),(1592,103915996913831),(1596,574473699433001609407595872390),(1597,103366240837765),(1599,995412079304810661),(1600,9002898420463094104198),(1602,138552693170293),(1603,17114218662),(1604,139105000005820),(1605,8302034753797039472801),(1606,73752444949314401467441285),(1607,1360031),(1608,11544109215),(1609,109413353537668),(1610,136349642825769),(1611,127555160875089),(1613,7047444454062500708488),(1614,15369412777),(1615,1135044009657704550),(1616,140204511650014),(1617,11812462745),(1618,7785431306752970793092),(1619,1031442526463664276),(1620,127008962560166),(1621,73752924623199418436657316),(1622,99135754491495030840434705),(1623,12544222866020157857817),(1624,140199880630432),(1625,1062973220607885481),(1626,11946500231),(1628,15503605895),(1630,972895731106242695),(1631,16979927200),(1632,1031423832416747653),(1633,140204511314031),(1634,1099004218327802025),(1635,2596448046424512667976128891944992),(1637,108203214782563847118823462),(1641,136354877857879),(1642,102762421323924269040902169),(1643,118211593625671),(1644,125907236135081),(1645,136903627546777),(1646,125906229469205),(1647,7969952817076222886035),(1648,16712106153),(1649,16711868629),(1650,140204712902846),(1652,4706043976286440924873786215661721),(1653,138003206561990),(1655,968373436022988947),(1657,1458335),(1658,1482911),(1659,12544308441011691626564),(1660,106390195064580722116526109),(1661,106390195064580722116960288),(1662,12818825246),(1663,21270224085809726762340896556001263636),(1666,140204712845471),(1668,9408812373322977894601),(1669,1144034165945630846),(1672,2089213),(1673,12617908396),(1674,2089126),(1675,129756332163183),(1676,4021795574921199894572),(1677,1040453574143418569),(1678,122060220833993),(1679,13134604256868827963428),(1680,17114579125),(1681,12685058076),(1682,16980025492),(1683,107598678076773038438522948),(1685,16980025508),(1686,16912916606),(1687,17114300592),(1689,99516809379868),(1690,9371972933313453039716),(1691,9003002018100078477460),(1692,1062977069167222960),(1694,108312969494662),(1695,99135754568056224505602065),(1696,9335079442970970595496),(1698,106390195064580722184085584),(1700,9298118379386046660742),(1704,118761685827679),(1707,1148557009576493229),(1708,136903694917801),(1709,123707810250905),(1710,17114169513),(1711,127558852821167),(1712,981902380337037398),(1713,118761685950662),(1714,12617908399),(1715,12617908383),(1716,972895731106521223),(1719,2596448046424512667976128757628960),(1720,125906699329705),(1722,8523368657784785150088),(1723,1117012568382709880),(1724,136904097587413),(1725,604183655912936430039030988932),(1726,954862087519248519),(1728,1144052854421200991),(1730,125906632220841),(1731,139102986404013),(1732,122060489285830),(1733,122408425186410819356295234),(1734,119688342092277903713206338),(1735,1013427024415588488),(1736,15643275875352775884832),(1737,99517749076133),(1738,15503630505),(1739,1130537659036631188),(1740,66800973678358627643179140),(1742,122060220809287),(1743,1040450275608510599),(1744,15348127970173423058976),(1745,12617777297),(1747,604184865318429938479321612420),(1748,70125667467949770584162437),(1749,8560262142083443769477),(1750,574473094970082798742581878982),(1751,73752444949314404689027219),(1752,2596435660676447550407540109213716),(1755,140204511314095),(1756,140204712829133),(1757,75264229462674642682151064),(1760,108203214755541699263078479),(1763,761196308224704647),(1764,1148544913740734662),(1765,8818336396986193051784),(1766,122060287959187),(1767,136905573982361),(1768,977398225181523992),(1769,13909421545661928276000),(1772,106390194929471082819952657),(1773,1556519),(1774,1035950524204638342),(1775,9187451443338951557268),(1776,1044931881915711623),(1777,1044931881915850887),(1778,76473782561664169179316385),(1779,113643749955258445950935113),(1780,131404995559591),(1781,139104932864153),(1783,139105000005852),(1784,139103590645979),(1785,972875386315767943),(1786,1144031963700273247),(1787,12618036868861838139414),(1790,17114202272),(1791,1121515609998917656),(1792,99135754586077220420763656),(1794,1044961021591658672),(1795,127004935766152),(1797,2596440612436604691929739217338390),(1799,1035950523265114246),(1800,16712015912),(1802,1728702),(1803,130857454854310),(1804,69521204589670402100879494),(1805,8486475169637500256390),(1807,17114800360),(1809,2040037),(1811,21270102396309607776060447882343612445),(1812,140204712829085),(1813,9371954918371362455710),(1814,8117540287063193264261),(1817,2596462902913983667603504900849696),(1818,42208120870465346206040787860703559838),(1819,16980582629),(1821,1148545462221480112),(1823,129754184147025),(1825,67103426624814251013980302),(1826,4021795574921199894565),(1827,484581366512395422107198893967327657230402),(1829,16980582631),(1830,1067452079008948356),(1831,959366238378950809),(1832,139104060407965),(1834,17114833065),(1835,118757927362708),(1836,810740851927318556),(1837,136904768159768),(1839,8560081978854747472005),(1840,8449581680390569533588),(1841,70126220946839223790018693),(1842,1135017066924613713),(1844,69521204589670402503540870),(1846,1139548161054703789),(1848,118761685926095),(1849,16980025513),(1850,9371648620262064889941),(1851,9002984002601856114836),(1852,1121499673456427156),(1855,139104932921560),(1856,1013430876934611104),(1857,626473226745166383067380097156),(1860,1139528917520589001),(1861,8560262141533687939208),(1863,106390194929471084095070233),(1865,1013431976714764441),(1867,139100369002656),(1868,8449599694788474871961),(1869,9003002018649833898131),(1870,1071986467646464175),(1871,1071984268623061157),(1872,16711983273),(1873,139104932864215),(1874,16711876777),(1875,122060489294039),(1877,136905573982409),(1879,1139541563179376841),(1880,129757943029936),(1883,93094261502033005851738132),(1884,614085967227608355171911016596),(1885,9335047910074916995096),(1886,99135754568063921825587268),(1887,855787295105851537),(1892,118761685328007),(1893,9371954918370355814558),(1894,139102516584601),(1897,1360019),(1899,70126147096801536703266948),(1900,626471413061271037147977580700),(1903,1044931881915957381),(1904,136351522816152),(1906,972888031169290375),(1907,67103352950438944727679108),(1908,13872528070710259417173),(1910,1013427024415490181),(1914,16711999701),(1915,1035941177416278183),(1922,1328598175166021636),(1925,972865490711093383),(1926,12544736293421719396372),(1930,99135754491495030840434713),(1932,7600959387707163091078),(1934,106390194929466135487815712),(1936,11812470943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e39a864f0ead 0x179c68f87af13f5 0xd743c488a7145e 0x1a545978203144a) (w 0x16bc50782eb0d22 0x18e61a58a128c17 0x28bc68f460b8c16 0x1bd44fd88a70cc2)) (q (w 0x28944f1835d043a 0x16a431c8bb30406 0x36544b38cf5125e 0x1d24502833d137e) (w 0x1cd417586910c16 0xcf64f085af141e 0x179c3198c271409 0x8ac3c488a9049e))) (q (q (w 0x1a54512831506ba 0x283c17586930d22 0x23b419e86ed0b5e 0x5f64f789e102fa) (w 0xec40be81031301 0x40e12989e1004a 0x283c19981411301 0xcce5b58140849f)) (q (w 0xec40be8103049d 0x2784129802511da 0x8c416f80bc804b 0x12b43688e9e817b) (w 0x13c2081c2770876 0xff20bec4f3076a 0x93e28885130b8e 0x1d72129c4b5113d)))) (q (q (q (w 0x15ec39787770db6 0x7942fd433d8ece 0x15ec74941e58af6 0x141c0d9868c8763) (w 0x8c75388e4876b 0xc7c4bc45af8762 0x1d9c57285af1d4e 0x27922d7c0230af6)) (q (w 0x15ec2fc8ea7067a 0x1a3219ec5af0046 0x16be4f2853d8a7a 0xc7c076857512ed) (w 0x1d4c44d87dd029e 0x1d1c0478999134e 0x26d46f7813900ca 0x249447188c11392))) (q (q (w 0x12ec2bd876704a6 0x17ec0df85f90762 0x3a9c19e81e50af6 0x158c197818884a7) (w 0x15ec3b384cd096e 0x17e436d87548313 0x1dec0c489d50eee 0x17ec3b38253158a)) (q (w 0x12d419e81e50af6 0x3820c4c57b0bf2 0xe0c55940e1811e 0x94e1a78d8683cb) (w 0xcf64bb802312f1 0xec6472831f13c9 0x1a340f2857b0769 0x27940118ac4876b))))) (q (q (q (q (w 0x742c3833c896f 0x1944da45758046 0xed4320457b9182 0x243400e8984876b) (w 0x193434645fb92ee 0x18ce739868c8c17 0x17ec3468b6b1305 0x182c47185d70c66)) (q (w 0x18ce1f4850e8bf7 0x39cc75187b313a9 0x1a3430589c911c6 0xd940bd45fb8bf6) (w 0xbcc269831301d6 0xe8435985068c17 0x292c28885130bda 0x17cc10545ed8a42))) (q (q (w 0x17bc77b85b50a22 0x82e65f83b50bda 0x1c5438781b30ef1 0x278c18a83830416) (w 0x32fc56985f70626 0xed412883790c16 0x3794645877a8417 0x1c5c388871d03ca)) (q (w 0x349a105ccbf0416 0x4b41054379875a 0x17ec26c82511ce6 0x94624486e68417) (w 0x2dac73983b112f1 0x1a3410585fb0046 0x16d429086328417 0x37346d583a28763)))) (q (q (q (w 0x128c1f483b1154a 0x82a1d8c5b50a42 0x8c17d43b59506 0x16c40c442fb9ac2) (w 0x1c9439389768313 0x33ac57387768947 0x17ce0478a1a8bdb 0x1454289855b0ba1)) (q (w 0x22e404189748ab7 0x17ee2c184f08107 0x182e26982f301d5 0x18ce1d083a30a1d) (w 0x8fc3f082b91c2d 0x392c4eb463984ee 0x19361788af88c7b 0x19fe1b783130722))) (q (q (w 0x2304033849f16a9 0x16ec0a681bf1bea 0xf6c0478aa90c82 0x29846ff895d0c9e) (w 0x2dac5c683571396 0x1d3c4eb8deb1532 0x16ee31e89cf0286 0x238c3888ce10281)) (q (w 0x15ec3ed463d8b76 0x3d40df81f710f6 0x8ac482867f17ee 0x100431e8c871812) (w 0x15ee2dd88e3139a 0x25dc39a8ce10d19 0xdf4492457b8af6 0x16ec471857b0272)))))) (q (q (q (q (q (w 0x19d45c0801e86fb 0xdf45b089ce803f 0x150c752895c86fb 0xc6c2dd84fd0802) (w 0xdf42a18c1112ee 0x13f420085bb11c6 0x15ee2a1875886fb 0x16ec27e84010bae)) (q (w 0x18f439789d68c7b 0x18f404e89ca8c7b 0x19d4131895c8ceb 0xb7c4a986e28cff) (w 0x7a345c22b0d6e 0x3164492469189fa 0x272c43c884d17fe 0x2fdc345866a8d27))) (q (q (w 0x1a444e786850d26 0x18f433a895d0cfe 0x16ec471837d13b2 0x3a921bec9cd0802) (w 0x1ec45045238a46 0x2fcc11c826d163e 0x8c00e89ca84db 0x378c1c28ee48c7b)) (q (w 0xf0407c8c7915da 0x2c6a07cc0870d02 0xa94220466b8d0a 0x19d651282eb0332) (w 0x3c5233fcc3f1431 0x2eb44ba895511be 0x16fc605468b92ee 0x32f42c246918b8a)))) (q (q (q (w 0xfbc3028529084e 0x25e400e833c8b0b 0x189472687aa8d27 0xd8a34ac6790e62) (w 0x14942ff43638d46 0x9ec70785128d5f 0x102a359c51f0996 0x2dfa35ccdc107b2)) (q (w 0x3cc0f346c78e4a 0x79e1fe851681e7 0x1e643cd87150d92 0x1abe2db86ae8daf) (w 0x1c0c2b28b1d0c19 0xe8c1d085168db7 0x1db628e8dde8eab 0x1dce1758c3f1cf1))) (q (q (w 0x22123c2c74109e1 0xc8418f882b193a 0x1ebe1468caa8f13 0x286a3d9c71115a5) (w 0x47427b47b78046 0x1f5608f8aba8f9b 0x2a1c517844b09b5 0x22ac4ec444b8e52)) (q (w 0x8bc3df80ac89b7 0x3c12056c05b00ca 0x53c030822f01ba 0x2b43ee88250086) (w 0xa9c3f381af08fa 0x19dc427884b06ba 0x4e43be831314f2 0x324449b8df50392))))) (q (q (q (q (w 0x180c32983db05d6 0x262412288f51362 0x27dc29989c71406 0x276428e89e90a5e) (w 0x283428e84a08087 0x85c1078d590086 0x287426d898913b2 0x1ccc17f81fc8087)) (q (w 0x1f5c0a74061943a 0x24dc6fa81390d3a 0xc54115836d13d2 0x49448b8a25039e) (w 0x196c175830701da 0x147429789f70e66 0x25bc29989c700d2 0x2b477a8a0c815b))) (q (q (w 0xfd42a240ad91ea 0xa3414b891881bb 0x2b440341af84ee 0x262426d804300c2) (w 0x13da021c9d9143a 0x50447a40618c36 0xa9e1e08ed6815b 0x398223ec2cb0c75)) (q (w 0x170475342a7854e 0x136e1ee84308943 0x2b650e88ab0159 0x33822a2c1af0451) (w 0x125c5f0461b8e66 0x186c056459f8b3e 0x132c3b640ad943a 0xe401a876c8c37)))) (q (q (q (w 0x2b402146778996 0xbc4140404393b2 0x17ec68540ad93c6 0x132c2da85b10c02) (w 0xcc418c45fb8e7a 0xbcc5f382390502 0x35a4428476d9abe 0x276428d84cb07a6)) (q (w 0x262410b896e8efb 0x1efe47a831f0642 0x10c65380350efa 0x1efc021477d93b2) (w 0x154c3bd8a1e8faf 0x5842e887170706 0x13452c8c4b062e 0x358c65e85fb07ee))) (q (q (w 0x132c28f873d04f6 0xd43eb810d10a2 0x17ec13d47d793b2 0x287a2fdc9d90a3e) (w 0x16646c842c7858e 0x198c6568bbd104a 0x127c163896f011a 0x7c40af89c711a2)) (q (w 0xe9c030815d037e 0x13dc01c84f50aca 0x1f5c39e84cb0a3e 0x27dc02189d90efa) (w 0x121c30040618bf6 0x132c20a85130aa6 0x10c03087be858f 0x163c2bf800e80c3))))))) (q (q (q (q (q (q (w 0xc8440a88f4882b 0x10c030896f044e 0x2ec447a45fb93b2 0x17ec01c824d0642) (w 0x9364ec804312de 0x21422fdc3e90a25 0x154c28840eb81d6 0xfc42af80ea8efb)) (q (w 0x13d438885130a22 0xeec2fd87930efa 0x287a075c0390996 0x132c0758d7b0e72) (w 0x7f44c440eb8072 0x147c27588f5063e 0x141c50f40eb81d6 0x116411482970526))) (q (q (w 0x3ac276803911ea 0xe64ec804300c2 0xe418f86751311 0x18412680eb09de) (w 0x36ba01cc9d90086 0x39c468540618e82 0x1ce423584f10b1a 0x3ae28f8a1f0996)) (q (w 0xc7c4c487410ce9 0x93401c80eb11ea 0x5fa01cc04313b2 0x133c03040eb8ab2) (w 0x8a614a803280c3 0x10c4ec801d143d 0x2be201cc03913d2 0x16c47534043908a)))) (q (q (q (w 0x13ae2958bfa849b 0x1f32276c2df04d5 0x15fc27a43c38786 0xb3e05882ce89df) (w 0x39fa1b0c3e106c1 0xce22fdc5270d06 0x39c1d043398e5e 0x1ab469c4675806a)) (q (w 0x10ec22285968efb 0x2e241f4800e8f27 0x120422f8c0a8f7f 0xaec06147cd8aa6) (w 0x1d3c3698a4e8577 0x27f43ae8b970f06 0x82369c98705f2 0x24b43698533173e))) (q (q (w 0x25e44c382f913fa 0x24b406246d399c6 0x17940f0891c8faf 0x73c2e185990b96) (w 0x15942c889fd11fa 0x236c070899d0fae 0x14bc299853712f6 0x261c6718979011e)) (q (w 0x1a1401041e18da6 0x2afc0f0875d180a 0x7866718979130e 0x7ec17c41d583aa) (w 0x261c0ea89fd03f7 0xae414041d583c2 0x69e0d3898683c3 0x3394348805d0955))))) (q (q (q (q (w 0x261c0ea833d034e 0x13642fd833c834f 0x25d20eac975130e 0x7560ea897716a2) (w 0x8217cce37130d 0x100417c802196d6 0x261c27e833d03aa 0x194c1618cd485f3)) (q (w 0x1a8c5288bad0e52 0xb0e20089870d3e 0x345a19ec7d9130d 0x91c45c8ccb05c6) (w 0x180c6378d3f092a 0x25f45d6868b0e52 0x2c84412886d1c6e 0x1364200883b107e))) (q (q (w 0x69c4c48749130e 0x75405089550cb6 0x32bc71b8bac848f 0x261c19e82c3048e) (w 0x23f42b781d50802 0xb0e0058128848f 0x25e41238ce312ed 0xd5c46d424785f2)) (q (w 0xbe44bc8987048e 0xcf67258986848f 0x261c123835106c1 0x2e6430b891a86c3) (w 0x1474265859109e2 0x25e455f898706c2 0x368a1b0c24705f2 0x16a448e44ab83da)))) (q (q (q (w 0x159457c85e3101e 0x1a7c3bc85070ed2 0x2094517885f06f2 0x74c24f8a571042) (w 0x2afc06d84ab1172 0x91c0c081a71312 0x255419e897f0cb6 0x14ac46d89870142)) (q (w 0x1ca40ea8401175a 0xbe44bc851d12ee 0x261c54c836112fa 0x318c7408c0a834f) (w 0x25ea0eac1891892 0x69e0d38247813a 0x2860d380a112a9 0x1bac374829b03c1))) (q (q (w 0x1a4c4c341a78656 0x261217cc4fd03c3 0x1bdc697433d8142 0x14de341834086c3) (w 0x29522e5c64d0715 0x2a0230bc1e918b6 0xb3431d464d8a4e 0x1a2e40781db10c6)) (q (w 0x11f642a847d1b45 0x3812369c1551311 0x22540a446f7895a 0x157438f4149859a) (w 0x13da166c0e70a22 0x132c16684f5058e 0x1f3a163c6070e7a 0x302c30087d78d4a)))))) (q (q (q (q (q (w 0x16b444282c701ba 0x198c30389550476 0x1cf43278975005a 0xfbc3e6842681bb) (w 0x1f3428a42c79a36 0x1b7c13847d9884e 0x373422482190c46 0x24ec256841b1816)) (q (w 0xf040c287d907e2 0x1fc6e688848c47 0x1f641f886230862 0xc52311c3c1030a) (w 0x10c42c482590cea 0x188c2a987cd1816 0x24ec4aa87d907e2 0x614163897f0cb2))) (q (q (w 0x193c06e83c1194e 0x301c54b883c81bb 0x1db206ec4cb01ba 0x8ec2d68885000e) (w 0x198c4aa873d0c9e 0x301c016860712ea 0x2212003c0dd0a36 0x124415d40dd9b3e)) (q (w 0x25e400489768477 0x261a12cc5250a62 0xaee3cf898916ae 0x22e448e80db11dd) (w 0x236c0e981c9039e 0xbdc3bc42c792f6 0x145c0c787150e1e 0x6fc3e681b70376)))) (q (q (q (w 0x22e20c7c48508fe 0x63c48e81cb0952 0x11144bd845f0b2a 0x132c28f850e831f) (w 0x11fc3e682c7031e 0x236c2948514831f 0x17d40ea42c783a6 0xbde34981d58be2)) (q (w 0x193c0168c03180d 0x12540c78d6e890b 0x11fc25284850aca 0x1a4c24182bb0bae) (w 0x1d945ee418f8f9a 0x25ea248c7431312 0x1f34248818f03aa 0x19020c7c6930906))) (q (q (w 0x1644254827b03f2 0x21744498ee912ee 0x159424a85a90bc2 0x68423f84a5090a) (w 0x120c17b897b0576 0x26220eac7cd0d26 0x1f3424181d516ae 0xaee3a1878083ab)) (q (w 0x145a0eac7cd03aa 0x24740c784a30996 0x1a4c3e6847f03aa 0x10640a684bc831f) (w 0x1a4c3e68ea70a2e 0x318c22f8c0b0aaa 0x14a428841d5831e 0x1f342a5851085ef))))) (q (q (q (q (w 0x27f42aa86930e9e 0x63c6058c6303aa 0x1e7c3c041d588be 0x145c20c8ea6890b) (w 0x63c605855503aa 0x63e22f87cd0d26 0x261a0eaca3d1461 0x11fc0ea418f831e)) (q (w 0x63c19e41d58906 0x11cc2b28358831f 0x7142f485e508a6 0x2fbc265800711fa) (w 0x25f44b8851f0e72 0xd664c38693175e 0x346435086bd04e9 0x9d63068611050a))) (q (q (w 0x17844bb890112f5 0x1a4c22b84510766 0xe9c4c380a1130a 0x5c60b888fc8767) (w 0x16a42b78563123a 0x1e7c2f485eb0b32 0x11463488ca08833 0x72c16385c11239)) (q (w 0xfbc0208504858f 0x37bc05089850d26 0x2844c287670ea6 0x115e44a83e08083) (w 0x1d943618eaf08a1 0x2844c286930c9e 0xb1c430841888a3 0x22e426887671132)))) (q (q (q (w 0x63c25c83dd0082 0x10bc580897b092a 0x193c294853b010e 0x141400384a312ee) (w 0x26243a1869307de 0x2844c2883d08a2 0x5bc5a484928083 0x24c0d98a950472)) (q (w 0x10416f88950726 0x20f41f782350ea2 0x1a4c003864f0a0a 0x302a020c0a1130a) (w 0x1bac3e5818f1be2 0x193c0a484570dee 0x302a020c0410d46 0x23ea049c5c10b8e))) (q (q (w 0x1bac3e58c0b031e 0x19ec0a484570dee 0x17a20b7c7370d46 0x1b1a11ac5a90392) (w 0x3292163c8fd1746 0xaec3a943dd80fa 0x36c454385991122 0x23f45d182c70ade)) (q (w 0x12fc0b78baf0082 0x261434984cb12ee 0x10ec76542bb8142 0x2db44a187be858f) (w 0x106605089850d26 0x12d42908c630bf1 0x2844c2869312f6 0x1efc4458b28885f)))))))) (q (q (q (q (q (q (q (w 0x2b1c2658e8909e2 0x261434983f112ee 0x7940d944518142 0x1a1c16f86e31e42) (w 0x1adc55480a11dc2 0x1e7c682898888af 0x296c590888f0ea6 0x1042cc842f08ae)) (q (w 0xf540b78baf12fa 0xfbc4bf874507d2 0x115e05089850d26 0x2844c28d050d25) (w 0x146c228857688e7 0x2f442f289770aca 0x1d4c44c886108a3 0x74423989890f3e))) (q (q (w 0x5bc5d78041085e 0xfbc4bf874507d2 0x11ce05089850d26 0x25dc0e8879f1c4d) (w 0x1724744897b1312 0x115c23980930b72 0x2ebc020841911fa 0xfbc4bf874502de)) (q (w 0x22e405089850d26 0x25dc1ac89508833 0x2844c288fd17a2 0x25f44bf86030c12) (w 0x5ac0d443598a9a 0x8bc0228003014e 0x1a7c72840a78c6a 0x60405382050c1e)))) (q (q (q (w 0x20bc3ef87eb06b2 0x114c35d8c170f8a 0x218452d847b142a 0x1f9c5178b211492) (w 0x226c448888f1132 0x17443a9854d0aa6 0x25c42eb81cb0f3e 0xf545d780411302)) (q (w 0x25fc301874507d2 0x22e40b7897d07de 0x142c2cc8419123a 0x1e0c05089850d26) (w 0x5ae1da897a814f 0xaf2053c6d3014e 0x18d435b822b0882 0x1d4c4478b2114b6))) (q (q (w 0xa043c789890f3e 0x141c0ba86ab15f2 0x1efc26885811652 0x1040c080db1286) (w 0x180c3a283d5175e 0x5bc4be83ef12fe 0x10bc1f88419017e 0x261434983e9014e)) (q (w 0x16a422840bf8142 0x296c35b8b571312 0x223c44c8b2110c2 0x2ebc4be80410ea6) (w 0x25fc3a283d502de 0x29c21781cb07de 0x2844c2869307d2 0x23f445c8419123a))))) (q (q (q (q (w 0x29c2178485017e 0x2844c2869307d2 0xfa4242842e814f 0x2fe05089850d26) (w 0x1ba4343814d1dc1 0x1adc05384b905c6 0x1d4c4478b2114b6 0x5bc4be8baf017e)) (q (w 0x25fc020874507aa 0x2844c2869307de 0x349c34f86ea817f 0x8ac45a8873145e) (w 0xb8434384b90ff2 0x1a1c0428431074e 0x5bc5d7897d0082 0x12e41f7897f07aa))) (q (q (w 0x1a4c05f850b014e 0x29a0bac0a1130a 0x285460b41a985c6 0xecc102891d0a9a) (w 0x349c30780930f7e 0x1adc373869f0d52 0x2c84524886114b6 0x22444478899145e)) (q (w 0x1044b8879f0ea6 0x180c3a283d5175e 0x261434983ef12fe 0x12e40b7897d0142) (w 0x255405f8599014e 0xd6c36981a902ea 0x1a1c77040a782ea 0x5d62948d50817f)))) (q (q (q (w 0x10ac1d3843f09c1 0x3c601e807501e2 0x36aa0d4c5c10a29 0x6842ad41cb817e) (w 0x1e0c2eb80a70d26 0x2844c286d302d6 0x17b43548092840b 0x2844c286930a2a)) (q (w 0x56c2148201014e 0x73c0e888db0106 0x25dc47e8bd1037e 0x302c2568e891286) (w 0x1a4c102891d0352 0x226443080a70802 0x1040b5879f0ea6 0x1b4c3a1816f175e))) (q (q (w 0x302a041c0a1130a 0x247447e8b6d1286 0x261434981c9039e 0x3afa0adc16b0142) (w 0x6cc77041a985c6 0x81647e80db1ca2 0x56c2f28bd10aca 0x146c294897711b6)) (q (w 0x226443086930106 0x1040b5879f0ea6 0x1b4c3a1816f175e 0x3622041c0a1130a) (w 0x1a4c05380830b32 0x145a117c0a1130a 0x8bc60589430576 0x16640ba88db02b6)))))) (q (q (q (q (q (w 0x1a4c369879f0106 0x5ac05380a1130a 0x1a4c05385168107 0x8120adc0a1130a) (w 0x50c28d897717a2 0x226443085e50aca 0x2ebc02087430ea6 0x171c48e81c902de)) (q (w 0x1a4c2e289890f3e 0x2844c285990106 0x72c442417582d6 0x50c0ba8c3b1ad2) (w 0x1a4c0ad84a5014e 0x56e05089850106 0x56c46d85291ce1 0x20c05089850d26))) (q (q (w 0x72e7238d2682b7 0x221403f842b074e 0x1eb421c887d01e2 0x3c6301898112e2) (w 0x37c17488370865 0x178426f81d3064e 0x16745928cfb0e12 0x37e54387610ace)) (q (w 0x218406f80f11dc1 0x2a1c51786bf1492 0x1d4c448888f1132 0x5d42e189890f3e) (w 0x2ebc02084011b5a 0x1294237843b014e 0x132c4bb84d3097e 0x26143a2816b0d26)))) (q (q (q (w 0x51c4bf86030142 0x25f40ad80830e32 0x28405f88db02de 0x1b242e28b56817f) (w 0xe9c67b81ca81bf 0x2fc29483dd0852 0x22445438a2f0d7e 0x37c4c4879f0ea6)) (q (w 0x25dc4bf87450c06 0x1c6426984cb028e 0x11bc252815b097e 0x2ebc053816b0106) (w 0x25c4020816f12fa 0x10605089850d26 0x31bc1bc86bf1c89 0xea45e64083945e))) (q (q (w 0x15bc72888fc814f 0x169424b85e10aca 0x1044ba89711a32 0x1a7c05089850f3e) (w 0x178466b840a817f 0x9fc2b68455097e 0x31bc3068285017e 0x21845ce8a2f0d26)) (q (w 0x22445438cf71132 0x19743a1879f0ea6 0x2844c2804112ea 0x1764154878a817f) (w 0x41400183e70816 0x1ee43e3880d1102 0x102a001c7ad105e 0x169424b878708ee))))) (q (q (q (q (w 0x6c1f3840e81e3 0x20bc001880d0002 0x2e8437d856f01e2 0x1bf43818603014e) (w 0x25c45d68cf7017e 0x2a1c34984fd1302 0x2e744478a491122 0x1d0c3cf87531132)) (q (w 0x25d45d7897d0cba 0x605089850082 0x247445c806b019d 0x33e40df81c503a2) (w 0x1ae430882851a32 0x11a44bf86031a4e 0x374442844f08ba 0x43455783a7079e))) (q (q (w 0x27f427a84f117be 0x25dc56384cb0a3e 0x2c845ce88610002 0x22444478899145e) (w 0x19744b8879f0ea6 0x1a4c4be804112ea 0x26143a18143175e 0x17dc77b40038142)) (q (w 0x2cc434683150bda 0x318c0c48c0b0d52 0x1974001897b04b2 0x1a4c4be804112ea) (w 0x3c62001c0a1130a 0x1be4774401b95a6 0x217454388931742 0x29e32e85e510b6)))) (q (q (q (w 0x1782001c0030da5 0x262205fc5a5092e 0x3c63a180dd9a2a 0xcf2082c64f167d) (w 0x147c097415b83c2 0x2c008815902c2 0x39640c0807102b6 0x5ae17c833c82b7)) (q (w 0x26420b7c2371a29 0x25d41098b0f175e 0xb7c5a080c104d2 0x25e40af812f000e) (w 0x1d0c3cf85a902d6 0x4419e816f1312 0x60411b80710016 0x7c445c8b191cb2))) (q (q (w 0x5be0ad81df123a 0xc0bac0df1311 0x1d146b789870f3e 0x9a4109897f005a) (w 0xcf416f80c11c0e 0xcf2060c975093e 0x15bc06040f181e2 0x147c29489770946)) (q (w 0x5bc19e816b12f2 0x6fc58c81f11172 0x1c411b8e5902b6 0x32a460340c18016) (w 0x41403a804d005a 0x151c2a44105867a 0x175c060833d0e9e 0x4a40198d3682b7))))))) (q (q (q (q (q (q (w 0x2c416780d103da 0x12542b2862b04ee 0x2c00885e90bca 0x1746ab40338e72) (w 0x9a2068c78f0163 0x6ec0668367052a 0x1b42cc81e3015e 0x16a406e40af85be)) (q (w 0x3a0a057c0af123a 0x34dc3668561020e 0xdc409482bd037a 0x16a448e80cb0176) (w 0x1594068862b1312 0x127c6ec85eb0b32 0x30446d800b0022 0x1ce4020897505be))) (q (q (w 0x1b405780328177 0x56c16f80bb1172 0x3044c380410a96 0x2be19e874f0bae) (w 0x2bbc320806d03f1 0x294433e891b04de 0x224c3a98723175e 0xb7c08280af10ba)) (q (w 0x261c020854b01e2 0xcf43a785d70182 0x27f402e877a815f 0x262406f80bb8eca) (w 0x152c39c80af0f3e 0x1d3c0ad89870082 0x2be2eb80c1067a 0x24c0e78171036d)))) (q (q (q (w 0x125425985e91816 0x376445c81e301aa 0x16a4577891c8183 0x25dc01989868197) (w 0x3540f688fd0ade 0x7242f285e9092a 0x376406088b9123a 0x1e7c0a182df0196)) (q (w 0xce026805107ee 0x3b82028c7a91445 0xce3a781430066 0x3b8454d8237015d) (w 0x1d3c0a1800b0066 0x34dc4bb40338392 0x110447e8c290ade 0x35c1088d3d03da))) (q (q (w 0x1e44cd803104d2 0xc62b28ed3110a 0x15bc4c38ac70c55 0x7b420140af8aca) (w 0xc411880af11fa 0xb8c3a781431dc2 0x1d41f682568063 0x3060208986815f)) (q (w 0x25da065c2f313c5 0x1c5c44980fd1dd2 0x25d40198ad310ba 0x1e7c4c380410d26) (w 0x76c48e8d151312 0xa8a066c1ef12f6 0x2d7a06ec5990b52 0x47464640f185c6))))) (q (q (q (q (w 0x13d439c8986820b 0x56e0268d62820f 0x35a0b7c79f02e9 0xa0b8c1f105c6) (w 0xe39c858d186e 0x104001889f1815 0x39c44c3851f0996 0x4ea001c51f0996)) (q (w 0x73c66341238246 0x39dc2c7872111fa 0x19f4372413b8aca 0x1c8c5d782df14a2) (w 0x217444987531dc2 0x247424681c90bca 0x1e7c09d80931816 0x1c00188db0996))) (q (q (w 0x166405089850e86 0x24e2a9818f0aca 0x25ec2da85831815 0x132c08385530126) (w 0x16a4747409397ea 0x4ee2c68986820f 0x358c0ec804d019d 0x236c0918033123a)) (q (w 0x24c05089850006 0x166401885e4809b 0x4a40e780111dce 0x34fc45c804d11fa) (w 0x1d4c44c8b9d10c2 0xf1c22e8469175e 0x25d42788bdf074e 0x1e7c4c380410e72)))) (q (q (q (w 0xc46d84cb12f6 0x2844c28743000e 0x13609d843b0126 0x134001820b130d) (w 0x254438d801a809b 0x39c42898c0b13fa 0x132c0c089870082 0xc0508ee1009a)) (q (w 0x8dc06684028037 0x3b8400d88fd0246 0x236c0498743000e 0x6e05089850006) (w 0x1b9a026c0110585 0x6cc338836b15ee 0x261c0f289650716 0xb743c184950806))) (q (q (w 0x19040f2838a8127 0x1bbc3c5898706ba 0x217452488930ea6 0x1c049823510b2) (w 0x25ec2d4879f0e86 0x261477082dd0a32 0xc46d801b0a3a 0x41c24a80308127)) (q (w 0x145a018c79f046a 0x24e48e84cb0126 0x19424f8d9d16a9 0x16a40e480931172) (w 0x146c4ba84cb123a 0x14644bd879f000e 0x236c00d851d130a 0x122c72140938006)))))) (q (q (q (q (q (w 0xbc417983fd088a 0xdb45778cf30472 0x3b840498517191e 0x147428d80030996) (w 0x5240cd40938036 0x3b843c389870d6e 0x1d4c3778723175e 0x216442e8a491126)) (q (w 0x1e7c3a180070006 0x14744c2851912f6 0x33604985990036 0x8dc04880311239) (w 0x24658b8317112a 0xdb448e80330061 0x22e477089870122 0x26143cf88db1bb2))) (q (q (w 0x25ec0498599019a 0x147428d89750a32 0x1dd200dc0030036 0x6c4c489870e72) (w 0xae45ab40318aca 0xce3b287991326 0xca048c4970b4d 0x142c3ce40938e72)) (q (w 0x33e6e884f4819b 0x1d4a083c1df1d71 0x48e4e689990ca2 0x4ee195828f0559) (w 0x1d4a091c7450245 0x1c0c02241758cba 0x2c84519850109fe 0x4cc09b87a8808b)))) (q (q (q (w 0x4de1f989d28267 0x19a439f860709cd 0x1cfc303821d1b4e 0xbac19583068313) (w 0x63e39f80e9144a 0x63c38f83311449 0x63e39f82eb0c0e 0x181c11f84e70501)) (q (w 0x63e606818f0e7e 0x874310829b0615 0x26bc660419b8e7e 0x6ce39f8221078a) (w 0x62441a8441076d 0x181c17581b3031e 0xe8c10e87e88313 0x192461f82411766))) (q (q (w 0x63c39f8c931abe 0x6ce30382eb0366 0xdc4d78137073d 0x181c10e819b0c4a) (w 0xde0c7873f05d6 0x4a0cdc73f09cd 0x1c7c26686011722 0x190c1fd83190662)) (q (w 0x66c140873f05d6 0x1b140d986071abe 0x18945e7839e836f 0x72e1908866837b) (w 0x74e11086a31069 0x6dc3248241037a 0x6cc303873f031e 0x9040de8d3d0c3e))))) (q (q (q (q (w 0x1cfc30381b70c92 0x6f20dbc1b3031e 0x191412083a10442 0x63c39f86070c8e) (w 0x14d40e541d98366 0x1b545c08427160a 0x22841d0861f1056 0x6dc09b83c50782)) (q (w 0x1cfc30381b303b2 0xc845824137831e 0x20ac5d888671702 0x6f410b82211a7a) (w 0x1cfc3038137031e 0x6de1fc89d28367 0xe7c1e486c5001d 0x18940e9861e837b))) (q (q (w 0xdc140876f037a 0xbac3248645047e 0x6dc0d9818f0e7e 0xaaa0dec607026e) (w 0x18941e4800f0ede 0xbac01b83a10442 0x6dc0d9818f0e7e 0x4dc0de83f50c0e)) (q (w 0x30fc5ad40378cca 0x239209bc73f0882 0x187a0c7c8e30046 0x9644c241b38c02) (w 0x26140048978837b 0x1cf40d941cb92ee 0x275401189e48367 0x13c42bf804c83a7)))) (q (q (q (w 0x22b20ecc4cd09ee 0x1d042e641e585e2 0x5e629a817883df 0x1a8c3e78c7f06c5) (w 0x82e39e8bc0840b 0x88656985f71cd1 0x8be2bc8583127d 0x1eda11ac72f096d)) (q (w 0x1d0456b423f8e4a 0x9661a382a484af 0x1aba13fc73d0755 0x17140ea428583ea) (w 0x4de1b5813683ab 0x11c20dec53d0379 0x1974700428f8b26 0xa9639483788547))) (q (q (w 0x127209dc13b034d 0x13f42ba41a78e5e 0xaae1eb859e8553 0x9f2156c3ad0895) (w 0x1cf40be427d84ee 0x3e629a80f882fb 0x92215cc5990ea9 0x195c50542498e6a)) (q (w 0x194450042bb938a 0x8c47942bd9416 0x31ec07387888587 0x31c439f8303060a) (w 0x108c13582710096 0x1a3410b864f1b0a 0x83c27640e78012 0x2b6c11c82cf8882))))))))) (q (q (q (q (q (q (q (q (w 0xd0a170c64f057a 0xb82167c239059e 0x1a3401181998332 0x39e16180e70012) (w 0x119a161c31f11e5 0x1a32073c0e70046 0xa4c13642e1872a 0xcac253827d0502)) (q (w 0xb7c1c883930276 0x193c0fa82e111b2 0x33a466c427d8d1a 0x4ec25784410426) (w 0x7d416f83910726 0xe5413e868d0c9e 0x136427e868d01ce 0x3ec4c340e78012))) (q (q (w 0x2ea4276427d91e6 0x181c0cd82171b0a 0xba61de87d68337 0xbe6500865f12d9) (w 0x255218cc03712e9 0xc6618c8663006e 0xc9e1d083a30a25 0x3a6a198c49b1e39)) (q (w 0x744e743438222 0x331414043598046 0x279a1adc71b05e2 0x14c429289d701ce) (w 0xdc655f875886c7 0x25b21bcccf31269 0x3944e243a98a46 0x280450980ff0ca6)))) (q (q (q (w 0x25b439989d70e62 0xea464f83a913ce 0x33844b640e592da 0xc3420940e581ca) (w 0x39604e80e481ff 0xea65438a2f09c9 0xaca1bcc13906f1 0x9aa159c4cd0af2)) (q (w 0xeae10b8d850846 0x279a1d9c07f1cbd 0x194c6fb89c50c9a 0x23cc62089e6876f) (w 0x271441c864d19e6 0x17dc5058653076e 0x2804388873313ae 0x15121dbce2319c2))) (q (q (w 0xb7c64384ed1dbe 0x53c0d78c54878f 0x2dcc05e81bf0882 0x213c2b787dd122a) (w 0x287c2d083b71872 0x9f439080e513ea 0xde43a6873313ae 0x20e4479852713ce)) (q (w 0x28045058653138a 0xb7c3ae85f7078e 0x388c1318ce10e22 0x184c48a43b78c9e) (w 0xdbc3cc80bd0b32 0x1d341bc83c7076e 0x149c479827d13ce 0x282c32989c51072))))) (q (q (q (q (w 0x1c8439985f713ae 0x1d74500870b0e22 0x193c711826319c2 0x286a1dbc0e513ea) (w 0x662073c0e501ce 0xc7c0278987193a 0xf2650d80090642 0x261c6d88cdd0331)) (q (w 0xf5e2b78437038a 0x6241f3c7f1130d 0x1964505864f09b2 0x286c00482f912da) (w 0x13041eb89348313 0x1e7c2d08009047e 0x39c4fa8a1b143e 0x8a421543d78312))) (q (q (w 0x10140b88271138a 0x233c6a28081092a 0x36c454381d110b6 0xf5c08380ed0d8e) (w 0x136427e8bd907aa 0x24327823f0982 0x286c50f879f0b42 0xf24479818905be)) (q (w 0x39c4fa89150ade 0x2f440768322820f 0x28cc54388590d8e 0x13f448a8107108e) (w 0x1e7c2d084c109b2 0x6244fa8a1b143e 0x41e1e488f301ce 0x41c0f4878d0311)))) (q (q (q (w 0x8a607383c911e6 0x42447f8de11069 0x243278229022a 0x23cc0c482df1436) (w 0x20d2083c1070792 0x202c08ac11b0216 0x378c1468d5c8313 0xaea114c835163e)) (q (w 0x8fe327826d09aa 0x84c1148bf30579 0x84e327823f0422 0x357210cc21904e1) (w 0x26ac5d242138426 0x286c10980088453 0x84e08383c911e6 0x25b432c80b31415))) (q (q (w 0x2432781070426 0x388c50040b39436 0xc6c4c341078cc2 0x271441c88f30bce) (w 0x41e4b680b3020e 0x368a109c6ef1c65 0x233c38281f11d6e 0x2e6c52b8b830202)) (q (w 0x1eec412886d157e 0x282c421883f184a 0x24542b786d91742 0x20e40eb89c5061a) (w 0x25b407389f50982 0x388c5008729020e 0xc6c47941078166 0x9b64b68107047f)))))) (q (q (q (q (q (w 0x2841b88dbb1701 0x136427e810704da 0x20a083c0b301ce 0x159c40f88471d7a) (w 0x29a43708a210ca6 0xc343888a0b0c06 0x3a843ab801f1402 0x27d426084fd135a)) (q (w 0x2cc083868501ce 0x39c4fa85a1138a 0x23cc05988390e5a 0x28043e98a0a803f) (w 0x7c50f8e2316c2 0x23cc5098839138a 0x245200fc0b3020e 0x2ca041c56f03d2))) (q (q (w 0x27d2136c1070d0a 0x2cf2191c0e71472 0x110435b814f00aa 0x2dcc05e8ccb037e) (w 0x212c48a87dd10ee 0x30e4514856f109e 0x28041db872d13ea 0x1c441e3822b06f2)) (q (w 0x282c3a68e2305ea 0xb7c670870d083a 0x3ec136875d0a86 0x13f407380b3020e) (w 0x7e00f814309b2 0x7c2d08323143d 0x39c4fa8ce10e16 0xe3a00fc1070166)))) (q (q (q (w 0x2cc00f8107076e 0x1e7c5818a1e803f 0x1dc03588348167 0x25b419088f280ef) (w 0x282c01b83e6817b 0xde4b682f90cb2 0x27d2073cc3f1765 0x168442b41078d1a)) (q (w 0x46c0858c9284db 0x6240b642f985d6 0x7bc4eb801f13ce 0x30c40cd82ba82db) (w 0x1c2c6cb419b8c9e 0xdc63878b8e8647 0x14440d8855f02f5 0x23fc3da832f0316))) (q (q (w 0x275c00f89e702be 0x62e1b8830303de 0x62c0b187a311fd 0x1d0c3cf8ee882c7) (w 0x6c66588a1e8317 0x23fc732897301fd 0x27140cd80550102 0x5640f789d702da)) (q (w 0x6c40c58899173a 0x5b40cd81ef13ae 0x77c6c08bd081ff 0x6fc0f789d71a46) (w 0x6c46e587968363 0xc8c61f8383070e 0x287a0d8c30301fe 0x1e7c61f83831b6e))))) (q (q (q (q (w 0xdc60c58d2c865f 0xcbc0d8885d1126 0x14944fa80ff02ae 0x279c181832302c6) (w 0x275c0b6819b003e 0xbbc6c940ff83de 0x3fe07f8215106a 0x85c50080830559)) (q (w 0x226443081b10406 0x5b44e2819b1122 0x57c29289f502b2 0x7c4f380ff00e2) (w 0x66c1b881ef13ae 0x57c29289f502da 0x7c4f380ff00e2 0x3682041c1ef13ae))) (q (q (w 0x1e3c5008599055a 0x58e101820f042e 0x15bc0b181cd06d1 0x287c16f8e65122a) (w 0x20c3cf81f103d2 0x56429281bf13ea 0x66c07f807102be 0x7bc4eb801f13ce)) (q (w 0x13aa041c16d138a 0x279c0418a1b0d0a 0x6240f789d7003e 0x130c26283968107) (w 0xd9a07fc4dd09be 0x348c0dd8303043a 0xc340e885991b02 0x399452b8d6f0bc2)))) (q (q (q (w 0x56403b8049119e 0x218405f80ff01da 0x224444c8a87173a 0x25b450980b30316) (w 0x1d0c04180370e4a 0x271401e8011143e 0x20c08381ef13ae 0x2fe2948ee480ef)) (q (w 0x149448a856f13e9 0x279c0ac8161022e 0x41e0f789d7003e 0x1dc083804b1819) (w 0x275c00f89e7017e 0x1d8c13a407783de 0x16643c586f50dfa 0x104c1ea849b0a2e))) (q (q (w 0x29245ce8cf70546 0x223c44c8a87145e 0xc34059818b1122 0x1cfc4fa89c51402) (w 0x149429480550e1e 0x5740ac81fd06ba 0x1d0c03b8115144a 0x279c4d68a13143e)) (q (w 0x7bc4eb8725003e 0x1de5818083006e 0x1dc059ccdb1435 0x7bc4eb801f13ce) (w 0x7c05989e680ef 0x34b2059c1ef13ae 0x1e7c66340bf8f06 0x2fc50f8d810e86))))))) (q (q (q (q (q (q (w 0x7a44fa89150ade 0x1c9401b81f503be 0x20c03b81bf0166 0x179203bc1ef13ae) (w 0x8e459f40839bea 0x2fe6f480cc8167 0x16642e4864b0bc9 0x41e0f18390819b)) (q (w 0x262426c8ac70a7d 0x34208ac9870036 0x1d4c44c8861019a 0xc408a897f0e8a) (w 0xc46d833d000e 0x1364563801b1312 0x13e43bb4007930e 0x8240fd85bf13fa))) (q (q (w 0x13645638e290006 0xc600d89890eca 0x2ebc003816f0175 0x26244c38ac70062) (w 0x1e19e84d90036 0x36a200dc1f1168d 0xac5a5403180fe 0x261a05dc7191dae)) (q (w 0x97a066c14301c2 0x3b4c76f888507f2 0x346338823905be 0x25e208ac71106b5) (w 0x50c77080cd01a2 0x44c340cd8142 0x3344bb82471312 0x36c39b8aaa81a3)))) (q (q (q (w 0x17842b2856f130e 0x26143cf87430d82 0xa6c31040db8142 0xae431f85d5043e) (w 0xbcc28b8241091e 0x385418b81bb0e22 0x24740ef836d19e6 0x181c4c485990b52)) (q (w 0x33446d805f04ee 0x22e40a68986822f 0x17c08b80db093e 0x223c44c8a4910c2) (w 0x25d418c8ee90396 0x1d0c4bb80d10182 0x1e7c12280cd11b6 0x26240508985048e))) (q (q (w 0x34400181e081a3 0x33446d80a1130a 0x431c835a81a3 0xc4bb89890ce2) (w 0x261434985f70612 0x255406688db0142 0x57a000c98701a2 0xfe4442807b1336)) (q (w 0x8e45f98a730fa2 0x25ec0de80d112aa 0x606688db0002 0x2554066840711b5) (w 0x301a000c00101a2 0xc242fb863906b6 0x2554000864f0dba 0x261406688db01a2))))) (q (q (q (q (w 0x379a000c1550142 0x17a2001c7250e8a 0x30401640cd892e 0xb605089850002) (w 0x3740208b0f12e9 0x1d4c44c8861130e 0x44bf8745005a 0x5ac4bc80070946)) (q (w 0x2fa016c0a1130a 0x345428b85110e2e 0x2fe1b78e1515d6 0x25d442e88931bcd) (w 0x261c06e80410bca 0x128c000897f0e8a 0x26140b58979000e 0x15bc20181bf0142))) (q (q (w 0x100c45c81ed11fa 0x5ac4bc800712ee 0x15bc4bb402d805a 0x127c0f085eb000e) (w 0x22e447e80c112ea 0x26140df81e303b6 0x2184016891d0142 0x25da016c4031132)) (q (w 0x1a4c4ba80070006 0x25fc05089850082 0xc4a000c02d0002 0x862001cbb5022a) (w 0x44c3400780fe 0xe22080028003 0x25ec016c3b5130d 0x4e428040018002)))) (q (q (q (w 0x25ec3cf86d28083 0x2844c28001005a 0x35423180a28003 0xb613b82cb1936) (w 0x3a5c021c1490085 0x7d439d834b0d32 0xd2c39d80428143 0x38c67f404385be)) (q (w 0x37d44f481bf06ba 0x2844ed839303be 0xd2c021838b162a 0x28c76689c88147) (w 0x3065608d408147 0xd7405186ed0425 0x77c6fa89e9037e 0x2c5405089db0726))) (q (q (w 0x3042b280430716 0xab442d40a38696 0xc0c4ee85e30406 0x37fc71b849f0cb6) (w 0x2a644db89df02a6 0x1e7c4f288391c96 0x257c06085650146 0x37d44f481bf0286)) (q (w 0x2c5405089db03be 0xe4c0f888c30716 0x19fa051c34b0086 0x3b40438b410562) (w 0x1e7c0538cff136e 0x15bc3948b6b13ca 0x29436789c913ba 0x77c4f48df50146)))))) (q (q (q (q (q (w 0x241c1ae8b15037e 0x276c5a1838b0726 0x1cec1a580a10086 0x28e19f87788143) (w 0x279a068cc3f0001 0xed44f340db855e 0x27a43cf80dd93b6 0x39543f840db81b6)) (q (w 0x27a4537800101c7 0x4561da89db0f3e 0x247c0ef8a251dc1 0xdbc72a890b07ca) (w 0x276c3cf89e9022a 0x36e06d874f076a 0x208ac4b50869 0x23c4eb41178696))) (q (q (w 0x19fc12b8d4882ab 0x70a0b1c741187e 0x5ae3a082eb04b2 0x5ac118823702c5) (w 0x44c6a4416b803a 0x5be03b80bc82db 0x280453c8b511389 0x287c09b8a0b0b42)) (q (w 0x5b44248a250482 0xde41158c4d0ee6 0x286c07289f505d6 0x5bc18a807711e6) (w 0xbac43a416f85d6 0x279c28e8b990996 0xc8450d416f82de 0x1dc479896d02de)))) (q (q (q (w 0x6262b789d682df 0x66e4e1801d136d 0x393a0d8c7470ea5 0x8c00f41bb85d6) (w 0x29743a78b09037b 0x72c54c89c48397 0x7c4eb41cb9072 0x10c1c9401f93ce)) (q (w 0x227400041cd8696 0x19ac158894e83c3 0xcac09d84251682 0xb7c54083910726) (w 0x78e0f081410d06 0x78c0f7c6411389 0x1d3c5308aac83c7 0x2ab447041fb91c2))) (q (q (w 0x149c0c7801e8413 0x23840fd84d90412 0x78e0e581e303f7 0x2712104c3b51389) (w 0x1b8a109c14116d6 0x7a0f9c6eb03e6 0x504326817716d6 0x5de0e581fb0426)) (q (w 0x38ca0fdc6831701 0x84e2d08e0b0dfe 0x388c67080a91389 0x6f44da42198e6a) (w 0x5dc00085370432 0x64406089c48433 0x271210ec34915fe 0x388c10e82490696))))) (q (q (q (q (w 0x30944db8ce304c6 0x410c81fb0e6a 0x5de0f181cb02ee 0x1dac2df817315b9) (w 0x78e2df8ea682e7 0x2e1a0fdc3ed084d 0xeaa10cc7411902 0xecc35a421d98e2)) (q (w 0x1a1c59c80070062 0xc625a868d05be 0x289418b82290159 0x172c18942298882) (w 0xed42908030848f 0x1d1c3a289de8493 0x9d616c877c84bf 0x1a1c03f868f0e01))) (q (q (w 0x1a341df843b0016 0xc2124c249096a 0x1c35a4031876a 0xb7c3438cb30766) (w 0x1e124868d076a 0xb3c35a83c10229 0xed4175874104b2 0x14b416f8cb30d0e)) (q (w 0x1a341ca83b508ce 0x9661da801e8493 0xe7c21342498492 0x9343df8013002a) (w 0x1efa151c5210762 0xabe2908c3b049a 0x92425a84c90545 0x1ab43d84249800e)))) (q (q (q (w 0xd94220836b15f2 0x8b436842a38876 0x1df4356866f0dce 0x3024114827705b2) (w 0x8a621d84b5076a 0x1b42116cd210001 0x2ed44a382751aba 0x10ec16f86871626)) (q (w 0x1e00382490d1a 0x822124cc590d19 0x349403b4209800e 0x16a467f80ed1006) (w 0xd741b789c70f3e 0xe4c1c58923037e 0x240c2b787250c62 0x9d41a789c484eb))) (q (q (w 0x2ed43f8427585b2 0xd2c44a80010573 0x9d42208247138a 0x9d610489b903ae) (w 0x147c265810502bd 0x271408e87390336 0x132c71a827a8597 0x1ce40cd862b0a3e)) (q (w 0x77c1b7836b138a 0x20c457687f08337 0xb2e165831305e6 0xb2a167ccbd1a29) (w 0xe0c512419b8336 0x66c00082eb0faa 0x5dc13a81ef136a 0x2534000419b8412)))))))) (q (q (q (q (q (q (w 0x256c739800083df 0x144213ac321063e 0x9d447042cb9e1a 0x39cc1a580c084eb) (w 0x66c13a89c48183 0x87610e8d708337 0x5ba13accf50001 0x5ae4f3801f02d6)) (q (w 0x193c01b821d0331 0x58c71389d6806f 0x8745698b7d147e 0x58e01b82eb0d0e) (w 0x5bc4eb87251c4d 0xde01b81cf02c6 0x43c056820f1a65 0x2b4c5be8a27106a))) (q (q (w 0x2454691832112da 0x66c67a8d81006e 0x1d0c3c1800105d6 0x1dc47940378f3e) (w 0x409b8a2482c7 0x401b816282df 0x4696820913ea 0x1df433782a2806f)) (q (w 0x1b420ccc36f095a 0x10a4337806f0886 0x324c25c86e705b6 0x3b3412b84e903f2) (w 0xdbc35581991db2 0x359c0c88201044a 0x2f141f0838b1aca 0x34940e680430182)))) (q (q (q (w 0x1cec739834b1a56 0x82400082eb006e 0x23c06d40378336 0x36e3f8803680df) (w 0x106c3248b4903f1 0x12e40598239010e 0x1a1c65f896503e6 0x110457c86ab01b6)) (q (w 0xdb41b2819b0412 0x2ce1b5889506d6 0x276a0ccc35913bd 0x2b6c3f8419b8c7a) (w 0x36a059c0b3006e 0xa7206dc0b3156e 0x80651586210536 0x1dc210ec5bb11c5))) (q (q (w 0x3944fa429d8aba 0xa8e01189da81cb 0x65a18cc37d1369 0xc2467040eb81d6) (w 0xc2628188d2832f 0x239218cc3191391 0x5da195c95f0a06 0x1ccc00f432f8802)) (q (w 0x2fac479433d8e5e 0x1cbc19e896d0a06 0x65c3368b810002 0x1c6c65c4197984a) (w 0xbbc089830a867b 0x132c28e84f08227 0xa8c4e5430b8e66 0x86610c80008547))))) (q (q (q (q (w 0xab652b82ad1041 0x6e219fc4cd09dd 0x3c1d141b98522 0x15a41a942918026) (w 0xd24000434b8b36 0xd4e5e280008693 0x5f629a83c102f9 0xca2092c1250001)) (q (w 0x3a743cb416782ce 0x17240f543298d96 0xd66512800083d7 0x2177c2ef0001) (w 0x1c2c125435b889a 0x272c13d88e68497 0xd9e122868d13b6 0x21b4c1d50509))) (q (q (w 0xc14000420f841e 0xc1e1838000860b 0x219dc33b0001 0x47c0004347868e) (w 0xc0e1818000823f 0x2094c2f50251 0xbd409741218242 0x43e0878000825f)) (q (w 0x2085c10b0001 0x49c000411b8236 0xdc639d8000824f 0x21bcc7410001) (w 0xbac0004215842a 0xbb6176800085d7 0x88a10bc2170001 0xbd4113422385ea)))) (q (q (q (w 0xbfe17f8000844f 0x21aac3550001 0x2ecc000437d9676 0xe3e5b28000870f) (w 0x21cac8490001 0x2f6c000439798f6 0xece5d880008757 0x21dbcc2b0001)) (q (w 0x313400043bf9296 0xf2617a89aa878f 0x21ebcbbf0001 0x34ac00043e59a4a) (w 0xfb657f800087cf 0x21f9c5cf0001 0x142400043f599be 0xfe6526800087ef))) (q (q (w 0x21fdca6f0001 0x111c00044039a46 0x2d605a8000880b 0x2203ce990001) (w 0x2b94000440b9902 0x104e6778000881f 0x21e8c3d10001 0xbd476b44199316)) (q (w 0x107663680008837 0x2211c4590001 0xbd46be40a5814a 0x4b617a812c884b) (w 0x215fc2bf0001 0x303400044299346 0x7f60fe80008857 0x2217c2f51745)))))) (q (q (q (q (w 0x2f2c00044339ae2 0x10de56a8000886b 0x216ac2f505a9 0xbd407043c5878a) (w 0xdfe1bf800081c3 0x1a52154c2f50551 0x1e14000444785ea 0x18603080008897)) (q (w 0x212bc2570001 0xbd413e4137826e 0x98e131800084fb 0x1320ecc2f503b1) (w 0x1dc000404d85ea 0xc8e191800080ef 0x2ea073c0e70001 0xbe400040bb85ea))) (q (q (w 0x6ee0dd800085f3 0x20b1c1630001 0x28400041cd839a 0x5ae0b580008143) (w 0x2089c1130001 0x10c000416d82da 0x606080008087 0x6e2060c2f5054d)) (q (w 0xbd40be41b985ea 0xa9e29281e282fb 0x1eaa17ac65d0411 0x19e464486a30e26) (w 0x113e2ac817a889b 0x1146265851b1a11 0x35a400380311609 0x1e61185210996)))) (q (q (q (w 0x1e0038229055d 0x5d2018ca211369 0x16fc3ca42298e46 0x7b423e42af8ed6) (w 0x11560fa81e083db 0x23425880991281 0x39c40618221127e 0x7d4292824d02c2)) (q (w 0x278c13c827709a6 0x286a046cb0505e6 0xb645828ed314c6 0x26658282f313c6) (w 0x33643e7815317d9 0xe9c4ff83390c16 0x1aac26e8325089e 0x286c42d8a8704a6))) (q (q (w 0x127c080856f0bc6 0x7c40f488cd1226 0x27cc2d48099037e 0x2bac13c8a1d011a) (w 0x2c1426982f313c6 0x59a046c1a10802 0x324063835f066e 0x13141d780ab0f52)) (q (w 0x137407f87070dfe 0x21643e18a8716f2 0x16a42f1886510b6 0x15bc080849f0e5a) (w 0x9980ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980344884),(1,15369339049),(2,548888),(3,123709488275657),(4,66527433515093),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,118760745934993),(14,139102516093015),(15,16913187028),(16,9335174022962869764183),(17,16979255381),(18,876630),(22,472945991415284149890908749956),(24,846815067318801235305585868882),(25,1148557009576771804),(27,8120762420),(28,139649050722388),(32,12617996332615759814681),(33,16979992628),(34,8377363110718388754013192211447848),(35,12618577305764924899401),(38,702645114753835061),(39,1376296),(40,32154463441853626794769500527366956876862576443396),(43,9335115478367945072816),(46,17114833085),(47,1892524),(48,972894630654926900),(55,139102583267449),(59,16912687156),(65,871586562342371345145644417056),(70,41210428966247333075923535872951492639),(71,16979599447),(72,106390194929462836482801695),(73,1148557008100360405),(76,11601851317853246929826913479230395649769554976774),(78,1843241),(80,1139528363737268276),(81,9335178535360133726415),(82,1008923425862000692),(83,2596448041285876913300408279572512),(84,9335079439123485098071),(86,1425580),(87,69218862422775455957721223),(88,140204713083053),(89,1144053406190477384),(90,10671497268),(92,5756068777312087449624),(93,4706086068968265568331063597539381),(94,138549740634233),(95,140202632470696),(96,4706086069875033720002935811768373),(98,17114325164),(101,1409171),(102,106390194929471083222999072),(103,604181237950603191449312477208),(104,12685000756),(108,10884056434532395089986),(109,139654956261448),(110,14362083414),(111,140204712845519),(112,1139537709519003701),(113,140204712075317),(114,16913473632),(115,134152096874548),(117,4482878044082744748514611005898892),(119,17114800344),(120,130857723240593),(121,14647097636781151133702),(124,8449572673190710550681),(126,139104999874717),(127,6896306499370610955911931900362758),(129,76775349870719781553152165),(130,73752444949314401802985605),(131,104465417101457),(133,84122639949876),(135,86321663205428),(137,9002970478055991173172),(138,69521536635569527590518953),(139,16980090932),(141,84122639835188),(143,117108257234996),(144,86321663090740),(145,113647439713906251845656660),(146,117108525670452),(147,117107988668468),(148,5756068780064155664437),(150,954848893111279669),(151,7822122130718134927413),(152,136905573966025),(153,14647012049144898576388),(154,139099563614361),(155,15369494580),(157,127557309030589),(160,11274723353),(162,15235268774),(163,127008761307337),(164,16980418737),(165,981897982156275784),(166,16979796113),(168,136352260620318),(170,116556890300500),(173,972895731307323527),(177,16911859736),(178,1035941177416278206),(181,138552827387956),(182,1135024214086041652),(183,1876020),(184,936832844864520328),(185,631415919036265033522105000068),(186,113643749955258445950918729),(187,2039880),(188,117111478493317),(190,574473397349116154738472329269),(193,129757942767783),(194,1031445275377049801),(195,74960337584578234576740375),(196,1135023660840230941),(197,13872523567109692465237),(199,1139528367697231896),(203,2040039),(204,1139537163924217958),(205,1139533865389334624),(209,1139536613296603300),(210,11342708893),(211,17114833145),(212,104466222391441),(213,69521536635570077278822537),(214,123153758814260),(215,1144041864137384101),(216,13872528070710125199447),(217,71335183677961896652873934),(218,107598678076772488547999780),(219,1044962122311327879),(220,604184865318429919236056219701),(221,117108995465268),(222,712789),(224,139654620700759),(225,11946786982),(227,9003002018649833939091),(229,16711360584),(230,16979853364),(233,1139547059529613432),(234,1148536666665394383),(235,1286297),(236,604180935829842289423585173557),(240,1310772),(241,140202431152343),(242,105015374389413),(243,69521425950599287018160262),(245,140202162356383),(246,1286289),(247,1139548157161881652),(249,76775497453693314379677870),(253,70125667467950870096281735),(254,16375775284),(255,1139544860909068476),(256,4949482416688577880360226479358100),(258,76473561142190688398115016),(260,15100485704),(261,9224412494277075681458),(263,95119098552372),(265,2596462901704283062215931483914262),(266,92919806599220),(267,125905424130100),(268,65289927318511755197464628),(269,954848893111279751),(270,136903425425432),(273,774711505958502453),(275,1026913085091250229),(276,13872528070710259392585),(278,17114578996),(279,9150598491986426708088),(282,139104664338552),(285,131402243891334),(287,138548666081321),(291,1556668),(292,1843359),(293,1130533264211607716),(295,69521204589670402100551814),(296,1062963875161890992),(297,16980345005),(298,9003056068993060839629),(299,117110606028852),(300,15101247700),(302,8486403077402872586264),(303,126458199482487),(305,16711491636),(306,711654512695975969),(307,118761551274137),(310,1022577162761893200915098951753),(313,1103508367040241832),(314,1302580),(317,122060220833945),(318,1134990674685763605),(319,8449599694789079015577),(320,12483674284),(322,1148541614467711129),(323,1148557009576755357),(324,9335151509363181977757),(325,9335083944373252595860),(327,1139523418150256797),(328,981900731069595794),(334,1144052860663357626),(337,1139533865390080096),(338,107598382910852910686052425),(339,1148541614736203929),(340,1139494276729331765),(341,38689205287875036433350678),(342,17282012708762051217952512947041632273),(343,140203706245335),(345,1031448024424554697),(348,11745042485),(349,1135033563357323369),(350,1135033565236371561),(351,959377232891158580),(352,9150485859658302169097),(353,138548666638389),(355,1144037465621373086),(356,124809201172684),(357,841866330067008976390860742676),(358,604183051560720600715033223315),(359,1148536666665402503),(362,626467786025566774629265080373),(363,136904567349449),(365,1139538263033618577),(368,15101141145),(371,139100973039790),(372,1099005318041018569),(373,1466420),(374,12550823988),(375,12013690932),(378,123703179157605),(379,999917328870744217),(380,109411675840564),(381,9335034403677772824780),(383,103914923008052),(384,139100973023392),(385,103365100077108),(386,1098981675118133300),(387,1098981675118002228),(388,702645108310614044),(389,1121517267924459716),(390,1135032463845400645),(396,9187505487084370067540),(401,137999716352052),(402,12544240884268099248148),(403,972895726811005060),(404,1148555359772344495),(405,963862689435271221),(406,12752232635),(407,2040009),(408,106390194929466135286456352),(409,139104931455001),(412,139104663568484),(413,12685107252),(414,15504007303),(415,9002997515050206601364),(416,16712007732),(417,9003002018649833971859),(418,1139544860908699805),(419,12684992564),(420,12684861492),(421,316948316947814207631476891670),(425,1098981675117879348),(426,139100905906228),(427,139104932782233),(428,1556532),(429,136901815214132),(432,1148545463630561437),(433,1135030815719366777),(435,8190786761575905959960),(436,9408852906269715587225),(440,16980549684),(443,1062972121566273712),(444,16443416628),(445,1139536614571491485),(446,972863841443577908),(447,1139544857486024756),(448,954875284611965077),(451,134153036398644),(454,1139494275118276632),(455,136900204724276),(458,2089012),(459,103363288014900),(460,104465417052305),(461,16711950551),(462,1121517267924459668),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(468,126034354072502719557697556),(469,7969952822025031721012),(472,1044958823038181577),(473,968391031027605556),(474,2072801),(475,841875698208647448233018687540),(476,8560262142083443753095),(479,139100905914420),(481,73752444949314405024342149),(482,8560320698774203703348),(483,1433652),(484,1135011021691519029),(486,954875284611965060),(487,1026932878649892996),(488,689132665597231156),(489,1031441426146336915),(491,1032498816114906718314271637556),(494,950370032562618505),(496,139103590490300),(497,115457138711701986336292926),(498,16979755060),(499,16979886132),(502,134153036267572),(505,8412688192242478899252),(506,7969952817075350298676),(507,9408960999258379182132),(508,7969952822025367101492),(509,140204712886324),(510,1035941177416278150),(511,1035945575865442438),(513,12684001308),(514,17114832948),(515,8449599694788474642484),(517,9002898420460879396916),(519,139104999931956),(521,968358592548855860),(522,995412629462950021),(523,15828301781135698673696),(524,117108324327476),(525,70126147096801535897665589),(526,968391031362986036),(527,113647291869737134771208245),(529,990910129816936500),(530,954848892909838389),(532,139105066647604),(533,1359924),(535,702645110458195989),(537,125906699231284),(538,9003019995657095512092),(539,1098981673708707892),(540,15053020595190753755202),(542,112709740839044),(543,110025384135141628253405252),(544,1564844),(545,113809252466820),(547,75264081897717704300724277),(548,120406322233476),(549,8117540287063797563444),(550,1139547610291929276),(551,995397782834741403),(552,1148536116775346377),(553,12987084341976450572320),(554,15100747828),(557,17114833140),(565,1139531116745236676),(570,9187523506980571906200),(572,1004404982089474194),(588,8449568167941815607444),(592,120411020517535),(597,12617752721),(619,140199544955025),(621,70125741290952663082532997),(622,1531274456545656852),(625,140199545004185),(633,990910679573102740),(637,1148557009912430812),(641,3557105689),(643,139104060407996),(646,16980099232),(670,16711950489),(672,140202431144134),(679,88521223381022),(680,126035018123768025208995866),(685,76775054659769705311027358),(696,106390194929461736971173917),(701,75264635291042614890528920),(706,574474001627545014367587459225),(707,954846692007116853),(708,125907840344228),(709,16979845265),(727,1013427574171172950),(729,17114833109),(733,136903425990740),(734,1076477972109123721),(745,140203236368585),(751,31133566480230643780583444),(759,1013428127752831137),(761,136348099870807),(765,139104932782281),(766,13134545706772720951337),(770,1040449724912705683),(772,15436906723),(773,118207835963539),(778,122060220711091),(779,140199544987801),(780,968391028141875336),(781,1121514519011033236),(782,972894628239057043),(788,1071984270166614182),(789,139104597278894),(790,2089182),(791,17114808542),(793,8191327264453851922564),(795,886400735498763035596462563366),(797,12685000861),(800,2072736),(819,134705074331846),(825,107598198429891477224464425),(826,896314743211597958),(827,1121514519010779269),(837,1302685),(838,1843368),(843,11275280409),(845,4807218309590358092375423378292744),(846,124825428261900238379884582),(857,8486470664937689784454),(860,7261914762440218286556985017573444),(864,14094442946197835399262),(872,1144045712428351662),(875,77077507502623844480827526),(877,7221164273383666708286885067382852),(888,38690090808162764548907028),(889,1022577162761888692366998052926),(958,1044947826982125741),(959,9335178535356912214181),(967,17114579116),(969,1135030266232430748),(976,138553096519884),(978,972895727750684807),(979,1139547609956524128),(983,9003042556542897758381),(985,16443056263),(990,9334989346786818269320),(991,981902929958609095),(992,123155235209268),(996,1148545463832150192),(1000,11879653542),(1006,3547417),(1009,93393873465262491872837670),(1010,12752224431),(1015,1062976519612530855),(1016,11275280437),(1017,83569326497816),(1019,14942340130748496445506),(1021,1819512527466643500),(1022,1842030525603495980),(1023,76473745578097981160751256),(1026,1859774),(1035,1031448024021803144),(1038,9371981942711529709673),(1041,3449161),(1042,3481929),(1046,1026900988382969956),(1049,954843394345042004),(1050,138548264091780),(1056,3514709),(1064,1143994578694602878),(1065,963850593599782998),(1072,3514721),(1075,684627416702812184),(1077,9150346253019401756792),(1078,3481957),(1083,3481959),(1089,1008886589873487968),(1091,118757994471557),(1092,136904768659609),(1098,16980091054),(1099,3088743),(1109,16711852185),(1115,15200585535083281694728),(1117,7261830582517546880699940540317702),(1118,8449581680390435315848),(1131,13208413752811003355174),(1165,139104060350621),(1168,711649014467035166),(1176,1148544912062988454),(1181,1031442526463713481),(1182,70126147164368727669645445),(1183,1117012568181407864),(1186,8191286718314249969809),(1188,1040457422299799716),(1195,981897982155882520),(1196,9335169515514951745656),(1204,83571339853848),(1222,17114218668),(1226,107598678058758090038738980),(1231,1148538315999994054),(1265,1458348),(1290,115457138711701986000461855),(1302,14093889002891698135102),(1303,3416421),(1305,3383639),(1306,134705074340055),(1309,1148557009576632508),(1313,12654610563498200170504),(1314,520008285837809994842040350235648829612094),(1316,3383679),(1323,99135754568056224505733137),(1324,118757927362696),(1327,977365239832674376),(1328,977347095474798616),(1329,139100033441952),(1337,118761685827750),(1338,139100905808007),(1340,31133566520765789206003734),(1341,140204511649982),(1343,139104597278908),(1347,3416405),(1348,16980484287),(1351,1139538264443338948),(1352,73753182891143743537709225),(1355,1040450275608510665),(1356,16980582616),(1359,2454411750822624829774249354067988),(1362,999917878962102407),(1364,16979845273),(1368,12483698833),(1370,7969952819276588228756),(1372,136350717378613),(1374,7379386762146062336052),(1375,16712114228),(1376,139103590645948),(1377,139104060145843),(1378,139104663568468),(1385,11946762375),(1390,968384434159108228),(1397,2089138),(1398,12752068743),(1400,1556627),(1403,1144045712428294318),(1404,1523889),(1410,1116972980930379896),(1412,977365239832690760),(1415,106390194929471082820001809),(1416,7969952819276588228755),(1424,3383655),(1427,122060287959206),(1434,12752068768),(1441,139100033360025),(1444,139104060465309),(1445,8560320698775009566884),(1446,8560262144832491298952),(1448,16711852233),(1449,13023869734385554604040),(1450,2596405950115504647231149126713352),(1457,1013428124397019271),(1461,16980582569),(1465,1310877),(1468,12544222866021097578525),(1470,11946811561),(1478,16980582632),(1482,9224471041622993944754),(1484,136904768676053),(1486,3514697),(1490,12617900199),(1493,130857454641328),(1498,1433769),(1502,999917878961578119),(1507,8265145769249046364316),(1512,106390194929471083625316381),(1519,9003002018649834406021),(1520,316941969976562748141802356758),(1521,8449599696438547423365),(1522,972895731307847815),(1528,5608467797629438206005),(1531,13208332683068834390054),(1532,15200585535083281694788),(1535,103367843513964111937658905),(1536,1026918033095172228),(1540,1843357),(1545,106390195064580722183634975),(1546,9187469459386929922181),(1550,15200788170675012681736),(1565,118761685827731),(1570,1121530463003541705),(1572,1013428677844263072),(1576,1040449725517078681),(1584,1121524414547656776),(1589,972894623742074901),(1596,574473699433001609407595872390),(1602,138552693170293),(1603,17114218662),(1604,139105000005820),(1607,1360031),(1609,109413353537668),(1610,136349642825769),(1611,127555160875089),(1617,11812462745),(1623,12544222866020157857817),(1626,11946500231),(1630,972895731106242695),(1633,140204511314031),(1641,136354877857879),(1642,102762421323924269040902169),(1644,125907236135081),(1648,16712106153),(1649,16711868629),(1653,138003206561990),(1657,1458335),(1660,106390195064580722116526109),(1662,12818825246),(1669,1144034165945630846),(1672,2089213),(1673,12617908396),(1674,2089126),(1678,122060220833993),(1687,17114300592),(1690,9371972933313453039716),(1695,99135754568056224505602065),(1709,123707810250905),(1713,118761685950662),(1714,12617908399),(1715,12617908383),(1716,972895731106521223),(1722,8523368657784785150088),(1723,1117012568382709880),(1724,136904097587413),(1725,604183655912936430039030988932),(1728,1144052854421200991),(1733,122408425186410819356295234),(1734,119688342092277903713206338),(1735,1013427024415588488),(1740,66800973678358627643179140),(1743,1040450275608510599),(1745,12617777297),(1755,140204511314095),(1756,140204712829133),(1763,761196308224704647),(1764,1148544913740734662),(1766,122060287959187),(1767,136905573982361),(1768,977398225181523992),(1769,13909421545661928276000),(1773,1556519),(1774,1035950524204638342),(1783,139105000005852),(1785,972875386315767943),(1786,1144031963700273247),(1790,17114202272),(1791,1121515609998917656),(1800,16712015912),(1802,1728702),(1803,130857454854310),(1804,69521204589670402100879494),(1805,8486475169637500256390),(1807,17114800360),(1809,2040037),(1813,9371954918371362455710),(1814,8117540287063193264261),(1817,2596462902913983667603504900849696),(1819,16980582629),(1821,1148545462221480112),(1823,129754184147025),(1826,4021795574921199894565),(1832,139104060407965),(1834,17114833065),(1835,118757927362708),(1837,136904768159768),(1840,8449581680390569533588),(1841,70126220946839223790018693),(1842,1135017066924613713),(1846,1139548161054703789),(1848,118761685926095),(1850,9371648620262064889941),(1851,9002984002601856114836),(1860,1139528917520589001),(1861,8560262141533687939208),(1865,1013431976714764441),(1871,1071984268623061157),(1874,16711876777),(1877,136905573982409),(1880,129757943029936),(1885,9335047910074916995096),(1887,855787295105851537),(1892,118761685328007),(1897,1360019),(1900,626471413061271037147977580700),(1906,972888031169290375),(1910,1013427024415490181),(1915,1035941177416278183),(1925,972865490711093383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c20883d901fd 0x216c42e865b150e 0x166412085e31412 0x26450e80bf1a2a) (w 0x1cb44d4896b00ce 0x233424f81bf007a 0x244c2b7810103e2 0x2ae0fa89f303d2)) (q (w 0x9a414b87791435 0x1c5c05687d10706 0x8dc4358aed0f66 0x440558ad3176a) (w 0x233404c8a1c8157 0x25ac025806b1a2a 0x7140978dc702b2 0x444d484d90302))) (q (q (w 0x190450d404b807a 0x12c5b9891280d7 0x2ac3d2852513e6 0x3ac0cf404b811a) (w 0x286a046c279069a 0x92c3bc40ab869e 0x27fc19c821f0d62 0x2a1c26e8325074e)) (q (w 0x16a42f18a1b10b6 0x2fe2b78101037e 0x28741b782d90715 0x127c0f48913017e) (w 0x7d44f981f1119a 0x1e5c50e40ab8156 0x178c1ef8b52817f 0x19c05f85a90132)))) (q (q (q (w 0xad438b896b0cb6 0x278c18b8a09176a 0x2ac220805f015a 0x2334489849f0ade) (w 0x7d40f881e913e6 0x26a4025806b037e 0x12e50781bd13ca 0x16dc142845f1d25)) (q (w 0x1a9433d861e80d7 0x19ec26d4099877a 0x2fe67089e48157 0x279a061c86d1329) (w 0x230a05fc0bf046a 0x21bc5ce8a5703e2 0x27741d681fd0ce6 0x37fc58481530c9e))) (q (q (w 0x50c54c8b8d1c6e 0x16bc4ed819713be 0x279411a80bf12be 0x19044f340bf93ce) (w 0x1744f340bf817e 0x1262063c36f048e 0x14d445e40c98232 0x5f2075c3d307ba)) (q (w 0x129414841198cf6 0x1334075816788be 0xa4208cc11907a6 0x2a44216846108fe) (w 0x14d41e0873d0d02 0xf4c1ee84cd0e32 0x101a08cc11901d6 0x1334075811902ce))))) (q (q (q (q (w 0x1cc1d040eb87a6 0x111a08cc431084e 0x2c141d2842d010e 0xf041d583d30742) (w 0x1cf429a80eb0786 0x1cf43ad41678cf6 0x15f450d867b0a6a 0x9fc22f81670026)) (q (w 0xf0c33d8119094a 0xf4c29a873d01d6 0xfc407c41678782 0x14d4039867b085a) (w 0xeac0b387f10782 0x1ce1e0853501d6 0x10b42cb808705a9 0x1cc1d08449074a))) (q (q (w 0x19ec08c845f096a 0xeac064827f0786 0x1cf41e9853501d6 0x1a8c0d940738782) (w 0x286a064c5970592 0x1cc16140eb96a2 0x1294064857d01d6 0xf04213845f096a)) (q (w 0x19d410540eb8cf6 0x3e626685571cc2 0x2ae4001ccd90005 0x4663a780730782) (w 0x322001c3c10005 0x19ec1e08e8908d6 0xa404441679276 0x17fc05d81f71cc2)))) (q (q (q (w 0x1cc1e08ddd022a 0x22640b84b50cf6 0x1fc01480bb1cc1 0x984111407f8782) (w 0x1e0c08189e28177 0x2632081c5890cf6 0x40c01c814119b2 0x1cf404c871b09b2)) (q (w 0x59c2a985970b12 0x311447883c1000e 0x1cc39e83ef1a3a 0xffa003c11901d6) (w 0x1e4a081c43b05d2 0x3ac044c3ff0112 0x3e40644115800e 0x19ec08a83eb045e))) (q (q (w 0x46439e80eb0206 0x2ec37240f9800e 0xd42448c791d3e 0x1a8c4ac80e11aee) (w 0xf0407c846b0516 0x279403980eb0cf6 0x22205dc0070232 0xf0405d89490346)) (q (w 0x1e5a8800701d6 0x1d404c88170b2d 0x398414580c10e32 0x1c005804d03b2) (w 0x19ec03983c10e7a 0x133c49e8128800f 0x1c27884f30e32 0x19ec03983c10e7a)))))) (q (q (q (q (q (w 0x1d47458012800f 0x133420d83a30132 0x13c45f183430e32 0x1c33d83c10e7a) (w 0xe8c25280ae8113 0xf0426782910836 0x12940fd40998cf6 0xc7c58240af8026)) (q (w 0x3984088886716a2 0x15fc05780730132 0x19ec00380890b1e 0x1fc05540998782) (w 0x1c044857f0132 0x110a003c67b0782 0x1c6414880af078a 0x49455a8e61067e))) (q (q (w 0x1c030867b0e7a 0x12d4064407f8782 0x110c1d184270896 0x18433d83a1087a) (w 0x22603f83c1000e 0x26605784ad0771 0x2ae1e2871907f1 0x2ac1e080990111)) (q (w 0x324a044c67b000e 0x18433d80ab0e36 0x287a04cc3c1000e 0x10b2057c9f50f3e) (w 0x112438d8099196a 0x1c03080ab0112 0x53a04cc3c10cf6 0x17ac43287dd030e)))) (q (q (q (w 0x18e47880630be6 0x2ee1f88bbd0859 0x25ac4f281cf00c5 0x244c47889f3119a) (w 0x1b7c5a880bb017a 0x2d2c30f821705fe 0xee424a84b90132 0x112c07685650aa6)) (q (w 0x133423584491cc2 0x1fc05580890566 0xf0439e800700c2 0x2ae2003c67b00e6) (w 0x1c299816f00e6 0x16a450a40038006 0x18e0e28c12800f 0x145a039c5250a21))) (q (q (w 0x3cc07f407f89a6 0x45c18340898e5a 0x1b6c1db409986e2 0x28bc54383ad07ae) (w 0x194c061883e8157 0x2ee3948325075a 0x10e205ec7ed1175 0x33e42b88d8b019a)) (q (w 0x18aa060c7fb0ffa 0x1e7c71940c38e6e 0x3224478875f0e86 0x71406185651c46) (w 0xed447385a9112a 0x32635885068187 0x92c1e684211ce1 0x64c14a809b0402))))) (q (q (q (q (w 0x12041bb409b8e2a 0xa7c10f8c930a2e 0x182c04d808d070a 0x63c0648ebb0b26) (w 0x1c5c38a8b4906da 0x1cdc22086b10ef2 0xf32046c36b112a 0xe4c0dc87af0842)) (q (w 0x634738800d034a 0x1de438a808d02fe 0x3242c98ebb1692 0xdac44a83650512) (w 0x1104358873706da 0x145a046c18f026e 0x189c305821f1926 0x1c5c232844f058e))) (q (q (w 0x141c76c87130e2a 0x1ac439b83b50ef2 0x11041b2808d031e 0xdb41b7836b112a) (w 0x234c2c8862a811b 0xdac1ae808d0186 0xdb446a836f11ea 0xe34719408d8e6e)) (q (w 0xed447387430f3e 0xe4c1c087ae8137 0x1d7c04d88f105ae 0xa3c0c785650322) (w 0x246c5a4837b0ef2 0xdac44a836506ba 0x23d41da88e70b52 0x1cdc1b688d506de)))) (q (q (q (w 0x26e04684410d62 0x23c41548e7111c9 0x163427489571532 0x1de428387150ece) (w 0x26c09686b10e6e 0x22542208137011a 0xe34053408d86d6 0x1e7c12980b30aca)) (q (w 0x23d41da88e70b52 0x2aa04dc8e911c6 0xeb43948a2f0bfa 0x178c71f87908167) (w 0x1d7c059885b114e 0x2dac2b28779009e 0x193c57c82530d56 0x23843a4872f0eae))) (q (q (w 0x1cbc75588eb071a 0x63c04d88f1032e 0xed447385a911c6 0x37fa04dc8e911ea) (w 0x100426c8a990042 0x226420b82528043 0x1d0c3cf872302ea 0x239c2d4802111e2)) (q (w 0x2a62010c8e9076a 0x8406d88f114c2 0xed447388f5071a 0x2254046809b09b2) (w 0xd941b5836f06ba 0x23cc1b688d50882 0x236219804e8043 0x234a04dc6530549))))))) (q (q (q (q (q (q (w 0x62448a40b38ade 0x230401188c28187 0x3265b5868c8047 0x1652066cb6b009d) (w 0x29fa075c43b088a 0xccc08b40f38e5e 0x1d3c05f88e501e6 0x1d3c05f832a81e7)) (q (w 0x150c27483e481f3 0x5dc20080f91532 0x3cc3a780bf0192 0x2ac408340c996d6) (w 0x3e60ee894481e7 0x279a081c0c713d1 0x2f941cf40a18142 0xecc15f83f507f2))) (q (q (w 0xd9a083c4cb0a3e 0xdf408b85970aa6 0x2c082840b1b1e 0xde426c81431af6) (w 0x1194265851f023e 0x28408384230766 0xcec2278412820f 0xde4205839f0692)) (q (w 0x147c72b83b30846 0x56c0af4111823e 0x13a08ac51f023e 0xf2c6c78107014a) (w 0x132c08a8111020a 0xde408f83b30a3e 0x9c402740a58142 0x41e08b8076820b)))) (q (q (q (w 0x44603b811b07c9 0x42c177809900ed 0x26608884551106 0x103a029c0530855) (w 0x145467582c7178e 0x1dc3c180530217 0x2640d681df03d2 0x1f02029c0a50142)) (q (w 0x1da029c05302a6 0xb7c02740a586e2 0x29605283868223 0x2b4c0528c010725) (w 0xd6400582eb026e 0x14e083809900a6 0x26402981f516c5 0x100401b40538142))) (q (q (w 0x296120842a8133 0xfb417c81530215 0x18a083c371022e 0x175c08340638ade) (w 0x45410c410783be 0x41a085c11f0a3e 0x14c02181cd1686 0x28403b81170216)) (q (w 0x1da029c077080a 0xeb415640a187ca 0x7c478541078cc2 0x272c2d189248217) (w 0x4660ef8ee4822b 0x13f401b81d300ed 0x72c050811f00a6 0x1bcc42c411b8802))))) (q (q (q (q (w 0x2494460835d161e 0x10c0ef81f10716 0x168403b8117039a 0x2af40aa839513b2) (w 0x28408f89cb0236 0x14c0de805308aa 0x1c6038804e80ef 0x273a029c1bd00a5)) (q (w 0x47c02983d1014a 0x41a029c0770142 0x3a941394077840e 0x6f405f852b1b9e) (w 0x22ac2dd874f032e 0x29616783268143 0xe1457b86a70dcd 0x58418b844106d6))) (q (q (w 0x38ac25e84f1079e 0x358c73882c715ba 0x42c0528511197a 0x1864193816103ea) (w 0x324c6b140a594b2 0x367c0528711020f 0x13a052c619064e 0xb6414f410b966a)) (q (w 0x49629283688237 0x91a096c6ab1cd9 0x278a09bc2530882 0x38ac0ff41418d56) (w 0x19f454741538ba2 0x59e2d9883482ab 0x18ca0bac37f0d2d 0x17441f2800109d2)))) (q (q (q (w 0x1124221831f02ea 0x214c0b383b50e72 0x2a20b3c835003a 0xc2c38b885316fa) (w 0xd4407e862b1582 0x100439c839f0b22 0x11240b3893f02ee 0x5d641a843d0886)) (q (w 0x214c7118ce10151 0x100439c839f0c36 0x11240b3893f02ee 0x5f641a843d0886) (w 0x338c42982630151 0x5f40948117089a 0x24fc0bb840102ea 0x110c1cf814302ce))) (q (q (w 0x2a641a843d0892 0x74429851f064d 0x2a44ab80a1160a 0x20d421e84490886) (w 0xbec29483268153 0x110c21e84490152 0x1a1c0274167906a 0x2c140b38bf082eb)) (q (w 0x112417d814b0bf6 0x2a4221843d106a 0x13c0aa882c8297 0xe7c1d286630cba) (w 0x2d0c031801682ab 0x218409a82df1242 0x2a4419818b1132 0x255c41a814b02aa)))))) (q (q (q (q (q (w 0x110c21e8449063e 0x395441a40178fe2 0x5e3f8801710a2 0x5c3cf80e310a1) (w 0xed44414017906a 0x219a00bc835002e 0x5c49f83570666 0x20d422480a905f6)) (q (w 0x32200bc443087a 0x14c4b44063811e 0x4d63cf85f281c7 0xca089c3790225) (w 0x149403540338e5e 0x52e1b987e480d7 0x8120aac3731b6d 0xbac0e141678e6e))) (q (q (w 0x3a607482cc82fb 0x84a016c2b70059 0x1d34022417f8e96 0x61e3cf826c808b) (w 0x13a0c4c2d1009d 0x844027418f85a6 0x686107804e833f 0x13a0d1c2c5009d)) (q (w 0x1a2402741a585ba 0x6ce33e804e835b 0x13a0dcc671009d 0x21402740818102) (w 0x21e043804e810b 0x13a03dc07b009d 0x1b4027407980f2 0x1d603a804e80db)))) (q (q (q (w 0x13a0e1c215009d 0x8cc02741cb8462 0x76611c804e839b 0x13a0eec25b009d) (w 0x9ac02741fb846e 0x7fe134804e83fb 0x90a027c26f009d 0x9141124201848a)) (q (w 0x82e1228226840b 0x14a055c7290155 0x3664000420f802e 0x20d410783e503c2) (w 0x13a00bc0170152 0x76432440a98222 0x84618e8052841f 0x91a109c89717ed))) (q (q (w 0x72c31d421586de 0x85e1b683170712 0x5a10cce110eb9 0xae015821f9da6) (w 0x35a10fc07b043d 0x1e604a818f00f2 0x23aa04ac1fb002d 0x1020c7c1970142)) (q (w 0x1064e189e507b6 0x12606b804901a5 0x238a110c07b1dd9 0x2912111c8f3003a) (w 0xc5c18a835d0e36 0x8965248a3303b2 0x89e0b08071002d 0x221c3d28109002d))))) (q (q (q (q (w 0x386a084c1e902ba 0x8be18b8e15197a 0xc5a118c0710149 0x39c40b2423383f6) (w 0x38b20b2c4cb1ac6 0x15fc0b94235882a 0x5ce2288235133e 0x8ac38b8cc311ad)) (q (w 0x8de1b78d1515d6 0x8e636181d91c2d 0x3452120cadd1ac5 0x38646b1424383f6) (w 0x16fc3b5862e848b 0x2c76480a48497 0x132c11840a58996 0x7ec18a400b8016))) (q (q (w 0x9362438ef68463 0x96e0938677071d 0x912130c3d50fc5 0x76410f42458996) (w 0xc4c158820084c7 0x2bc2134c2f31da6 0x794027426b86ba 0xa020f2c317062a)) (q (w 0x31417883170396 0x66c4fa40c5931a 0x27ca137c4fd04db 0x2a2136c0a104da) (w 0x764215427183f6 0x9fe0fd842a84e7 0xa160ec81b9009d 0x2baa144c07b002d)))) (q (q (q (w 0x1ec00b828b85e6 0x8e60dc8238851f 0x2a2148c419002d 0x94214ac1fb00ea) (w 0xddc28b425188fe 0x682152c2510952 0x10c1c584410642 0xaa618f811707ce)) (q (w 0x7640eec1dd035d 0x11043558ac3062a 0x14c18e81110716 0x2f1c1fe8666855b) (w 0x76435980eb1db2 0x2b0c236831503f6 0x110412986ab0236 0xc74158c1110716))) (q (q (w 0x10040f48053055a 0x66e320819b01b6 0x66a156c1111685 0x66e15488e70f06) (w 0x66e0cd821513ed 0x66c44a82b900a5 0x5f20cdc2a911ce 0x5f61a380d10396)) (q (w 0xca20cdc19b13e9 0x28ec3bb83bf08be 0xaa61b887650d52 0x2a7a159c3fd0a81) (w 0x391215ac1010ade 0x180c04d89950d72 0x134417b82b2856f 0xc840b142b38b7e)))))))) (q (q (q (q (q (q (q (w 0xc7407142b9863a 0xae412142bf8642 0x1d40ba82708573 0x90c18e839480eb) (w 0x174c15787a08487 0x1e7c15f42718d86 0x1b0c10042bf8336 0x2bac38b81550f2e)) (q (w 0x752162c36f062e 0x2eac3d08e3b0a96 0x1b0c0dc87c9055e 0x1ba2157c01f0222) (w 0xe2a0eac6c903aa 0x2104657831f0806 0xc341b7809b10de 0x44434f86a51402))) (q (q (w 0x34410a42c7938a 0x2eac365831f0593 0x152c0f181d50f42 0x50c26c801f0222) (w 0x1df405641d58e9e 0x92c00f42cd8222 0x1b2c166424b89b2 0x38ec12587a11756)) (q (w 0xc120eac1d50222 0x28d438b83470342 0x1b242e287950f1e 0x32bc20182148497) (w 0xb22166c821150e 0x233c25986e70d96 0x1e8416382cd1a7e 0x271450581110496)))) (q (q (q (w 0xc7c26c801f03c6 0x6cc0ba830d0a96 0x136415781d50c9e 0xaea0eac1430e9e) (w 0xa42125c2bd0006 0x16fc191817b0386 0x3440f5878f02aa 0x34bc19d8349068e)) (q (w 0x275c18f816d02d6 0xafc088824303aa 0x52a068c19b1a22 0x444697414b8792) (w 0x1a745fc4155857e 0xec2d183db074e 0x5c73280c7023a 0xdbc14583990d66))) (q (q (w 0x271414781ff0456 0x193c0dc81751416 0xee08884e3126a 0xa6401d828f0209) (w 0x31201dc0c50222 0x344479803b0526 0x34440aa8243057e 0xcb41c5403b8336)) (q (w 0x185c0a5836f0502 0xacc3d0414b8222 0x5d471d82710efa 0x166415a41558222) (w 0x39940d9830d0dae 0xe4414981f1020a 0x24d40e2836f0716 0x185c0aa891509c6))))) (q (q (q (q (w 0x8e40aac28f0222 0xec4eb801f0296 0xafc06880e311e6 0x66c3cf8d110486) (w 0x2b041f081668077 0x98a02bc6a300ae 0x444068c28500e2 0x30ec1268dcc81c7)) (q (w 0x55c10f801702cf 0xac203dc07100f6 0x72c44a80ad03ba 0xe0c3bf4157855a) (w 0x7fc38b87110882 0x1ec0ab8315062e 0x44406d86410802 0x8440abc0e300f7))) (q (q (w 0x5b601d80af00de 0x15e0a4866500ad 0x734274815b03fd 0xbb400b877b03de) (w 0xc0c18281270e2e 0x44439c81170226 0xe44ec82bf063e 0x5b447a80af00de)) (q (w 0x1be0cd879f0076 0xa0418f81171ac9 0x44e08888f50ed2 0xc7c1b881170ef1) (w 0x5b447a8113024f 0x1e7c01d80af0d52 0x6e436841138336 0x94c22f86eb0dce)))) (q (q (q (w 0x10ec088811304ee 0xc8401d80af0d52 0x1e7c01d816d11ea 0x1d9c09341138336) (w 0x1b8c37584831a16 0x44447a86a30366 0x3b641758140824f 0x208469f88d10956)) (q (w 0x136447a80ab075a 0xc7c06d811706e2 0x2bc0938d35103a 0x44c037816d11ea) (w 0x66c3cf803b057e 0x12ac5448ed8824f 0x2ac4108d3f11a2 0xe2c06d83ad0cba))) (q (q (w 0x44447a8371022e 0x15c69a831f09b2 0x136408982bf024e 0x2bc0b688f500de) (w 0xee0cd879f0076 0x7d41c94057876a 0x54009801680df 0x494153800f801e)) (q (w 0x15c15d401380d6 0x15c1b1803a802b 0x2ae02b801e80d7 0x2712057c05713ad) (w 0x15c479411380ae 0x4ba093c31f024b 0x57444383fd1876 0x7d403587a51892)))))) (q (q (q (q (q (w 0x49c01d8c090156 0x18741108226824f 0x2740a0c53103ea 0x49c01d88f302b7) (w 0x942093c31f00ae 0x17bc1ea8ef70d36 0x684073870f0856 0x280418684410c06)) (q (w 0x5f4046838b1aca 0x321405783210222 0x1940b58a0b002a 0xec0f081f7119e) (w 0x14c092811300ae 0x6842204015824e 0x4440be838b070e 0x541bc809d00af))) (q (q (w 0x1ca00ac1270076 0x12bc00785b109a2 0x4440378d5b0276 0x2ac00a803b0372) (w 0x2ac0358c49063a 0x56c01d812503ea 0x1ae18f803b024a 0x27403582730029)) (q (w 0x82401d40158076 0xa2200ac0150802 0x67c04a403b80e2 0x6841c3406b83ca) (w 0x3a037c37106aa 0x1c606f81e30552 0x52a039c6a9001d 0x85402e82b902aa)))) (q (q (q (w 0x34444fa409580a6 0x41204ac0950157 0x23ca035c0c500d6 0x1c40ea40af9a22) (w 0x1d3c2a580af063e 0x23ca038c0ab012a 0xc7c0574095876a 0x16dc11680710026)) (q (w 0x1744eb401380e2 0x852009c013042a 0x6f4063405d82fa 0x131c06c40718026) (w 0x244018804508a6 0x24144928115038a 0x274400a861709c6 0x195c1ed89cb131e))) (q (q (w 0x4442c38a33136a 0x1d4c447889910c2 0x26d44e789c90cae 0x4c12f801500e2) (w 0xc600982590e4e 0x8ac4e682130245 0xbac0be8c87011a 0x26d44e789c9002a)) (q (w 0x4e018801300e2 0xc649a81c911e5 0x1aa022c1a51d7d 0x2bc035c0870516) (w 0xc7c009811102ea 0x239a009c0130132 0x8e4009407184da 0x24613b8200811b))))) (q (q (q (q (w 0xdbc046831d06b1 0xb1470a8d68811b 0x147c0b2409986de 0x24c2be800e8157) (w 0x1efa049cdb901be 0x8d40b98add1622 0xb0a057c4510a36 0x8b4046827b0126)) (q (w 0x31e6dc808c8127 0x3a06cc11d002d 0x24c2e285bf018e 0xdbc11c80aa818f) (w 0x23418f80c711e6 0x1aca02ec05d0802 0x47c73b40ab8472 0x31e1bc84cb0a3e))) (q (q (w 0x1761ca831d00b9 0x2ac0ba80871699 0x3c046851f0016 0x2ae04985c50b7e) (w 0x21405781f91bf9 0xeec2568b4d084e 0x2ac47081750a36 0x17242db808d0222)) (q (w 0x24c2e285bf001e 0x902055c31d00ba 0x146c20e83bb00c2 0x23405580c711c2) (w 0x24c2e285bf001e 0x17401b831f00ba 0x18673a89d880bb 0x1fa049c1d9191d)))) (q (q (q (w 0x15401d841107aa 0x1fe05988e280ab 0x287a055c36d0465 0x2be02e88f5055a) (w 0x44415682171b01 0x2ce2d4805d0a9e 0x235408881db042d 0x2ce05785a90166)) (q (w 0x5640ca84410089 0x233c0408171012e 0x17a424a81e9055a 0x1d0c3a9889910c2) (w 0x1832022c727002a 0x23a41ae83ad07c6 0x394456081a90d3e 0x11445788f306a2))) (q (q (w 0x17a42f2849f0aca 0x29244488a2f0166 0x1d4c44c8861111e 0x1c9c00a80af0e86) (w 0x238c15689d6808b 0x2712022c31f008a 0x11418f88e1055a 0x23d40ab8a1e808b)) (q (w 0x23da04bc5d700ba 0x30c2b788d31552 0x226443085a90bd6 0x22ca057c0150316) (w 0x1852059caa9029a 0x24c67980b707fa 0x77c467808101aa 0x166405989350222))))))) (q (q (q (q (q (q (w 0x162c45740b38b52 0xf405988f311aa 0x125424f85d90112 0x2a1c0028d8d015e) (w 0x226443083311122 0x16a42d280150316 0x13f40128045012e 0x2040d287bc807b)) (q (w 0x234c45889150113 0x17a45e88495093e 0x62c44c8861007a 0xc7c0228015012e) (w 0x16a45548924807b 0x11602e89d913ae 0x125424f80891181 0x226443080450bd2))) (q (q (w 0x543a1875313ae 0x161c02e89d90e4e 0x36c4e2403d807a 0x2dca01ec05d007a) (w 0x562022c03d037e 0x72c44a405580aa 0x69418b83890113 0x74450f88d119fa)) (q (w 0x6fc02e8917038a 0x2be3208934812f 0xdb446380f907f9 0x16401f86350126) (w 0x12fc28b83d50822 0x109437884df01fe 0x2244543805501da 0x22645ce888f1642)))) (q (q (q (w 0xfe39380150ea6 0xfc2a5842f0595 0x6fc2eb874f015e 0x1d0c3a98891150e) (w 0x16942cc8727002a 0x25c2ed85dd0b52 0x11427e8025007a 0x12fc07c81e6804b)) (q (w 0x24c1b680ab117e 0x238449181d116f2 0x16642d480251206 0x1d0c3a98891150e) (w 0x1143938015012e 0x19040614025807a 0x4bc1358a2c807f 0x35c076802f09be))) (q (q (w 0x23ca017c08102b2 0x9940d2802f0c82 0x29244488a87037e 0x21842f08495111e) (w 0x1c9c3a187531132 0x2254732402f802a 0xa040c480790712 0xbcc17881cb002e)) (q (w 0xdb467980ab062e 0xfc2f0802f092a 0x1d4c44c8861037e 0x9439380150e86) (w 0x9601e8045012e 0xc5c38e81d9049d 0x23dc1b68cf30156 0x50c0e481cf0a96))))) (q (q (q (q (w 0xf42eb874f004a 0x2aa44eb4025808a 0x73c0e288e3124a 0xf40228025120a) (w 0xa1401581fc804b 0x974119811103b2 0x17403d402f8042 0x44406885d70576)) (q (w 0xc7c012864f005e 0xbe28188ae804b 0x1c4c3668255001d 0x1ca01ec6eb0dc6) (w 0x37c27d80330b7e 0x3c30480e88067 0x65c0088268801f 0x6141dd800e8023))) (q (q (w 0x13409482451ce2 0x14741ce8c150e66 0x3e0cb84cb0616 0x86201fc50311cd) (w 0x37fa022ca99047e 0xd4409b404d8636 0x1342b7830880ab 0xfc2b284fd00aa)) (q (w 0x8fc01fc045019a 0x3423c819c809b 0x4140458029004e 0x9e41a681af03f6) (w 0x1a2c0f689e3062a 0x1e0c0cb85650186 0x38443ab87110222 0x149c01f804d01ca)))) (q (q (q (w 0xf2006c0450a3a 0x10fa013cdef0d46 0x1384106813310fe 0x2a1c51783a9029e) (w 0x34fc41488210fba 0x194c0f688cf00ca 0x28041868031126a 0x9f447989ad1416)) (q (w 0x65c061856d0d16 0x1c844eb80e502ee 0x8fc70887571c46 0x35e40228527007e) (w 0x72c18b400d801a 0xa1c007807e8053 0x1594397833311ea 0x4447118360801f))) (q (q (w 0xf650f80c31c22 0xf201fc1ad0eb9 0x3c479831b19c6 0xcc072400f801a) (w 0x1594006800f13ee 0x3592007cc95001b 0x1d9c01340338346 0x18ac0888def0366)) (q (w 0x18ac2208028804f 0x1ce42b2800f04a6 0xd440888d12801f 0x244c2b28c9504a6) (w 0x27cc00789d50ade 0x360068a1b001a 0x34007c3b51435 0x5a006c00d0736)))))) (q (q (q (q (q (w 0x33c5ef810d014a 0x275456284cb1ba2 0x340a1856509fa 0x15bc0eb89128053) (w 0x27cc0068a1b0052 0x3600680a1001e 0x6cc3518eb112b1 0x9e39c8111004e)) (q (w 0xa618b80890715 0xa944ac403d86da 0xa422082530d56 0x3b62022c4cb0222) (w 0x38ac51a86e70966 0x94c35580eb0da2 0xa4220836b0706 0xf40fc80450a96))) (q (q (w 0xb9a022c6410222 0x2a416d81cb0882 0x4440ba84b9010a 0x1346888044809b) (w 0x444320803d03f2 0x44401e40459436 0x7e4036802a80ab 0x764142864103fa)) (q (w 0x11402a81b90222 0x8c400b40459436 0x2b0c14f860b033e 0x1aac0c88193031a) (w 0x19041c5844104a6 0x286c022811106a2 0x8ec0784045992a 0xa6414d804901a6)))) (q (q (q (w 0x368c1c8836d0882 0x112024c4bb03ee 0xd40164045801e 0xe4c0ac81ff112a) (w 0x7c40408a630a1a 0x294359402d8222 0xd60a184fd1ba2 0x12c4998aa91435)) (q (w 0x1144e1803513aa 0x286c4ac8252806b 0x13f42658dd11ce2 0x11401a805f0286) (w 0x12c651893280ab 0x17c16c805513aa 0xd64e18045006a 0x4140e581af0159))) (q (q (w 0x21c0ba8111009e 0x1ac0228035009f 0x11401a81750222 0x5e41348b0480ab) (w 0xc5a02cc529014a 0xf840f983830306 0x190433d81490d46 0x144c13082fc80cb)) (q (w 0xdac4f18e1505ca 0x3ac715406b84ee 0x2b41008253154a 0x2aa4294822b00d6) (w 0xe0c388815280d7 0xc5c18a8b2707d2 0x37ca036c52914e6 0x2e941878201084a))))) (q (q (q (q (w 0x1b40358335048e 0x27fc10386550c06 0x14a43208aa900ca 0x4045048a1d0e92) (w 0x1644ea872d1226 0x286c022803500aa 0xd429480550132 0xf746ba4055808a)) (q (w 0x14a42508a971aee 0x1c640a340598c0a 0xfbc2948c510ab6 0x11401a805500b2) (w 0x1c646bb858480b3 0x1646e48931133e 0x14a402a866f07de 0x11202ac045006a))) (q (q (w 0x42401a805505c2 0xd602280350a52 0x1164f180910629 0x1560cb80cd1415) (w 0x216c04d8c970bc5 0x360441f8a8710da 0x3ec67983250062 0x1d5c50089d70e22)) (q (w 0x4440668e5b1732 0x388c0bb80551c22 0x392018c00d006a 0xc601a8031019a) (w 0xd40188e111c3d 0x156281818e8063 0x23a202ccce30069 0x7b421740658636)))) (q (q (q (w 0x238c03b80bb005e 0x15403282070636 0x3433c8059005f 0x15601a81770062) (w 0x1545cc8e23005d 0xd40bb8031001a 0x3418d87f2801b 0x3601a80a10062)) (q (w 0x7640dc8145041d 0xc60888028805f 0xd664a836d1436 0x27fc3fb84090179) (w 0x15c41558be10696 0x283c4d4808f004e 0x53c02d8a1b07b6 0x23c40e4813901ea))) (q (q (w 0x279401a89330b46 0xcc1a24027801a 0x15656283510b22 0x53c2f18c6b0819) (w 0x270c46682c1093e 0x9c0f6891280b3 0x275402c8c9513aa 0x209443b8859037a)) (q (w 0x213c4258a330fba 0x282466983db0082 0x168c47881c90272 0x270c4f280351266) (w 0x9e00685d70a92 0x279401380e11435 0x1340fc4027801a 0x6f40e980550c82))))))))) (q (q (q (q (q (q (q (w 0xd42eb89e51436 0x9e64a8027001a 0x3e013800f13e5 0x77c1ba81a30601) (w 0x168c50e893309c6 0xb8c26b40278b42 0x196c34e88b6806b 0x1874582404187b6)) (q (w 0x77c52c811900fa 0x2b1405880c4809b 0x282202ac1bd1436 0x21641ae82250de6) (w 0xb44668b0f0062 0x70455482ad1266 0x23c0138055143a 0x27944e1800f1436))) (q (q (w 0x1d45824027801a 0x297c0bc815f021a 0x279450d81bd03a6 0x3c0438401001a) (w 0x2d52013c027005b 0x17a018c3db0cb6 0x1b040188a09025a 0x127c58788591492)) (q (w 0x6fc49988cd00ce 0x2b143208aa9029a 0x16840e08a1b037a 0x10202aca1d026a) (w 0x196c34e4041893e 0x270c02a800e80b3 0x156013800d13ca 0x166450480670081)))) (q (q (q (w 0x8ac3cc8a7b119a 0x34541b780350e2e 0x27944e1805515d6 0xd6013800f001a) (w 0xc5c11e81c71609 0x106129862b0882 0x6d4360869f0145 0x216c42c8a2f1492)) (q (w 0xe0c355811a80ab 0x154041405b8882 0x51c50440558b42 0x27c02d880500aa) (w 0x15944ac858d094a 0x1cac10386410082 0x1344ff820b04ca 0xc0bc801b04ce))) (q (q (w 0x6f40e98ac514be 0x704200800f1436 0x344f28a1d026a 0x116a001c035004e) (w 0x279450d81bd158a 0x362001c00d0006 0x127c018401b821a 0xa5400d402780ce)) (q (w 0x14d4043817502be 0x42c02581508037 0x3c0fa814113aa 0xb44e1800313e6) (w 0xe00189f3013a 0x23d2007c0a111d9 0x284479402d8142 0xd605088e88063))))) (q (q (q (q (w 0xfa020c0bf11c9 0x3244f3403f8a72 0x6f43ff89d68097 0x2352026c0a10096) (w 0x3402540558142 0x100423a405b8006 0xc7088143001a 0xc6202fc00302ee)) (q (w 0x86401f852f1c46 0xfe02f8003001a 0xfc02dc1bd00b5 0x17e1da82a2807f) (w 0x11d201fc31b007d 0xc70885d71112 0x100401f821d001a 0x18c01340658006))) (q (q (w 0x3cc05c88af0062 0x1a2c010831305e2 0x1042d08003031e 0xb4050800d007e) (w 0x29e2033c03f0006 0x2164028406b9bb6 0x8ac00b80590032 0x4fc09e831714ea)) (q (w 0x18c07e88d300d6 0xc4c1798717000a 0xe440df838b0b42 0xbc457c80310042) (w 0x8471180350626 0x34020818f001e 0x284001803f00aa 0xc10e802d00ce)))) (q (q (q (w 0xc2007c065007e 0x3c01f8003034e 0x862007c00302ee 0x3401f80710a5e) (w 0x3c038809d0006 0x238a00cc00d007e 0x64001803f0a7a 0x3401f800f00e2)) (q (w 0x664505400380b6 0x3e1da89d6801b 0x7f4015833d036d 0x7640dc81110152) (w 0xa622080288033 0x23aa015c31f0005 0xb601588e50032 0x18a2018c1b7002d))) (q (q (w 0xa14188802f0b7a 0x4440dc81d90042 0x100401588eb09fa 0xa84060402d805a) (w 0xd4444a800711a6 0xf41c6838b11aa 0x226452488610042 0x25420f88e7111e)) (q (w 0x23b4002801511e6 0x23d401687450cae 0x44400188e500ba 0xa447940058056) (w 0xac08880050506 0x140048222800b 0xac001802d0cae 0x1c0c023879a800b)))))) (q (q (q (q (q (w 0xf6c31b86350d6e 0xc18e8004800f 0x261da8a00800b 0x2762007c00f1395) (w 0x4443744029811a 0xc02e80da805b 0xac47288f3000a 0xbe0de8222800b)) (q (w 0x1600280030056 0x6cc4dd402b81c6 0x8ac1498007020a 0x28cc68a80ad046e) (w 0x1c9c3a9888f1642 0xec0888003002a 0x141b782470516 0x3450f8d150396))) (q (q (w 0x74015825f0576 0x40c002801b0006 0x61c00d89c4800f 0x5041368753111e) (w 0x1400e800d0496 0xac12f8727002a 0x279a00dc0070006 0xd600d80051552)) (q (w 0x37d4587814d1185 0x22644308035124e 0x26dc32b80dd0ea6 0x1e0c12f8727002a) (w 0x279c01589df000e 0xd600280030036 0x279c01a840101b5 0xc00387830036)))) (q (q (q (w 0x4c0de89d8800f 0x6e001802b000e 0x6c44478657030d 0x6f400780db0cae) (w 0x5400d801f001a 0xac00380130e4e 0x2aa400f400d8006 0x8a007c007000a)) (q (w 0x1406d814d161e 0x249c6fa8003002a 0x1d4c44c8861001e 0x4c12f8727002a) (w 0x3406e801f0056 0x36a007c003000e 0x277c00f800f0cae 0xc0038013001a))) (q (q (w 0x4441c940078056 0x374a006c9f503ea 0x6ac01d400f8aca 0x4e00380050056) (w 0xc015805d009d 0x1aca00dc007000a 0xc00d80250016 0x2e003802b000a)) (q (w 0x5841c1807b0019 0xc02e804f045e 0x3600380050056 0x3b2401d8167043d) (w 0x174005804f001a 0x1c00280030056 0x58404380128017 0x2e005800503ea))))) (q (q (q (q (w 0x174015807b0009 0x944fa8003000e 0x1428f85250a52 0xc7400180070016) (w 0x1602980038006 0x30a003c00302dd 0xc2b2806107f6 0x233c05a89348017)) (q (w 0xc181400d8006 0x6e0018abe8027 0xde2011c00306e1 0xc17540258006) (w 0xd600181168057 0xd6a01dc003070d 0xc1a0403d8006 0x1060018394807f))) (q (q (w 0x782023c003072d 0xc1e3404f8006 0x14e00183e480a3 0xfb202ac00307cd) (w 0xc1f940598006 0x17600183f680b7 0x10a2030c00306a5 0xc21540658006)) (q (w 0x1ae001843480cf 0x95a036c003086d 0xc07340718006 0x1d600181ba80e7) (w 0x5aa03bc00302c5 0xc01b40798006 0x10e0018042806f 0x43a000c0030001)))) (q (q (q (w 0xc13a407b8006 0x1fe001834880fb 0x70a040c0030241 0xc0d040838006) (w 0x1be001806e810b 0x9fa02bc00300ad 0xc0be40878006 0xe001825a8113)) (q (w 0x286a040c081002d 0x5a42a8408d81ca 0x1d842d5856b0986 0xa601489d4811f) (w 0x940388061002d 0x24601580870112 0x24e015806f13c5 0x5a04ac09113ae))) (q (q (w 0x21c04280830196 0xac01083128107 0x25e0028321010b 0x15403b4095812a) (w 0x1ec04040998106 0x1fc04380830026 0x16a40538a008027 0x4c06189350392)) (q (w 0x26426c8015006e 0x25403e8093000e 0x20c02a89f48027 0x286c009c0970026) (w 0x20632982b680f7 0x2049c09300f5 0x25602986410322 0xac03884e9020d))))))) (q (q (q (q (q (q (w 0x11425987ee80e3 0x7e4038821b1db2 0x1f400286410002 0x81414b828d00a6) (w 0x8c01a802b00c2 0x254003806700aa 0x4c4f2807b0126 0xfe708803e8027)) (q (w 0x5dc00940458026 0xac001810680cf 0x4c28e805b0a3a 0xe0338401000e) (w 0x280202dc09513ad 0xa7428b4067800e 0x177c13c84bf0e3e 0x324c101820501da))) (q (q (w 0xf401d805900e3 0x18243c180670056 0x6c03f806d032e 0x254003805b02ee) (w 0x16c04a8a0a80b7 0xd403b405b832e 0x13c0fc82e30716 0x16c002807d0042)) (q (w 0x8600980450006 0x1de029803d0255 0x1400889d7006a 0x114009800300b6) (w 0x146028807280f7 0x245407b80bb0406 0x4c00d806700e7 0x84001805b0186)))) (q (q (q (w 0x1ec022801302ee 0x1400880768043 0x16c0108011806a 0x8602280130006) (w 0x16c01080111415 0x11400981970006 0xf4038803a8007 0x1b4035802b012a)) (q (w 0x6c3c1818100fe 0x65c4f689eb0c12 0x338c4e5804502ee 0x8600380030026) (w 0x338c010801101c9 0x12c02280130006 0xbc47840038026 0x8603c8a1a8027))) (q (q (w 0x24cc1ae813902fd 0x359c0df85650716 0x7432080010086 0x13f40098021006a) (w 0x4e0018135000a 0x411481bf001d 0x27544e680db0c82 0x13f43c181bd003e)) (q (w 0xc09a85a10e96 0x212007c0070026 0x13a40294013800a 0x4e460e40018002) (w 0xe0c00686f300b2 0x282c189802706ba 0x6fc01580690b42 0x65c3ac804f0002))))) (q (q (q (q (w 0x3b452140018036 0x24d402c813917fe 0xc4c0df836d0706 0x18c505802b009e) (w 0x6c0cb84fd0002 0x4c0bb803f00d2 0x5dc20084fd009a 0x27d2000c003001e)) (q (w 0xc13789f30f4e 0x6f4001400d8002 0x6000800d1396 0x15a001c0070012) (w 0xb2004c025013a 0x2e52006c4b502ea 0x134c769806503b2 0x21c0378061002e))) (q (q (w 0x3e00380230056 0x2a5c61d87190061 0x14843378e6307de 0x3401986d0802f) (w 0x1e0c0ba83b10112 0x2006c001002e 0x1447840179812 0x404e8098803b)) (q (w 0x33542b980808043 0x245450583ad011e 0xc4d6893513ae 0x2c845ce8a2f150e) (w 0x1d4c448888f1132 0x8241da80910032 0xc00a87430e46 0x3a00ac001013a)))) (q (q (q (w 0x8400a808d006a 0x404e85d7002e 0x175c06e80010492 0xbd4001400f8002) (w 0x22a001c00f0002 0x340248105008e 0x21c08880830112 0x50c3278001013a)) (q (w 0xe6c0078003003a 0x42eb80dd0002 0x2600480008007 0x175c004805f003d) (w 0x6000800309fa 0x40418055143d 0xe403a40038082 0x2600088f513b2))) (q (q (w 0x363a78a6101dd 0x34002803711e1 0xc8400140098012 0x340988a1c801b) (w 0x44e380250012 0x3604e80028013 0x387a004c0410011 0x2401489d918c2)) (q (w 0xe402840098002 0x3e0208001004a 0xc6400ac05d0c59 0x1004007802913b2) (w 0x2600080070012 0xc8450e400f89b2 0x10400080030026 0x5a00cc197002f)))))) (q (q (w 0x25450f401b8036 0x2c039401d8002 0x28344fb801d0022 0x2400b81771406) (w 0x3c000801b0026 0xe00c80070006 0xc00b80070029 0x15ea000c0010206)) (w 0x5c002800109fa 0x5c197800f0036 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h28 h44 h62 h75 h81 h91 h96 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4146 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1818,(R Z2487 u128 128)⟩,⟨⟨Z184,Z3820,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),Z2689⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1334,(R Z2192 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z671,Z4044,Z671,Z671⟩,(R u96 Z1634 96),Z2365,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,Z1858,Z2589⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R Z2034 u56 56),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,(R u28 Z1414 28),Z2254,Z2946⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),Z2388,(R (R (R Z3288 u32 32) u56 56) u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z982 91),(R u101 Z1892 101),Z2636⟩,⟨⟨(R Z349 u69 69),Z3907,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1188,(R u57 Z2067 57),(R Z2830 u56 56)⟩,⟨⟨(R Z533 u27 27),Z3993,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1532,Z2270,(R u121 Z2982 121)⟩,⟨⟨Z778,Z4109,Z778,Z778⟩,Z1752,Z2421,Z3390⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,Z1027,(R u101 Z1934 101),Z2663⟩,⟨⟨(R u1 Z417 1),Z3928,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1227 120),(R Z2141 u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4025,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1573,(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z810,Z4127,Z810,Z810⟩,Z1782,(R Z2456 u44 44),Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3582,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z4151,Z899,Z899⟩,Z1837,(R Z2537 u81 81)⟩,⟨⟨Z188,Z3833,Z188,Z188⟩,(R u21 Z1086 21),(R u101 Z1996 101),Z2693⟩,⟨⟨Z486,Z3952,Z486,Z486⟩,(R Z1338 u92 92),Z2197,(R u57 Z2929 57)⟩,⟨⟨Z698,Z4049,Z698,Z698⟩,(R u96 (R Z1653 u92 92) 96),Z2370,Z3233⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),Z1866,Z2593⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,(R u21 Z1144 21),(R u120 Z2047 120),(R u120 Z2793 120)⟩,⟨⟨Z506,Z3972,Z506,Z506⟩,Z1470,Z2258,(R u57 Z2954 57)⟩,⟨⟨Z746,Z4097,Z746,Z746⟩,Z1723,Z2392,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,Z992,(R u101 Z1898 101),(R Z2644 u123 123)⟩,⟨⟨Z378,Z3912,Z378,Z378⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u120 Z2840 120)⟩,⟨⟨(R u28 Z573 28),Z4001,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u96 Z1538 96),Z2274,(R u57 Z3010 57)⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1757,Z2427,Z3417⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,(R Z1036 u92 92),(R u101 Z1938 101),Z2676⟩,⟨⟨(R u65 Z441 65),Z3932,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u27 27),Z2156,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,(R u96 Z1583 96),Z2333,(R u121 Z3138 121)⟩,⟨⟨(R u96 Z815 96),Z4132,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1796,(R Z2460 u44 44),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z4157,Z921,Z921⟩,(R Z1843 u44 44),Z2565⟩,⟨⟨Z261,Z3859,Z261,Z261⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z492,Z3956,Z492,Z492⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2219 u75 75) u123 123),(R u121 Z2934 121)⟩,⟨⟨Z710,Z4082,Z710,Z710⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2374,Z3237⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z967 91),Z1870,Z2615⟩,⟨⟨Z332,Z3896,Z332,Z332⟩,(R u85 Z1166 85),Z2052,Z2797⟩,⟨⟨Z511,Z3976,Z511,Z511⟩,(R u85 Z1488 85),Z2262,(R u121 Z2974 121)⟩,⟨⟨Z754,Z4101,Z754,Z754⟩,Z1728,Z2409,Z3326⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1003 28),(R u37 Z1906 37),Z2649⟩,⟨⟨Z402,Z3917,Z402,Z402⟩,(R u96 Z1219 96),(R u121 Z2102 121),Z2858⟩,⟨⟨Z602,(R Z4013 u62 62),Z602,Z602⟩,(R u96 Z1542 96),Z2299,(R u28 Z3070 28)⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,Z1762,Z2432,Z3427⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,(R Z1041 u92 92),(R u37 Z1959 37),(R u120 Z2680 120)⟩,⟨⟨Z463,Z3937,Z463,Z463⟩,(R u121 (R u91 Z1274 91) 121),Z2164,(R u57 Z2916 57)⟩,⟨⟨Z648,Z4036,Z648,Z648⟩,(R u96 Z1587 96),Z2344,Z3155⟩,⟨⟨(R u96 Z820 96),Z4136,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1800,Z2472,Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z925,Z4161,Z925,Z925⟩,Z1849,Z2580⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,(R u85 Z1110 85),Z2020,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z498,Z3961,Z498,Z498⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2250,(R u121 Z2942 121)⟩,⟨⟨Z720,Z4086,Z720,Z720⟩,(R u37 (R u1 Z1672 1) 37),Z2382,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),Z2620⟩,⟨⟨Z336,Z3901,Z336,Z336⟩,(R u85 Z1170 85),(R u120 Z2056 120),Z2823⟩,⟨⟨Z519,Z3981,Z519,Z519⟩,Z1517,Z2266,(R u121 Z2978 121)⟩,⟨⟨(R Z773 u75 75),Z4105,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1737,Z2415,Z3338⟩⟩,⟨⟨⟨Z148,Z3758,Z148,Z148⟩,Z1018,(R u37 Z1911 37),Z2656⟩,⟨⟨Z406,Z3922,Z406,Z406⟩,(R u120 (R u96 Z1223 96) 120),Z2117,(R u120 Z2892 120)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4021,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1546,(R u101 Z2311 101),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z805,Z4123,Z805,Z805⟩,Z1771,Z2437,Z3433⟩⟩,⟨⟨⟨Z179,Z3791,Z179,Z179⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u120 Z2684 120)⟩,⟨⟨Z474,Z3941,Z474,Z474⟩,Z1296,Z2168,(R u57 Z2921 57)⟩,⟨⟨(R Z666 u69 69),Z4040,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1596 91),Z2356,(R Z3206 u128 128)⟩,⟨⟨Z825,Z4141,Z825,Z825⟩,Z1811,(R Z2482 u128 128),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z4147,Z883,Z883⟩,Z1819,(R u57 Z2490 57)⟩,⟨⟨Z185,Z3822,Z185,Z185⟩,Z1076,(R u101 Z1987 101),(R u120 Z2690 120)⟩,⟨⟨Z479,Z3949,Z479,Z479⟩,(R Z1335 u92 92),(R Z2193 u44 44),(R u57 Z2926 57)⟩,⟨⟨Z681,Z4045,Z681,Z681⟩,(R u96 Z1635 96),Z2366,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),Z1859,Z2590⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),Z2042,(R u120 Z2790 120)⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2255,(R u57 Z2948 57)⟩,⟨⟨Z730,Z4092,Z730,Z730⟩,(R u101 (R u65 Z1703 65) 101),Z2389,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z985 u81 81),(R u101 Z1894 101),Z2639⟩,⟨⟨(R Z352 u69 69),Z3908,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R u57 Z2070 57),(R u120 Z2837 120)⟩,⟨⟨Z565,Z3995,Z565,Z565⟩,Z1533,Z2271,(R u57 Z3000 57)⟩,⟨⟨Z779,Z4111,Z779,Z779⟩,Z1753,Z2424,Z3399⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,Z1028,(R u101 Z1935 101),Z2667⟩,⟨⟨Z429,Z3929,Z429,Z429⟩,(R u120 (R u96 Z1228 96) 120),(R Z2143 u44 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4026,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1574 u27 27) u32 32),Z2325,(R u57 Z3118 57)⟩,⟨⟨(R u96 Z811 96),Z4128,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1785,(R Z2457 u44 44),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R Z4152 u62 62),Z901,Z901⟩,(R Z1839 u44 44),Z2541⟩,⟨⟨Z189,Z3835,Z189,Z189⟩,Z1102,(R u101 Z1997 101),Z2697⟩,⟨⟨Z488,Z3953,Z488,Z488⟩,Z1339,Z2201,(R u121 Z2931 121)⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2371,Z3234⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,Z1867,Z2594⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,(R u85 Z1156 85),Z2048,(R u120 Z2794 120)⟩,⟨⟨Z507,Z3973,Z507,Z507⟩,(R u85 Z1475 85),Z2259,(R u57 Z2955 57)⟩,⟨⟨Z747,Z4098,Z747,Z747⟩,Z1724,Z2398,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z994 28),(R u101 Z1901 101),(R Z2645 u123 123)⟩,⟨⟨Z397,Z3913,Z397,Z397⟩,(R u96 Z1216 96),(R u121 Z2093 121),(R u120 Z2841 120)⟩,⟨⟨(R u28 Z577 28),Z4003,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u96 Z1539 96),Z2275,(R u57 Z3011 57)⟩,⟨⟨Z786,Z4115,Z786,Z786⟩,Z1758,Z2428,Z3422⟩⟩,⟨⟨⟨Z172,Z3776,Z172,Z172⟩,(R Z1037 u92 92),(R u101 Z1939 101),Z2677⟩,⟨⟨(R Z455 u75 75),Z3933,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 (R u91 Z1265 91) 121),Z2157,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4031,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 (R u91 Z1584 91) 96),Z2336,(R u121 Z3143 121)⟩,⟨⟨Z816,Z4133,Z816,Z816⟩,Z1797,(R Z2461 u44 44),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z4158 u62 62),Z922,Z922⟩,(R Z1844 u44 44),Z2567⟩,⟨⟨Z262,Z3860,Z262,Z262⟩,(R u85 Z1107 85),Z2009,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z495,Z3958,Z495,Z495⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2220 u75 75) u123 123),(R u121 Z2939 121)⟩,⟨⟨Z712,Z4083,Z712,Z712⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2375,Z3253⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u37 Z1875 37),Z2616⟩,⟨⟨Z333,Z3897,Z333,Z333⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z2799⟩,⟨⟨Z513,Z3978,Z513,Z513⟩,Z1496,Z2263,(R u121 Z2975 121)⟩,⟨⟨Z760,Z4102,Z760,Z760⟩,Z1729,Z2411,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1006 28),(R u37 Z1907 37),Z2650⟩,⟨⟨Z403,Z3918,Z403,Z403⟩,Z1220,(R u121 Z2106 121),(R u120 Z2886 120)⟩,⟨⟨Z604,Z4015,Z604,Z604⟩,Z1543,(R u101 Z2304 101),(R Z3073 u44 44)⟩,⟨⟨Z795,Z4119,Z795,Z795⟩,Z1763,Z2433,Z3428⟩⟩,⟨⟨⟨Z176,Z3786,Z176,Z176⟩,(R u21 Z1045 21),(R u37 Z1961 37),Z2681⟩,⟨⟨Z469,(R Z3938 u62 62),Z469,Z469⟩,(R u121 (R u91 Z1277 91) 121),Z2165,(R u57 Z2917 57)⟩,⟨⟨Z651,Z4037,Z651,Z651⟩,(R u96 Z1588 96),Z2347,Z3192⟩,⟨⟨Z821,Z4138,Z821,Z821⟩,Z1801,Z2474,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z4165 u62 62),Z926,Z926⟩,Z1851,Z2583⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,(R u85 Z1111 85),Z2022,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z499,Z3963,Z499,Z499⟩,(R u28 Z1408 28),Z2251,(R u121 Z2943 121)⟩,⟨⟨Z721,Z4087,Z721,Z721⟩,(R u37 (R u1 Z1677 1) 37),Z2383,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,Z972,(R u101 Z1889 101),Z2624⟩,⟨⟨Z343,Z3904,Z343,Z343⟩,(R u85 Z1171 85),(R u120 Z2057 120),Z2824⟩,⟨⟨Z521,Z3983,Z521,Z521⟩,(R u96 Z1527 96),Z2267,(R u121 Z2979 121)⟩,⟨⟨(R Z775 u75 75),Z4106,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1749,Z2416,Z3339⟩⟩,⟨⟨⟨Z150,Z3759,Z150,Z150⟩,Z1019,(R u37 Z1913 37),Z2657⟩,⟨⟨(R u1 Z408 1),Z3923,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),(R Z2138 u44 44),(R u120 Z2897 120)⟩,⟨⟨(R Z613 u75 75),Z4022,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1551,(R u101 Z2313 101),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u96 Z806 96),Z4124,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1773,Z2439,Z3436⟩⟩,⟨⟨⟨Z181,Z3792,Z181,Z181⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u120 Z2685 120)⟩,⟨⟨Z475,Z3943,Z475,Z475⟩,(R u28 Z1302 28),Z2169,(R u57 Z2922 57)⟩,⟨⟨(R Z668 u69 69),Z4041,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1597 91),Z2358,(R Z3207 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4142,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1813,(R Z2484 u128 128),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z896,Z4148,Z896,Z896⟩,Z1824,Z2511⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u120 Z2691 120)⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,(R Z1336 u92 92),(R Z2194 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z694,Z4047,Z694,Z694⟩,(R u96 Z1640 96),Z2367,Z3220⟩⟩,⟨⟨⟨Z61,Z3656,Z61,Z61⟩,(R Z932 u81 81),Z1862,Z2591⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,(R u21 Z1133 21),(R u120 Z2043 120),(R u120 Z2791 120)⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2256,(R u57 Z2949 57)⟩,⟨⟨Z736,Z4093,Z736,Z736⟩,(R u101 (R u65 Z1704 65) 101),Z2390,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u101 Z1895 101),(R Z2641 u123 123)⟩,⟨⟨Z374,Z3909,Z374,Z374⟩,(R u96 Z1213 96),(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨Z566,Z3997,Z566,Z566⟩,Z1536,Z2272,(R u57 Z3001 57)⟩,⟨⟨Z781,(R Z4112 u62 62),Z781,Z781⟩,Z1754,Z2425,Z3410⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,Z1031,(R u101 Z1936 101),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z437 65),Z3930,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2152,(R u120 Z2908 120)⟩,⟨⟨Z619,Z4027,Z619,Z619⟩,(R u96 (R u91 Z1580 91) 96),Z2329,(R u121 Z3132 121)⟩,⟨⟨(R u96 Z813 96),Z4130,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1788,(R Z2458 u44 44),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z4153,Z903,Z903⟩,(R Z1840 u44 44),Z2562⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2700⟩,⟨⟨Z489,Z3954,Z489,Z489⟩,(R Z1340 u92 92),Z2207,(R u121 Z2932 121)⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2372,Z3235⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1868,Z2600⟩,⟨⟨(R Z323 u5 5),Z3892,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u120 Z2795 120)⟩,⟨⟨Z508,Z3974,Z508,Z508⟩,(R u85 Z1478 85),Z2260,(R u57 Z2956 57)⟩,⟨⟨Z748,(R Z4099 u62 62),Z748,Z748⟩,Z1726,Z2399,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z997 28),(R u101 (R Z1904 u69 69) 101),(R Z2646 u123 123)⟩,⟨⟨Z400,Z3915,Z400,Z400⟩,(R u120 (R u96 Z1217 96) 120),(R u121 Z2096 121),(R u120 Z2842 120)⟩,⟨⟨(R u28 Z579 28),Z4006,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u96 Z1540 96),Z2276,(R u57 Z3013 57)⟩,⟨⟨Z788,Z4116,Z788,Z788⟩,Z1760,Z2430,Z3424⟩⟩,⟨⟨⟨Z173,Z3780,Z173,Z173⟩,(R Z1039 u92 92),(R u101 Z1940 101),(R u120 Z2678 120)⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u121 Z1268 121),Z2161,(R u57 Z2914 57)⟩,⟨⟨Z645,(R Z4032 u62 62),Z645,Z645⟩,(R u96 (R u91 Z1585 91) 96),Z2340,(R u121 Z3144 121)⟩,⟨⟨(R u96 Z817 96),Z4134,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1798,Z2465,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z4159 u62 62),Z923,Z923⟩,Z1846,Z2571⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,(R u85 Z1108 85),Z2011,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z496,(R Z3959 u62 62),Z496,Z496⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2221 u75 75) u123 123),(R u121 Z2940 121)⟩,⟨⟨Z714,Z4084,Z714,Z714⟩,Z1659,Z2377,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u37 Z1878 37),Z2618⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,(R u85 Z1168 85),(R u120 Z2054 120),Z2804⟩,⟨⟨Z516,(R Z3979 u62 62),Z516,Z516⟩,Z1500,Z2264,(R u121 Z2976 121)⟩,⟨⟨(R Z771 u75 75),Z4103,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1732,Z2413,Z3328⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,Z1012,(R u37 Z1908 37),Z2651⟩,⟨⟨Z404,Z3919,Z404,Z404⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R u120 Z2888 120)⟩,⟨⟨Z606,Z4017,Z606,Z606⟩,Z1544,(R u101 Z2307 101),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R Z798 u32 32),Z4121,(R Z798 u32 32),(R Z798 u32 32)⟩,Z1765,Z2434,Z3430⟩⟩,⟨⟨⟨Z177,Z3787,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),Z2682⟩,⟨⟨Z471,Z3939,Z471,Z471⟩,Z1288,Z2166,(R u57 Z2919 57)⟩,⟨⟨Z654,Z4038,Z654,Z654⟩,(R u96 Z1589 96),(R Z2353 u62 62),Z3204⟩,⟨⟨(R u96 Z822 96),(R Z4139 u62 62),(R u96 Z822 96),(R u96 Z822 96)⟩,Z1808,Z2476,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4166,Z927,Z927⟩,Z1853,Z2586⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,(R u85 Z1112 85),Z2026,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z500,Z3964,Z500,Z500⟩,(R u28 Z1409 28),Z2252,(R u121 Z2944 121)⟩,⟨⟨Z722,Z4088,Z722,Z722⟩,(R u37 (R u1 Z1678 1) 37),Z2385,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,(R u91 Z979 91),(R u101 Z1890 101),Z2627⟩,⟨⟨Z345,Z3905,Z345,Z345⟩,Z1180,Z2059,Z2826⟩,⟨⟨Z525,Z3989,Z525,Z525⟩,(R u96 Z1529 96),Z2268,(R u121 Z2980 121)⟩,⟨⟨(R Z776 u75 75),Z4107,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1750,Z2418,Z3341⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,Z1021,(R u101 Z1932 101),Z2661⟩,⟨⟨(R u1 Z411 1),Z3926,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1225 96),(R Z2139 u44 44),(R u120 Z2898 120)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4023,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1553,(R u101 Z2316 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z808,Z4125,Z808,Z808⟩,Z1774,Z2444,Z3439⟩⟩,⟨⟨⟨Z182,Z3810,Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u120 Z2686 120)⟩,⟨⟨Z476,Z3944,Z476,Z476⟩,Z1313,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z4042,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1598 91),Z2361,(R Z3208 u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4143,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1814,(R Z2485 u128 128),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4149,Z898,Z898⟩,Z1831,(R u121 Z2516 121)⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u120 Z2692 120)⟩,⟨⟨Z484,Z3951,Z484,Z484⟩,(R Z1337 u92 92),(R Z2195 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z697,(R Z4048 u62 62),Z697,Z697⟩,(R u96 Z1646 96),Z2369,Z3232⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z933 u81 81),Z1865,Z2592⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R u120 Z2792 120)⟩,⟨⟨Z505,Z3971,Z505,Z505⟩,(R u21 Z1458 21),Z2257,(R u57 Z2950 57)⟩,⟨⟨Z741,Z4094,Z741,Z741⟩,Z1712,Z2391,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z991 28),(R u101 Z1896 101),(R Z2642 u123 123)⟩,⟨⟨Z376,Z3911,Z376,Z376⟩,Z1214,(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨(R u28 Z568 28),Z3999,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u96 Z1537 96),Z2273,(R u57 Z3002 57)⟩,⟨⟨Z782,Z4113,Z782,Z782⟩,Z1755,Z2426,Z3412⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,Z1034,(R u101 Z1937 101),Z2675⟩,⟨⟨(R u65 Z440 65),Z3931,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2154,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z621,Z4028,Z621,Z621⟩,(R u96 Z1582 96),Z2330,(R u121 Z3137 121)⟩,⟨⟨Z814,(R Z4131 u62 62),Z814,Z814⟩,Z1791,Z2459,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z4156,Z920,Z920⟩,(R Z1842 u44 44),Z2563⟩,⟨⟨Z258,Z3858,Z258,Z258⟩,(R u85 Z1104 85),(R u101 Z1999 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z491,Z3955,Z491,Z491⟩,(R u91 Z1378 91),(R Z2217 u123 123),(R u121 Z2933 121)⟩,⟨⟨Z707,Z4081,Z707,Z707⟩,(R (R u96 Z1656 96) u128 128),Z2373,Z3236⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z957 u27 27),Z1869,Z2613⟩,⟨⟨Z331,Z3895,Z331,Z331⟩,(R u85 Z1159 85),(R u120 Z2051 120),Z2796⟩,⟨⟨Z510,Z3975,Z510,Z510⟩,(R u85 Z1481 85),Z2261,(R u121 Z2973 121)⟩,⟨⟨Z749,(R Z4100 u62 62),Z749,Z749⟩,Z1727,Z2401,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1000 28),Z1905,Z2647⟩,⟨⟨Z401,(R Z3916 u62 62),Z401,Z401⟩,(R u120 Z1218 120),(R u121 Z2100 121),Z2850⟩,⟨⟨(R Z587 u44 44),Z4011,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u96 Z1541 96),(R u37 Z2294 37),Z3052⟩,⟨⟨Z790,Z4117,Z790,Z790⟩,Z1761,Z2431,Z3425⟩⟩,⟨⟨⟨Z174,Z3782,Z174,Z174⟩,(R Z1040 u92 92),Z1958,(R u120 Z2679 120)⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u121 Z1271 121),Z2163,(R u57 Z2915 57)⟩,⟨⟨Z647,Z4033,Z647,Z647⟩,(R u96 (R u91 Z1586 91) 96),Z2342,(R u121 Z3150 121)⟩,⟨⟨(R u96 Z819 96),Z4135,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1799,Z2468,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3635,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z924,Z4160,Z924,Z924⟩,Z1848,Z2579⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,(R u85 Z1109 85),Z2016,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z497,Z3960,Z497,Z497⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R Z2222 u75 75) u123 123),(R u121 Z2941 121)⟩,⟨⟨Z718,Z4085,Z718,Z718⟩,(R u37 (R u1 Z1666 1) 37),Z2379,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z970 91),(R u37 Z1879 37),Z2619⟩,⟨⟨Z335,Z3900,Z335,Z335⟩,(R u85 Z1169 85),Z2055,Z2806⟩,⟨⟨Z517,Z3980,Z517,Z517⟩,Z1506,Z2265,(R u121 Z2977 121)⟩,⟨⟨(R Z772 u75 75),Z4104,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1735,Z2414,Z3331⟩⟩,⟨⟨⟨Z146,Z3756,Z146,Z146⟩,Z1016,(R u37 Z1910 37),Z2655⟩,⟨⟨Z405,Z3920,Z405,Z405⟩,(R u96 Z1222 96),Z2112,(R u120 Z2889 120)⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,Z1545,(R u101 Z2310 101),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z804,(R Z4122 u62 62),Z804,Z804⟩,Z1770,Z2435,Z3432⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1970 37),Z2683⟩,⟨⟨Z472,Z3940,Z472,Z472⟩,(R u28 Z1291 28),Z2167,(R u57 Z2920 57)⟩,⟨⟨(R Z665 u69 69),Z4039,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1595,(R Z2354 u62 62),(R Z3205 u128 128)⟩,⟨⟨(R u96 Z823 96),Z4140,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1809,Z2479,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R Z4167 u62 62),Z928,Z928⟩,Z1855,Z2588⟩,⟨⟨(R Z295 u69 69),Z3868,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,Z2029,Z2753⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,(R u28 Z1410 28),Z2253,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z723,Z4089,Z723,Z723⟩,(R u101 (R u65 Z1692 65) 101),Z2387,Z3270⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z980 91),(R u101 Z1891 101),Z2630⟩,⟨⟨(R Z348 u69 69),Z3906,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1182,Z2064,(R Z2829 u56 56)⟩,⟨⟨Z530,Z3990,Z530,Z530⟩,(R u96 Z1530 96),Z2269,(R u121 Z2981 121)⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,Z1751,Z2420,Z3388⟩⟩,⟨⟨⟨Z153,Z3761,Z153,Z153⟩,Z1022,(R u101 Z1933 101),Z2662⟩,⟨⟨(R u1 Z414 1),Z3927,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 (R u96 Z1226 96) 120),(R Z2140 u44 44),(R u120 Z2901 120)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4024,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1569,(R u101 Z2317 101),Z3105⟩,⟨⟨(R u96 Z809 96),Z4126,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1775,Z2449,Z3446⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2687⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,Z1331,(R Z2191 u44 44),(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),Z4043,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1599,Z2362,Z3209⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4145,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1817,(R Z2486 u128 128),Z3534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
