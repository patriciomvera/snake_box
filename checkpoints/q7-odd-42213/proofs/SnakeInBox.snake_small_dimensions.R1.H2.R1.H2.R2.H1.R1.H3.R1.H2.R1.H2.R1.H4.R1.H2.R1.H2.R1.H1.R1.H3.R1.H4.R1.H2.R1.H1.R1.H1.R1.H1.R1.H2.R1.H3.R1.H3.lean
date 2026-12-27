import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2675612 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1581225) (lf 123710025097375) (lf 3277149)) (node (lf 47832446984211) (lf 1441187619047604256) (lf 132506789388489) (lf 98966515908636)) (node (lf 125906229502117) (lf 6241755205) (lf 1126035161941164210) (lf 126455112319016)) (node (lf 11879702695) (lf 1531274456545656852) (lf 3244321) (lf 126457259802696))) (node (node (lf 11074117765) (lf 35738221977645) (lf 1062977070778040516) (lf 3309933)) (node (lf 1286173) (lf 46734143692805) (lf 110016824868412175078228012) (lf 100066161770526)) (node (lf 6715398561535624495238) (lf 7449747535) (lf 25233924200) (lf 131953475846196)) (node (lf 35737416605737) (lf 15101239497) (lf 3309867) (lf 126458199326806))) (node (node (lf 86321394720901) (lf 106115557073053) (lf 9076870068535266394278) (lf 3449251)) (node (lf 122608365592731) (lf 127008023060679) (lf 132507192058063) (lf 12885426211)) (node (lf 15637815465) (lf 62127843434569) (lf 210014103650366) (lf 13087801408)) (node (lf 132503030833297) (lf 53332555816989) (lf 3473729) (lf 136354743648356))) (node (node (lf 97316511015053) (lf 4228341815) (lf 66527500738601) (lf 92368640737296)) (node (lf 1351843) (lf 13490512069) (lf 9445818464107210014928) (lf 16107044899)) (node (lf 11879686309) (lf 132506252353741) (lf 3293443) (lf 14362001475)) (node (lf 34638307581975) (lf 121510330736797) (lf 3244363) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 4228358203) (lf 1843297) (lf 3440993)) (node (lf 10256632915856606773254) (lf 17248559295) (lf 9150666052578913616040) (lf 109961632350236)) (node (lf 1368103) (lf 14027432133) (lf 991285) (lf 138549740404776)) (node (lf 12819226791) (lf 52232641372183) (lf 3211559) (lf 138551887888456))) (node (node (lf 1105927) (lf 33538661785629) (lf 1062977070777794724) (lf 3285391)) (node (lf 51129505521685) (lf 125908377215173) (lf 139104396091597) (lf 117658348077086)) (node (lf 57727649128487) (lf 14027448519) (lf 2072701) (lf 12214362166)) (node (lf 62126769446953) (lf 2040021) (lf 3522869) (lf 136353804124246))) (node (node (lf 112711552966797) (lf 139100905971885) (lf 9076870067985174806694) (lf 3187075)) (node (lf 122058542669966) (lf 127008023044231) (lf 1080995317913600174) (lf 13423108168)) (node (lf 1433773) (lf 62128917192781) (lf 141304224751809) (lf 123158187999296)) (node (lf 8855301943827497320616) (lf 68725987057693) (lf 3178821) (lf 131956831289446))) (node (node (lf 936845489248256140) (lf 106115691405471) (lf 62129453998121) (lf 109960827043856)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 16912449571)) (node (lf 11611185293) (lf 123709085524113) (lf 3449251) (lf 15301640259)) (node (lf 1396149973036613654) (lf 53332690034775) (lf 3391821) (lf 1396149973036613654)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 1585320401323032608) (lf 3539297)) (node (lf 87421711769747) (lf 565315) (lf 1958123) (lf 125354795368476)) (node (lf 56628540137479) (lf 14832738501) (lf 827477) (lf 13087703092)) (node (lf 16040583343) (lf 1540282755446259734) (lf 3424553) (lf 126458065109076))) (node (node (lf 11208351879) (lf 106115557187765) (lf 1612349146718330950) (lf 3441009)) (node (lf 121508719730829) (lf 8412634141899923931268) (lf 130307497500845) (lf 131951999451166)) (node (lf 10920940892388331929636) (lf 14966972615) (lf 1153060609606910172) (lf 123157516910646)) (node (lf 132503030849705) (lf 6376104027) (lf 3473719) (lf 15033262176))) (node (node (lf 96217938927759) (lf 1564735) (lf 62129454243881) (lf 3383707)) (node (lf 35736342732817) (lf 57729796874311) (lf 13577312605488510992464) (lf 14362632278)) (node (lf 1925307) (lf 62128917192721) (lf 141303956250849) (lf 15772155968)) (node (lf 12148170899) (lf 123709890977949) (lf 3375433) (lf 16108052592))) (node (node (lf 1543675923) (lf 864796144299327662) (lf 132506789404901) (lf 126453501706256)) (node (lf 55528088969221) (lf 1925325) (lf 2023635) (lf 105564391079976)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 3383707) (lf 16643981379)) (node (lf 1499317) (lf 53332690001951) (lf 3408215) (lf 1499317)))) (node (node (node (lf 4630585349) (lf 35738222026805) (lf 15504023779) (lf 3539303)) (node (lf 120407060603027) (lf 1728707) (lf 62129722662989) (lf 136349911810076)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 16577781975) (lf 123157382692916)) (node (lf 35737416622121) (lf 16711950551) (lf 3162411) (lf 136353669906516))) (node (node (lf 40134925950983) (lf 139100906021045) (lf 128108608413863) (lf 3539313)) (node (lf 990895282651873420) (lf 47833655336967) (lf 7584211023) (lf 11275624488)) (node (lf 11342766245) (lf 14966972559) (lf 1153060608667254972) (lf 131953610063926)) (node (lf 97318390276241) (lf 9224371956933029675162) (lf 3277117) (lf 138553498501216))) (node (node (lf 113810124955783) (lf 35738356211743) (lf 66528037642341) (lf 3506559)) (node (lf 10625612834976808796176) (lf 12101532526851584983048) (lf 141303419363565) (lf 15302156388)) (node (lf 7315267629) (lf 123709085573265) (lf 3187075) (lf 13422362691)) (node (lf 1387141674136010772) (lf 139103322218709) (lf 3490121) (lf 16913358972))) (node (node (lf 46731190509573) (lf 35738356162593) (lf 136905372803303) (lf 138548129792016)) (node (lf 95119098552453) (lf 1794243) (lf 2056371) (lf 116559507521576)) (node (lf 4228259887) (lf 14430134419) (lf 3178773) (lf 116561655005256)) (node (lf 1581237) (lf 6376054863) (lf 3539287) (lf 1581237))))) (node (node (node (node (lf 1106053) (lf 2040001) (lf 122610245099679) (lf 3318163)) (node (lf 47830836371463) (lf 1441187618913386528) (lf 132506789388457) (lf 100066027552796)) (node (lf 125906229436549) (lf 7315628109) (lf 1024121) (lf 15771959336)) (node (lf 12819243183) (lf 14832804037) (lf 3178789) (lf 15772221512))) (node (node (lf 13221601413) (lf 35738221977629) (lf 1062977070778040484) (lf 3342701)) (node (lf 33537319477275) (lf 55530236715013) (lf 139104396091621) (lf 105563719991326)) (node (lf 8486322024707362447522) (lf 7449731143) (lf 17249018089) (lf 136351522422836)) (node (lf 62125695672361) (lf 16711950549) (lf 3326251) (lf 14362173526))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 8781695141208057757862) (lf 3473785)) (node (lf 104464276209806) (lf 127008023109831) (lf 132507192058031) (lf 12886237248)) (node (lf 1044931881915957412) (lf 62128917192783) (lf 210014103650366) (lf 109964048269376)) (node (lf 132503030800529) (lf 53332555767837) (lf 3506497) (lf 138553766936676))) (node (node (lf 96766755192972) (lf 4228341791) (lf 57731139051561) (lf 98965710602256)) (node (lf 1368227) (lf 14027399365) (lf 9445818464107210014896) (lf 16107462768)) (node (lf 12685025453) (lf 123709085556881) (lf 3326211) (lf 14362894422)) (node (lf 170428463505446) (lf 139103053717661) (lf 3260747) (lf 170428463505446)))) (node (node (node (lf 1335431) (lf 4094124059) (lf 1585320401457348688) (lf 3473761)) (node (lf 1269787) (lf 12953559217) (lf 893035) (lf 116558702215196)) (node (lf 30239724216359) (lf 14832771277) (lf 1024101) (lf 100067638165556)) (node (lf 11745419407) (lf 188022797295686) (lf 3309863) (lf 117661971955796))) (node (node (lf 2617434119) (lf 68723570810925) (lf 1892455) (lf 3309935)) (node (lf 51131384602653) (lf 125908377247941) (lf 139104396091565) (lf 123155906297886)) (node (lf 26940786647049) (lf 14966989007) (lf 68726792364093) (lf 109963377180726)) (node (lf 62125695639569) (lf 1843401) (lf 3359031) (lf 138552827412566))) (node (node (lf 918828891648401540) (lf 139100905971869) (lf 1908841) (lf 3219847)) (node (lf 35736342749213) (lf 7896134315035445444742) (lf 1974385) (lf 14227767331)) (node (lf 1925293) (lf 62128917192777) (lf 141304224686305) (lf 125357211287616)) (node (lf 8855301943827497320592) (lf 105181121531399715726917660) (lf 3162439) (lf 136354877866086))) (node (node (lf 114361021636750) (lf 106115691307167) (lf 66527500509225) (lf 116557896908816)) (node (lf 55528357437477) (lf 1695949) (lf 9445818463007429755056) (lf 16912769148)) (node (lf 15906218149) (lf 132505178546321) (lf 3482023) (lf 15302418532)) (node (lf 1107989974220161190) (lf 6510338139) (lf 3359055) (lf 1107989974220161190)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 15101321425) (lf 3359079)) (node (lf 102815008792731) (lf 581699) (lf 1925347) (lf 126454307012636)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 827445) (lf 109963242962996)) (node (lf 16040452239) (lf 1108007568553951430) (lf 3457321) (lf 14227955796))) (node (node (lf 13355835527) (lf 106115557187741) (lf 1612349146718330918) (lf 3457393)) (node (lf 103364630364300) (lf 1630279) (lf 8855504637150434525356) (lf 136350046027806)) (node (lf 10920940888539839889416) (lf 16040714439) (lf 1153060609606910140) (lf 125356540198966)) (node (lf 106114751783057) (lf 6241869851) (lf 3506487) (lf 15772418144))) (node (node (lf 113810124972175) (lf 35738356244535) (lf 66527500755017) (lf 3408255)) (node (lf 53328528777233) (lf 44535120453641) (lf 13577312605488510992432) (lf 15033172003)) (node (lf 1053944579064430754) (lf 132505178595529) (lf 1157563659344150720) (lf 131954281152576)) (node (lf 12550856883) (lf 139103053766869) (lf 3408201) (lf 16643981419))) (node (node (lf 1234000593027235859) (lf 1581121) (lf 136904835916005) (lf 15771762704)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 2023603) (lf 11274838056)) (node (lf 8707709976289488437388) (lf 14430150867) (lf 3522833) (lf 16644595832)) (node (lf 1581239) (lf 6510338127) (lf 3424599) (lf 1581239)))) (node (node (node (lf 2483200005) (lf 35738222026781) (lf 1876069) (lf 3178857)) (node (lf 120409073901723) (lf 1613893) (lf 62129722662957) (lf 138548935098396)) (node (lf 127005875364007) (lf 1695823) (lf 16577781943) (lf 125356405981236)) (node (lf 62125695688745) (lf 1843415) (lf 3195179) (lf 138552693194836))) (node (node (lf 40134925950981) (lf 139100906021021) (lf 127008828350631) (lf 3252619)) (node (lf 120958896808076) (lf 56630687883271) (lf 7584210991) (lf 12080021539)) (node (lf 11879653543) (lf 16040714383) (lf 25636487262) (lf 136351656640566)) (node (lf 132503030833321) (lf 1810525) (lf 3350935) (lf 15301697636))) (node (node (lf 113811198828687) (lf 4362592311) (lf 62129454227529) (lf 3539327)) (node (lf 10625756950164884652048) (lf 12101532530700077023240) (lf 141303419363537) (lf 15435874339)) (node (lf 4094009381) (lf 132505178595473) (lf 3195139) (lf 13423370312)) (node (lf 12685058213) (lf 139103322218701) (lf 3539273) (lf 136355548954736))) (node (node (lf 10182836931262867980292) (lf 35738221944865) (lf 132506789404873) (lf 86871887822876)) (node (lf 125905692598437) (lf 1925339) (lf 1859795) (lf 117659019165736)) (node (lf 7449485359) (lf 14698569875) (lf 3211543) (lf 117661166649416)) (node (lf 16711688373) (lf 6376054815) (lf 3359067) (lf 16711688373))))) (node (node (node (node (lf 1335429) (lf 2039977) (lf 122609976598687) (lf 3375457)) (node (lf 47832447049751) (lf 12953575613) (lf 128108474212521) (lf 105563585773596)) (node (lf 6641602578041397330052) (lf 6241755149) (lf 991333) (lf 131952670539816)) (node (lf 11879702671) (lf 120960574963908) (lf 3227941) (lf 131954818023496))) (node (node (lf 13221798021) (lf 68723839311925) (lf 1044961022799544484) (lf 3211631)) (node (lf 51129505521691) (lf 97926681115943859833552900) (lf 132507057823949) (lf 109961766567966)) (node (lf 1384489) (lf 5302181903) (lf 16980599003) (lf 138550545711156)) (node (lf 62126769446957) (lf 1843413) (lf 3440941) (lf 15772336214))) (node (node (lf 112710479126669) (lf 139101174472861) (lf 9076843046387410583718) (lf 3506553)) (node (lf 122056462254222) (lf 118211393151111) (lf 132507191861423) (lf 1597603)) (node (lf 385069) (lf 53331750395977) (lf 141304224751857) (lf 116561118134336)) (node (lf 132504104607889) (lf 68725987057741) (lf 3522881) (lf 15435915366))) (node (node (lf 114358941237388) (lf 4228309039) (lf 66528037642313) (lf 100065222246416)) (node (lf 1859747) (lf 647245) (lf 8892402629997261095088) (lf 16643981347)) (node (lf 15906250925) (lf 132505178579089) (lf 3350935) (lf 15033172035)) (node (lf 170428463505430) (lf 139103053652125) (lf 3293515) (lf 170428463505430)))) (node (node (node (lf 1597575) (lf 1414164371881811994) (lf 1585320401457348640) (lf 3490145)) (node (lf 50029725442067) (lf 17248559281) (lf 909419) (lf 117658213859356)) (node (lf 30239321546759) (lf 15906513101) (lf 1024085) (lf 105565196386356)) (node (lf 16040452263) (lf 188022797295638) (lf 3326247) (lf 123159530176596))) (node (node (lf 4764917767) (lf 95509714830349899919622172) (lf 61029942616135) (lf 3342703)) (node (lf 33537050976269) (lf 125908377182341) (lf 139104127590605) (lf 126454441230366)) (node (lf 57727649128457) (lf 16040730831) (lf 141304224768189) (lf 116560447045686)) (node (lf 62126769446929) (lf 2040033) (lf 3408183) (lf 125359358771296))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 66527500755045) (lf 3416479)) (node (lf 53328528793629) (lf 1646665) (lf 62129856946257) (lf 14228414548)) (node (lf 1532079) (lf 53331750363153) (lf 141304224686273) (lf 126456722931776)) (node (lf 12282405043) (lf 105181121517887267174711324) (lf 3227975) (lf 138553901154406))) (node (node (lf 114361021636748) (lf 105015911309471) (lf 108807751488355205487820872) (lf 117657408552976)) (node (lf 29139809902597) (lf 1679555) (lf 2056439) (lf 98967321215016)) (node (lf 12684992653) (lf 132506252353681) (lf 3514795) (lf 15435874371)) (node (lf 12953510069) (lf 53332690001999) (lf 3391829) (lf 12953510069)))) (node (node (node (lf 1089541) (lf 9224227824150620029082) (lf 17248821457) (lf 3424615)) (node (lf 120407194837147) (lf 1614019) (lf 2056427) (lf 15771861020)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 696373) (lf 116560312827956)) (node (lf 8781505959783715618958) (lf 16711868629) (lf 3506473) (lf 15772319828))) (node (node (lf 13356032135) (lf 139101174472891) (lf 1612345848116068390) (lf 3482023)) (node (lf 120956816408716) (lf 47834058006599) (lf 1957999) (lf 138549069316126)) (node (lf 10920940892388331929608) (lf 13893165199) (lf 1153060609606779068) (lf 126456051843126)) (node (lf 132504104607919) (lf 1558297154291458074) (lf 3522871) (lf 131956428636256))) (node (node (lf 113811198713999) (lf 4362592315) (lf 66527500754985) (lf 3441023)) (node (lf 53330676293661) (lf 12101532530700077023300) (lf 13577312605488242360368) (lf 15033720928)) (node (lf 1417261) (lf 114912858284177) (lf 1157561459784024256) (lf 136352327729216)) (node (lf 12282388627) (lf 121510733455517) (lf 3424585) (lf 16644923512))) (node (node (lf 115460667555987) (lf 35738356260913) (lf 128108608659657) (lf 131951059927056)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 2056419) (lf 13087604776)) (node (lf 1433647) (lf 14698586323) (lf 3391763) (lf 16912449603)) (node (lf 1499305) (lf 6510338079) (lf 3473751) (lf 1499305)))) (node (node (node (lf 4630683653) (lf 33539064504349) (lf 130307766132901) (lf 3342697)) (node (lf 981886983818403986) (lf 46734412161093) (lf 62129722466349) (lf 92369580261406)) (node (lf 127005338427527) (lf 5436465223) (lf 16577650871) (lf 126455917625396)) (node (lf 35737416622097) (lf 1761481) (lf 3244331) (lf 123159664394326))) (node (node (lf 40134926016521) (lf 106115557138605) (lf 131407143297191) (lf 3375481)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 7449927759) (lf 12080930868)) (node (lf 11879653541) (lf 1712209) (lf 25636487230) (lf 138550679928886)) (node (lf 106114751766673) (lf 53332555817045) (lf 3375425) (lf 15772450916))) (node (node (lf 1187857) (lf 4362592303) (lf 62129454227497) (lf 85771570872336)) (node (lf 303139) (lf 12101532530700077006856) (lf 141303419314385) (lf 15436374118)) (node (lf 7315365933) (lf 132505178579145) (lf 3227907) (lf 14227767363)) (node (lf 103366241173668) (lf 139103322218653) (lf 3162443) (lf 138554572243056))) (node (node (lf 10182981046450943836164) (lf 1441187619047702576) (lf 136904835915945) (lf 10940022812)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 1859763) (lf 123156577386536)) (node (lf 7449468967) (lf 1744981) (lf 3277083) (lf 123158724870216)) (node (lf 1482921) (lf 123710025195679) (lf 3391835) (lf 1482921))))) (node (node (node (node (lf 1597573) (lf 1116998272919437480) (lf 1008928926708973774) (lf 3408225)) (node (lf 47832446984199) (lf 12953575601) (lf 9150666052579047833768) (lf 13087506460)) (node (lf 8412490009117514285188) (lf 100344827939109294114897932) (lf 991317) (lf 136350717116456)) (node (lf 16040468655) (lf 1761367) (lf 3309861) (lf 136352864600136))) (node (node (lf 107763146522757) (lf 35738221912093) (lf 1062975421309026468) (lf 3244399)) (node (lf 33537319477269) (lf 125907840344261) (lf 132507057823917) (lf 116558836432926)) (node (lf 26940786663433) (lf 100949364644900102929432590) (lf 16980598971) (lf 105565330604086)) (node (lf 35737416572945) (lf 1745097) (lf 3375413) (lf 131955757547606))) (node (node (lf 95118293049477) (lf 103915996946589) (lf 9076870068535266164902) (lf 3539321)) (node (lf 122058542669978) (lf 127007486173319) (lf 131407143362735) (lf 13422362659)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 141304224751841) (lf 117660629778496)) (node (lf 7084346957107568115856) (lf 53332555702301) (lf 3547567) (lf 15772467302))) (node (node (lf 936845489248256140) (lf 4228309023) (lf 66528037642281) (lf 105562780467216)) (node (lf 1351717) (lf 745551) (lf 9445818464107209818288) (lf 16644333688)) (node (lf 12684992677) (lf 132506252353737) (lf 3416479) (lf 15033983072)) (node (lf 170427993604118) (lf 1826911) (lf 3342667) (lf 170427993604118)))) (node (node (node (lf 1335443) (lf 12819341499) (lf 1585320401457250336) (lf 3514795)) (node (lf 10404369013426501156891) (lf 1153027620231151792) (lf 1941739) (lf 123155772080156)) (node (lf 56628540153895) (lf 14027432077) (lf 1024053) (lf 12080144436)) (node (lf 12819226767) (lf 188022327394326) (lf 3375401) (lf 125358553464916))) (node (node (lf 4765048839) (lf 95509714816837451367415836) (lf 61029808136231) (lf 3375473)) (node (lf 103914386186381) (lf 7822338331541218279556) (lf 139104127590573) (lf 15771877406)) (node (lf 10920688686960707141640) (lf 14027448463) (lf 141304224653533) (lf 117659958689846)) (node (lf 97318524493969) (lf 2040009) (lf 3424567) (lf 126458870415456))) (node (node (lf 87420906365063) (lf 9298023808194401697964) (lf 66528037642343) (lf 3359103)) (node (lf 53330676293663) (lf 40136939708425) (lf 62129856716849) (lf 14362001443)) (node (lf 1925295) (lf 62127843385361) (lf 141304224555201) (lf 12885778496)) (node (lf 12550840499) (lf 139103322218715) (lf 3293511) (lf 16107044971))) (node (node (lf 1204243) (lf 105015642808479) (lf 108807751488355205487820840) (lf 123154966773776)) (node (lf 55528894308389) (lf 1794253) (lf 2023651) (lf 100066832859176)) (node (lf 15906349229) (lf 8855446076609906966728) (lf 3547567) (lf 16107044931)) (node (lf 12282405033) (lf 6510338135) (lf 3359063) (lf 12282405033)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 1153045214564942032) (lf 3457383)) (node (lf 102814874558611) (lf 1630403) (lf 1941613) (lf 131951865233436)) (node (lf 127005338443943) (lf 15906480269) (lf 16712130791) (lf 117659824472116)) (node (lf 1450033) (lf 1761493) (lf 3522857) (lf 131955623329876))) (node (node (lf 108862792384647) (lf 103916399665309) (lf 13208364209916567142438) (lf 3506545)) (node (lf 120958896808090) (lf 56630687899719) (lf 7584211047) (lf 11274616867)) (node (lf 10920940892388331913224) (lf 16040845519) (lf 1139548160517701820) (lf 15772074038)) (node (lf 132503030849681) (lf 14967070875) (lf 3391803) (lf 136354475212896))) (node (node (lf 96217938911367) (lf 35738356211759) (lf 57731273269289) (lf 3473791)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 13577312604388730732592) (lf 15301640227)) (node (lf 4094042157) (lf 132506252353743) (lf 3162371) (lf 138551351017536)) (node (lf 1482805) (lf 139103053766813) (lf 3457353) (lf 16912449643))) (node (node (lf 46731190509587) (lf 35738356260897) (lf 128108608659625) (lf 136349106503696)) (node (lf 99517413531813) (lf 1925327) (lf 2056403) (lf 109962437656616)) (node (lf 3288719399) (lf 14295916691) (lf 3490067) (lf 16913031292)) (node (lf 2039991) (lf 6376087639) (lf 3490135) (lf 2039991)))) (node (node (node (lf 4630814725) (lf 68723570860085) (lf 130307497435301) (lf 3178861)) (node (lf 981886983952621714) (lf 55531042054213) (lf 110016824881924623630630956) (lf 98966650126366)) (node (lf 127005875298439) (lf 6376005711) (lf 2039929) (lf 15772057652)) (node (lf 62126769446959) (lf 2040023) (lf 3260715) (lf 125358687682646))) (node (node (lf 1155085) (lf 139101174472885) (lf 9076870068535266394310) (lf 3424633)) (node (lf 34636831121431) (lf 127007486189767) (lf 110620845065368920025317422) (lf 12214255651)) (node (lf 15637749925) (lf 53331750412361) (lf 25636356158) (lf 12885450816)) (node (lf 132504104607917) (lf 68725987057755) (lf 3440961) (lf 131956697071716))) (node (node (lf 82209907429036952849055752) (lf 4362592287) (lf 66527500738633) (lf 86871082516496)) (node (lf 319523) (lf 114912455614661) (lf 141303419314353) (lf 1925283)) (node (lf 90673421238059478307602444) (lf 114912724066449) (lf 3252619) (lf 14228676692)) (node (lf 1499191) (lf 139103053717709) (lf 3195211) (lf 138555109113976))) (node (node (lf 47830836371475) (lf 1441187619047702560) (lf 136905372803301) (lf 92369446043676)) (node (lf 99517413499013) (lf 6241787981) (lf 1728691) (lf 125355600674856)) (node (lf 7449600047) (lf 6241820741) (lf 3211553) (lf 125357748158536)) (node (lf 2039989) (lf 123710025162911) (lf 3440987) (lf 2039989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3223f0c2b70715 0x5340c1809f0802 0x1f8e18a804a813f 0x10d23f2c6510bdd) (w 0xe442fa856b0c2e 0x15ae15b8457021e 0x78a30bc6510b55 0x51c132c2650216)) (q (w 0x157c2c1859d01e6 0x42ab855d0ab2 0x1f9e25b853c8b07 0x17cc2b486550a7d) (w 0x1fa604281e48ad3 0x2ca3f5c6510c9d 0x15a41c647ed8122 0x1fc604283fb0fdf))) (q (q (w 0x1fce3aa82050de1 0x1fd62b8864f0a81 0x1c8439284a30e35 0x1e6c251878e8fef) (w 0x7e437847f98f2e 0x9ac0a947fb83fa 0xeb43be47fd84d2 0xeac3c347ff875e)) (q (w 0x1c523ffc7ff0f6e 0x1fca400c713074e 0x80438348038406 0x18123f9c7f31006) (w 0x201e32788058ca2 0x7fc3834809881e 0x14fa406c1fd1017 0x16f4407c5710c9e)))) (q (q (q (w 0x1df41d3878c9023 0xeac1d287789027 0x19342f648139026 0xaa42518420902b) (w 0x1d0c1d38744902f 0x1bc40fa87269033 0x7cc10086ee9037 0x20142f7481b9036)) (q (w 0x181240ec38b100b 0x183c30647f58fea 0x103c410c5c3103f 0x20962b686589047) (w 0x203437682050e45 0x209e4118282901b 0x3dc07e87bd02a5 0xe9c39640f781c2))) (q (q (w 0x96c29f48298e56 0x15c42de82809057 0x15ec044482d8c9e 0x15ee30b85bc8113) (w 0x20be38983af0e45 0x14e2418c6510c5d 0x13e429948338946 0x1c3410086ec906b)) (q (w 0x180c2f247fb8ff6 0x20de0a382e90b42 0x168a192c3250715 0x14d22d1c1470aca) (w 0x149c0a948398496 0x20f641182809077 0x1c2a41fc4b70a81 0x1bba420c6ed03ea))))) (q (q (q (q (w 0x21040fe884383e2 0x1834412882a9083 0x1b9c3b980128c1b 0xf9425485388ee7) (w 0xe741d787a88953 0x21164168540904b 0x18fa416c82d0a7d 0x211e2df863f8c82)) (q (w 0x1382309c6510c25 0x42401b48498946 0x16862d081469097 0x14f4327c8310c9d) (w 0xdec04c83b89063 0x15c42f7838c8133 0xfbc20786050773 0xb0c15f877a909b))) (q (q (w 0x15ee2bd827e909f 0x1c52428c25b04fd 0x7fc385485383fe 0x7dc396485583ee) (w 0x216612d81e290af 0x15ee12d857b03c5 0x216e2c886410b7d 0xcc442ec3b7080d)) (q (w 0x109242fc0c90186 0xfbc1c548618552 0x21962b885ef10c7 0x16cc2b685f70715) (w 0x15b612d83ef03c6 0x19542f9c6410be5 0x33c12f828090cf 0x15c42f7838a90d3)))) (q (q (q (w 0x21b632085d490d7 0x21be20782db0c12 0x16be32a86410b5d 0x21ce29f887183c6) (w 0x164243ac24902a5 0x4c431885918c82 0x109424b80e709ae 0x8e443a48778842)) (q (w 0xb5443585d090eb 0x21ee256842090f3 0x8ee11d824d02a5 0x9c243ec8070a7d) (w 0x21fe06480c50426 0x1d22b1c5650ac5 0x183c2fb456583a2 0x14fa440c5b30bef))) (q (q (w 0x3bc098488384a2 0x96c439445d88ba 0x221e410827e910b 0x20742064889881a) (w 0x60409d8120903b 0x223644081e69117 0x1654447c60f0bb1 0xd2c09a82db1123)) (q (w 0x103a449c1a908d2 0x1574000489586a2 0x24c063455d8abe 0xfbc1fa86a88abf) (w 0x22662d1862c912f 0x16d22cbc56f0b2d 0x45c0a945b58ade 0xd2c23482da9137)))))) (q (q (q (q (q (w 0x2e604980b8913b 0xb522b7c56f0b51 0x16740a345a98696 0x17862f082e88b3b) (w 0x54a118c23102a5 0x18ca123c247046e 0x227e30586338c6a 0x116c16a48a189ae)) (q (w 0x117214fc34b053e 0x1454376445b8352 0x144428a871a88bb 0x175e31a85d69147) (w 0x2ea2bdc2170af5 0x17b41c048a58082 0x12bc21145678ace 0x15642ab80008bdb))) (q (q (w 0x156628a87248aaf 0x1d5a453c88d071d 0x18d42c948a984b6 0x22b61e1840c9157) (w 0x222a40ec3ef1039 0x95444c488b81c6 0x14ec29f817f097e 0x22be1a587a69133)) (q (w 0x79a458c56d0df5 0x2da2b8c5710b56 0x22bc42748b38122 0x2014207484f8586) (w 0xfd429f48058722 0x24403a48af84be 0x7561bb81d5116b 0x80c38b856d0e19)))) (q (q (q (w 0xe7c45bc85503fe 0xdba45cc2b30212 0x22ee0358063061e 0x176442c829f0e55) (w 0x165431a860f0b62 0x163a14fc45b0b26 0x164e2d5845b8ca2 0x1ce22cac8b10ddd)) (q (w 0x19922d5c7a70ada 0x1cac449803d00d6 0x8c15745d98ada 0x19b43cf806710ee) (w 0xea43c5803d053e 0x1dec427889308d2 0xacc2d581a90bb2 0xcd419482eb052e))) (q (q (w 0x19c2a284e880cf 0x81409085950302 0x10e415980e30212 0x7dc45c843d0876) (w 0xa5c1cf82cb0652 0x99c3f84067806a 0x1c9c06486a3053f 0x4840c482030e8e)) (q (w 0xcd419880e3024a 0x200c01a82970596 0xe7c0fb851f00ce 0xbae04a80b680cf) (w 0x1eaa033c3af00cd 0x80c3ab856d073e 0x19c39e82b30212 0x93a033c50f03ee))))) (q (q (q (q (w 0x69c14142118422 0x7a4440838e849f 0xacc08488b683d3 0x8c2033c39f00ce) (w 0x193c2694231847a 0x12ec0cd823d8a76 0x10ee44882d88873 0x10f61fd825f0a7d)) (q (w 0x1aa2cac34f05b5 0x12dc29d45ab80a2 0x18d632784d48bb3 0x17ba2a1c8670a85) (w 0x1f64118445b88b6 0x9040a94231847e 0xccc26442338466 0xcce32086308483))) (q (q (w 0x134a2f7c62f09a9 0xccc2ea4665896e 0xf41a782dd09ae 0x65602881948667) (w 0xe322eac0930429 0x24c05b47f190ce 0x11ac22a87809007 0x140c283879a909f)) (q (w 0x2206251853290ef 0x1e42458c5330fb1 0xb7245bc797096e 0x158c00048b9869e) (w 0x22f628687988ac7 0x1efa45fc03d05b9 0x7a2460c46708c2 0x14406448c3856e)))) (q (q (q (w 0x6a40d38674918b 0x17162e385c48ceb 0x10d2463c0210175 0x1fc421e48c9856e) (w 0x190430a47f187f6 0x90c11a81528c2b 0x165601e85948c83 0x232e23584670f09)) (q (w 0x41a466c4f5084d 0x1f8a467c02102d2 0x38446747e38046 0x48e0718122919f) (w 0xaba14bc2970595 0xa5415842af852a 0x48607181208563 0x12ca165c4910991))) (q (q (w 0x38408344b3891e 0x4160708104820f 0x1282120c4910481 0x122c24f44a18916) (w 0x45606f8114893f 0xa92089c0df0225 0xa4c15e42a58522 0x12fe24684be857b)) (q (w 0x3d2079c0dd01e5 0xfe419240f581ba 0xcce0d58332864b 0x160a04fc185013d) (w 0x1584000418581ba 0x62ad80008993 0x1ca2adc57500e5 0x16640a340738aee))))))) (q (q (q (q (q (q (w 0x15d62cd81468ac3 0x57a0a3c59f028d 0x16dc106415f8b4a 0x15de2ee82e8841b) (w 0xba22c1c5df05d1 0x179417445998bc6 0xba62f382e88b37 0xc9a183c5e9060d)) (q (w 0x17ec1da43278bd6 0x16962fe83b48b3f 0xc9a1dac5ff0769 0x19442cf43278ca2) (w 0x156e326855a8b3f 0xc1a106c64d0419 0x19342d243078c9a 0x1ce30780728b4b))) (q (q (w 0x172a2b9c5c70ae5 0x19242b045b78c92 0x15de32485768ac3 0x15d2000c64b0001) (w 0x192c2c145758c96 0x161631d85848b07 0x51a2e3c63b0b99 0x18a42cc41478c52)) (q (w 0x172e30185ce8b33 0x166a264c6030991 0x16ec2c6459b8c06 0xbce17980128b1b) (w 0x4a14cc2990025 0xbb40094295852a 0xbe617c801285db 0x4a2ddc6f50025)))) (q (q (q (w 0x1d6c00945cd8ed6 0x17763af80128b9f 0x4a2efc7410025 0x1d8c00945e38eee) (w 0x179e3b380128bcb 0x4a2f4c7110025 0x4417e40138d0e 0x17ae36282fc8023)) (q (w 0xbf2003c00705f9 0x1b7c2f5400d801a 0x16ee35c85ba85fb 0x173a2e6c6d90b99) (w 0x1b342ee45cf8d92 0x177e36185de8bbb 0x17922f1c6eb0bc5 0x1b542f345e58da2))) (q (q (w 0x17a635e85e88bcf 0xcca009c67d0025 0x2404f433388d2 0x11ac230877e813f) (w 0x3400887728bd7 0x1fa22fdc7d5000e 0x211c13f425984b2 0x141c282878e8bfb)) (q (w 0x1c4c15b871c8bff 0x1c8425b871c8c07 0x1414284871a8c1f 0x112425a853c8c53) (w 0x63c031463b89ea 0xd2c16e46498306 0x14d40b2883a8c97 0x9cc2aa41658a72))))) (q (q (q (q (w 0x6f40d981528c9b 0x12dc0878432837b 0x19461f5853e8867 0x1e62343c4f90a6d) (w 0x123426946c58bfe 0x37409846df8916 0xde403a40dd81be 0x1f0203ac09103a2)) (q (w 0x188425043798a22 0x201c20646218b36 0xef41f586510deb 0x1c461f5840c877b) (w 0x14d23a0c1150261 0x51c2dc475b8a4e 0xf04388422f845e 0x1d7e18a804c8e23))) (q (q (w 0x17ea3b1c5050f3d 0x177a3b3c4050806 0x177e003800d0022 0x14fa3b5c10d03cd) (w 0x944147426384c6 0xc5401182b08eef 0x1f0241dc0bb070a 0x5ec2a048d18a16)) (q (w 0x9bc0ca417982f2 0x234e1a68742832b 0x178246ac47b09c9 0x153439c48d7867e) (w 0x1cfa46cc73d0e4e 0x236e3ba876f0a9a 0x23760ee84f90a69 0x14fa46fc48d0a75)))) (q (q (q (w 0xb0421f48e184aa 0x103c190853a8583 0x9414a48e387e6 0x4400685cc91cb) (w 0x223c32245cd800e 0x8fc375823091cf 0x239607088e48463 0xa0c423c8470a41)) (q (w 0x23ae323852091d3 0x14fa2efc7510bbd 0xc4401348ed87e6 0x14c1ad806891df) (w 0x19741f1867891e3 0x23ce31684be8cbb 0x23d60cc81a10b41 0x44003800d0bc9))) (q (q (w 0x216c09a48f78f4a 0x171413f485b8502 0x2046408827e91f3 0x20aa47dc8e1106d) (w 0xf5c2fd48fd8fd6 0x149c29b48ff87ca 0x16f430b81e49203 0xb0c22449038502)) (q (w 0x24160e2828e8587 0xd761a9835d0bf5 0x241e029835b00c9 0x14fa484c5270a65) (w 0x3447246f58dea 0x24362da86189217 0xfae1f983eb0b35 0x1032487c5b503c5)))))) (q (q (q (q (q (w 0xf2420649119042 0x6fc0da81528793 0x10fc0c68120837f 0x96c4814913888a) (w 0x245612d882c9207 0x245e12f83f51089 0x10cc30c85b510b1 0x6a448a4433821e)) (q (w 0x1034403853a8c33 0x245602280ba900f 0x1a60db805100d1 0x233e46784ff03b9) (w 0x164e0f185930265 0xb5248cc2b305ad 0x207c322491b8566 0x247e1a6840e923b))) (q (q (w 0x14c2456c0d51159 0x247420749218946 0x1bfc22c87049247 0x1bdc2298700924b) (w 0x24a62578536924f 0x108a495c5090dd9 0x1c12253c4a70202 0x19c220492d88ca)) (q (w 0x12dc2a14067887e 0xfc420745438fc2 0x106421143f1819e 0x24c620c8420925f) (w 0x604031493388e6 0x1bd249ac12100a2 0x106403349378776 0xc9a49cc51708e6)))) (q (q (q (w 0x1f9425c82b5064a 0xc9e32784d0864b 0x1c3a327c7e5071d 0x96c2b4493b83fe) (w 0xfbc456493d87de 0x2196432863c915b 0x1d7249fc5090ee1 0x250e1d289418a0e)) (q (w 0x1c3a4a2c5030ee9 0x11942d449478a12 0x21422d4c2910526 0x2526111885181aa) (w 0xa4c43183ef0ad1 0x1464160494b84b6 0x239e47385208583 0x14da20fc41f0709))) (q (q (w 0x145449d494d87c6 0x103249dc3a90eba 0x69c140494f819e 0x254e251842292a3) (w 0x1082258c4b10209 0x43c2b649558552 0x255e14988628adb 0x239a4acc3ef1055)) (q (w 0xe4a2d4c5a908ca 0x7e439f42c5858a 0x14821c9c70f1296 0x128c484470f8c7a) (w 0x242612d827c91cf 0x250e4a183ad0ee1 0x14f24a5c1a909a9 0x20242a0495b84b6))))) (q (q (q (q (w 0x25761f787e09013 0x257e1b2804500d9 0x14824b0c24b1065 0xaa449849638896) (w 0x24ec28287709263 0x259e26284e292cb 0x112c432c8650a41 0x1dc44a187650526)) (q (w 0xa4c43249699276 0x24ec3b889430eca 0x108c07e894690cb 0x114c379876d0832) (w 0x1da4251886508d6 0x25a449d877112ca 0xe9c3ac46f38ede 0x9fa379c6f30eb3))) (q (q (w 0x16a43ac476d81aa 0x1d941cb87610de6 0x251449d87711286 0x1dc44a0893b0ee2) (w 0x24ec49f45a99276 0x250c3b287290726 0x141c1cb875c8727 0xe4c3b0893b0ee2)) (q (w 0x1bce24b84d68727 0x10f2394c51d03d5 0x17723acc5f70cb2 0x1e5400680070022) (w 0x61e0c382ca8ebb 0x11042218519052d 0x219601281048ec3 0x108c49dc42102ce)))) (q (q (q (w 0x128c419853109ea 0x92c342493f8a8a 0x35c067865e9283 0x54c11d89009287) (w 0x251e2328520928b 0x2724b2c3770ac9 0x11943e4409d8426 0x83c0a9496988a6)) (q (w 0x14d4298816f12d7 0x112c43088c092db 0x27604e80c492df 0x1614043876b01e5) (w 0x3ce2d0859d0992 0xe322c2c31d0579 0x17dc1c6497187de 0x17de3f480850b66))) (q (q (w 0x1b923f4c7eb0879 0xd9c27249738a06 0x171e2e3862692eb 0x141c37488170d95) (w 0xfbc29d46278a06 0x119c0d480dc902f 0x3f4251892e81bb 0x117c22986d70db6)) (q (w 0x25de23286e10896 0x25de4bb846b0d6d 0x17b2446c88d0719 0x106431349798202) (w 0x118436386db0dae 0x1484225897708aa 0x22ac31e80dd0dc2 0x1b0442c85b10c2e)))))))) (q (q (q (q (q (q (q (w 0x37c0fe81f90d6e 0x7c435f81ff0dca 0x189e069889481bb 0x221235bc51f0aa9) (w 0x7fc4b946c787de 0x1b9206ec0dd0dd2 0x5c425946d78a12 0x145435d46db862e)) (q (w 0xfbc20546e181ba 0x1b841d186ca8dcb 0x22ae27b83848dd3 0x1afa06fc0df1109) (w 0x1b4c1f780df03ee 0x37e10186c10dd2 0xf3235fc25f04fd 0x37c36b46c185fe))) (q (q (w 0x175206fc0dd0d76 0xcf420741d383a6 0x1b841ca86ca8da7 0xaba06fc0df0d9e) (w 0x37c36b4395804a 0x19a06ec0dd0d76 0x25bc46540678a2e 0x27e17a809e81bf)) (q (w 0x245a310c48b0c41 0x13b431d46bb819e 0xc961fc83248c77 0x110e22184ef088d) (w 0x150a223c47f127d 0xd04192454387de 0x1b2e1ee8960864b 0x14e446e84f7083d)))) (q (q (q (w 0x92c1f1841f8a6a 0x1b5e008890a8d9f 0x4f417184e9098a 0x41c25982b1027e) (w 0xe140a980250626 0x149c29280e102d6 0x237429c849509ee 0x961f1824b1072)) (q (w 0x2ea09ec84f124d 0x20e209fc5390db6 0x14e2259c52507ae 0xc441ca43138626) (w 0x10c2370c4230db7 0x21ac31e4431856e 0x17363de85cc8dd3 0x92625582490a71))) (q (q (w 0x1ea427c08103cd 0x1ee06e85570af2 0x21ae3de85050fa9 0x242e04283fb0719) (w 0x1ee248bc5050f59 0x21c03d49278a06 0x564310493f8102 0x25aa0acc4d109aa)) (q (w 0x2d405b818f02da 0x15020b6c0c7018a 0xfdc29d418f8c6a 0x13ee27d83848c43) (w 0x18d620782ff0819 0x155a44cc0dd1131 0x374000455781ba 0x158e06e85628003))))) (q (q (q (q (w 0x13222aec0dd0ab9 0x3742d044c981ba 0x168e06e85a28b43 0x15822cec0dd0b39) (w 0x3742ba456181ba 0x51e06e81468aeb 0x20da47dc0dd11f5 0x37447a483781ba)) (q (w 0x8be06e822e91eb 0x1ea206ec0dd01e5 0x1e2a079c3a9072e 0x16643004961873e) (w 0xe32360c6c112d7 0x3cc4b040838106 0x23e432d40f38a3e 0x22be067825f115e))) (q (q (w 0x5ae0b5816109c9 0x13520c7c34b031d 0xfbc2a048f98696 0x1c00685e692c3) (w 0xba24b7c7b30022 0x94c47a49738ac6 0xf224bbc27f0506 0xc4418943c981aa)) (q (w 0xc4e27c85308623 0x5be0b8816f0175 0x226e22180e31135 0xfe44bdc2b50715) (w 0x226000808887f3 0x146408c82c90889 0x1ee038807a8233 0x25ca0bdc17b097d)))) (q (q (q (w 0x14243ea42c9853a 0x25fe28187d892fb 0x260624784950a65 0xbc421083950845) (w 0x25521cac493091e 0x260e249848f08ea 0x10fa4c2c5070fa9 0x12444c3c441006a)) (q (w 0x141c3ca49898926 0x2636284871e9317 0x25524c7c10f03c5 0x14ca4aac493091e) (w 0x14243ec871f047e 0x1f5424784950a06 0x264e08781349323 0x26022a4c5491301))) (q (q (w 0x8c60a787d90462 0x1482242c48512a9 0x1402318c6310c7e 0x124c24a83730a3a) (w 0x143c3ec4373839a 0xa2c0fd85490e3e 0x140628d81ea83f7 0x26320fdc1fb1321)) (q (w 0xa340fd451d839a 0x1f644a6869483f7 0x255428285cc8a93 0xbdc17885070f2a) (w 0x125429842f185f6 0x219421045cd891e 0x123c0a586958846 0x2041c649818926)))))) (q (q (q (q (q (w 0x265601e81349323 0x1ecc2a8836d09c1 0x124c247849100ce 0x13842a5897e80cf) (w 0x123c248855186da 0x71c0e480670faa 0x25fe0fd814f0296 0x1ef24cbc3971315)) (q (w 0xa5c17085050842 0xb86249848f05ee 0x72403387d5132e 0x26240fd814b038e) (w 0x1d641c84989829e 0xcc06486af010a 0x1e9420382e107de 0x146c28c873704e2))) (q (q (w 0xbdc0a882b31312 0x72403387d505f6 0x1d440a7814b038e 0x19e4bf87b303f6) (w 0xb8604280cf1205 0xc417080c90d5d 0x9c409087a5080e 0x110c28d85190e6e)) (q (w 0xbdc0a88491087e 0x1ecc0cb849305f6 0x7ec3a8814f12fe 0x65c484403180ce) (w 0xb8628287bc80cf 0xc423c847110d5 0x7ec0a7814b0392 0x1ef407b84228063)))) (q (q (q (w 0x124c2478151029e 0x546487864681ef 0x142428280f70e3d 0xb8223cc03105f7) (w 0x11e6018847908ee 0x145c23e813b0881 0x124c24884790faa 0x1f9c3e840318062)) (q (w 0xc43e386730386 0x8942a444798fd6 0x123c24a82170446 0x1ef44aa878288fb) (w 0x168a226c44d08a6 0x1f822a4c2190442 0x8143ea46af8fca 0x7fc38f475985f6))) (q (q (w 0x2602435c7bd0a26 0x240e3ac886b03fe 0x2162487c5130f79 0x191c2da8955821e) (w 0x12442a887b292ff 0x52c0e481c7091e 0x240c3ea8759029e 0xbc43ea41c783f6)) (q (w 0x147439442f19206 0xe543de451d84a2 0x7c438f847d0a26 0x65c2e2851d04fa) (w 0x115417885210c8e 0x240c3ea87590e06 0xc43e381fb0ea2 0xe544aa8736872b))))) (q (q (q (q (w 0x115429086470b6a 0x1d6401887c70e06 0x7ec3a889030faa 0xe544ae87a4872b) (w 0x1e0c290863d0fca 0x1f5422a81c705e2 0x1c0c01887c71206 0x11fc43541c78eb2)) (q (w 0x53c0fd814b0392 0x11fc48742f1838e 0x71c0a082f0872b 0x85c11288b08283) (w 0x1e52178c48f092a 0x1424283871f06e6 0x1f540f8898c86e7 0x11e431e447d8282))) (q (q (w 0x72c02e81c90a42 0x71c225814b029e 0x96c0a087d503f6 0x7ec3a8847d0e6e) (w 0x71c24182e080bb 0x17602e81410faa 0x1c0c0a5c97f0a41 0x112c23e873700ba)) (q (w 0x1f5401887c7038e 0x1760fd87510282 0x184c02e81091191 0x1e0c22985210c7a) (w 0x1cda0a0c0310f8e 0x1d4402e810910b2 0xdcc32385b503f6 0x1f1c3c184530a42)))) (q (q (q (w 0xe9c0a087a50062 0x71e2d1862c8283 0x1720a0c1411315 0x7dc091413b8276) (w 0xc402e814f0276 0x1f82018c1410faa 0xfbc40b86550be6 0x48e1a586e480bb)) (q (w 0x20da09dc9110505 0x10c20a0c49b0932 0x11cc487414f8c2a 0x16f430b898f0f8e) (w 0x1c7c1ca89028397 0x72c13e41fb83fe 0xbc40fd87d10352 0x1cdc381871f04b6))) (q (q (w 0x7dc10281ff0ea2 0x72e48185230406 0x3dc38141fb92fa 0xadc1fb838a81ef) (w 0x3ac0d0813685c3 0xdce0e5898485e3 0xe5629b83d91315 0xc7e18f84b909a9)) (q (w 0x157223cc9830f79 0x14ea23ec59d021a 0x7ec38f4499899a 0x126e0d4827c83f7) (w 0x1672266c3d90b99 0x258c17d451d8976 0x148e3f585d885f7 0x135a2a8c5750b11))))))) (q (q (q (q (q (q (w 0x1544089458985fe 0x97412a85a08aa3 0x1856309870e8b9b 0x8c63ec854f0461) (w 0x125413e82170729 0xe560e587d5091e 0xe540d481fd0e05 0x8c43a887d90b8a)) (q (w 0x11e623c8782872b 0xe540e588eb0fa9 0x1d440f8873704b6 0x13344c542318462) (w 0x1f5411887d10a96 0x1f5428187d90396 0x1f543d9898d0396 0x117c07b42318396))) (q (q (w 0x112c0e587d508d6 0x123c2488974872b 0x8c422587b30062 0x116423380f6892b) (w 0xe543c184950fa2 0x8c422581cb0faa 0x3de0e587d5131a 0x1cda118c8fd0c79)) (q (w 0x1f54290823103e2 0x7e43a844958396 0x125607b83ef092a 0xdac20780d70ce5) (w 0x2632266c0f7067a 0x12560e587d5092a 0x1042190c321106d 0x133446a467381aa)))) (q (q (q (w 0xc6018848f0922 0x1482266c0870ab9 0x57426b45fd8bfa 0x1b9606b895082bb) (w 0x1e941b983970f29 0x1f944b84495892a 0x118423584788e3f 0xdcc3ca844d0f8e)) (q (w 0x125422581cb0faa 0x1f441f7803088f3 0x207c24287bd08b2 0x11343e382fb0c8a) (w 0x125422583730f2a 0x1f5423c870301ee 0xe540fd40318396 0x1e9424a80310f06))) (q (q (w 0x1d440fc898c8063 0xc60e587d50062 0x117c3de81390845 0x46416087610f06) (w 0x1f1c23c87030062 0x112c1b98795089a 0x124c0e587d5092a 0xc624882f7091e)) (q (w 0x158a053c0a704f9 0x56c2d040f7810e 0xe2c191853a8233 0x166430083ca8273) (w 0x7ee2c2838a8397 0x1b2a160c23f1281 0x56c09b42f78a96 0xdce04980c285f7))))) (q (q (q (q (w 0x8b611681470b71 0x1b7a07ac0f50261 0x7c439343958352 0x5c00d81368797) (w 0x11660f8873c889b 0x76223cc04f006d 0x14fa242c0e90442 0x3a40c2448f84c2)) (q (w 0x82429f418581de 0x68c0cd859c8923 0xba42c681148927 0x1d2224ac2b5056e) (w 0x16222c2c54b0a9a 0xc7c1d881cb0606 0xae401c82d88397 0x16260878436863f))) (q (q (w 0x10822dcc4f50841 0x2040f2460188e2 0x7c00c81328d97 0x41200cc84f0ac6) (w 0x10643004703895e 0x1c743fb87210c03 0xc40a947298e36 0x1cde01887fc82a7)) (q (w 0x91a11dc0310475 0xc411942478062 0x190601886408467 0x1a3a8c03110e9) (w 0xc40b240078062 0x6f601881bc82cb 0x42006c0310019 0xc40df40118062)))) (q (q (q (w 0x1d66018896c837f 0x5b23b0c0311289 0xc436b416d8062 0xc6018889a8daf) (w 0x2223a0c15b0e81 0x17a23c1c5a900e2 0x7c43984795800e 0x1ece0d484d68f4b)) (q (w 0x6523dec2570b41 0x65608d81b70986 0x178a3e3c4b71295 0x343ca47d18022) (w 0x27406447958022 0x104013409d80b2 0x1c00687d0804f 0x86411085a08fa3))) (q (q (w 0x21c15c838e8fab 0x1fde02880628fb3 0x6c60d881bb02a5 0x2dc021809302a5) (w 0x54a0ddc23b0176 0x1bb2136c26f04da 0x14da377c6ef03e2 0x3400947fd82de)) (q (w 0x5b2427c0070022 0x200c0a9486b8122 0x7b439848038476 0xb2615082c883db) (w 0x105a435c00f10d5 0x54a1abc54b06ae 0x134a2afc26d0abe 0x8ec3fe44d38976)))))) (q (q (q (q (q (w 0x13f40f5826f04da 0x128c2dc47fd89ea 0xa3a2dcc9210906 0x9042204875837e) (w 0x227e44f84d49137 0x110207dc0fb0bd9 0x10042fd45ed8986 0xd5e20083569163)) (q (w 0xe32464c4c509cd 0x1a6246ac3ef127a 0x20e61dd83c31072 0x108a475c54b1241) (w 0x54a481c4a30906 0x60c064490f895e 0x1fc604287f09223 0x250629e84b50881))) (q (q (w 0x1cf202ec4b700b9 0x4440f449458a1a 0x14343dc41118576 0x1a04122870c83d3) (w 0x252e22187ca8577 0x203609285071019 0x203248dc33d1235 0x67c269480d8a2a)) (q (w 0x254625a844289a7 0x19524aac0910ee5 0x9bc0f5414f829e 0x258e04a80b492bb) (w 0xa024a8c2b312a1 0x1aa0d6c0d7035a 0x208c0d6496d80a6 0x15520d6c35101ae)))) (q (q (q (w 0xcf416a43518996 0x25f614b844892eb 0x8b2129c2530f79 0x240c371415b82b6) (w 0x3b40c247bd81c2 0x43415c88a6830b 0x260601982969207 0x131c19b833b10fd)) (q (w 0x22e601e88b89307 0x22724c2c34d117d 0x1743904989807a 0x1c324c5c71d0e32) (w 0x1454101898d83fe 0xa4614882c8932f 0x2192164c4c10885 0x10842118243047e))) (q (q (w 0x2286450812290cb 0x436043810d1119 0x7e4446c5150e45 0x1a624ccc9970a0e) (w 0x604221499b8786 0x10843818424933b 0x267e25a84e28e07 0xa9c36b835309d5)) (q (w 0x108c2108525037e 0x11844a986d88daf 0x112c07080e50d72 0x230646089249343) (w 0x1b5a492c8cb0ded 0x128c44088e709ea 0x1c8423386ec8daf 0x1c0423387c89347))))) (q (q (q (q (w 0x226e44d84448f93 0x1b8a36bc4810dad 0x1b8e23381251342 0x173a43ac73710e9) (w 0x173e0088007001a 0x177a4d0c8e7037d 0x220427185250982 0x10840b381610622)) (q (w 0x128c20c84230d2a 0x11543a587530e9a 0x112c092846108ce 0xafe15f82c882cf) (w 0x1382164c2a710f5 0x54c2ef84c306a6 0x1b0c44088e70a4a 0xb7c4ce44618946))) (q (q (w 0x1d4426184e109c6 0x25e421082a708c2 0x11543a1874d0832 0x128c22586c308d6) (w 0x2664283875488c3 0xf5c29a487b932e 0x13040a985fb0a4e 0x265e25486e70986)) (q (w 0x16aa4ccc4ab02a5 0x130c3b0499d836e 0x60427144d989b2 0x74c0a945ed8bda) (w 0xb8c0b084ea83a7 0x106449986950846 0x106449986e108fe 0x145441742e388fe)))) (q (q (q (w 0x1a540b0842288ff 0x14941eb853682c3 0x20be08489508dc3 0x110a4a8c2b70ad9) (w 0xacc42c84b50212 0x1f943f588630a82 0x269e0ef8854934b 0x1c2c1d689510e31)) (q (w 0xb8c28a871d134e 0xdf445184a3088e 0x11742a2847f10f6 0x11c449742e3911a) (w 0x14e424b823c888f 0xc6c0ba8836847b 0x11fe293890e88bb 0x14dc257826d03a5))) (q (q (w 0x14c427a869483a7 0x4be22d812e8a63 0x116e4c785af107d 0x16be28a83af0e25) (w 0x8ec29a847f0a71 0x20fe24b87b288ff 0x17ba451c11b12b9 0xd061a083250972)) (q (w 0x21520cfc19f0fa9 0x24e425a818f04b6 0x21ec0d485110e36 0x11a4204898b07de) (w 0x2244325418f8e42 0x21561ee847e8bdf 0x1bb40c783ad0e31 0x63e17185af0a2a))))))))) (q (q (q (q (q (q (q (q (w 0xf941af80450631 0x223218cc4ad054e 0x146c451435f831e 0x11c15784268b5f) (w 0x25f2023c04902d2 0x12602d80570326 0xafa0b4c0230ebd 0x119c1ca419388f6)) (q (w 0xe5607287bc857f 0x264a23dc44f0cc9 0x16a4044466588aa 0x1ee2d4807a8113) (w 0x22e2394c5290e51 0x2404e475f88d2 0x27624581408013 0x122088c0870221))) (q (q (w 0x11840b340498316 0x59e15c84948283 0x72a0c5c8df1131 0x13bc3fe41cb8dbe) (w 0x96367802488c3 0x59a004c2f50011 0x8ec0e941678526 0x396072846083a7)) (q (w 0x63a20ec41d0a71 0xec4b9418f83fe 0x149c4cc4461868e 0x218a24ac5350a72) (w 0x63a277c6550be6 0x1b7e44686cf840a 0x1ef627684f903d5 0x1b7a3fec3fd1161)))) (q (q (q (w 0x2236367873b03e2 0x157e13688c50abd 0x17ea2e3c5c7097d 0x1b940c986770632) (w 0x42408785c50f96 0x1b8441588730cb6 0x7f4383825b0496 0x1f04251888d0dbe)) (q (w 0x21ec36783ef0a22 0x1a6430688ac9133 0x1b3c43d83ef1132 0x226616687ff111a) (w 0x12cc18c89830bf5 0x11d415986990886 0x207c3e5838b115a 0x1964084810f0be6))) (q (q (w 0x19dc41588730caa 0x1edc2aa83ef035a 0x1f6c14f86b304b6 0x1f040fe87071132) (w 0x9cc0ef86df0a22 0xeac367888d10f6 0x265c47f84d89133 0x92c22189791306)) (q (w 0x1f2c34c84710832 0xe2c3f088ad0566 0x196408485f3103e 0x20ac43987c10caa) (w 0x1b9c14f86b30a22 0x96c0ef86df04e6 0x21ec44c8787111a 0x136636787b707de))))) (q (q (q (q (w 0x92c222841d03b9 0x20e434c84ed09f2 0x48c45682b30776 0x10642f9881f0716) (w 0x1f0408486550cb2 0x1b7c28888731056 0x1f2c139855507de 0x1edc26c87db0a86)) (q (w 0x1e1c43d888d04b6 0x1d4220ec6cf1132 0xd8418884e10986 0x111c2108103055e) (w 0x128c2a584710832 0xd8648684348623 0xadc22b810f03c6 0x7f418887070f96))) (q (q (w 0xdf43ed85110f82 0x223412d86df0dce 0x1b3c44c878710f6 0x82c08c4435883a) (w 0xb3c2d284c9026e 0x4661bf82a10522 0x104150c4790ee5 0x1a6405b80bb0122)) (q (w 0x1d7c1dd80ab0cee 0x85c15981190702 0x21b4140827d0716 0x17142cb88150be6) (w 0x194c32a81090216 0x20ac43980810cb6 0x1dc43e987ef021a 0x223414f86b304b6)))) (q (q (q (w 0x11a443d81a90682 0x1b3c44c8787086a 0x9f405581ca821b 0x16f408cc3810502) (w 0x16c430b88150c66 0x118416c41cb8b5a 0x462167c46905aa 0x223c2e288150c6e)) (q (w 0xa4416785db0ba6 0x11a404080870712 0x82c04741198352 0x1664039857d0146) (w 0xa74148828104fa 0x16cc30b81cb0b7a 0xfdc08c81e51206 0x11a40d48341021a))) (q (q (w 0x96c3b887d30a52 0x10d414f841d0812 0x22643c3888d10f6 0x203438340738d9e) (w 0x852039c6cf00e6 0x29c140410d8136 0x4660c78378814f 0x4244318197025d)) (q (w 0x260c0c982bd09ca 0x186c2fd85b70636 0x10ac20c846d0592 0xb3425184cb0836) (w 0x1502097c35d0902 0x43c2b6842d10e2 0x1fbc043812f0f96 0xa7c35983ef04b6)))))) (q (q (q (q (q (w 0x1b8443d82730e76 0x424439412f8946 0x106416485fb0326 0x120443d825b07de) (w 0x164a0e5c4a30dc2 0x4bc0e587cb021e 0x92c03d801b002e 0x21c0eb80730142)) (q (w 0x1cec1f7825b0fde 0x29a00dc87b03e2 0x22242e2821b11ea 0x3541e184c90c22) (w 0x1e61f78079115a 0xabc1f283150175 0x1f2c23884190842 0x128c00d878712a2))) (q (q (w 0x5434c824b06fa 0x1dc4038807900f6 0x1cc04381d70fa6 0xfbc39d825b0fde) (w 0x255200dc87b03e2 0x60442f80c3006e 0x1ac02181c90306 0x17ec029835500ca)) (q (w 0x2244226412f8632 0x1e1c1a5846905ba 0x6b42598677025e 0x6c3ed85550352) (w 0x1ec00a801d002e 0x1acc08c80790d32 0x1fbc14f8071010e 0x75c0f8873b04b6)))) (q (q (q (w 0xfbc43d827306be 0x1f4c3b887070f6e 0x6e0398387031e 0xb3a00ec5ef026d) (w 0x43c46140798522 0x4be12d845a80f7 0x21fa0e4c4bb1089 0x1ff420b41cb9222)) (q (w 0x43c1b088588417 0xadc0f8873b042b 0xb8c18887cb08ae 0x46438386e706fa) (w 0x10243ff887b059a 0x17ea164c18f0036 0x12b4025820b06b2 0x237429c80bb0206))) (q (q (w 0x215412584b30292 0x1e2105c6e707ba 0x79429f83f70712 0x1f943f5886d0fb2) (w 0x29c2de85bf0c2e 0x1e60f8873b04b6 0xd04105869900ee 0x1f6c0d4846906be)) (q (w 0x1cc3ff887b0592 0x1dc43e9801b0812 0x29e08c818f0e0e 0xa7c105c1f10e75) (w 0xd7c0c780a70d66 0x1134407858e814f 0xb2623487ef127e 0x16c2023c4af008d))))) (q (q (q (q (w 0x7943d982cf8c66 0x19dc213834f092e 0x40c0208023127e 0x2840eb8771002a) (w 0x10ec22642d988d2 0x24fc1c48291002e 0x175c2ca407180e2 0xe3c03585f50cee)) (q (w 0x11a420a80370566 0x60c038854b0fb6 0xa402b811d0192 0x11c0a982d90ee6) (w 0x464373837d0832 0x2dc04980910176 0x11a41a083dd0496 0x1e1c16483f707ce))) (q (q (w 0x96c14f86b30756 0x75c05081f10e76 0x153c3aa81a906be 0x1dc4383854b0fb6) (w 0x6c05380730fa6 0x1c403d4029831e 0xfdc01487cb0222 0x1e1c23483410592)) (q (w 0x7c439d825b0756 0x1dc43e980730142 0x1c1c2a787550352 0x6c053854b0fb6) (w 0xa61af81d7031e 0x1e1c234834100f1 0x6a43b887d30756 0x1f6c383854f0eaa)))) (q (q (q (w 0xd7c00d80a70a96 0x63c014869900ee 0x150200dc80d00e6 0x11543d7402984b6) (w 0x115438240478dfa 0x119c3da4057889e 0x24b449240718dfa 0x1b8c35c40739196)) (q (w 0x117c23586fe80ef 0x544417854080f3 0x1fac3f283ef10c6 0xc24157407b8c7a) (w 0x141c00d40a785be 0x44612d807a8037 0x46620c893b088d 0x12d40f582510a81))) (q (q (w 0xacc222844309fa 0x146c3f287eb10c6 0xb4044418f87de 0xfbc0888863071a) (w 0x54a044c63d0fca 0x14d2148c7510eb6 0x113c3c042c989ea 0x144c3e042d98f0a)) (q (w 0x62a171c72305bf 0x144c39143118fd6 0x17340e485a08633 0xd561bb88b48393) (w 0x103a0fdc5cb03f5 0x231c381435d913e 0xf8c23a82a910c2 0x6cc0b2435f8832))))))) (q (q (q (q (q (q (w 0x14243854165851e 0x1c541548712851f 0x141428486290e52 0xdfe284870c86c3) (w 0x2c33e83e30bb9 0xd821c0c00f000a 0x1c521c4c52108ce 0x11ac1c4438f8a12)) (q (w 0xc0415243898a42 0x107628487208757 0x173413f819f0501 0x10b602980c8833f) (w 0xf3e1e783db0eb9 0x3241edc32b00d5 0x142438c443580a6 0xf4c1ef85fa8877))) (q (q (w 0x60e0c18152889f 0x116e1e983df109d 0x1a2a0d2c1a50b99 0x168222fc3d907ba) (w 0xa0a230c21b044e 0xed20d2c27f034a 0x8a42d043b587ee 0x5143ea421d843a)) (q (w 0xfbc0fd819f034a 0x67e1ac875c828b 0x21c0f3802f0721 0x79e2638448805f) (w 0x8a627684f51281 0x14021fbc5090f6d 0x11b63f5888309f2 0xbf400680110529)))) (q (q (q (w 0x1e6214ac2ad0556 0x46c23f44c78a12 0xa4e149838a89b3 0x2ec02080910bb9) (w 0x15cc3084501816e 0xd2c491405f80be 0x46c2364511928e 0x3bc07480dc8a87)) (q (w 0x3be38f860481bb 0x6a4113821b0391 0xe4c06e41c9834a 0x26400840dd83be) (w 0x155c2bc807c8133 0x127428e407d8b52 0x124c1a384d709aa 0x20c2ae44938bc2))) (q (q (w 0x5e00b807c8107 0x18d4207871111ad 0xe44015889280fb 0xe32015c2b90072) (w 0x185c4d2449d8f06 0x209a26ac25b07de 0x1ef228ec34b0352 0x4fc29a847f04de)) (q (w 0x25419b8406827f 0x217c06180c90892 0x93411d826d0092 0x4fe28d80e5027e) (w 0xda19bc3a507ed 0xde16384490676 0x20b223fc1ab1329 0x32e1fd825f0196))))) (q (q (q (q (w 0xcde19b83a50e31 0x17da1fdc04f00c9 0x21c3b5454f84ce 0xfde1fb87188ae7) (w 0x23ca2bcc5af02a5 0x12ac43a45938b46 0x165629a85390a4e 0x1c5219bc3a9066d)) (q (w 0xeb400d8337098e 0xcde00d83370f1a 0x12bc27c85270af1 0x1a222bcc5390a6a) (w 0xeec2ccc123074e 0x15e633e867b0af2 0x14d423680e309b1 0x38e1f7857907c6))) (q (q (w 0xd3416d86af0ba1 0xb6e15b8457007a 0x11b625184710231 0x1e0226cc3e30b29) (w 0x3222bcc671069a 0x14421a80c310ba 0x169608081dc8b2b 0xa5212cc61704b1)) (q (w 0x16b649085b90a4a 0x8d432081bf1191 0x16ce1ad866e846b 0x16de0cb81a709ce) (w 0x12522dcc5050dfd 0xf7c4b744958c82 0x259c0a945cb87a6 0x13d429380fb0362)))) (q (q (q (w 0x6c62d684830946 0xb622d6c5050f7d 0xbf414c42d992d2 0x176e124829085fb) (w 0x1aa26cc24509b1 0x5d423045ef836e 0x166c124829112ee 0x18d419f83bb0782)) (q (w 0xa4606a840f081a 0x10422fbc46112ed 0xa0230dc345078e 0x17dc12b86378332) (w 0x17de0fc871a84af 0x23d40ba846111d1 0xcfc1dd859b0bb6 0x18d4207840d0e22))) (q (q (w 0x19143f5881f11c2 0x1d2c06a85210c7a 0x941f786910bee 0x1dfc37f871b00f2) (w 0x1eb43dd86d90ed2 0x17da03cc5090a0a 0x17de282874b0a12 0x5f419185c70579)) (q (w 0x15040f18863085e 0xfbc4b8825b010e 0xaf6226849c82fb 0x185c3f287eb02f9) (w 0x1484094887282fb 0x96c416817d0c7a 0xe9c03c432387de 0x10be12e863680f3)))))) (q (q (q (q (q (w 0x24aa226c23f1255 0x25d22e3c6f103f2 0xa6c27387130c06 0x14c41c281bf0902) (w 0x8fc121846d0d7a 0x149c27b88330946 0xd6c14a41bf9242 0x199c0db838509ce)) (q (w 0x234c333453181a6 0x139c27081b70902 0xb04298840f067a 0x6fc361870d0bb6) (w 0x149429d84b50a12 0x128c490883309ee 0x223c31e87eb07de 0x6fe2908645103e))) (q (q (w 0x8fc35e82350f29 0x3840ee86bc846b 0x14ec25a84e71342 0x128c11a888109f2) (w 0x54a070c3df07a6 0x220447384f90b4a 0x1a8c02985ef0ea2 0x177c06980cd0cce)) (q (w 0x384361870d0d0a 0x1034205833d0a12 0xeec1f183d307be 0x19143f5881f037e) (w 0x3861f785210c7a 0x248441984f510c9 0x46438e41bf8946 0x138a11ac4a3047e)))) (q (q (q (w 0x268409e85cf0982 0xf7c28482350dae 0x50403b81bf07a6 0x384225845508d6) (w 0x38603c84a30b8e 0xcac1ad80c90cbd 0x1b4c2734141865e 0x23a43228197103e)) (q (w 0x17b409e41bf8a42 0x35426281bf0896 0xe1433f82a9052a 0x1ae437680250bb6) (w 0x13dc27a84ed0946 0x20cc10b89210a4a 0x200211ac50907de 0x1154290863d0d5e))) (q (q (w 0xfbc419846d0e3a 0x8d611a801b0a12 0x354298c1f10d05 0x14ec41584b5037e) (w 0xfbc290863d0fd6 0x176c26085ec837f 0x6fc2258077027a 0x941c282a9052a)) (q (w 0x13dc2928217046a 0x248441984ed09ea 0x267c29d41bf8946 0x1fac31f85210896) (w 0x4ec3028609032e 0x17ba09dc3ef081a 0x1d4402d823586b6 0xe0422d867b0cba))))) (q (q (q (q (w 0x33c06a80d70d02 0x6c29482170276 0x4f209dc3e30776 0x108415982a9087e) (w 0x18fc290844b103a 0x10344038609096a 0x17bc0a945a587de 0x7741ad80530202)) (q (w 0xe0422d867b0cba 0x33c06a80d70d02 0x13b427a84f90b4a 0x142409d888111ce) (w 0x3840df83bb07c6 0x1e4251801b0a52 0x147c0fc83f681c3 0x6dc0a9413b81c2))) (q (q (w 0x504034866e837f 0xa0c13e80d104a2 0x1fac21e86ab0b6e 0x1484323863d0b8a) (w 0xa543be84c508d6 0xe1434781690552 0x1c6401282490ea2 0x248427b85250a12)) (q (w 0x1bf436a80790946 0x85c070813b0e92 0x13841a9877c8283 0x19ba124c44b08d6) (w 0xa0c11ac0d1046a 0x92429086470b8a 0x16dc06586ab00b6 0x1a3c21d8751098a)))) (q (q (q (w 0x85c0a083e30b96 0x1bf436a80790946 0x32e070813b0e92 0x1bf402384c10491) (w 0x96c0f587308283 0x8d414041eb84a2 0x1aac084805b03d6 0x1fac2db843d0262)) (q (w 0x18f426285c50b2e 0x40429081530c8e 0x142438c81dd01ce 0xf8c2e5868f0282) (w 0x239c41984ed09f2 0x4ec3a480cb1102 0x128c07086d50dfa 0x18842cd407980f2))) (q (q (w 0x16b414181a5099e 0x1714207863511c6 0x255c322881f0c8e 0x1fac1f788df0fca) (w 0x32e46085210c7a 0x38633f80251255 0x94298413b81aa 0x1c442cd41418c52)) (q (w 0x1d020d2c6350392 0x5140fd822f0b16 0x516431838d005a 0x16b428885d9034a) (w 0x238c29f882b04ea 0x14a4065842f081e 0x207c32385970b8a 0x1f944ab85b90c8a)))))))) (q (q (q (q (q (q (q (w 0x1fac1f788e111be 0x32e46085210c7a 0x18f43f5882b0281 0x50606a83ef0a42) (w 0x7261dd83e30b31 0x23042fb81410195 0xb0415d40cb80f2 0x7ae22686f08283)) (q (w 0x153c0fdc1f30e15 0x8d42d5869e846b 0x225419e86630366 0x1484322881f081e) (w 0x1c8435e89a30c82 0x8d611f83ef0a12 0x1c4a124c3870b29 0x9ac1244275874e))) (q (q (w 0x1904331869f0366 0x50435e80d3019a 0x1e411a823f0a12 0x4fe08d813e819b) (w 0xe1408484f10891 0xec16e829b0032 0x12d43a6855d0832 0xba415982b70572)) (q (w 0xc9437481590bc2 0xf1c1e083a70e86 0x1cfc20d840b0776 0x191c2cb85b50e9e) (w 0x18cc322881f111e 0x1f941f789910c86 0xd2c1e581598c7a 0x14240a0870d1032)))) (q (q (q (w 0x119c00d85290a42 0x1e40f580cd0ea6 0x7e439040cd8196 0x65c3bb41418a12) (w 0x14e424b84d70a7e 0xfbc1a581230776 0x8d600d882883d7 0x7ac00d81f91001)) (q (w 0x190c3f5881f0c66 0x119c290863d0c8a 0x1e40a085090ff6 0xd2c0ac41eb819a) (w 0x1c3401286851032 0x1d342a187270a12 0x12bc29385d902a6 0x6c29485390a6a))) (q (q (w 0x18f43f586c307de 0x20620acc4670a42 0x6c0ac83bb0246 0x119c2908645103e) (w 0x3340f586f10ea6 0x166a066c0cb00f2 0x207c31a871111c6 0x173431e86450fd6)) (q (w 0x23a42fe85210342 0x76c06f415987de 0x56402b87c90832 0x142439080250d2e) (w 0x1c143e7876f042e 0x1a5c012841c81bf 0x32c03c80df01aa 0xe9c37b40df819a))))) (q (q (q (q (w 0x23a20f5c51102b3 0x7aa124c1a908ce 0x85c12481eb87de 0x183a154c0df019a) (w 0xe9c38988f9027e 0x1a04385823b07c6 0xe1c284869f0d7a 0x171448486430c66)) (q (w 0x6a423385210c8e 0xaa406780d501c2 0x33406f8079042e 0x16bc2918692827f) (w 0x19ec3418751039a 0x18f409f80250cfa 0x191c2e2890907de 0x3840d484670a42))) (q (q (w 0x85c15480cf01aa 0x107206fc0cd01be 0x20ac070c73903e2 0xfbc290863d0fd6) (w 0x38209fc0cd00f2 0x941af40e18646 0x1f2407080d50d2e 0x4fc02b807308d6)) (q (w 0x33406580790e0a 0x4ec0f5405781be 0x69423d814481c3 0x103c12d83430932) (w 0x9242178511105a 0x165c2e281a90a52 0x18cc322881f0c8e 0x23843f289570c86)))) (q (q (q (w 0x148431e87eb11be 0x1e0209dc3ef08ce 0xd2c11a80e3074e 0x125c25b87b31056) (w 0x18f43f58539047a 0x171443486430c66 0x191440f81a90c8e 0x3541f784670a42)) (q (w 0x4ec06a81c90276 0x119c2908645103e 0x33406f805701c2 0x8fc21d40578196) (w 0x15c21d40cb80ae 0x211c48487a4819b 0x6a410b8071019a 0x1e43da80cb0e92))) (q (q (w 0x10ea065c0570dfa 0x245a066c68f004a 0x7e438c40df80ae 0x15c070c5090e92) (w 0x20dc1a3881281c7 0x89c10d80a3076a 0x18fc2e2827d0502 0xc6c3d887650c8e)) (q (w 0x6a426987b30a42 0x1e9424b825b0c62 0x192402d80c88277 0x34435583e70cde) (w 0x1fac140843d1056 0x96c323863d0b8a 0x54c02687a50a42 0x149c0ee81010206)))))) (q (q (q (q (q (w 0x172c09d853309f2 0x1c6420f83bb07be 0x1b5400d80a10a12 0x38c0d480cb00e2) (w 0x15c37e80790f6a 0x13602b80cd01be 0x3402bc35b00d5 0x22cc04a85bb008a)) (q (w 0x16e05b88a50176 0x1c61c6807f0105 0x1e641d88cf0175 0x76203fc96b0799) (w 0x192a041c0ab0152 0x3da065c03b0546 0x158a066c2931322 0xa4c32385b5005e))) (q (q (w 0xbe31e87e51322 0x37e1a483c70815 0x207c31e87eb11c5 0x6dc2ca40e38c8a) (w 0x6ec09dc26f01ef 0x1af434f870b07c6 0x1f3a09fc6810cc6 0x7c438d4145857e)) (q (w 0x17dc41587330a12 0x18f43f5850507de 0xe9c2f541a58a42 0x13ba0d2c5b9034a) (w 0xfbc20788e3063a 0x1f943f581388393 0x4e61f781c90c0a 0x72611381a10505)))) (q (q (q (w 0x58429d84b509c9 0x58625184710832 0x1024026854d06fd 0x7ae1f786ae839b) (w 0xec09981e10719 0x191c2cb807b005e 0xfbc290863d0fca 0x8f60f888d8846b)) (q (w 0x11c422380e7046a 0xe9c3a181eb0e9a 0x171c38882e9039a 0x236c0d284a30c7a) (w 0x132c071854d0e9e 0x207c204804d0a52 0x1d820e6c5210c8a 0x111c272816b036e))) (q (q (w 0x1f84333874d08e2 0x188425a8819069a 0x6c0e686850d82 0x128c31e87eb0fca) (w 0x1d3c36188db034a 0x10341dd80e30a9a 0x132c1f7840f067a 0x207c204804d0a52)) (q (w 0x12fa071c5210c8a 0xa920e6c53b02fe 0xd2c44e82d50076 0x10240a08554846b) (w 0x207c207834b0a3e 0x102402680e30c8a 0xe9c3c2423f8a42 0xa4e28487128493))))) (q (q (q (q (w 0x8fc151c3a703f2 0x134071851f0aaa 0x18d2071c3ef0812 0x191440f80e307de) (w 0xe9c03940e38a42 0x1d0c498874c847f 0x8fc152c54d0946 0x38c225845508d6)) (q (w 0x694204804d0b8e 0x5062a6814081c7 0x192c00c81e1101d 0xba42da802f0076) (w 0x19144478325071a 0x18f43f286470b2e 0x7e40fd40198a42 0x64154c50903f7))) (q (q (w 0x15dc2e482350572 0x223c00d80df0782 0x102c3f588df0b52 0xc94322881f0696) (w 0x4d200cc5210c7a 0x42ba803b0346 0x15fc23f80d88003 0x26440f082610002)) (q (w 0x121a000c0bf0b52 0x39c21384290832 0x135c09b829b092e 0xb340d5803d117e) (w 0x165c0008150817f 0x37e31e87e50c8e 0x1c613180710925 0x15d424881d903f5)))) (q (q (q (w 0x1c406c87830afe 0x4ac093803b01be 0x135c32584bb0346 0x1fc181830109a2) (w 0xae42d486470ade 0x102c192838d0716 0x18cc46f881f0696 0x1fac322888f0c86)) (q (w 0x18f43f285290036 0x415440718a42 0x1c4328862102fe 0xe2c1c682b9017e) (w 0x237c0a0834b0032 0x38c0d2841b0a3e 0x1fac3f286470b2e 0x18cc322888f0c7a))) (q (q (w 0x15342e385210c86 0x61f78409009a 0xba4386802f0479 0xf041e380830076) (w 0x191c2b7840b05ba 0x1484322881f111e 0x1ea00cc74f0b52 0x4240c7872703c2)) (q (w 0xa6c00c82d30266 0x1064223842101ce 0x1f841c6874d08e2 0x191c2cb83f90716) (w 0x1d4c290863d0fca 0x3642ae85808033 0xbe2d4854f1322 0x146c0b084db087d))))))) (q (q (q (q (q (q (w 0x11c429488d90796 0x4ca038c4190ea6 0x1ec0f0802f0076 0x39c14d898500e2) (w 0x11c420c84470842 0xe3415982b90e9a 0x128c00c838b0fc2 0x102402685290ea6)) (q (w 0x191c2cb80e3034a 0x223c31e87eb0fca 0x42e385210c8a 0x1024026851f06a2) (w 0x922000c3ef0002 0x13400d88190a9a 0x1c7200cc0010812 0x4151402f8a12))) (q (q (w 0x102435b804c8003 0x600c84cb0002 0x1024026854d047d 0x11ac15287528033) (w 0x64378846708aa 0x102402680010896 0x39c2234001834a 0xfa41e0840c8033)) (q (w 0x20ac421816080e3 0xbec47440838e02 0xb4c041818b0342 0x69419f838b0fc2) (w 0x15543f286470b2e 0x1024026851f04e6 0xcf4000863d0fd6 0x1484322881f081e)))) (q (q (q (w 0x1cac0f8829281b3 0x148431e80d902fa 0x147c1a883ef0002 0x41398409009a) (w 0x1f8438040d9874e 0x6dc02d824b08da 0x148431e87e5034a 0x6ec02883a70dee)) (q (w 0x35433f86b907c6 0x35c33080cf0d3a 0x147c2aa800101b2 0x41398409009a) (w 0x1fe4bd807e81bf 0x1bc0c7811f0025 0x10840448683055a 0x1a4c23884190222))) (q (q (w 0x63a009c2b70c7a 0x1bc35088e5023e 0x111c04481110842 0x18f435684710832) (w 0x22613680f680df 0x81c36e867103a6 0x2534126824b08da 0x77409f40e38946)) (q (w 0x12740af848501ce 0x20ac0c5827904ee 0x38c27c852d0a7e 0xadc01d801300de) (w 0xc0418f82d505ba 0x1fc1728303060a 0x6c1c385290816 0x15bc31f82730a3e))))) (q (q (q (q (w 0x207c44787e50c8e 0x35c06a80cf0c8a 0x37c00080d90b52 0x13446f81a50946) (w 0x148431e87eb0812 0x1a4c00c81368027 0x23d41c582b705a6 0x1f94323859711c2)) (q (w 0x148431e87eb11be 0x12fc01481668033 0x15e435681bb02ea 0x4dc07384470dba) (w 0xb4c47088f5026a 0x128c3238597056e 0x148431e87eb11be 0xe2c3158345067e))) (q (q (w 0xcfc1a2859b0032 0x35406787e50026 0x37c00080d90b52 0x1fac46f81a50946) (w 0x180a009c5210c7a 0x39c223873503e2 0x18b42c681150262 0x9e415e84bf090a)) (q (w 0x14ec415818b04ba 0x191c2b785970a7e 0xb9c25180cf0fd6 0xe2c1c6802d0fc2) (w 0xa6290863d0fca 0x406c81a50026 0x166c00c401381be 0x102c18d83450052)))) (q (q (q (w 0x4c1dd83e308b6 0x16a406a8645103e 0x128c06f800101b2 0x18f43f588df034a) (w 0x52404440138a42 0x5f41f181bb0e56 0x1a2436486a50cd2 0x148431e83870026)) (q (w 0x36406b80d5019e 0x15541d384090002 0x9cc204804d0a3e 0x13428f83510002) (w 0xfbc00082730812 0x14243f888408027 0x76c08c40198d3a 0x54a014c4a3088e))) (q (q (w 0xd6c26085ef02d6 0x149c292829500a6 0x108422380290a6e 0x2102014c4a30832) (w 0xb6302850909aa 0xeec1a680290cc1 0x64016840d081e 0x1dc22582cd027a)) (q (w 0x19fc06a81a50026 0x1caa00cc1590002 0x1424191871303e2 0x132c00083a708d6) (w 0x1a22014c0130032 0xa406a86931262 0x400c845508d6 0x69425180130896)))))) (q (q (q (q (w 0x1fc428486ee8033 0xe2c43380828053 0x1be207833d05a2 0x6dc34a824b00b5) (w 0x19840dd814900a2 0x1a74016806f01ae 0x1dc00086f70052 0xe9c09e84190856)) (q (w 0x112c251801907c6 0xc42014c1a50026 0xe2434a863d02aa 0x4e4191872b03e2) (w 0x132c22580010036 0x4f420c842b0946 0x4c014846b074e 0x1b842e7402d834a))) (q (q (w 0x1a54272824b06b6 0x6ec0a481b70986 0x33c06b86a50cd2 0xaac014846b005a) (w 0xe9c09e84190842 0x694251801907c6 0x4c03b844b0002 0x61f78013047e)) (q (w 0x409285091081 0x660fe87208027 0xe9c014c1fd0e25 0x8c4290402d8002) (w 0x202dc0130bee 0x7f4037c37f0402 0x11dc08840778002 0x142437481fd0c06)))) (w 0x16c290800100ee 0x1d4a009c013059a 0x1424016405b8402 0x138026))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335011860384760733783),(3,119860593524869),(4,999912927401312391),(6,119860593524871),(8,119860593524883),(9,76472416948593431595958359),(11,3099179116718851170310),(12,131952737648692),(13,16979255381),(14,2292169806059954773563903186337800),(18,1153060607123431581),(19,882795697455374469),(20,109962504765492),(21,6936863888217669286326006142279687),(23,126455917781094),(24,71939646596761015184359593),(27,9076838540037728813191),(35,8486511172590022500448),(36,609136323133382041685091147919),(38,77380587516760990008942679),(43,1085481321462112398),(45,131952737648704),(46,508963389251969097),(47,106690655276233193636855816),(51,1441249191900184631),(52,8892267488468435869836),(55,76472417214315155459596352),(56,12986944727088997072925),(57,1080973873006977129),(58,968373436358566035),(59,9335011834544626786368),(60,564567156693426008650593665181),(61,113949818828313847023517751),(62,8032705744873831707113114852130845),(76,75566055071188231870718099),(78,279807395833728110513388732462),(79,8301967175610688299143),(83,954878033323925636),(92,8117414171977157157004),(95,33618195383758859511485768336414239308130097111057),(101,812122821762991257833175326725),(102,123625283051928447866822660),(110,421967749017621098016838501415330152333316),(112,123153423269952),(114,76472933903327293913424029),(119,194070312574998),(121,16710811732),(122,49187358565167906820731697376048496644),(125,9335097462319832473769),(130,810742502202318980),(131,1026915284316102788),(134,75565944255605904046964895),(137,10847144907794660253702),(144,819750800968704134),(145,12987016787981905879113),(151,4169428083101386858537),(157,72846045736997366971752593),(162,13577884568688433569833),(163,1806001728584532012),(165,4464580496828169379881),(167,14130701413602044862537),(168,207262103035942),(169,102266259734690),(173,307041168638452088749129244700),(174,111225344837124888237309997),(178,633901772789642017670159417489),(180,108313439338637),(182,8191345249716175872154),(183,130306893258909),(188,210013029539887),(189,13503521126143398363185),(193,860289795288826018),(194,51509734935509093791522631834990166022),(195,131957436039345),(201,1085494517682479270),(202,8892371075658985758865),(207,68010121088617062100770900),(214,4169401061503622692881),(216,5192923332063693573856379245240482),(221,76472675441733133778788497),(222,869296994543485073),(223,8892168410377017901201),(227,1652879341253935148),(228,11806208965891655467037),(229,8191219159922933751950),(230,115465919294318281243607103),(234,959367336615452819),(243,74357461319989076585472166),(244,138553498271829),(245,1860043277463117897),(246,1008912431550562358),(261,136351589531702),(262,1878035133500973082),(264,9298023808193998979227),(266,3837386676580475396137),(270,14905446626656480772125),(276,14094443003379419758654),(278,307041168638452088749129302044),(279,307041168527758110209454997532),(281,869298643609600157),(285,1139514621251829917),(288,131957435981998),(291,851279847053607069),(295,11806208974137992675345),(297,14905446628856175190060),(299,1000352269719158940293994381341),(300,1860034479222349855),(305,210013029621791),(306,170427993677865),(310,860288145685758111),(314,117110068543540),(327,100067638714422),(328,17678280272726256659062871672742953437620349178842547730325533),(330,1031444175731146949),(331,963883583378350214),(332,950348591616016516),(335,5838921759),(336,614078107438654725580517310584),(343,954875284611965060),(344,1026932878649892996),(353,74357719596934553157623974),(354,9076798001593970188423),(356,1153060608063275196),(357,131957436039342),(359,3023159),(364,1080990367828877417),(365,31133418946813199529615377),(367,136354743648309),(368,1540287703517159497),(369,136354744139896),(372,15053020595190753755202),(373,990912327162519709),(374,923326993851793540),(376,89464348029149190027550728),(377,932334193106534532),(379,9335137994716411764893),(380,986377388634980484),(382,65894242622850078675615876),(387,126034501605920164077404172),(392,124825723405301817501294636),(393,1153060608667254963),(396,136351522422885),(399,99135754523020228232028167),(400,2251609936497483573855380341899308),(402,1860048774350102601),(403,14130714927699797540944),(409,4169450589554852831249),(411,139100301295703),(416,4169432582853663203376),(426,959364587836383379),(427,9335137992517053178015),(430,279807698175895012607363776544),(432,76471199463488965147525192),(441,855786744209186958),(444,136354743648341),(455,116560313131092),(457,1491011),(458,1139536611148849264),(469,11953940570859454898180),(474,1891562427138105370),(476,227055460081686),(478,436899197338763296),(484,12987070831177568362525),(487,9335065932723455115348),(493,1004416528169443470),(501,14942340134597927993410),(504,12986944724889504325663),(508,188022327468105),(509,936836143399403655),(534,999912929481711761),(535,1441187618040913952),(536,13208364209916567281737),(537,4169432591648816554025),(538,932349588282794129),(540,4169450606599027941417),(541,123157382897760),(545,1071984270166769830),(547,1085497268072390820),(551,9335169515514951745656),(556,138550612820022),(558,512560070679870683213390626860),(559,1139534415614607388),(560,14905446628856040898589),(572,891803996355960967),(574,17613609726801645310645872814238875652),(583,210013029621815),(586,77380587593326033643094178),(589,11806425149670295044137),(591,13429788193594314358828),(592,13429788191944442740780),(595,8892375604550803300525),(596,9445872508949925167261),(600,71637304344289428509073540),(601,1153060607526084765),(611,136353669611573),(612,1823994134176776196),(614,119989097627488584571437060),(618,124830151204845509595897911),(620,633901773564495342406030581917),(631,210562986991686),(637,124809335447748),(640,544757697290698826678812065876),(654,279803768797938281253037219872),(676,15089914069593136472110),(680,262474118076930293647676858374),(683,1751936540138848260),(684,138550545711189),(685,1878015339741216787),(686,1787965337157812228),(687,67102135271651103913255057),(688,1751958533056086060),(690,115460868882579),(691,1878051627853185044),(692,23019110462),(693,31133308234815862091358230),(694,31133418915278655752429609),(695,3547445),(696,227052842434582),(697,1396163716931985415),(701,851216067392225312),(705,14499618272979467206722),(706,1157564208629153856),(708,108202919607636518030991401),(710,3350823),(712,3449129),(713,277332120402588641210264829996),(714,67707741960663479440629905),(715,3547433),(717,14942340130748496445506),(718,1783483730447679532),(719,1860038329325281306),(720,1819512527466643500),(721,1842030525603495980),(724,67),(727,1040432131183337631),(729,8892339564757392293904),(730,3547447),(738,3547457),(741,9335061429123894853728),(742,1819512527936544812),(746,75564874335441879278280861),(747,3481929),(749,77380587593326032837787810),(750,954843394345042004),(753,1134987379439861884),(754,963850593599782998),(755,1008886589873487968),(756,810728206269186100),(761,3449175),(765,1117012568181407864),(767,15302557817),(768,1085497268072390852),(774,194070111068215),(777,3383655),(778,24093073512),(779,3383607),(780,4169387534761150717984),(781,12986944719391476154397),(787,12987016787982039621649),(788,15302295673),(793,3481969),(794,1585320401457225760),(797,14094443002827449352254),(799,3449209),(800,1139516821281816738),(804,105015105691788),(805,99136086640987943144554504),(806,1157561459784024129),(807,227054990180374),(808,210013231210558),(818,89464975227449398050234376),(825,12986944727638283395101),(826,1080943079768596521),(835,1139540462862303411),(855,1860043277261791305),(861,495449289687171103),(863,1441187618913255455),(864,20605184100368234344513846969725632540),(866,136354744402004),(867,436896996973273126),(869,1396163717401862163),(877,995412079304810661),(880,1139540462795194525),(882,11806353092076256960529),(889,13577871053491303743536),(890,436900847075967008),(903,27649843304),(904,1585320401255530525),(911,227055661408278),(923,869299742987010207),(936,1139514621721690274),(940,77380587633858430155210914),(942,981901280825409620),(944,76473265944715673285705885),(945,125358687854678),(947,9150589481488032718968),(950,11806353092076257116189),(953,1116972980930379896),(978,123157449801782),(985,111225344855152482161532969),(995,111225344837137533896237097),(1000,1135026966690889852),(1009,108313439240333),(1010,3383639),(1011,210014305050686),(1012,227054990139423),(1013,3383679),(1014,846764151657357452),(1017,8053588008),(1018,194071185047614),(1019,792729752356135052),(1020,8744711522236567945300),(1025,76472675441738631538270365),(1026,29319919505397767626555414),(1028,4058720597062372016160),(1029,99517077585960),(1032,423374103261970464),(1033,6443139144),(1035,210014103674967),(1036,105558754000960),(1037,4295409704),(1039,3514721),(1040,2892097),(1041,1445708813008764960),(1042,13489864790),(1045,210013029670967),(1046,423374103261872160),(1048,24764071998),(1050,1153060608666992819),(1051,262470492037476332793191841836),(1053,68916889244808477935108253),(1054,29319919473864323361013792),(1055,111229919670200760267186217),(1058,4058707070319363227680),(1060,77380587593335931865440464),(1061,108861181714471),(1062,436896997979717654),(1064,11806353092076122857501),(1065,136903425425460),(1067,136903425425462),(1068,170428664832038),(1069,257511175503540295367743766536),(1071,8265105224756295360654),(1073,188022998622278),(1075,3137879),(1076,1441205211434975263),(1077,999920074226901139),(1078,3449161),(1079,257520848090832965900962103304),(1081,51681207705638),(1083,16913170553),(1084,31435539689723368883929156),(1086,23690199102),(1087,8191219159922732425358),(1090,51681409032230),(1091,1589806406750928928),(1092,29319919527907518889558048),(1093,100067437764742),(1095,3514697),(1099,117658348167263),(1101,74357793388417197140197542),(1104,2292179711696774792755075644727344),(1106,990895282651799685),(1107,391851654179504150),(1108,1135012667535646775),(1109,138003474981060),(1111,53330676514847),(1113,990895282786115731),(1115,1080990368634101844),(1117,72543814246074258574942350),(1118,136353669947512),(1123,990895283188768901),(1125,1080973869852729385),(1126,1130533264211607716),(1128,136354743689336),(1130,436896996973273110),(1138,108312969494662),(1139,9445872508951535780027),(1141,9335178533710396661980),(1142,210013231112254),(1143,995408228597727365),(1144,8892262985418564313228),(1147,981902380337037398),(1148,111225344864159682557190192),(1149,63472786966907651102848931733105393708),(1150,227055459901495),(1151,9335169515514481582200),(1152,1139540462862303419),(1154,9445818439365111021713),(1155,1085481320321261708),(1156,1441187618913443888),(1157,188022327271455),(1161,609136625549358428175966994566),(1162,990904630581108881),(1163,125359358943328),(1164,12101960372664677203976),(1165,12102005474083973177412),(1166,3088737),(1167,12986944728737324990481),(1171,138553498476640),(1172,9335178527112722612397),(1177,1121526065091354820),(1178,55012323650662952535687302),(1179,995348850271567904),(1180,1121527164602982497),(1182,1544788004341030967),(1185,711647912471830561),(1186,138550679609398),(1187,206716307120201),(1188,11806353092075787296797),(1189,74962182511230070920511590),(1190,9335178530960543547549),(1191,12986944728738600329247),(1192,31133418915280305019871273),(1193,9335137996365948010660),(1196,1720428389808480311),(1197,210014103412791),(1199,1085480221950582929),(1200,1720435537305329726),(1201,990912325216346252),(1202,117110136324243),(1206,936862533759000721),(1208,188022998622230),(1212,9335097462319832539309),(1215,1697913688730034217),(1216,963883583378350223),(1217,8818584112559428124831),(1218,99135754568056224505733137),(1219,9076870068535266394247),(1220,99136086609449551411879953),(1222,136902083084340),(1224,1540282755446136851),(1229,9150287688079015387221),(1230,1085481871150932113),(1232,633901773564567400001813487778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675612,get4 s2675612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb639c81ef0e41 0x148203fc0810999 0xfbc0094083923a 0xe9c23287128027) (w 0x9d206cc7210113 0x4c06fc4530a12 0x17cc168886281c7 0x20ac3028655081e)) (q (w 0x1c741f7836109aa 0x6c26585090e16 0x38c03780130896 0x1bc28480d880df) (w 0x7f4000406f8026 0x96431e406f80de 0x38e100874281b3 0x7f400980df005d))) (q (q (w 0x13bc415402f8002 0x53426180310566 0x1a041f783e30ec2 0xe5420c80fb0a12) (w 0x112c00086290946 0xa3c06a84cb0026 0x7f4017806f00ee 0xe9c16c402f8002)) (q (w 0x142404480188063 0x4009802f03fa 0x245c000c00103ea 0x52c2c24013874a) (w 0x13437e80470e62 0xbe1d280010f5e 0x7c4023c0010875 0x1de264846080df)))) (q (q (q (w 0xbe1d2806f005d 0x11c0f686150b11 0xadc37e8749096e 0x1ed432680010efa) (w 0x1cc00087af009a 0x10c2023c51f005e 0x251c31e8613096e 0x11e1d2804680df)) (q (w 0x1934039c00101c1 0xe84017804d0a3e 0x6c4475402f808e 0x11e265839507b2) (w 0x22632781e1086d 0x22206fc585008d 0xadc02d84b70c26 0x4c06f83a701c6))) (q (q (w 0x11a044c001005e 0xe9c3be40478a96 0xc60188453008e 0xbc28481fd0e31) (w 0x22438740df8002 0x4c000803101be 0x53c29e4089805e 0x11c02d84b70112)) (q (w 0x4c000803101be 0x494071881b005e 0x6202dc02f074e 0x18f43f5825b0fce) (w 0x1bc01640198a42 0xe9c02d80290032 0x11c00080310a12 0x66017801301be))))) (q (q (q (q (w 0xbc28481fd0e39 0x419b40198032 0x1d42016c1fd0053 0x47449a402f8fee) (w 0x14dc293822902a6 0x65c0d3866f005e 0x1da017c6fd0daa 0x9f4018c10b0076)) (q (w 0xc7c0178131026e 0x1b2c073829b02d2 0x25e421184210d56 0x11c4251890b04b6) (w 0x1d9400c80130832 0x16d42e280290f62 0x1fac3f286470b2e 0x1484322888f0c7a))) (q (q (w 0x28400086fd08d6 0x13428f855503be 0x43be807304e6 0x22cc08e85e6805f) (w 0x1aac40181030452 0x96c4bc8423129a 0x106423884a31216 0x6400987a50daa)) (q (w 0x1554000868f0496 0x1f94139851f005e 0x1cc290863d0fd6 0xa43d286fd08d6) (w 0xbe000804d0efa 0x24240988031026d 0x16cc272403188d6 0xc7c0188197034e)))) (q (q (q (w 0x108407386cb0536 0x11c4260844704b6 0x17143d887650832 0x223c32385970b6a) (w 0x155423585210c8a 0xf8c2e5852f0d1e 0x4c28f87a5005e 0x9cc014804d0032)) (q (w 0x43be86fd00e6 0x61d383a5005a 0x4e2a2854d0ea9 0xb8a00cc00105c5) (w 0xb7a014c0010752 0x15b4105402d8002 0xadc3db81f90eaa 0x7fc00080291016))) (q (q (w 0xcfc47d402f8052 0xa60ff80288063 0xbe01780010f96 0x1e1a023c255106d) (w 0xe9401780010052 0x23ec16982f08053 0x1f943f5859110c6 0x18d42de85bf067e)) (q (w 0x18341488711081e 0x35423185db02ea 0x1dc412d893707de 0x1a6406a86e70fa6) (w 0x82c1f78001004a 0x1c1c3e081f90eaa 0x43c380190002 0x2341e0859e805f)))))) (q (q (q (q (q (w 0x32c3d9855d013a 0x21b4319859d0056 0x12ec113821b0fca 0x147430286090c16) (w 0xd2c06a840f06ba 0x118c0d4834107de 0x1a6401283188057 0x1f043e987710056)) (q (w 0xc62015c0010fb6 0x7e43aa404d8002 0x13400087070056 0x1edc01780010f82) (w 0x1552015c0010f0e 0x66015801903f2 0x1e2017c1950375 0xc42026c3e30496))) (q (q (w 0x103c4378605056a 0x181202dc3ef08c6 0x118413f406f8622 0x3341054073885e) (w 0x1cc2de87e50772 0x1c442cd82e90b9a 0x16c19f834500de 0x3541f780f101d6)) (q (w 0x1dc43e987c10e0e 0x1c440cc803080ef 0x4dc178861b081e 0x170c3f58591103e) (w 0x35423185bd0b7e 0x166c2e680728063 0xcfc1a2806f0e22 0x72406a83ef00b6)))) (q (q (q (w 0x1f4c3b880770062 0x3541f787070f82 0x16e12d820a8063 0x1cc264893d1321) (w 0x1f2037c0d507de 0x170c1dc881f00fe 0x7c439d806f0b7a 0xc401d803900b6)) (q (w 0x1c1c3e987710856 0x13434c80d507de 0x1c8c00087870052 0x642658013005a) (w 0xea400087b70056 0x42c23e4019874a 0xae23488f88053 0x482016c0d7081d))) (q (q (w 0xc6220843f006a 0x13627684f30ba9 0x1be3a280010e8d 0x14e2039c19104e1) (w 0x1c5a03bc4ab0486 0x177203cc7150036 0x1dca03ec0010036 0x6c3ae407f8a0e)) (q (w 0x141c39d408991ee 0x2762838722811b 0xe3a065c5150f31 0x155429c40cd8a0e) (w 0x3860bb81e281bf 0x1cb2071c5030bc5 0x2fa075c72f0036 0x188c25040bf869e))))) (q (q (q (q (w 0x11cc21240f18b46 0x3ee436898881ef 0x44600d80010f19 0x45638b800100f1) (w 0x1bac00d83a90bb9 0x1b440ff85e90a1e 0x1400786e7073e 0x128c22341198016)) (q (w 0x1f428186ea824f 0x464002800f0016 0x17941cb85dc8257 0x141c0058005001e) (w 0x247a002c1190256 0x14342ee400b81a6 0xe7c03f85dc801f 0x16bc11d407f872e))) (q (q (w 0xb2a069c3130a72 0x466222843f031a 0x3e044800f0bc5 0x3a03ec07d01c5) (w 0xbb4179807f0752 0x23da007c00505f2 0xbb4179807f00fa 0x3c3b9800505f2)) (q (w 0x1f606b824e801f 0x18a03fc3ed0b35 0x229a071c06d065e 0x2012095c10f056e) (w 0x2ea09cc3ed067e 0x3da09ec0b50422 0xab401340f78832 0x16540c08478804f)))) (q (q (q (w 0x16f209fc04f10be 0xea403c414191fa 0x1c5a03cc725070e 0x1c9203cc079073e) (w 0x143403c41498a06 0x4cc0f0853e829f 0x110401a888a8267 0x4540a44035887e)) (q (w 0x6d432089a0822b 0x56604980b28293 0x10420afc4a50c01 0x97c2a040838106) (w 0x15340a4416187ea 0x59e2a684948293 0x20220b4c1cd0a7d 0x21f44a7416b84ce))) (q (q (w 0xf544b1417787ea 0x6f411980b882fb 0x96c37240b98366 0x62e109818282ff) (w 0x8e0118315055d 0x58e10781630305 0x60e0de826906e5 0x127a0c6c46b0a41)) (q (w 0x1f7a0c7c5610c3e 0xff406241958a0e 0x141c37c41a3812a 0x6c62838744834b) (w 0x6ce37c801b0df5 0x1f7a0dac2950841 0x6c3d441cd8a1e 0x12c407b41d38f32))))))) (q (q (q (q (q (q (w 0x11cc20c8295036a 0xc5c18a893281ef 0x180436d812683db 0x3840e341ef8946) (w 0xf3a070c25b02f6 0x153426c417b87b2 0x3c624580f0838f 0x164a0c7c48b031d)) (q (w 0xad409c41fb891a 0x80617f86c08273 0x57a05fc125017d 0x604018415f854e) (w 0x105a018c4e50882 0x3a0c0c3d107fa 0x254048820b800e 0x1e242358708841f))) (q (q (w 0x5ae1fa816a8423 0x8c63cf801b0f1d 0x8ce1ee824b0175 0x40c07e80a70061) (w 0x111c20c8519087e 0x1e42018c4710c02 0x1be2053c01b0002 0x1e207ec7090002)) (q (w 0x10ca03cc51503fe 0x1424392423588a2 0x8fe2e2817e847b 0x178c049837b0ac9) (w 0x14c02781530fa2 0x11402186eb00a2 0x25fc1fc80e08487 0x1e243e884030f56)))) (q (q (q (w 0x1f5c265836b06b6 0x6843f286470b6a 0xf9c31e87eb091e 0x15040d487dd133a) (w 0x5b412883e704fa 0x2bc05880450186 0x1fac32385c50dd6 0x2be02882170c7a)) (q (w 0x144057806700c5 0x17143758217048e 0x2ec033c6b50c8e 0xcac0e540af8616) (w 0x58c06140b18fa2 0x2bc05880950166 0x1c2428f86eb040e 0x19403181df04e6))) (q (q (w 0x23ba032c5210d6a 0x2540a987d101fe 0x2cc05d85e30126 0x8f437582470fda) (w 0x1ad4027805300a2 0x2c60ff8194815f 0x64442f40b38ab2 0x244a024c2410092)) (q (w 0x69c42d40e1852e 0x2cc1d3879a81ff 0x36429041638422 0xe943dc40d982c6) (w 0xec41e3807e82db 0x191440f8083081e 0x1c441b407f8a42 0x86c03f8199067e))))) (q (q (q (q (w 0x72412b861b0502 0x191c2e280d50eda 0x1c60c68645103e 0x1960b180af00c9) (w 0x1ac0c4832908f1 0x62c0a987d10bc6 0x32410980950122 0x1040218243018a)) (q (w 0x19e434d8065008a 0x1f5c45486e500e2 0x1ad40b186eb0eea 0x1eac22c875701b2) (w 0x63432385c5072e 0xe9c3c4816d03f2 0xea43ef81fd0e12 0x424198847880ff))) (q (q (w 0x178c1ea81510fa2 0x20e0608965016e 0x24c2f1813f02a5 0x19c04180c30122) (w 0x11402080430486 0x1c433c869b00ca 0x1bac3ba87d70dca 0x36435a81630812)) (q (w 0xe5c3d584590eae 0x7e40c686470b8a 0x1c241d3878902da 0x1fc1d487df03fa) (w 0x11640fc875704b6 0x194058879a80cb 0x19e44b840c80cb 0x1c52038c50d0165)))) (q (q (q (w 0x7040df407f829e 0x2be12f81768107 0x2c64ac823f0cb5 0x30612d810f10e5) (w 0x103a03fc3a900fd 0x1fc04e40d9867e 0x1c541cb8114813b 0x1fe03f8723013a)) (q (w 0x2204ec5070f15 0x18c187836f0656 0x2122004c04f00d6 0x55c19040638a96) (w 0x19441318635081e 0x207c35f816102f2 0x18f432285c50fd6 0x97c067882d0c8e))) (q (q (w 0x106423884a6822b 0x53e130820c827f 0x58600085070f1d 0x27e1ac809f00d5) (w 0x1f020b1c3d505d5 0x6c038416d8a06 0x5de059879a80e3 0x5e63c6801b03d1)) (q (w 0x62e000801b0f2d 0x1fa0c8c1f900fd 0x141c3c641958a1e 0x6fe05387a08333) (w 0x1e7a088c1110f39 0xe7c075416182c2 0x7a639689450752 0x7a201ac03509d1)))))) (q (q (q (q (q (w 0xcb41b741e98752 0x7a60fb81e8841b 0x1032108c3ad0f71 0x22cc00742138fea) (w 0x10e441b423d914a 0x9061938816847f 0x90e345801b0d19 0x33c1fa882310d1)) (q (w 0x96430283f08493 0x93e3f5895a849b 0x1fa0cac1ff0329 0xcdc3ce425d83fe) (w 0x972131c39f03fe 0x98c10842678a26 0x1d12108c3ad032a 0xe7c1d4874700e2))) (q (q (w 0xd2c12642638406 0x11a441888f8849b 0x98c10881a904b6 0x1a92134c4b503d2) (w 0x6a435d82691306 0x98c0f4827303be 0x260a134c4b50422 0x7a40ef826304e6)) (q (w 0x1a74067816a84e3 0x9a437b834b04e2 0x84413181e9040a 0x1ac33a416b896a) (w 0x260c3584269832e 0x5ac38282690d76 0x12d4260833b065a 0x7a4102827303be)))) (q (q (q (w 0x8c20b5c21104c6 0x9c63e1839f0752 0x8440ca816b1272 0x1e60ca807882d7) (w 0x19aa138c19504e1 0x1a9c2e283fb02fe 0x24cc14f865b0612 0x1e2c0d984ad12c2)) (q (w 0x98c12d819502ee 0x3841088939096a 0x5ac102841908e6 0x7b428b81e903be) (w 0x7b40ff80f683db 0xe7c0708003001a 0x8140f481df0a2e 0x9c4239841902d6))) (q (q (w 0x19b207bc3af00f2 0x16fc3bd87a701f6 0x3ee422828107de 0x9a407d80491285) (w 0x834159803300d6 0x24cc2518119030e 0xea40bb81b3055e 0x145c1d780e10006)) (q (w 0x654102840903be 0xbd413181e904b6 0x11cc20c80f705de 0x8441388939096a) (w 0xbf2019c267073e 0x341054007800e 0x1041b840118022 0xe001820f016a))))) (q (q (q (q (w 0x1304261817b0bb5 0x1e00680068093 0x361eb83e50021 0x3f205ac1fd00fd) (w 0x5a2070c5030a0e 0x45207bc5830c4a 0xfb406c40fb87ea 0x4560e8807e81fb)) (q (w 0x4663eb80010f25 0x33600081f90199 0x8ea03bc54d00ed 0x1d74254804500d2) (w 0xdb42a583570302 0x1a6050845f0d9a 0x142403f824b016d 0x2540c085470f32))) (q (q (w 0x1fa0b5c0a108be 0x131a0bdc0450466 0x27c28041818a8e 0x117c36681bb016e) (w 0x1d74029824b0142 0x105c0c0807f02f6 0x5ee1b1819e813f 0x1004008804507f5)) (q (w 0x5ec04fc09f02f6 0x5aa0c0c0a108be 0x1fc0c084b3082a 0x117c03f824b0a02) (w 0x5ac04f41818142 0x5ea04fc0a108be 0x27e027809f0346 0x149404c8003001d)))) (q (q (q (w 0xd641b4841302f6 0x1a4050845f06c6 0x14240c04003813e 0x117c20b85470f32) (w 0x1e2a001c0030142 0x75c00183ff066e 0x1fa001c4090302 0x7c403f406983ba)) (q (w 0x27e0e7807e8133 0x1fa050c23700fd 0x40403f416b8472 0x40e081807e8203) (w 0x4120bdc1d7040d 0x76c03f410583ae 0x61e125807e8303 0x1fa0cac24700fd))) (q (q (w 0xbdc03f407580ea 0x68e259807e833f 0xcda012c02500fd 0x16c03f41b383ae) (w 0x4f60eb813c80b7 0x1fa018c03100fd 0x4fc03f406580ca 0x126024807e827f)) (q (w 0x1e4203fc36500d9 0x420e7c7990066 0x1aa20e8c3d507c2 0x1e820ebc6a70036) (w 0x1a20edc1cf0036 0x1e62050c09f0142 0x54429041dd875a 0x1d120a8c10f08aa)))))))) (q (q (q (q (q (q (q (w 0x2ca066c25b019a 0x7a628780b38036 0x3ca0f6c3ad0f51 0x11a079c7a90a2a) (w 0x3543b6842f0392 0x7c606a868c808f 0x3ce3d480f304b9 0x1a08ac11506a9)) (q (w 0x249a003c37706ea 0x43c4a541f98222 0xd3401641fd8212 0x7fe1f08914805b) (w 0x38607083970df5 0x38607083a90e0d 0x1e438341a5834a 0x1e607086f9034a))) (q (q (w 0x582070c02300d9 0x80c0e941a58a0a 0x81e1d285090736 0x772105c5130461) (w 0xe943cc420d8036 0x81e1038190841f 0x82e05a83a50415 0xb340f680190419)) (q (w 0x6fa00cc1a50416 0x152c1b684e70092 0x9e40c587f902a2 0x1b3429481970352) (w 0x81c00d806f0002 0x406681e48093 0x6c0c686470b6a 0x67c05f8796819b)))) (q (q (q (w 0x34600d80d10486 0xed416e8347106d 0x86c264801f064a 0x118405580a3044e) (w 0x784093827d0f2e 0x4d407381bf0216 0x77c1c981370cca 0x14a408c80010032)) (q (w 0x171431f863d08d6 0x191444786470b2e 0x81c00d806f031a 0x7e06680870102) (w 0x90c00f85090091 0x6c00c841b0006 0x4066808503ae 0x19ac28480d08007))) (q (q (w 0x428f80190006 0x223c323859708d6 0x63432186330c8a 0xe103801b00de) (w 0x11c40df82b70b11 0xdb427384eb096a 0x62c3fc866b0a96 0x14a40cb81a9034e)) (q (w 0x11ac00080190836 0x1bc0c6863d0c26 0x1ba00fc2070036 0x126103801b04b6) (w 0x1184113810b01e9 0x161c2c0825901b6 0xe4264855d0366 0x9f4001803d0076))))) (q (q (q (q (w 0x7c02486cb0502 0x18f42e285b50b2e 0xe4c235818d0c8e 0x6420d840903be) (w 0x6c03785290232 0x142405a4003840e 0x3fa001c00300f2 0x266c0e74019807a)) (q (w 0x1cb200dc42b0066 0x147c079401f8a0e 0x12604e87a88073 0x1eda051c3a50072) (w 0xd6c2fd40cd8a0e 0x9540d085a281a3 0x10bc2a4827f0506 0xd9c240806281b7))) (q (q (w 0x1cbc00080ea80c7 0x3fe466853681eb 0x76a08cc0b30231 0xcc02d4135837e) (w 0x37607680dc80b7 0x1e200ec4690039 0x6e403c4151840a 0x3e607c8078833f)) (q (w 0x1e20d2c48300f1 0x6bc03c41b38386 0x6e60fa8078835f 0x1e208bc11700f1) (w 0x50c03c40b5816a 0x486092812080f3 0x412083c125020d 0x4942444105824a)))) (q (q (q (w 0x496092817a8287 0x44205fc4cb017d 0x1fa088c3870006 0xcc3e2407f8366) (w 0xd2c41f417b8fa6 0x9cc3db87db01be 0x54c04b800e8387 0x1de204bc11b023e)) (q (w 0xe9c0bc411f8002 0xadc22b821482f3 0x1cc20ebc0330f5e 0x5e43be81d703ee) (w 0x5e6101874902a2 0x1064238835b0069 0x1edc1c381f8806b 0x94c0f1417982f2))) (q (q (w 0x81c3a241a18342 0x128c04c803083af 0x76e0bc879c8063 0x420abc15702b9) (w 0xc341b7415d80a6 0x10c03680e302e6 0x4c407380a080db 0x286084818902a6)) (q (w 0x1a20b9c2c30019 0xf4c00841e1918e 0x116022807e83c7 0x1fe4af815d00d5) (w 0x257c03f835b0021 0x1bcc29c407f8366 0x1f1a0aec21704f6 0x1406941e58696)))))) (q (q (q (q (q (w 0x12ec0cd802a81a7 0xcfc25e88088057 0xe5c3cc419b87e6 0x50442841ed8a2a) (w 0xd2c12441418446 0x18cc0e141f58352 0x147420782170c16 0x1f6c1a584690812)) (q (w 0x7b61cf81ec8387 0xf6a0fcc1af0fed 0x7cc39d42058672 0x82e47885fa840f) (w 0x2e2065c3a70195 0x60c030805303a2 0x140a94061800a 0x54e00287368173))) (q (q (w 0x6520c1c0050475 0x143204195800a 0x6f600281bc841b 0x1d62108c0050531) (w 0x143b04215800a 0x8de002826c8467 0x157a11cc0051005 0x140b3423b800a)) (q (w 0x6ee00281ba82cf 0x71a0b2c00502c9 0x1401741c7800a 0x5260028148805f) (w 0x25a041c0050105 0x140504097800a 0x994167802a800b 0x2861d387988057)))) (q (q (q (w 0xa8203bc44f00ed 0x192403580410652 0x31443f81cb0122 0x2462028053085a) (w 0x91e3e084a30dc1 0x7e40c181590171 0x67c07c806c82b3 0x1040fc81590306)) (q (w 0x21b431980be80db 0x7dc39540f98b2e 0x60e038879882b3 0xfbc1df83c5047d) (w 0x7de1d381d2833f 0x1ea211fc1ed0fbe 0x7b40fb424b8306 0x7b442687a883ef))) (q (q (w 0x94e3ed87870696 0x156c05283b3011d 0x51c2d0857d0992 0x217c19a8980811f) (w 0x26442478028814b 0xa63f287eb0ae2 0x17c42b48261011d 0xa4302812312e2)) (q (w 0xac1f780e901da 0x7641dc85a68053 0x23e1f782b90052 0x15bc2b9802903b1) (w 0x23c1c885f90b6a 0x47423c402987de 0x1a64122823d0376 0x48c33b83bb0152))))) (q (q (q (q (w 0x1744302862f017e 0x1c7c047c4690b1e 0xa409587cb0566 0x1f7c05e81f30e76) (w 0x1dc43e981ed0f52 0x23c12880a48153 0x2a41c887e50ad2 0xa41f7812b0f96)) (q (w 0x102405e81f30e76 0x7b43d487df0f0e 0x1f6c16f87710fa6 0xa63f982530eaa) (w 0xa4359829f040d 0xe9c0f687a90eaa 0xa60f687df03a6 0x138c261838302cd))) (q (q (w 0x524251860108e2 0x15ac047c7cb05be 0x1e1c0f687a903a6 0x7b43d483ef040e) (w 0xa400987f303ee 0xa628787550fbe 0x182430580f90f81 0x11a431385130c22)) (q (w 0x7b43d483ef0f0e 0x2e408685fa8153 0x13cc29b8929095a 0x50c20c844909da) (w 0x83422782cb0886 0x242ca84350242 0x2f605287df03a6 0x59424b83bb1141)))) (q (q (q (w 0xa2c14685270a66 0x102405e8197037a 0x11a41a587df03e6 0x1f6c3d4805d0f96) (w 0x50c44d40bd8f0e 0x14e416484ed095e 0xca431d40bf842a 0x5c403587eb0a66)) (q (w 0x48c07180530c0a 0x48405f83bb089e 0x54c14282870012 0x2f4128826b0512) (w 0x102434c80a90cee 0x1cec04286b30fe6 0x74c3aa802903e6 0x1ea402e87cb0fbe))) (q (q (w 0x263c387db03da 0x172424b83ab0665 0x84156855701fe 0x12bc0254015802a) (w 0x53c0784021895a 0xccc0aa85d30606 0x22ac14d87e30c96 0x1f0400a8021129a)) (q (w 0x1dc433b803d0a26 0x11a405980870102 0x2ec3c387f30056 0x1ea401480b70116) (w 0x74c1f18755048a 0x6ea025c7df03da 0x61409b40538b2a 0x181c2da8597029e))))))) (q (q (q (q (q (q (w 0xf40d581230c22 0x1f4c3b886770096 0x1e1c23480870102 0x1cec05b808b0fe6) (w 0x9143d4802903e6 0x7b40e983e30eaa 0x9ac2ca404b8fbe 0x12c030c0610376)) (q (w 0x1acc204800907c6 0xa40f9873b010a 0x1f7c0e987550f52 0x23a004c7db03da) (w 0x1f7c0e986050d5e 0x12e3c381ed0f52 0x71448285950419 0x1dc1ad896c8117))) (q (q (w 0x7140e9808b02a6 0x12c005867700ef 0x10243d4878707de 0x1f7c0e981c70d32) (w 0x1acc004801303da 0x1d540f9873b010a 0x7b43d487df0052 0x7b43ef81d3074e)) (q (w 0x115c43740098a1e 0x4e42cd400b856e 0x2ac10e83c70782 0x9840ab822c8053) (w 0xe342fa85690c66 0x243e987710052 0xac234834b07de 0x7cc39d87db0fe6)))) (q (q (q (w 0x7b43d487870eaa 0x7b43d480ef0246 0x67a014c7870fb6 0x143c014404b8a56) (w 0x166c19286048053 0x8741e383c1081e 0x2161a583ef0156 0x1dc445280150ced)) (q (w 0x563e083bb0f32 0x253400e829b1155 0x19dc010803d0356 0x1e1c2898014803b) (w 0xeec00482170176 0x21cc02c884a802b 0xa241048295014a 0x253429c815b1156))) (q (q (w 0x144c3e08021003a 0x3c05d816307de 0x20404387df002a 0x21434c88b30052) (w 0x1dc43e987db0056 0x1fcc14f86b30776 0x1e6400482170812 0x1d540f9873b00e2)) (q (w 0x1840f687a90f0e 0x1dc41dd80850d32 0x1c43cc80090fa6 0xac204829f0d66) (w 0x1cec3c387f30fb6 0x7b43d4875503e6 0xec09940158fbe 0x55c2d080dd0992))))) (q (q (q (q (w 0x165c3f58633091e 0x1844302860b0b6a 0x11a41a583ef0246 0x7604380810056) (w 0x14ac02584b90481 0x7400a821f0456 0x1f6c1a584690052 0x1e1c00487d30ee2)) (q (w 0x1cec3f981ed0f52 0x1da004c75503e6 0xb6c047401583da 0xfbc00980150cee) (w 0x1acc3c380710f32 0x1fcc0f9873b053e 0x1d540f687a90812 0x8fc004c1cd0012))) (q (q (w 0x2428680a08027 0x208c4a440098026 0x21ac007401381aa 0x22ec194832b08f2) (w 0x1b40d7811700d6 0xf8c09281bb00a2 0x1acc33b80130d32 0xd2c12681ad0f96)) (q (w 0x77c1f7878700ba 0x1ea43ef81d304b6 0x2413987db03da 0x1f7c0e983a70812) (w 0xfbc0a0401383da 0x35c443802c802b 0x76400b82d6803b 0xadc35785a70ba2)))) (q (q (q (w 0x18742378878802f 0xacc44281130b1a 0x39c00b87cb0886 0xac420d81a500f2) (w 0xcf41ba83850536 0x1fc03981890082 0x5340ba81f9133a 0x6cc0dd804500a6)) (q (w 0x77c1f7801d0cee 0x4c26580b304b6 0xf8c46a80870102 0x5434c87df03a6) (w 0x102414f86b30f0e 0x2413981ed0f52 0x21640ce8550802f 0x17142da86af0502))) (q (q (w 0x35c01686110c0a 0x8640b1807f0cee 0xfbc00b82170442 0x2354043801304b6) (w 0x5434c87df03a6 0xa7c35987d30f0e 0x49400481ed0f52 0xe9c00481df04e6)) (q (w 0x143c0f687df03a6 0x88c28e81b88027 0x101a00ac3ef01aa 0x39406183b703ce) (w 0x29408d80510476 0x35c11b82390cee 0xf8c06981c302de 0x146c139855507de)))))) (q (q (q (q (q (w 0x7d4359805d0f96 0x1e1c20487a90fb6 0x6e428787df03a6 0x243ed80150d32) (w 0x1ea43c380130e76 0x6e439d401583da 0xd3400540178026 0x7ac3c3400b807a)) (q (w 0xba200ec1ed0f52 0x36c30d871101fa 0x8606a85bd0c0a 0xa6016882100f9) (w 0x186c38880fd01ed 0x843f580d507de 0x5a415a88628057 0x1fac06d862d07de))) (q (q (w 0xac30885c50fca 0x542658021003a 0x1e1c00b87710fa6 0x7b43d4800901aa) (w 0x8648381d0803b 0x4f40e0895f0415 0xf8c0dd402b82fa 0x9cc010802a8077)) (q (w 0x13c1b940218012 0x10c3b982370172 0x4ec01d80210082 0x19dc038879903aa) (w 0xfbc45780290d66 0x1ea43c380130e76 0x5c00a840903da 0x8600e86990012)))) (q (q (q (w 0x35c01681a700bd 0x19dc01f803d069a 0x922014c02f0176 0x842015c34d034e) (w 0x13ec1bb8007006e 0x25c09382b1070a 0x2dc05d8043020a 0xac33b81ff114a)) (q (w 0xfbc28d80290d66 0x543c380130e76 0xf8c3d48217002e 0x8411287df03a6) (w 0x7434c81ed0012 0x2e06b800a800f 0xec041826f0b29 0x74c1f180b70126))) (q (q (w 0xb8443386508053 0x181403383f10402 0x33c12f87e90336 0x2c33b80290d66) (w 0x1f7c05980070f96 0x1a640108217044a 0x1e1c00a8017003a 0x2420487d30ee2)) (q (w 0x1cec0f687a907de 0x2e2003c0cb0026 0x31c2fd80510136 0x83a004c42d0192) (w 0x1edc0f687a903d2 0x7b401c4007800e 0xe9c09a400b800e 0x1f34003803303da))))) (q (q (q (q (w 0x1d12009c0070066 0x54400340158406 0x7611a8134802f 0x562010c3a9000d) (w 0x7a40054029874e 0x1c01080148017 0x1e444a88856805b 0x5c00380210066)) (q (w 0x860f680f3005a 0xb60f683ef01e5 0xbe00382031031 0x1c01980130f01) (w 0x4c06080168027 0xa4010802d005e 0x4e28780070042 0x43c0f686c701e5))) (q (q (w 0x1c019879110ae 0x80c00b80130e8a 0xe8c0034013800e 0x77400981ed03b6) (w 0x2c0f6801303b6 0x6fc3e640078a12 0x4e0eb879a8017 0x166a00bc0f50e79)) (q (w 0x186c38883eb01b2 0xf7c0f1402181aa 0xb6162800e8053 0xbe3bd80b30ef1) (w 0x1dea01bc1190f45 0x28c0ed403b823e 0x58c0ff8010807b 0x10600380b4807f)))) (q (q (q (w 0x972021c461008d 0x11ac0a54045800e 0xf9c0c4842c808f 0x8a441581b50172) (w 0xe0c29b85250a4e 0x4fc09386010302 0x11c00584710832 0x3ec0bf86a90cda)) (q (w 0x5c01b85a904b6 0x191c2e284a3007a 0x264290863d0fd6 0xec235819100de) (w 0x405a83a706fa 0x2e003839700ca 0x1554140802503e1 0xde003840904b6))) (q (q (w 0x12e00381871299 0x148432385c5006d 0x6a401d846b0a3e 0xdf403780010f4e) (w 0xee1d281da806f 0x26400b800b006e 0xe9c0328191016a 0x1e1a005c007072e)) (q (w 0x239201bc00704ba 0x22cc27684c3130e 0x12c1f181870466 0x17142174051800e) (w 0x89c10d861103f6 0x2224109840d0636 0xa606a83bb0052 0x96c1f782171021))))))))) (q (q (q (q (q (q (q (w 0x86c22e405381aa 0x2e41e383c1044e 0x149c37a88110bf6 0xa402985370a4a) (w 0xaac028869901aa 0x106409f81270c02 0x16a43e586b308e2 0x96c25184cb07de)) (q (w 0xdc4a8817b053e 0xa60038041074e 0x1cea01bc0070131 0x11401480518132) (w 0x35441e4029800e 0x943e5869900b6 0x15540d4834b00ba 0xe9c0c887870fb6))) (q (q (w 0xa41f784090082 0x3cc003825d000e 0x26343aa40298076 0x1941cb800b0052) (w 0x239a005c0070322 0x1d52014c00702d6 0x140c005403b8a06 0xe5c28180f280a7)) (q (w 0x1c08a40598016 0x26744af80d080b7 0x31443f81cb012a 0x110c002804c80bb) (w 0x81416381970106 0x4fc01f8983006a 0x110a01ac00708e2 0x4744ce829b1236)))) (q (q (q (w 0x6040ca84250986 0x1e1c027805d006a 0x1c2388419074e 0x1c0818026806b) (w 0xb1c0fe8858804f 0xfe0ef803f1306 0xa6c221833d1231 0x130c08e899d025a)) (q (w 0x6040ca827d084a 0x11c401a803f042e 0x14a4204855303be 0xe9c3c3825b0016) (w 0x16c013800f0832 0x14ac3d94027800e 0x11a41a581230936 0x1f2c34c80270fb6))) (q (q (w 0x18cc40f89510792 0x17142da859710da 0x19643c386b30cee 0x2c432d86550cae) (w 0xfbc12d89590a06 0xec00583a7053e 0xe940bc400b8016 0x64402080590016)) (q (w 0x12d4127400b800e 0x14c0058050804f 0x2e003825d000e 0x11c3c8403590ee) (w 0xd445e403b8ef2 0xfe003800b00ca 0x63401880270c79 0x1c00587790076))))) (q (q (q (q (w 0x3540108256804f 0x60448080b88077 0xc4093813f0986 0x1c251800b03de) (w 0x9e2838026808f 0x186c388842f0085 0x7a021c0d50042 0x9e005839d004e)) (q (w 0x175c4c280e30ced 0x23fc2d8829b0046 0x21644a9842709be 0x1a427e88350d0e) (w 0x2c3c384a3030e 0x13740704023800e 0x20d44a984270106 0x128c00584fd013e))) (q (q (w 0x207c01d404d800e 0xa742b340518b8a 0x95c01d859b0c0e 0x96c06a83bd0786) (w 0x1c026806880a7 0x35400c86770af6 0x43c12d80230d32 0x15a011c78708ae)) (q (w 0x8cc00881b700aa 0xeec057404d922a 0x1e1c0158677009a 0x6606b80188057) (w 0x13c1f2876700b9 0x1acc03a800f009a 0x128c20d82470056 0x8c08181810202)))) (q (q (q (w 0x43c22b80190cee 0x96c3c380470f96 0x3e00382730e76 0x2b414e8345060d) (w 0x86c2cd818f0c0e 0x72401d842f00a6 0xef41e1885104ae 0x68200cc25b01aa)) (q (w 0x164440f81310042 0x16f42df85c30c2e 0x1a6406a819b0032 0x115c01180e7001e) (w 0x11c3c387cb021e 0x1f4c39d825b073a 0xfc29480270f32 0x1041c9800b0836))) (q (q (w 0x3e00580490996 0x66005839d0139 0x1a2c140817302b9 0x126c1a584190a32) (w 0x12d445b80430352 0x23b43bc87970212 0x171428388590a7a 0x18f43f586470b6a)) (q (w 0x18cc0a28645103e 0x2c46585210c86 0x10242aa839304b6 0x9cc0078019006a) (w 0x40c01640198082 0x1a427684f7080a 0x37c41a8533001a 0x36003818700ea)))))) (q (q (q (q (q (w 0x7c00580190139 0x8641280198016 0x2404885970009 0x1ecc3b380110c72) (w 0x68c24b84af095a 0x19dc06a8699001a 0x1f6c0d4817f0502 0x9cc2aa873b04b6)) (q (w 0x19ca002c0070812 0x125c00686990036 0x207c0f287b30f96 0x142e085c30c66) (w 0x1554359850d00ca 0x11a4139840903ea 0x1f6c1a5800b0f32 0x1ea40108787000e))) (q (q (w 0x16020800f0032 0x2600581910361 0x14004400d800e 0x6443aa4009800e) (w 0x1c0028009001f 0x25fc03d80a6800b 0x1b82004c25b0a42 0x3544848243042e)) (q (w 0x64c41685c50112 0x20ac08481290cb6 0x1154053815f10e6 0x96c1f784810012) (w 0xe1c28181770946 0x11c400440118016 0xbc4a8846b014e 0x2c28181770022)))) (q (q (q (w 0x104005801f070e 0x55c1174011800a 0xbc484848f0696 0x3542e287eb0c66) (w 0x18f4321810b08ea 0x21cc004882d0c8e 0x119c0d480a70a42 0x5dc08c818b025e)) (q (w 0xe1c005850304b6 0x10400f800707de 0x60c00580050022 0x34002c0050016) (w 0x160038005001e 0x26003800b10a5 0x16003825d0009 0x52a006c0b30071))) (q (q (w 0x6443a2804108aa 0xba007c0070016 0xc403180a30006 0x152c01480b90986) (w 0x1c09f800b00ca 0x1e6400787910a06 0x2c3cb878d0012 0x1c0344003800a)) (q (w 0x3e00381868013 0x192008c0070049 0x1c0c84019800e 0x1e00381e08037) (w 0xf4022839b0199 0x143400280030166 0xcc06640038006 0x2c0cc401f8f5e))))) (q (q (q (q (w 0xe640464021800a 0xc398800b0e5a 0x3ac4a24023800a 0xc005872d0046) (w 0x7e11a801e8007 0x1401081510f6d 0x1e3400f80028047 0x7e00280230016)) (q (w 0x1d2401082030f6d 0xe6c00fc005003e 0x5dc00681d28043 0x14409400d8a1a) (w 0x8d400a40238a0e 0x2c3cc8015839e 0x94005800c804b 0xc01080410046))) (q (q (w 0x2c010809c801b 0x8c08888768047 0x92c00680050016 0x4a002c0210016) (w 0xcc0bb80b3003a 0x8402080050072 0x360058003003e 0x14286851f0029)) (q (w 0x3400580030082 0x1cb4022808c8007 0xe01b80030016 0xc1cb876301e5) (w 0x2e2828798800b 0x1600180050d89 0x36001850311a1 0x4e00183970bfd)))) (q (q (q (w 0xc00783e31075 0xde42838004802b 0x160228003000a 0x41a00ec0370e75) (w 0x12c00480070956 0xf8c00a84f709fe 0x1962003c003001e 0x1a64415865b00a2)) (q (w 0xfbc1d38787000e 0x1400087db0fa6 0x640008755003a 0x1e00280410b52) (w 0x263aa80010ead 0x1c0bb800b0461 0xc00283870166 0x1cea003c045001a))) (q (q (w 0x6c003400b802e 0x1a6406a8618800f 0x6402080010022 0x155400283ef0012) (w 0x2cc36280070996 0x1f0a000c003000a 0x1e00187c102c2 0xe1c00080370015)) (q (w 0x6c022800d000a 0x40bc80048003 0xc009879e8003 0x2402287c08013) (w 0x11400340098006 0x5b2003c009070e 0xe0018007008a 0x142c00140078a0a))))))) (q (w 0x41d281d28007 0xc00c4001870e 0x11400380050002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h63 h64 h76 h92 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675612 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 (R u76 Z1437 76) 92),Z2417,Z3746⟩,⟨Z528,(R (R Z1631 u28 28) u64 64),Z2685,Z3944⟩,⟨Z927,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z4027⟩,⟨(R u85 Z1156 85),(R (R Z2139 u41 41) u44 44),Z3471,Z4107⟩⟩,⟨⟨(R u65 Z67 65),Z1511,(R Z2588 u122 122),Z3816⟩,⟨Z671,Z1727,Z2778,Z3965⟩,⟨Z983,(R u37 Z1961 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4046⟩,⟨Z1193,(R u108 Z2260 108),Z3524,Z4126⟩⟩,⟨⟨Z284,Z1540,Z2642,Z3861⟩,⟨Z766,Z1799,Z2838,Z3987⟩,⟨(R u92 Z1033 92),Z2017,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4066⟩,⟨Z1224,Z2333,Z3617,Z4145⟩⟩,⟨⟨Z382,(R u63 Z1566 63),Z2662,Z3900⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z1846 108),Z2906,Z4009⟩,⟨(R u85 Z1103 85),Z2051,Z3325,Z4083⟩,⟨Z1358,Z2373,Z3665,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),Z2435,Z3760⟩,⟨(R Z533 u12 12),(R u92 Z1639 92),Z2699,Z3949⟩,⟨Z936,(R u101 Z1932 101),(R u58 (R u57 Z2950 57) 58),Z4032⟩,⟨(R u85 Z1166 85),Z2188,Z3500,Z4112⟩⟩,⟨⟨Z88,Z1517,(R Z2593 u122 122),Z3823⟩,⟨Z684,Z1752,Z2793,Z3971⟩,⟨Z996,(R u101 Z1985 101),Z3158,Z4051⟩,⟨Z1200,(R u108 (R u76 Z2265 76) 108),Z3570,Z4130⟩⟩,⟨⟨Z293,Z1544,Z2646,Z3866⟩,⟨(R (R Z775 u75 75) u80 80),Z1811,(R Z2856 u127 127),Z3994⟩,⟨(R u85 Z1060 85),Z2025,Z3303,Z4070⟩,⟨Z1230,Z2345,Z3632,Z4150⟩⟩,⟨⟨(R Z403 u80 80),Z1582,Z2666,Z3906⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2910,Z4013⟩,⟨(R u85 Z1108 85),Z2055,Z3333,Z4087⟩,⟨(R (R Z1367 u25 25) u59 59),Z2383,Z3672,(R (R Z1367 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1481 85),(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨Z956,(R u101 Z1936 101),(R u58 (R u57 Z2954 57) 58),Z4037⟩,⟨(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3510,Z4117⟩⟩,⟨⟨(R u65 Z126 65),Z1527,(R (R Z2615 u49 49) u59 59),Z3828⟩,⟨Z717,Z1761,Z2798,Z3977⟩,⟨(R Z1011 u28 28),(R u101 Z1995 101),(R Z3205 u122 122),Z4056⟩,⟨Z1215,(R u37 Z2278 37),Z3577,Z4135⟩⟩,⟨⟨Z334,Z1553,Z2654,Z3881⟩,⟨Z791,Z1824,(R Z2880 u64 64),Z3998⟩,⟨(R u85 Z1073 85),Z2031,Z3307,Z4074⟩,⟨(R u121 Z1271 121),Z2359,Z3652,Z4155⟩⟩,⟨⟨(R u1 Z408 1),(R Z1601 u127 127),Z2674,Z3911⟩,⟨Z899,(R u101 Z1892 101),(R u121 Z2937 121),Z4019⟩,⟨(R u85 Z1112 85),Z2060,Z3341,Z4097⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2389,Z3718,(R u92 (R u76 Z1423 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1501,(R u121 Z2516 121),Z3792⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2765,Z3958⟩,⟨Z972,Z1957,(R u121 Z3039 121),Z4041⟩,⟨Z1187,(R u108 Z2255 108),Z3517,Z4121⟩⟩,⟨⟨Z151,Z1533,Z2630,Z3832⟩,⟨(R Z721 u80 80),Z1774,(R u63 Z2814 63),Z3982⟩,⟨(R u92 Z1017 92),(R u101 Z1999 101),(R Z3210 u122 122),Z4061⟩,⟨Z1220,Z2325,Z3602,Z4139⟩⟩,⟨⟨Z344,Z1559,Z2658,Z3885⟩,⟨(R Z798 u12 12),(R Z1842 u44 44),Z2887,Z4002⟩,⟨(R u21 Z1080 21),Z2046,Z3318,Z4079⟩,⟨(R (R Z1309 u25 25) u28 28),Z2367,Z3658,Z4159⟩⟩,⟨⟨Z477,Z1614,Z2678,Z3916⟩,⟨Z921,(R u101 Z1898 101),(R u121 Z2941 121),Z4023⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3412,Z4103⟩,⟨(R u92 (R u76 Z1432 76) 92),(R u63 Z2399 63),Z3724,(R u92 (R u76 Z1432 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 (R u76 Z1439 76) 92),Z2421,Z3756⟩,⟨Z530,(R (R Z1632 u28 28) u64 64),Z2686,Z3945⟩,⟨Z929,(R u37 Z1913 37),(R u58 (R u57 Z2947 57) 58),Z4029⟩,⟨(R u85 Z1157 85),(R u108 Z2154 108),Z3488,Z4109⟩⟩,⟨⟨(R u65 Z68 65),Z1512,(R Z2589 u122 122),Z3817⟩,⟨Z674,Z1728,Z2790,Z3966⟩,⟨Z984,(R u37 Z1970 37),(R u92 Z3096 92),Z4047⟩,⟨Z1195,(R u108 Z2261 108),Z3525,Z4127⟩⟩,⟨⟨Z287,Z1541,Z2643,Z3862⟩,⟨(R (R Z771 u75 75) u80 80),Z1808,Z2839,Z3988⟩,⟨(R Z1038 u68 68),Z2019,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4067⟩,⟨Z1227,Z2342,Z3618,Z4146⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R u63 Z1569 63),Z2663,Z3901⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z1855 108),Z2907,Z4010⟩,⟨(R u85 Z1104 85),Z2052,Z3327,Z4084⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2374,Z3666,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1455 21),(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨Z618,(R u92 Z1643 92),(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z941,(R u101 Z1933 101),(R u58 (R u57 Z2951 57) 58),Z4034⟩,⟨(R u85 Z1167 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3505,Z4114⟩⟩,⟨⟨(R u1 Z102 1),Z1518,Z2594,Z3824⟩,⟨Z687,Z1755,Z2794,Z3972⟩,⟨Z1001,(R u101 Z1986 101),Z3178,Z4053⟩,⟨Z1201,(R u108 (R u76 Z2267 76) 108),Z3572,Z4131⟩⟩,⟨⟨(R Z296 u69 69),Z1545,Z2647,Z3868⟩,⟨Z780,Z1813,Z2859,Z3995⟩,⟨(R u85 Z1064 85),Z2028,Z3304,Z4071⟩,⟨Z1232,Z2353,Z3642,Z4151⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z1587,Z2667,Z3907⟩,⟨Z896,(R u101 Z1889 101),Z2911,Z4014⟩,⟨(R u85 Z1109 85),Z2056,Z3335,Z4088⟩,⟨(R Z1393 u75 75),(R u63 Z2385 63),Z3680,(R Z1393 u75 75)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1487 85),(R u108 Z2466 108),Z3784⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3954⟩,⟨Z959,(R u101 Z1937 101),(R u58 (R u57 Z2955 57) 58),Z4038⟩,⟨(R u85 Z1171 85),(R Z2222 u75 75),Z3512,Z4118⟩⟩,⟨⟨(R u65 Z127 65),Z1529,(R (R Z2616 u49 49) u59 59),Z3829⟩,⟨(R (R Z718 u74 74) u80 80),Z1765,Z2802,Z3978⟩,⟨(R Z1013 u28 28),(R u101 Z1996 101),(R Z3206 u122 122),Z4057⟩,⟨Z1216,(R u37 Z2285 37),Z3578,Z4136⟩⟩,⟨⟨Z335,Z1554,Z2655,Z3882⟩,⟨Z792,Z1825,(R Z2881 u64 64),Z3999⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2043,(R Z3313 u127 127),Z4075⟩,⟨(R u121 Z1274 121),Z2361,Z3653,Z4156⟩⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z1606,Z2675,Z3913⟩,⟨Z906,(R u101 Z1894 101),(R u121 Z2938 121),Z4020⟩,⟨Z1128,(R u121 Z2093 121),Z3399,Z4098⟩,⟨(R u92 (R u76 Z1426 76) 92),(R u63 Z2390 63),Z3719,(R u92 (R u76 Z1426 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1503,Z2541,Z3793⟩,⟨Z660,Z1712,Z2766,Z3959⟩,⟨Z980,Z1958,(R u121 Z3040 121),Z4042⟩,⟨Z1189,(R u108 (R u76 Z2256 76) 108),Z3519,Z4122⟩⟩,⟨⟨Z157,Z1536,Z2636,Z3854⟩,⟨(R (R Z723 u74 74) u80 80),Z1785,(R u63 Z2815 63),Z3983⟩,⟨(R u92 Z1020 92),(R u101 Z2000 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4062⟩,⟨Z1221,Z2329,Z3613,Z4142⟩⟩,⟨⟨Z346,(R u63 Z1560 63),Z2659,Z3886⟩,⟨(R Z799 u12 12),(R Z1843 u44 44),Z2893,Z4003⟩,⟨(R u21 Z1081 21),Z2047,Z3319,Z4080⟩,⟨(R u92 Z1325 92),Z2369,Z3660,Z4162⟩⟩,⟨⟨(R Z480 u12 12),Z1620,Z2679,Z3940⟩,⟨Z922,(R u101 Z1901 101),(R u121 Z2942 121),Z4024⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),Z3424,Z4104⟩,⟨(R u92 Z1433 92),(R u63 Z2401 63),Z3733,(R u92 Z1433 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u92 (R u76 Z1440 76) 92),Z2426,Z3758⟩,⟨Z531,(R u92 Z1633 92),Z2689,Z3946⟩,⟨Z930,(R u37 Z1914 37),(R u58 (R u57 Z2948 57) 58),Z4030⟩,⟨(R u85 Z1158 85),(R (R Z2168 u74 74) u122 122),Z3491,Z4110⟩⟩,⟨⟨(R u65 Z71 65),Z1513,(R Z2591 u122 122),Z3820⟩,⟨Z675,Z1737,Z2791,Z3969⟩,⟨Z989,(R u37 Z1971 37),(R u121 Z3137 121),Z4048⟩,⟨Z1197,(R u108 (R u76 Z2262 76) 108),Z3530,Z4128⟩⟩,⟨⟨Z288,Z1542,Z2644,Z3863⟩,⟨(R (R Z772 u75 75) u80 80),Z1809,Z2842,Z3992⟩,⟨(R u21 Z1044 21),Z2022,Z3301,Z4068⟩,⟨Z1228,Z2343,Z3619,Z4148⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R u63 Z1571 63),Z2664,Z3902⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),Z2908,Z4011⟩,⟨(R u85 Z1106 85),Z2053,Z3328,Z4085⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2375,Z3668,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1470 u25 25) u61 61),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨Z625,(R u92 Z1650 92),(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨Z944,(R u101 Z1934 101),(R u58 (R u57 Z2952 57) 58),Z4035⟩,⟨(R u85 Z1168 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3506,Z4115⟩⟩,⟨⟨(R u1 Z103 1),Z1524,Z2600,Z3825⟩,⟨Z688,Z1758,Z2796,Z3974⟩,⟨Z1008,(R u101 Z1987 101),Z3188,Z4054⟩,⟨Z1202,(R u108 (R u76 Z2268 76) 108),Z3574,Z4133⟩⟩,⟨⟨(R Z298 u69 69),Z1546,Z2649,Z3875⟩,⟨Z781,Z1818,Z2862,Z3996⟩,⟨(R u85 Z1066 85),Z2029,Z3305,Z4072⟩,⟨(R u121 Z1265 121),Z2354,Z3645,Z4152⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z1591,Z2668,Z3908⟩,⟨Z897,(R u101 Z1890 101),(R u121 Z2935 121),Z4017⟩,⟨(R u85 Z1110 85),Z2057,Z3337,Z4089⟩,⟨(R u92 Z1421 92),Z2387,Z3708,(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨Z35,Z1496,(R u108 Z2478 108),Z3787⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3956⟩,⟨Z962,(R u101 Z1938 101),(R u58 (R u57 Z2956 57) 58),Z4039⟩,⟨Z1180,(R u108 Z2252 108),Z3514,Z4119⟩⟩,⟨⟨(R u65 Z130 65),Z1530,(R (R Z2618 u49 49) u59 59),Z3830⟩,⟨(R (R Z719 u74 74) u80 80),Z1770,Z2806,Z3979⟩,⟨(R Z1014 u28 28),(R u101 Z1997 101),(R Z3207 u122 122),Z4058⟩,⟨Z1217,(R (R Z2299 u41 41) u61 61),Z3579,Z4137⟩⟩,⟨⟨Z336,(R u63 Z1557 63),Z2656,Z3883⟩,⟨Z793,(R Z1839 u44 44),(R Z2884 u64 64),Z4000⟩,⟨Z1076,Z2044,(R Z3315 u127 127),Z4076⟩,⟨(R u121 Z1277 121),Z2362,Z3654,Z4157⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z1608,Z2676,Z3914⟩,⟨Z908,(R u101 Z1895 101),(R u121 Z2939 121),Z4021⟩,⟨Z1129,(R u121 Z2096 121),Z3403,Z4099⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u63 Z2392 63),Z3721,(R u92 (R u76 Z1428 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1506,Z2580,Z3800⟩,⟨(R Z669 u69 69),Z1723,Z2769,Z3963⟩,⟨Z981,(R u37 Z1959 37),(R u121 Z3041 121),Z4043⟩,⟨Z1190,(R u108 (R u76 Z2258 76) 108),Z3521,Z4124⟩⟩,⟨⟨Z160,Z1537,Z2639,Z3858⟩,⟨Z724,Z1788,(R u63 Z2823 63),Z3984⟩,⟨(R u92 Z1026 92),Z2011,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4063⟩,⟨Z1222,Z2330,Z3614,Z4143⟩⟩,⟨⟨Z353,(R u63 Z1562 63),Z2660,Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1844 u44 44),Z2902,Z4004⟩,⟨(R u21 Z1085 21),Z2049,Z3321,Z4081⟩,⟨(R (R Z1339 u74 74) u122 122),Z2371,Z3661,Z4163⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z1628 u28 28) u64 64),Z2682,Z3942⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4025⟩,⟨(R u21 Z1142 21),Z2117,Z3446,Z4105⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2412,Z3735,(R u92 (R u76 Z1434 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u92 Z1442 92),(R Z2429 u127 127),Z3759⟩,⟨Z532,(R u92 Z1637 92),Z2698,Z3948⟩,⟨Z932,Z1931,(R u58 (R u57 Z2949 57) 58),Z4031⟩,⟨(R u85 Z1159 85),Z2170,Z3495,Z4111⟩⟩,⟨⟨(R (R Z87 u68 68) u74 74),Z1514,(R Z2592 u122 122),Z3821⟩,⟨Z683,Z1750,Z2792,Z3970⟩,⟨Z995,Z1983,(R u121 Z3138 121),Z4050⟩,⟨Z1199,(R u108 (R u76 Z2264 76) 108),Z3563,Z4129⟩⟩,⟨⟨Z290,Z1543,Z2645,Z3864⟩,⟨(R (R Z773 u75 75) u80 80),Z1810,Z2851,Z3993⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,Z3302,Z4069⟩,⟨Z1229,Z2344,Z3620,Z4149⟩⟩,⟨⟨(R Z402 u68 68),(R u63 Z1572 63),Z2665,Z3903⟩,⟨Z883,(R u37 Z1879 37),Z2909,Z4012⟩,⟨(R u85 Z1107 85),Z2054,Z3331,Z4086⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2382,Z3670,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨(R Z642 u5 5),(R Z1656 u80 80),(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z945,(R u101 Z1935 101),(R u58 (R u57 Z2953 57) 58),Z4036⟩,⟨(R u85 Z1169 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3508,Z4116⟩⟩,⟨⟨(R u1 Z104 1),Z1525,Z2613,Z3826⟩,⟨Z705,Z1760,Z2797,Z3976⟩,⟨(R Z1010 u28 28),(R u101 Z1988 101),Z3198,Z4055⟩,⟨Z1214,(R u108 (R u76 Z2269 76) 108),Z3575,Z4134⟩⟩,⟨⟨Z331,Z1548,Z2652,Z3880⟩,⟨Z787,Z1822,Z2869,Z3997⟩,⟨(R u85 Z1068 85),Z2030,Z3306,Z4073⟩,⟨(R u121 Z1268 121),Z2358,Z3649,Z4154⟩⟩,⟨⟨Z406,Z1596,Z2669,Z3909⟩,⟨Z898,(R u101 Z1891 101),(R u121 Z2936 121),Z4018⟩,⟨(R u85 Z1111 85),Z2058,Z3339,Z4095⟩,⟨(R u92 Z1422 92),(R u63 Z2388 63),Z3716,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,(R Z2485 u80 80),Z3789⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2753,Z3957⟩,⟨Z969,(R u101 Z1941 101),(R u121 Z3027 121),Z4040⟩,⟨Z1182,(R u108 (R u76 Z2253 76) 108),Z3515,Z4120⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),Z1532,(R Z2619 u59 59),Z3831⟩,⟨(R (R Z720 u74 74) u80 80),Z1773,(R u63 Z2811 63),Z3981⟩,⟨(R Z1015 u28 28),(R u101 Z1998 101),(R Z3209 u122 122),Z4060⟩,⟨Z1218,(R u101 Z2317 101),Z3591,Z4138⟩⟩,⟨⟨Z343,Z1558,Z2657,Z3884⟩,⟨Z797,(R Z1840 u44 44),(R Z2885 u64 64),Z4001⟩,⟨(R u21 Z1078 21),Z2045,Z3317,Z4077⟩,⟨Z1288,Z2365,Z3656,Z4158⟩⟩,⟨⟨Z466,Z1609,Z2677,Z3915⟩,⟨Z920,(R u101 Z1896 101),(R u121 Z2940 121),Z4022⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),Z3408,Z4100⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u63 Z2394 63),Z3722,(R u92 (R u76 Z1430 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1507,Z2586,Z3810⟩,⟨(R Z670 u69 69),Z1726,Z2775,Z3964⟩,⟨Z982,(R u37 Z1960 37),Z3052,Z4045⟩,⟨Z1191,(R u108 (R u76 Z2259 76) 108),Z3522,Z4125⟩⟩,⟨⟨Z247,Z1539,Z2641,Z3860⟩,⟨Z730,Z1797,Z2829,Z3985⟩,⟨(R u92 Z1030 92),Z2016,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4065⟩,⟨Z1223,Z2332,Z3616,Z4144⟩⟩,⟨⟨Z379,(R u63 Z1563 63),Z2661,Z3897⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,Z2903,Z4008⟩,⟨Z1102,Z2050,Z3322,Z4082⟩,⟨Z1341,Z2372,Z3663,Z4165⟩⟩,⟨⟨Z525,(R (R Z1629 u28 28) u64 64),Z2684,Z3943⟩,⟨Z926,(R u37 Z1907 37),(R u121 Z2944 121),Z4026⟩,⟨(R u21 Z1144 21),(R u58 Z2134 58),Z3470,Z4106⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2415,Z3737,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
