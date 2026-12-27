import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1460180 : Store4 := (node (node (node (node (node (lf 57349) (lf 68723839311917) (lf 17248821441) (lf 57349)) (node (lf 12013756563) (lf 13758931085) (lf 3490133) (lf 12013756563)) (node (lf 8191210140627843104918) (lf 53332555817045) (lf 131956697071716) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 16175145161) (lf 15906250925) (lf 15906250925))) (node (node (lf 2617434119) (lf 1441187619047702576) (lf 3326221) (lf 2617434119)) (node (lf 117110136283283) (lf 62128917192781) (lf 3244397) (lf 117110136283283)) (node (lf 88521357631633) (lf 15101321375) (lf 88521357631633) (lf 88521357631633)) (node (lf 1450033) (lf 1080994217999302828) (lf 1450033) (lf 1450033))) (node (node (lf 40133852274697) (lf 1026932878649892996) (lf 3408169) (lf 40133852274697)) (node (lf 10671546503) (lf 8855378520966094717072) (lf 3359103) (lf 10671546503)) (node (lf 125905424130181) (lf 140752589553824) (lf 125905424130181) (lf 125905424130181)) (node (lf 12148170899) (lf 2056419) (lf 12148170899) (lf 12148170899))) (node (node (lf 87420906365063) (lf 99135754527527676485861384) (lf 3506497) (lf 87420906365063)) (node (lf 10404224882845128286226) (lf 14295793812) (lf 1474612) (lf 10404224882845128286226)) (node (lf 11342766245) (lf 62129454227529) (lf 11342766245) (lf 11342766245)) (node (lf 1581237) (lf 1711436585126035516) (lf 1581237) (lf 1581237)))) (node (node (node (lf 1204359) (lf 139101174472861) (lf 3219847) (lf 1204359)) (node (lf 29138736029715) (lf 7449731087) (lf 3318163) (lf 29138736029715)) (node (lf 35736342749213) (lf 53332555767837) (lf 35736342749213) (lf 35736342749213)) (node (lf 15906349229) (lf 68727060930637) (lf 15906349229) (lf 15906349229))) (node (node (lf 13355786375) (lf 12953559201) (lf 3277079) (lf 13355786375)) (node (lf 117110136348821) (lf 62128917192721) (lf 3441009) (lf 117110136348821)) (node (lf 123705863954577) (lf 1843297) (lf 123705863954577) (lf 123705863954577)) (node (lf 35737416605737) (lf 7584210991) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 110510650499207) (lf 13893181639) (lf 3162411) (lf 110510650499207)) (node (lf 10330573015638421454868) (lf 14295916691) (lf 105562780467216) (lf 10330573015638421454868)) (node (lf 1026915284316102788) (lf 13134568226422339960868) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 33538661720085) (lf 137454121795762) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 82209907429036952849055752) (lf 1044949476249747592) (lf 3408201) (lf 82209907429036952849055752)) (node (lf 981886983952621714) (lf 14094483606) (lf 131953475846196) (lf 981886983952621714)) (node (lf 11342749833) (lf 16175145189) (lf 11342749833) (lf 11342749833)) (node (lf 1581209) (lf 140754468946156) (lf 1581209) (lf 1581209)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 3293443) (lf 13221568645)) (node (lf 46731190542357) (lf 16040714439) (lf 3473761) (lf 46731190542357)) (node (lf 35736342732825) (lf 1826911) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449468943) (lf 139104396091621) (lf 7449468943) (lf 7449468943))) (node (node (lf 7305658333200028598407) (lf 117111747322053) (lf 3473689) (lf 7305658333200028598407)) (node (lf 17044108140551) (lf 123709085556937) (lf 3252619) (lf 17044108140551)) (node (lf 123705863938193) (lf 12986944728738600452128) (lf 123705863938193) (lf 123705863938193)) (node (lf 62126769446953) (lf 131957436039342) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7379454317793297612932) (lf 13490512007) (lf 3391797) (lf 7379454317793297612932)) (node (lf 10268893333) (lf 1531274456747122756) (lf 98966515908636) (lf 10268893333)) (node (lf 11342766215) (lf 1044961022799544484) (lf 11342766215) (lf 11342766215)) (node (lf 1387141674136010772) (lf 16980598971) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 7674638256168252850312) (lf 1794253) (lf 3539273) (lf 7674638256168252850312)) (node (lf 846763051944411276) (lf 48933972287513) (lf 1835104) (lf 846763051944411276)) (node (lf 1433773) (lf 1974505) (lf 1433773) (lf 1433773)) (node (lf 12550824091) (lf 210014103650366) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 13221666949) (lf 4362592303) (lf 3449251) (lf 13221666949)) (node (lf 46732801122309) (lf 62127843434569) (lf 3391845) (lf 46732801122309)) (node (lf 53328528744465) (lf 6510338079) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226791) (lf 139104396091565) (lf 12819226791) (lf 12819226791))) (node (node (lf 40134925950983) (lf 125908377247941) (lf 3391773) (lf 40134925950983)) (node (lf 87421443301511) (lf 132506252353737) (lf 3416479) (lf 87421443301511)) (node (lf 55528894308389) (lf 141302345490593) (lf 55528894308389) (lf 55528894308389)) (node (lf 132503030849681) (lf 13577312604388730732592) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 112709673787525) (lf 99135754527527676485877828) (lf 3350935) (lf 112709673787525)) (node (lf 10268876937) (lf 12544200349672429617172) (lf 1294366) (lf 10268876937)) (node (lf 10920940892388331929636) (lf 130857454813382) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12685058213) (lf 208915598770268) (lf 12685058213) (lf 12685058213))) (node (node (lf 10134659219) (lf 14027432133) (lf 3293515) (lf 10134659219)) (node (lf 86441664369572614550765582) (lf 16846151899) (lf 109964048269376) (lf 86441664369572614550765582)) (node (lf 4094042157) (lf 15638012073) (lf 4094042157) (lf 4094042157)) (node (lf 68723570860085) (lf 141304224686305) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 141838207991812) (lf 68723839311901) (lf 1157563658807279808) (lf 141838207991812)) (node (lf 7748434236364146507923) (lf 15906480269) (lf 3539285) (lf 7748434236364146507923)) (node (lf 8191210140627843072142) (lf 68725718605909) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12684992677) (lf 1941613) (lf 12684992677) (lf 12684992677))) (node (node (lf 4765048839) (lf 1441187619047702560) (lf 3211535) (lf 4765048839)) (node (lf 117108257235077) (lf 62128917192777) (lf 3211631) (lf 117108257235077)) (node (lf 123705863954589) (lf 123710025097375) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737416622121) (lf 1135039063399170220) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 40134926016521) (lf 1026937276964839556) (lf 3424553) (lf 40134926016521)) (node (lf 711652314142883974) (lf 8855446076609906966672) (lf 3383707) (lf 711652314142883974)) (node (lf 125905692565637) (lf 1876195) (lf 125905692565637) (lf 125905692565637)) (node (lf 12550824083) (lf 2056403) (lf 12550824083) (lf 12550824083))) (node (node (lf 96217938927759) (lf 110514274869385) (lf 3522881) (lf 96217938927759)) (node (lf 87421711769747) (lf 14967005383) (lf 105565196386356) (lf 87421711769747)) (node (lf 11879653543) (lf 62129454227497) (lf 11879653543) (lf 11879653543)) (node (lf 1482921) (lf 1711436585126035516) (lf 1482921) (lf 1482921)))) (node (node (node (lf 9798992004) (lf 103915996946589) (lf 3227907) (lf 9798992004)) (node (lf 46730922074131) (lf 14966989007) (lf 3375457) (lf 46730922074131)) (node (lf 35736342749209) (lf 68725987057693) (lf 35736342749209) (lf 35736342749209)) (node (lf 15906218125) (lf 68727060930605) (lf 15906218125) (lf 15906218125))) (node (node (lf 11208417415) (lf 17248559265) (lf 3375385) (lf 11208417415)) (node (lf 117110136283269) (lf 123709085573321) (lf 3457393) (lf 117110136283269)) (node (lf 88521223381137) (lf 53332690051153) (lf 88521223381137) (lf 88521223381137)) (node (lf 62125695672361) (lf 1648379043718479918) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 110510650499205) (lf 13893181639) (lf 3195179) (lf 110510650499205)) (node (lf 10330573011789929414664) (lf 1794259) (lf 109960827043856) (lf 10330573011789929414664)) (node (lf 1368103) (lf 130307766132933) (lf 1368103) (lf 1368103)) (node (lf 169328817643556) (lf 2105577) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 6493974569610265067656) (lf 1044949476249731208) (lf 3424585) (lf 6493974569610265067656)) (node (lf 85835946946058649289785356) (lf 14899789974) (lf 1572928) (lf 85835946946058649289785356)) (node (lf 385069) (lf 1908965) (lf 385069) (lf 385069)) (node (lf 1384601) (lf 140754468946108) (lf 1384601) (lf 1384601)))) (node (node (node (lf 11074117765) (lf 35738356244511) (lf 3326211) (lf 11074117765)) (node (lf 46730922074117) (lf 16040845519) (lf 3490145) (lf 46730922074117)) (node (lf 53328528777241) (lf 6510338139) (lf 53328528777241) (lf 53328528777241)) (node (lf 11879702695) (lf 132507057823949) (lf 11879702695) (lf 11879702695))) (node (node (lf 1122313) (lf 125908377215173) (lf 3490073) (lf 1122313)) (node (lf 1252017190627065862) (lf 132505178579145) (lf 3449251) (lf 1252017190627065862)) (node (lf 123705863905425) (lf 12986944728738332016672) (lf 123705863905425) (lf 123705863905425)) (node (lf 62125695639569) (lf 1974385) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 9887797121270329483268) (lf 1695943) (lf 3424565) (lf 9887797121270329483268)) (node (lf 10805780631) (lf 12544200349672429617172) (lf 1277980) (lf 10805780631)) (node (lf 11745419399) (lf 15637995687) (lf 11745419399) (lf 11745419399)) (node (lf 1387141674136010772) (lf 16846119099) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 7674638256168252833928) (lf 14631420108) (lf 3195211) (lf 7674638256168252833928)) (node (lf 846764701413179532) (lf 53332287234073) (lf 1867876) (lf 846764701413179532)) (node (lf 1532077) (lf 16175145161) (lf 1532077) (lf 1532077)) (node (lf 1548349) (lf 17249050865) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13221798021) (lf 4362592287) (lf 3514795) (lf 13221798021)) (node (lf 117108257235091) (lf 62128917192783) (lf 3424613) (lf 117108257235091)) (node (lf 53330676293657) (lf 15101321435) (lf 53330676293657) (lf 53330676293657)) (node (lf 11745419407) (lf 139104127590605) (lf 11745419407) (lf 11745419407))) (node (node (lf 22541666164741) (lf 125907840311429) (lf 3359007) (lf 22541666164741)) (node (lf 10671562903) (lf 123709085524113) (lf 3441021) (lf 10671562903)) (node (lf 55528088969221) (lf 123709957996704) (lf 55528088969221) (lf 55528088969221)) (node (lf 132503030833297) (lf 141303419363565) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 99135164195684672269221896) (lf 3375425) (lf 95118293082253)) (node (lf 720660063086346376) (lf 14295908548) (lf 105563719991326) (lf 720660063086346376)) (node (lf 10920940888539839889416) (lf 130857454813350) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12685058197) (lf 208915598770236) (lf 12685058197) (lf 12685058197))) (node (node (lf 10403094675) (lf 15906513101) (lf 3342667) (lf 10403094675)) (node (lf 88521357615255) (lf 14967070875) (lf 125357211287616) (lf 88521357615255)) (node (lf 7315267629) (lf 16175145189) (lf 7315267629) (lf 7315267629)) (node (lf 35738221977645) (lf 141304224555201) (lf 35738221977645) (lf 35738221977645))))) (node (node (node (node (lf 1106053) (lf 68723570810909) (lf 3187075) (lf 1106053)) (node (lf 1220629) (lf 6376005711) (lf 3359067) (lf 1220629)) (node (lf 8191210140077751713934) (lf 53332555767885) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11611185293) (lf 68727060930661) (lf 11611185293) (lf 11611185293))) (node (node (lf 10134560903) (lf 1441187619047604256) (lf 3440913) (lf 10134560903)) (node (lf 99516339626117) (lf 53331750363153) (lf 3285391) (lf 99516339626117)) (node (lf 88521357598865) (lf 14967070879) (lf 88521357598865) (lf 88521357598865)) (node (lf 62125695688745) (lf 1957999) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 40134926082057) (lf 1630279) (lf 3506473) (lf 40134926082057)) (node (lf 1253401) (lf 1745107) (lf 3539327) (lf 1253401)) (node (lf 125906229436549) (lf 1603340847951945764) (lf 125906229436549) (lf 125906229436549)) (node (lf 102266662445202) (lf 2056371) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 927837191354310790) (lf 1044949476249747652) (lf 3547567) (lf 927837191354310790)) (node (lf 837756402579759250) (lf 14899888326) (lf 109963242962996) (lf 837756402579759250)) (node (lf 11342766217) (lf 57731139051561) (lf 11342766217) (lf 11342766217)) (node (lf 1482905) (lf 141304224768237) (lf 1482905) (lf 1482905)))) (node (node (node (lf 2483101701) (lf 139100905971869) (lf 3252619) (lf 2483101701)) (node (lf 46732801122323) (lf 16040730831) (lf 3408225) (lf 46732801122323)) (node (lf 53328528793625) (lf 68725718556701) (lf 53328528793625) (lf 53328528793625)) (node (lf 1433647) (lf 68726792429613) (lf 1433647) (lf 1433647))) (node (node (lf 13355901063) (lf 1613893) (lf 3408153) (lf 13355901063)) (node (lf 1237015) (lf 132505178595529) (lf 3482023) (lf 1237015)) (node (lf 123705863938201) (lf 12986944728738600517712) (lf 123705863938201) (lf 123705863938201)) (node (lf 62126769446957) (lf 16175194319) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110511187435657) (lf 1646791) (lf 3244331) (lf 110511187435657)) (node (lf 10330573015638421454856) (lf 1728659) (lf 125353990062096) (lf 10330573015638421454856)) (node (lf 161631296610310) (lf 1062977070778040516) (lf 161631296610310) (lf 161631296610310)) (node (lf 169328817643540) (lf 2097384) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 7674566190327676371080) (lf 181425459019852) (lf 3457353) (lf 7674566190327676371080)) (node (lf 103914654638235) (lf 53332287332425) (lf 1638472) (lf 103914654638235)) (node (lf 483373) (lf 15638241481) (lf 483373) (lf 483373)) (node (lf 105565197238424) (lf 139105000063164) (lf 105565197238424) (lf 105565197238424)))) (node (node (node (lf 13221601413) (lf 4362592315) (lf 3350935) (lf 13221601413)) (node (lf 46732801155093) (lf 1712209) (lf 3514795) (lf 46732801155093)) (node (lf 53330676293661) (lf 53332690034719) (lf 53330676293661) (lf 53330676293661)) (node (lf 11879702671) (lf 132507057823917) (lf 11879702671) (lf 11879702671))) (node (node (lf 22541666164743) (lf 117111478853765) (lf 3522841) (lf 22541666164743)) (node (lf 87421443301523) (lf 132506252353741) (lf 3219847) (lf 87421443301523)) (node (lf 1351717) (lf 12986944727638820388896) (lf 1351717) (lf 1351717)) (node (lf 62126769446929) (lf 13577312605488510992432) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 9887797121271134789636) (lf 1630343) (lf 3506485) (lf 9887797121271134789636)) (node (lf 10268893321) (lf 1531274456747122708) (lf 105563585773596) (lf 10268893321)) (node (lf 95668787273862) (lf 15235342503) (lf 95668787273862) (lf 95668787273862)) (node (lf 12148170917) (lf 138555311210682) (lf 12148170917) (lf 12148170917))) (node (node (lf 1204243) (lf 1679437) (lf 3244363) (lf 1204243)) (node (lf 1302559) (lf 1794139) (lf 1966192) (lf 1302559)) (node (lf 1532079) (lf 1908937) (lf 1532079) (lf 1532079)) (node (lf 35738222026805) (lf 17249050849) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 1105927) (lf 105565935583406) (lf 3547567) (lf 1105927)) (node (lf 99516339626131) (lf 53331750395977) (lf 3506533) (lf 99516339626131)) (node (lf 53330676293649) (lf 123710025195679) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040452263) (lf 139104127590573) (lf 16040452263) (lf 16040452263))) (node (node (lf 40133852209157) (lf 125908377182341) (lf 3522847) (lf 40133852209157)) (node (lf 10268893319) (lf 132505178546321) (lf 3506557) (lf 10268893319)) (node (lf 125905692598437) (lf 140752589668512) (lf 125905692598437) (lf 125905692598437)) (node (lf 8855301943827497320616) (lf 8892402629997261095088) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 112710479126669) (lf 99135754527523827993837576) (lf 3408193) (lf 112710479126669)) (node (lf 17044376608787) (lf 14295908500) (lf 1376296) (lf 17044376608787)) (node (lf 10920940892388331929608) (lf 127558517047462) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12148056213) (lf 208915598639164) (lf 12148056213) (lf 12148056213))) (node (node (lf 12013707411) (lf 14027432077) (lf 3391829) (lf 12013707411)) (node (lf 122606352326811) (lf 16846119067) (lf 131954281152576) (lf 122606352326811)) (node (lf 4094009357) (lf 132506789388457) (lf 4094009357) (lf 4094009357)) (node (lf 35738221977629) (lf 17248952545) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 1204357) (lf 103916399665309) (lf 3195139) (lf 1204357)) (node (lf 15944596496403) (lf 7449862223) (lf 3277149) (lf 15944596496403)) (node (lf 1318945) (lf 68725987057749) (lf 1318945) (lf 1318945)) (node (lf 15906218149) (lf 62129722662989) (lf 15906218149) (lf 15906218149))) (node (node (lf 11208302727) (lf 1441187618913386528) (lf 3211543) (lf 11208302727)) (node (lf 117108525670533) (lf 62127843385361) (lf 3408241) (lf 117108525670533)) (node (lf 123705863954585) (lf 1008928926708908190) (lf 123705863954585) (lf 123705863954585)) (node (lf 62126769446959) (lf 7584211023) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 92918464454791) (lf 179225630400518) (lf 3522857) (lf 92918464454791)) (node (lf 10330320810210796666888) (lf 14698586323) (lf 1179664) (lf 10330320810210796666888)) (node (lf 810742502202318980) (lf 1603338648727093284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482805) (lf 1859795) (lf 1482805) (lf 1482805))) (node (node (lf 82209907429036952849072136) (lf 1044945627757707400) (lf 3211591) (lf 82209907429036952849072136)) (node (lf 981886983818403986) (lf 14899888278) (lf 125356405981236) (lf 981886983818403986)) (node (lf 11879653541) (lf 62129453998121) (lf 11879653541) (lf 11879653541)) (node (lf 1581225) (lf 141304224653501) (lf 1581225) (lf 1581225)))) (node (node (node (lf 11074084997) (lf 9298023808194401697964) (lf 3260675) (lf 11074084997)) (node (lf 29139004497941) (lf 14027448463) (lf 3440993) (lf 29139004497941)) (node (lf 53330676293663) (lf 105181121517887267174711324) (lf 53330676293663) (lf 53330676293663)) (node (lf 3288719399) (lf 13429734148748914294828) (lf 3288719399) (lf 3288719399))) (node (node (lf 13356032135) (lf 55531042054213) (lf 3424537) (lf 13356032135)) (node (lf 17044108140563) (lf 123709085573265) (lf 3539313) (lf 17044108140563)) (node (lf 106113677893777) (lf 12986944728738600517664) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737416572945) (lf 16175194287) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110512261177481) (lf 13490512007) (lf 3309867) (lf 110512261177481)) (node (lf 10330573015638421438472) (lf 1744981) (lf 1245208) (lf 10330573015638421438472)) (node (lf 11745435815) (lf 1062977070778040484) (lf 11745435815) (lf 11745435815)) (node (lf 169328347742228) (lf 16980599003) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 7674638247921714299016) (lf 1695949) (lf 3490121) (lf 7674638247921714299016)) (node (lf 720662262378037388) (lf 53332287332377) (lf 1736788) (lf 720662262378037388)) (node (lf 163831125229612) (lf 15638241449) (lf 163831125229612) (lf 163831125229612)) (node (lf 12685107355) (lf 140754468831420) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 11074183301) (lf 35738356146207) (lf 3416479) (lf 11074183301)) (node (lf 46732801187861) (lf 53331750412361) (lf 3539297) (lf 46732801187861)) (node (lf 35736342700049) (lf 6510338127) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040468655) (lf 139104396091597) (lf 16040468655) (lf 16040468655))) (node (node (lf 40133852209159) (lf 125907571875973) (lf 3293467) (lf 40133852209159)) (node (lf 10268893331) (lf 123709085556881) (lf 3391869) (lf 10268893331)) (node (lf 55528357437477) (lf 141302345490641) (lf 55528357437477) (lf 55528357437477)) (node (lf 97318524493969) (lf 13577312605488242360368) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 86321394720901) (lf 1646665) (lf 3522869) (lf 86321394720901)) (node (lf 10805780629) (lf 1531272257522401300) (lf 138548935098396) (lf 10805780629)) (node (lf 1384489) (lf 16040648871) (lf 1384489) (lf 1384489)) (node (lf 12148170901) (lf 2072701) (lf 12148170901) (lf 12148170901))) (node (node (lf 1812127763) (lf 7315529805) (lf 3260747) (lf 1812127763)) (node (lf 86441664369572614550798358) (lf 1558297154291458074) (lf 2064508) (lf 86441664369572614550798358)) (node (lf 12483674284) (lf 1908905) (lf 12483674284) (lf 12483674284)) (node (lf 68723839311931) (lf 17249050817) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1543577607) (lf 1581121) (lf 3178765) (lf 1543577607)) (node (lf 117108525670547) (lf 62127843418185) (lf 3539301) (lf 117108525670547)) (node (lf 88521357631641) (lf 15101321423) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040452239) (lf 130307497500845) (lf 16040452239) (lf 16040452239))) (node (node (lf 22541666230281) (lf 954875284611965060) (lf 3227943) (lf 22541666230281)) (node (lf 10671546515) (lf 8855446076609906966728) (lf 3539325) (lf 10671546515)) (node (lf 125906229469349) (lf 1153045214564843680) (lf 125906229469349) (lf 125906229469349)) (node (lf 12550840499) (lf 9445818464106941382832) (lf 12550840499) (lf 12550840499))) (node (node (lf 9961593105864873598982) (lf 99135754527527676485877768) (lf 3440961) (lf 9961593105864873598982)) (node (lf 32437673631771) (lf 117112082825364) (lf 105564391079976) (lf 32437673631771)) (node (lf 10920940892388331913224) (lf 130857454583974) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 846776247694688404) (lf 1711436585126035516) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 10403111059) (lf 15906480325) (lf 3424597) (lf 10403111059)) (node (lf 7010483411371519295630) (lf 1126021967331868826) (lf 125357748158536) (lf 7010483411371519295630)) (node (lf 11879686309) (lf 15638241481) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311925) (lf 17248952513) (lf 68723839311925) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def p1460180 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e21784b3091d 0x141620c84bb07b1 0x12da24cc4b90931 0x142624685078972) (w 0xb741c880190481 0xb1c1e783e905b6 0x3cc0f780e88a17 0x27c005450d81de)) (q (w 0x143e16d82dd0032 0x14461f483c305b9 0xb7a289c4c30981 0x117228ac0ab046a) (w 0x12d423945178972 0x402f826d0846 0x17e25984528003 0x1234211c4b908f9))) (q (q (w 0x146e24a84928a33 0xba228ec51708a1 0x12cc23f451f849a 0x105c24683348a43) (w 0x8c416d452388fa 0xc60a880308a4b 0x3fa293c4c308b5 0xae41a040ff823e)) (q (w 0x14a61c883ee8573 0x9b4227848908f1 0x284005452b82de 0x105c23e82d68a5b) (w 0x14c6199848d0a5f 0xfaa299c2c505b9 0x11841124535841a 0x14de19984930836)))) (q (q (q (w 0x14e6133827904d1 0xba229dc4b908a1 0x149c260453d849e 0xb6629182d88983) (w 0xfba240c4950901 0xf3c17f45238706 0x113e227816e8a4f 0x712298c3190a61)) (q (w 0x79c0f0815502ea 0x73402f84ba8a7f 0x12cc25d405f87ba 0x14b6055852c8a83) (w 0xbcc2a1c24d09d9 0x28c04d800a8a8b 0x152602680da8a8f 0xb722a5c0d105b9))) (q (q (w 0xbe41ea45478a8e 0xb142a3454d82ea 0x152e162854a8a8f 0x133c2a7c1e509c1) (w 0x154e2a384ce8aa3 0x155627782ed09d9 0x72a2a9c02f0aa6 0x114e25d841908a6)) (q (w 0x154a2abc1390395 0x13722a2c545049a 0x12da2a9c4cf03d6 0x156611185178a2e) (w 0x156e22184b308bd 0xb9c00c80790015 0xbe42aec2db05ba 0x1f416e455f858a))))) (q (q (q (q (w 0x14fe16281ed0a7e 0x15860aa817507a9 0x8922b1c2c50a1d 0x11aa2b2c10f0436) (w 0x15a624785678966 0x11342b5c4b10815 0x61c1d1456d8006 0x110a2b7c34d06a2)) (q (w 0x15c625484438966 0x9b4001856b08e9 0x142628483dc8ad7 0x12e623e84b908d1) (w 0xf222b9c39b069d 0x2c0bb81c307a2 0xd341a7823b027a 0x1054209423b8736))) (q (q (w 0x105c23e82d08827 0x15d60178154882b 0x15de1b1813902b1 0xf322bcc3cf0791) (w 0x11fc168457b86a6 0x13e22bec4bb0832 0x13d22bfc4fb045e 0xf722c0c4f3070a)) (q (w 0x147411145598ab2 0xcba2c1c1cd0a3b 0x58c0aa45098a12 0x145c1ed45858326) (w 0x16260ff82270b0f 0x1114237c49508dd 0xa8c0ae825f088b 0x10d22c5c1b106ce)))) (q (q (q (w 0x2b40664435883a 0x134604884d08b1b 0x12ea2c7c1e309c1 0x8b41ec82d30a42) (w 0x16461a783510706 0x102e206840b0005 0x20a206c451039d 0xf2400583d505fa)) (q (w 0x5d40ea81dd028a 0xbf6022858a83ab 0x11a22c9c36504b9 0x1141b2825d082a) (w 0x51413c823e882b 0xf641c1834f077a 0x754216858c8b2b 0x9cc25b82cb082e))) (q (q (w 0xd441c1839307b2 0x16520eac3d7069a 0x1140ea822d0afa 0x5540f684dd09da) (w 0x46c10f8307059e 0xe4e00d814683ab 0x100c0ea819302a9 0x75619483d7043e)) (q (w 0x139a2bec0450b25 0x17a2c6c4e5045e 0xef22c9c09503fe 0xcd41ec82950706) (w 0x106424684bb077b 0xc1c23e847f082e 0x11f418382d088fb 0x8bc276447d8236)))))) (q (q (q (q (q (w 0x64c23e859589e6 0xd4c01781d502aa 0x9342a2835506ae 0x87c20184cf04a6) (w 0x163c2bd832907ae 0x75626783070b26 0x106c25b84930779 0xc1c22e8461082e)) (q (w 0x111e20e8446877b 0x13a223ec14f02ed 0x139c271838507fe 0xa8c1b3825e8b1f) (w 0x115a2cbc04504bf 0x1604282441d883a 0x13ac16a83ff08fe 0x14162b6816e88ff))) (q (q (w 0xa8c20b846904b1 0xf6427484b706c2 0x138c2c7858d07fe 0x11fa271c30709ca) (w 0x15ec2718095060e 0x138e26782450a8a 0x138c273809508fd 0x754183824d0a8a)) (q (w 0x134a23fc57b099e 0x51c00b801301e6 0x584115815502e2 0x7cc102816103da) (w 0x138404a805f0b22 0xd541a9802f08fe 0xc1c2bd84cf0a8a 0x9c42b083c88457)))) (q (q (q (w 0x2c11f82cd0382 0xbc1a6834f0036 0x66c0c9806e88ff 0x540f081550992) (w 0x8fc14a82a50022 0x914116827f04b6 0x1140ab82cf005e 0xf6425b841708d2)) (q (w 0x13aa0c9c3070706 0xf54138856f07fe 0xf241eb815502ea 0x51400582cd0382) (w 0x64c26f425b86a2 0x5c41d183ff09f2 0x78c12d827f02aa 0x15141aa8353005e))) (q (q (w 0x15ec1eb824d099e 0x11fa0c9c22b03aa 0x8ac0c9834f027e 0x934167835506a6) (w 0x15a419a413f87ae 0x96e226816e8327 0x9b21eac3650a01 0x784201444d88ea)) (q (w 0x137a23ac3d70652 0x13ec1838245082a 0x10561ff84f90afe 0x81e105820702ed) (w 0x8ac23a81e30829 0x15ec126854503aa 0x135209fc4cf027e 0x12b425541d5840e))))) (q (q (q (q (w 0x8ae19a83b90922 0xd8419a856904b1 0x96220ac2a3045e 0x77a23ac22f06c2) (w 0x6c42bb447f878a 0x11c4223815a8923 0x13f4022836704be 0x103212fc4f909be)) (q (w 0x1036067842d082e 0x97c27682fd09e9 0x58426e8245026a 0x9342bd83f707e6) (w 0x97e267814b0a8a 0xd4c27a83f30799 0x11b6256846c8957 0x25426844ad8862))) (q (q (w 0x20604081c489a3 0xbfc1e481f102ed 0xd3c13983e5073a 0x12b4064423b8476) (w 0x13cc151809508ea 0x13ac08d84ed09c2 0x91417380ad0476 0x11d425c82d68477)) (q (w 0x2542b984f30b2a 0x13b427082a304e6 0xbc122823b0596 0x94c126835506a6) (w 0x15a4199423b829e 0x13cc151811b08ea 0x93412284ed09d6 0x46c29842ff8622)))) (q (q (q (w 0x132a256c4eb09b2 0x1bc25682a30552 0xbec078806509a2 0xafc1398019064a) (w 0xf9c116823f002a 0xbfc1a783510ae6 0x58c0b281e30476 0x15141aa802f0652)) (q (w 0x97c129824d059e 0xecc1a981e7029e 0xd4c1e684cf0956 0x58e02b80f2829f) (w 0x91427582fd09b9 0x53c26785450296 0x53c1fb83cc829f 0xe741a7414f86a6))) (q (q (w 0x53e0a785428477 0x97e08d811309a9 0x10b20a7c14f0955 0x4e420642fd8846) (w 0x4fc0a784f685ff 0x53e17e82d4827f 0x117c16ac4b3085d 0x103609f84ee873b)) (q (w 0xbc255c2c50ab9 0xb9a25cc311095b 0x1dc07544cb858a 0x107c21380530166) (w 0x9cc202840904ea 0x5bc19284490896 0x85410c81ad09b2 0x3400f80410436))))))) (q (q (q (q (q (q (w 0x3240678223044e 0x1144217846103a6 0x105c20c841b0872 0xccc246848f0926) (w 0x12b40fe808f0546 0x138427684f504a6 0xfcc25c84d304be 0xfdc275854507ee)) (q (w 0x1034126802f0ac6 0x14ca006c4cf0af6 0x3400fc02f0a5a 0x8f41a8400d881a) (w 0x1de02280cc80a7 0x7e09f801f09dd 0x3ae09c836502b5 0x14fc1e4855f0ac1))) (q (q (w 0xb1401784eb03ce 0x2b418882e6827f 0x10b424680c9065e 0xc2c1ee84b7082e) (w 0x7fc28784d3011e 0x4fc08d82c509ee 0x133c2a28355005e 0x36206801f001a)) (q (w 0x4fe20b84510399 0x1382202c08505b9 0x153c006c01f001a 0x11d42228490803f) (w 0x102627684f50546 0xd32206c14b09d6 0xe6c2b984178726 0x51c11f83508833)))) (q (q (q (w 0xf3c1e481c5000e 0xafa20dc41904e6 0x1334038806b04fa 0x14042c580330086) (w 0x1ae19484ff09f6 0x106c13ec2cb04e5 0x103403544198832 0x5c40ba85470832)) (q (w 0x16140aa819b038e 0x7a40a58245005e 0x1ae0f583cd07e6 0x136a204c40909e5) (w 0x123c08f83330632 0x11ac18484b309aa 0xd941518259082a 0x13e42bf84fb09fa))) (q (q (w 0x52c03581070812 0x10641f981e9048a 0x5c40ba83cd0a8e 0x71c0f5802f02aa) (w 0x1374017854709de 0xd541a9825303d6 0x1ae00f800d0a8a 0x1aa12cc3f3077d)) (q (w 0x17a035c4f7049a 0x72a02fc205012e 0xe141ec43bf8a3a 0xb2c16680e68813) (w 0x40c082811f05ce 0x5540ba819b0332 0x134a073c02f03d6 0xf24040805f01fe))))) (q (q (q (q (w 0x136407382e30a9a 0x5540ba819b0332 0x71c1eb802f03d6 0x1ac0068355060e) (w 0xbc2a384ee81cf 0x1362073c0e7001a 0x39e073800d0176 0x43c27783bd0445)) (q (w 0x13ac2a381ff0436 0x39c0f485850806 0xca41ab8353005e 0x1ac1eb800d0a8a) (w 0x1ae0f7820e801b 0xd4c1e6800d003d 0x80c0888226801b 0x17e186805e803f))) (q (q (w 0x12fc2328457039d 0x3fe022815c81cf 0x1c2082c09109a5 0xd0c1ae407180c6) (w 0x150424d419986d6 0xb8e18f82e48337 0xd4e165831b05c9 0xb5a1aac2cd05d1)) (q (w 0xa441d843bd845e 0x105625984a8881b 0xcf220cc20503a1 0xe141ed441b8636) (w 0xd240cd83e0883f 0xf8620a846a8337 0x982014c02906b9 0x9ec1a04415854e)))) (q (q (q (w 0x104e2098002884f 0x118a217c04304c1 0xa9c1dc443988ca 0x10f6232843c8893) (w 0x114627b820309a5 0x115e00981850291 0x165a040c1f10101 0x104400141f185e6)) (q (w 0x101e20380028823 0x5ba001c40f0005 0x11cc136416f8896 0x112e23b826c881f) (w 0x9b2231c47904d9 0x121417b426d88f6 0x10ee261843a85ef 0x10ca17bc4c305ed))) (q (q (w 0x12d42034433892a 0x5be25a816e880f 0x10fa207c4b5081d 0x1294001443f8962) (w 0x112e252844a8007 0x104221bc489086d 0x122423144118912 0x108622c842088c7)) (q (w 0x73a22cc2710a15 0x4e41a444658272 0x7f40ff84d688d7 0x11d629d855688e7) (w 0x7f4113813f08b9 0x114c1ed413f812e 0xfaa229c139070a 0xf0c23bc3a10312)))))) (q (q (q (q (q (w 0x144416e82e104fe 0x6d41c2844888f3 0x11de23b83e88893 0xaa40af85710771) (w 0xfaa23dc1b3007e 0x11d422e4485878a 0x12641a24489844e 0x124e15182608923)) (q (w 0x1256184809105b1 0x126e06782fd05a5 0x982252c3090122 0xa8411541938326) (w 0x53c067422b870e 0xa6c150826c829f 0xe841e283ec870f 0x115c02d805d03be))) (q (q (w 0xc54197405b81e6 0x12b60d88226862b 0x70416680bf0105 0x10a204ec09d01c6) (w 0x84001c0b30006 0x3340ae80930116 0x2ce2238435019e 0x38e263812f09a5)) (q (w 0x4be1808313065d 0x32218ac3010629 0x77a214c08b015e 0x8aa258c085026a) (w 0x12c40af422b860a 0x12ce22182d5019e 0x135225ac0610015 0xb7225bc4c90242)))) (q (q (q (w 0x130e16284b98152 0x982266c3e104c1 0x1ca268c045045e 0xcd226bc0570096) (w 0x2c406642a18542 0xa1c19944df806a 0xe1e1c3826d076e 0x56a271c0c10a79)) (q (w 0x10d401a80cd0042 0x93417244e5888e 0x5e60bc83e289cf 0x33a1f1c1f707b9) (w 0x101a274c03b0126 0x2be26f80cd015e 0x121c0458087061d 0x21e226844b0816))) (q (q (w 0x88a187c48503bd 0x6c0054407842a 0x121629984ee8897 0x121e0fb82130445) (w 0xd427284b1019d 0x5ec0bc44b1886a 0x4ec01d815e82f3 0x5ee162851e8277)) (q (w 0x134c27780a90909 0x139610b8224890b 0x15aa13bc27707b1 0x13a418a84df0852) (w 0x137c214850489f3 0x10e421a848709d2 0x14aa27dc1a90346 0xc541f18277050a))))) (q (q (q (q (w 0x125c25f8335065e 0xc1c0d481a309f6 0x85c100850484ef 0x121c27484df0852) (w 0x10e421a8225044e 0xa16183832f092e 0x2b419785030199 0x121e17282e90622)) (q (w 0x113a0fbc1f7080d 0x9820d4c1a30352 0xfc2130c3330ad2 0xc06644078756) (w 0xf8c28b81f689f7 0x8942ad815c83ef 0x140621c822289ff 0x12c406784e9010d))) (q (q (w 0x8542034087886a 0x101e207852b0946 0x8640be800100a9 0x894113806900ce) (w 0x33a000c45f084a 0x13041f84055873a 0x10d40664067844a 0x5f616284e680d3)) (q (w 0xdcc1cec24d04d1 0x9de13b8284884b 0x28416e42858632 0x139e02284ec8983) (w 0xb9c172802d0185 0x972285c2c50982 0x119c24782470ace 0x137c27480af09f2)))) (q (q (q (w 0xe940d08258815f 0x144c22f83f1044a 0xdc4057842b05aa 0x98414e8297052a) (w 0x13a420540af8632 0x13da0d0c4df0852 0x165410d8285015e 0x31426c850b09de)) (q (w 0x139c27684f306ca 0x976116825c84b3 0x10c4055846d05be 0x30412280cd0016) (w 0x130417382e5015a 0xe340cd40ab858a 0x122a0cdc1370402 0xc4c09780e105ee))) (q (q (w 0xa74227852b086e 0x64c0cd808b052e 0x12941b283070936 0x11c4182808681c3) (w 0x66e1b284d10326 0xbde059848305a1 0x127c1c181370691 0xc0404383ef0a56)) (q (w 0x10d425884fa8693 0xcbc0458093092e 0xbda1a4c3490936 0xc1c0fb80e10346) (w 0xd941f984f701c3 0x3861b280e08347 0xd9413083170335 0x5b426284068337)))))))) (q (q (q (q (q (q (q (w 0xcac14b8349010e 0xe640bb818d0336 0x14d41f783c507a2 0xd941d98301060a) (w 0x58c0054087841a 0xb420b1c121003a 0x58c00180cd05fa 0x22c04982a5098e)) (q (w 0x21c24d8193010a 0x68c07084f7041a 0x165425284d3013a 0x96407a80ab09de) (w 0x139c27684f306ca 0xc2c28440ab89d6 0x12e427b84d308a2 0xf320b6c2c50622))) (q (q (w 0x66e1f9819386e2 0x2ba0b6c4eb02da 0xc4413b84f70436 0xc03440af86ca) (w 0x22c049849702c6 0x83424d832f010a 0x68c07084f7010e 0x27413082a5098e)) (q (w 0x129426980af09b2 0xd940b684ef0b2a 0x2ac18884f309d6 0x1562001c4e709da) (w 0x88a034c30b0406 0xc4c23140878b0e 0x834187408b862e 0x2ae16282da8127)))) (q (q (q (w 0xc057c2f309d9 0xb5428d84f88007 0x8941d3845f08c2 0xd9c1ea40e180ce) (w 0x2ac236825c82c7 0x91405680cd0862 0x13bc16282e505ce 0x11c2066c4ed02c6)) (q (w 0xa8c27984d10166 0x5b60b184f50362 0x13d40d882a30a6d 0x5b418c81a38436) (w 0xc27380cd09da 0x8b413040cd89d6 0x13bc27a82a30156 0x7de27384ed02c6))) (q (q (w 0x9820b6c1a302d9 0x5b427e857f0546 0x139c276816303ee 0x2bc00180cd0622) (w 0x33c297842c8007 0x33c2818332815f 0x58e12a82e8819b 0x13aa001c1e10005)) (q (w 0xe00181e10236 0x12120b6c24904e5 0xbbc14241a3859e 0x7de27584ef09ee) (w 0x92626c83f30346 0xd8c0d8822b01c1 0x13cc27a821b05de 0x38618c84eb09de))))) (q (q (q (q (w 0x68e26c82490346 0x13ac27b821b00d1 0x4dc282424987e6 0x56406f80dd006a) (w 0x2b40a580f709fe 0x93409d82e906be 0x116c22f843b0886 0x19c11283a50752)) (q (w 0x86c18c83630362 0x92427584f309ea 0xd626c83cb058a 0xd407083f303ed) (w 0xd600184d90346 0x5b206ec2c50a29 0x132c17482fb0462 0x28405f808305be))) (q (q (w 0x2a041c2c50382 0xb1406e808309c6 0x3760df81de8107 0x6e42258177040e) (w 0x29426b826b0376 0x37e15e800b0096 0x386127804904d1 0x16a06fc2bd01be)) (q (w 0x99a02dc20d014a 0x12407bc5390486 0x16c005824f026f 0x48404e80df0806) (w 0xa54116849481bf 0x486177826904ce 0x48209dc2ef029d 0x24409d8033049a)))) (q (q (q (w 0x13bc06f84d30612 0x55c19484c70106 0x24601a83cb0006 0x37e15e804b04d1) (w 0xd741ac819d02a9 0x75406e81768243 0x9ac03181bb0036 0x29402b806d00e6)) (q (w 0x135425b82bd0096 0x12dc02d404b8992 0x9a202bc4c909aa 0xb4a02dc049057a) (w 0x14e416140638a32 0xa2c13440a584d2 0x992052c0a501bb 0x99209dc2690022))) (q (q (w 0x9c07b414f8486 0xf1c090835d000a 0xbbc0018157090e 0x13dc12684ef060e) (w 0x55601f800307e6 0xfb400083c50965 0x13dc1c3820d0842 0xc04143838309a6)) (q (w 0xedc1dc8309060e 0x125c2578333066a 0xd8c15480b30456 0x6bc177815509ea) (w 0xf2c27584f309de 0x20c07a8091007e 0x19a000c003006a 0xb7a01ac21b0632)))))) (q (q (q (q (q (w 0xdd41e640838142 0x600180010123 0x2050c2cd0015 0x16c005400183c2) (w 0x4dc005405b81be 0x16c20184c300ae 0x100a02dc09d0992 0x93c005804b00ae)) (q (w 0xdd404e83cd00b6 0x55c194825f09b6 0x464086811b0226 0x6001800103c2) (w 0xf6a001c27f0481 0x1334224404b83fe 0x9c0144057854e 0x16e20e81d08053))) (q (q (w 0x361ac800d06b5 0xd3204ec343069d 0x32059c36b0686 0x99206fc36b0686) (w 0x10420a40f5849a 0x8040bc8226821b 0x4de1a183c88233 0xb720aac1ff08a5)) (q (w 0x12920acc2db0032 0x3ec061416d8226 0x29c11a82e08187 0x5e61478102814f) (w 0x51a0d1c0970399 0x8241f741af830e 0x6ee12682668373 0xcfa0a7c13b029d)))) (q (q (q (w 0x107424f41bf855e 0x74608380f28383 0xf32092c1250a91 0xb417341d586d6) (w 0x9fc1d0402d85ca 0xb6162802c83bf 0xd640a982930761 0xa2c13e41f786ba)) (q (w 0x9a429c82e905d6 0xf32013c0270056 0xbac0fb820787fa 0x7de12a835d0056) (w 0xf32104c39f028d 0x8ae28882e10696 0xfba124c2c50a49 0x42c111424f884e))) (q (q (w 0x97e16482dc84b3 0xd42132c18b0745 0xc6c29342778686 0xb6c1e183e884fb) (w 0xeda142c27904f6 0x9c1ae42878362 0x9e1ba824d0242 0xc44199428f8686)) (q (w 0xaa616582e6854f 0xf1c1a881af0699 0xaf61388326835f 0x2820c2c185028d) (w 0x28617582e704aa 0xc612a80610061 0x1861a681830725 0xfa41e08183869e))))) (q (q (q (q (w 0xb0e1f983910a52 0x9ca13ec2cb04f9 0x712155c2ab0562 0x83a0e2c07d03ae) (w 0xeaa0ebc17102ea 0x80c284420f8946 0x11c01842b18616 0x11e13f823e8063)) (q (w 0xb4e0a8825106b9 0xe8216ac1f30a45 0xa8217bc2830316 0x6dc03842a1860a) (w 0x6de145834080e3 0xc2132c28304c9 0xbbc0b640318182 0x1a608a806882db))) (q (q (w 0x125201ac10f0069 0xd8402b42fb8226 0xb0e1bd82c280af 0x3da17dc2ef05f5) (w 0xd5207bc2670032 0xbdc07942fd80f2 0x3a2180c3ef05ef 0x3c407980070246)) (q (w 0x14d2074c4570292 0x9fc1f74123879e 0x73c0e083468293 0x6de0db833c8383) (w 0x282100c20107b9 0xc260038321017e 0x9ca185c24d06a5 0x962157c2b7055e)))) (q (q (q (w 0xb7427742598436 0x160c2678085012a 0xddc00683c703d6 0x43c18c83f1074a) (w 0x4e427943138436 0xc4c1df80df09ba 0xc6410d83f1074a 0x14042624313821e)) (q (w 0xc4e087821b0626 0x3ca18bc2a3076d 0x3ca07ec0f101fa 0xd720c4c18b0312) (w 0x68a0c5c15104aa 0x15c40af41a383fa 0xcbe09c815e8657 0xd3a19fc38b0a55))) (q (q (w 0x42c1124349882e 0xc0c1ec434b8436 0xdee022815e86ab 0x164a0e4c1c9044d) (w 0x1541134387860e 0x8bc18182d080ab 0x86410a844e8607 0x86620e81a2842b)) (q (w 0x56c0af818f0299 0xfe01f815e829b 0x56e0d581a504b5 0x96a0c7c1f90395) (w 0x6120d2c213042e 0x6c41dc41858026 0x4f41ca834e8357 0x25426741cb86fa))))))) (q (q (q (q (q (q (w 0xdbc13b421389c2 0x7d40fd844e842f 0x41608284ce84b7 0x15a13bc40d06b5) (w 0x8ea02bc22f0082 0xebc1ad423b827a 0x2d605a800a86fb 0xd441a78019008d)) (q (w 0x1d603a800a808f 0x15ba19fc389067d 0x11f41be4389847e 0x2e405a417782ee) (w 0x1040da8054816b 0x24427640b9822e 0xe2e152842e86fb 0x5340af843f02b5))) (q (q (w 0xe360f084e0829b 0xd7a1c8c45708fd 0xac1ae4393875a 0x8dc0a082168057) (w 0x8de1258392842f 0x2721c9c3cf07d9 0x6540de409d86d2 0x8720dec07300da)) (q (w 0xe9406f417382e6 0xfa413d8476843b 0x1140888054872b 0x69e0d3825a80ab) (w 0x8da1ccc4450925 0xbc402b423786e6 0xe7e1fa809080af 0x152127c24f04e5)))) (q (q (q (w 0x7ac267405583e6 0x45c02080ce8743 0xe661cc815e819f 0xc3c1e8818701d1) (w 0x134a074c12307de 0x19a04bc4e1012e 0x3a429a40678752 0xe441f640e9841a)) (q (w 0xfe410682f701e6 0x18404e40e981d2 0x19c22740618686 0x69c0fa81fb042a) (w 0x276122825c80cf 0x892091c09f04bd 0x69e10a8223034e 0x14a0d6c1ad0429))) (q (q (w 0x89a0fac3430282 0x96a0d6c223035a 0x5ae0d381ad02d6 0x9ca0d3c2770331) (w 0x7240af41ad8472 0x8d4164800a8393 0x9a413582dd04a2 0xa400541fb86ea)) (q (w 0x441e382c90053 0xdd40fd82dd05c2 0x10e422381c88023 0x7ee14d84628393) (w 0x6dc22c82b504e5 0xb6a0dbc2b90682 0xda4030420d8482 0x13ac0fe84d280c3))))) (q (q (q (q (w 0x8561cd827283fb 0x6da111c3810799 0x56410641b78452 0xfac1cb83c3041b) (w 0xd020dbc1b707de 0xfac1ca82298452 0xa14114814884bb 0x9741e1820d05b6)) (q (w 0xa5c13641b7836e 0x9e41a64229853a 0x6ba12ec2bf04f6 0x6cc01f41af8146) (w 0xf1c1bc82d2807f 0x3a609880e884bf 0xd720c1c3e70305 0x21a136c24d06f2))) (q (q (w 0x8bc0e0427783fe 0x21a0e0c13906ca 0x9da043c21b0216 0xd6213bc10b0436) (w 0x6bc16d428586ea 0x5e419d41af85c2 0x1ec25a41798646 0x40408182dd0582)) (q (w 0x6b418e82c70676 0x8f411c823302f2 0xd240b8817280f7 0x141c1a1804b0706) (w 0x6c4108822108ba 0x40626e815509e6 0x1ee093807b035d 0xc341ee8219097d)))) (q (q (q (w 0x8f405a410389a6 0x40c27781af00f6 0x13d40aa84f308e6 0x2a03dc4dd09ee) (w 0xd0c051809b03ee 0x42409f84ef0a66 0x13cc080807b09b2 0xff427a81b102aa)) (q (w 0x137426984f709e2 0x7941e581eb03d2 0xd6203dc54f08e6 0x392051c35b0aea) (w 0x3ec03f81ef01da 0xf3c13e82a907d6 0x70205ac31b067a 0xc7c0df4095812a))) (q (q (w 0x16e02d84be81cb 0xc4a076c36b06a1 0x7fc11040fb83fe 0x40e1fe81928203) (w 0xa9a084c36b034d 0x18c19641278a36 0x6d408b822680c7 0xd640ce83b0822f)) (q (w 0x145c256413f86ba 0x446101811107be 0x5ce1ba824b029d 0x3ca0bcc22b08f1) (w 0x5c16f411f823e 0xec200dc2c50036 0xa4c17241a782e2 0xa4c17541af86b2)))))) (q (q (q (q (q (w 0xac09041b58522 0x6fe12982e28057 0x20a047c08f0831 0x1ac07940838592) (w 0xfec0db406b81de 0x3b61a180ec836f 0x1da0d0c2ef0341 0x6a4272407785e6)) (q (w 0xa7414b84630a56 0xf8c08c8335062a 0x10d42838461092e 0x7be183842d0866) (w 0xc0c1ec8201071d 0xa741518297089a 0x141c21184a1060e 0x4640d2822483ef))) (q (q (w 0x7dc19a84970872 0xc1c28383e30352 0xcd418a82288233 0x10442098119091a) (w 0x10a427480770162 0xc1c08d81ef0342 0x9bc146817280ef 0xb82058c285027e)) (q (w 0x1140b641198472 0x2fe05f800a82db 0x2a0d0c0a10182 0x56404d81a584aa) (w 0x6e204dc2e90a66 0xb1416d81590006 0x2ec0f6400387ee 0x44618681108353)))) (q (q (q (w 0xd220d5c3e10355 0xbc2c241b98706 0xf22017c35906b6 0x1e403e82e705f2) (w 0x1e61a182c505ba 0x8040b7833f041d 0xa240c883e307b2 0x141c28980f907e2)) (q (w 0x125c246848b087a 0x3e618c821b0662 0xfc20b7c0bb0551 0x4920c8c3190436) (w 0x6741ae41258176 0xec4126834306da 0x7be13782bc833b 0x8fa016c02d0955))) (q (q (w 0xef20fbc0150502 0x1fc07742018846 0x1fe16682fd05d2 0x5a41ae826301d9) (w 0x3be1a1837f02ca 0x15e208ac1150561 0x6b41a642038596 0x83c10480ec841f)) (q (w 0x8261b58343035a 0x2ce14182810165 0x5ba0fac36f03e9 0xfd40bc416f864a) (w 0x6be12981ae82f3 0x5ca084c3430211 0x43c07c417384de 0x1b40ca806481f3))))) (q (q (q (q (w 0x624035406580e6 0x24028406b84ca 0xc840164009800e 0x1b61b2832e80a3) (w 0xd941bd82010881 0x141c4418985e2 0xd0c09f812104de 0x65619081a0827f)) (q (w 0x120420784bd06a9 0x8412383bd08ce 0x32c2be829f0532 0x11a425383b901fe) (w 0xe140d8842d0882 0x11411783650402 0x32e1ba80f48043 0x4d40cc809d01d9))) (q (q (w 0x110c0ae837b0296 0x12a404ec0450ace 0x37c1d2828701eb 0x37e1b381b10546) (w 0xd0c1e981cb02ed 0x576162820c81ff 0x13d41ff822309d9 0xdcc126813a841b)) (q (w 0x8661ff83b08423 0xa9427b830700c5 0x81c27882c305da 0x28426383110762) (w 0x35c06c80d100e6 0x9bc13c821903da 0x28c1a6822d047e 0x51c0b8817f030e)))) (q (q (q (w 0x13b40238017030a 0xdac1a18085051e 0x134a031c4ef03aa 0x13bc023805f00d6) (w 0x1cc19b82bb005a 0x10e408b84c70252 0x12c26c8165097e 0x75420182770212)) (q (w 0x99427a81710742 0xd3c0c083830396 0x8ec27b81ff027a 0x78c270836b0686) (w 0xe8a023c1e709d6 0xd0c076834f0472 0x153401640a186d6 0xb1c16e81c5026e))) (q (q (w 0xdac1ad840d02ea 0x35e0b081990686 0xe0c042805b0095 0x35c139820f0232) (w 0x78c27084f703fe 0xa4409a81e709d6 0xdac0b0835b0332 0x854107405b8686)) (q (w 0x16c0c5800b00f2 0x5840cc835b0522 0x16e0fa836b0686 0x14cc005807d0791) (w 0x2841f2818b058a 0xd0c0fa805b069e 0x16e02381d506d6 0x67416680dd05c9))))))))) (q (q (q (q (q (q (q (w 0x8fc00580ef049a 0x1f61b583430316 0x80c13980c30369 0x134c07880f30102) (w 0x5427682a305f6 0x1f40038019042e 0xf9c278818b001a 0x8b413f83a307ea)) (q (w 0xdac1a180ed069e 0x11c1d081eb03aa 0x78c02d84ef09ea 0x149c0938454800f) (w 0x9cc1e48081039e 0x66270839b07ca 0x10412d808b0199 0x9d403784c70172))) (q (q (w 0x641a6823f03ee 0x13b412e82cd0546 0x9b408d82ef0016 0x7541fa84f10316) (w 0x13d40f384eb0742 0x16c27781eb0426 0x50409a81e309c2 0x634148816702d2)) (q (w 0xd6c0cc840d033e 0xd0c1b5800702c2 0x9640ca84d88033 0x7fc0e9853b08ba) (w 0x50400c84f70806 0x13bc1098007026a 0xe840f581d500b6 0x79c27581e309c2)))) (q (q (q (w 0xf240e181a4800f 0x58407f82c70332 0x13bc1a7820f03ea 0x341c383bb075a) (w 0xff40bb84f709e2 0x13ac023800707e6 0x78c0f383a109c2 0x1e0ea836b0686)) (q (w 0x6612a802b02c5 0x9cc0d680830411 0x640d7800b00f2 0xd0c1b58007058a) (w 0x6400d80528033 0x13c200cc36b0686 0xd0c1fe83bb001a 0xec4051401b86d6))) (q (q (w 0x9fc00d83a302e2 0x94c0ea80ed069e 0xd0c1b580050242 0x6c0844047800e) (w 0x11c0a281430692 0x14090835703aa 0x16003834306d6 0x6cc021832b0769)) (q (w 0x65c0cf806f098e 0x3c09a83a5000a 0x13d41b383830026 0x9ec14784ed09ba) (w 0xd240ea801b0746 0xd0c1b580070286 0x1ea002c047028a 0x75c0d8858903a2))))) (q (q (q (q (w 0x13c420084eb03da 0x13d4002800d0146 0x13841a483830036 0x5140a180170026) (w 0x7541b58343008e 0x1627b800709ba 0x3e08085170095 0x4e022810b09fd)) (q (w 0x15440e381b9001d 0x6c426c821b0026 0x13d4275830906ce 0x54c1fe84010016) (w 0xd6c27881710296 0xdac1a1800d0146 0x13b427b84dd03aa 0x3e0028007051e))) (q (q (w 0x1ec1a4812d00d5 0x100c206832902e2 0x7541b58343027e 0x64031800f051e) (w 0x4e10f800703da 0x27426c845f0695 0x2c2a8830905e2 0x100c0098255038e)) (q (w 0x7541b5821f027e 0xecc002801909de 0xa3c27684dd06ce 0x3d418b4013800e) (w 0x7a427884cf05de 0x75400984eb0802 0x3c1d2801909de 0xa3c27684dd06ce)))) (q (q (q (w 0x5c40a34013800e 0xbbc183840d0b22 0x13c409f84cf0426 0x13ac20081e103d2) (w 0xd0c1d980130362 0x13dc26e81d506d6 0x642778007051e 0x682009c00f000a)) (q (w 0x7740ec801781fa 0x5b40f684d909a6 0x13ac26e80c500ee 0x136400b84d28037) (w 0x3ec02f806300c2 0x7dc00d8551038e 0xd341a78555045a 0xff41dd84eb09e2))) (q (q (w 0x3c00984f507fe 0x13b400c84ef000a 0xdac1a184f7051e 0x47a002c00703aa) (w 0x6d413984d30166 0x5bc0d180630306 0x133c20e81c70176 0xc5c06f84af0aa2)) (q (w 0xa3c276855506ce 0x13641a1800d059e 0x1c26e81b1006a 0x13c41f984f5043a) (w 0x7541fb84eb07ea 0x13ba002c36b000a 0x2d2002c0050032 0x22c0b5400787ea)))))) (q (q (q (q (q (w 0x34100845c801b 0x8bc15182d9060a 0x804246400d8236 0x46c151800d0666) (w 0x79c27584e10426 0x3600284f3099e 0xa8409781fb0665 0x10d4230849702d6)) (q (w 0x2b418880c90866 0x46c1e3851f05ca 0x84c27080b105de 0x7ac0f1824d0742) (w 0x13ac27a8377000a 0x3e16781e709e2 0x15540f581e30019 0x13d4167800f09da))) (q (q (w 0x1d4208400d89e2 0x10e4263816b0062 0x125c0208037007a 0x904199826103de) (w 0xb6c0ac8311045a 0x78c270811b005a 0x7ac26782f304ae 0xa8c00284f306c2)) (q (w 0x13ac27a82c509e2 0x3e00684ef03ce 0xd7c26c83a50321 0xbf4005815109c6) (w 0x10ac289853302b2 0x77a009c24d058a 0x5441c9835f034e 0xbf4189800b03e6)))) (q (q (q (w 0x9cc192853309b2 0x6ec13482350516 0x101400980c70066 0xb14124817d015a) (w 0x46c002817b049a 0x13c41bb81eb099e 0x78c27081e709d6 0x3c276800d09de)) (q (w 0x79c1bb83cd0806 0x2c1648242801b 0x9ac03980150502 0x3e12f804f0576) (w 0x84c2ca82f105ad 0x13b416284ef0027 0x4e00984ec802b 0x1c4134840d005d))) (q (q (w 0x5402782bb001e 0x148408b84c70252 0x12fc25d84d90872 0xe140ff804b04ee) (w 0xe841fa84e109ee 0xf1c1e681eb03c6 0x13d400284f306ee 0x3e00681e709d6)) (q (w 0x131c02782bb0739 0x107c25f8439022e 0x13d400284f306ee 0x13ac0f184e103fe) (w 0x341cf84f703ce 0x10140e640158742 0x1074290801309de 0x7fc02584bf0976))))) (q (q (q (q (w 0xf341fa84f7070a 0x78c0f583a109c2 0x13ac006800f002a 0xddc27984f503ce) (w 0xb1c157400d800a 0x48c1a0800b02b2 0x8c0f884f10802 0x38c269814d003a)) (q (w 0xfc047818f098e 0x111c20e846f01d6 0x4e41a2849f093a 0x3141b184e103da) (w 0x3e26e8045070a 0x130c26c8451010d 0x13cc1c283d700a2 0x784275800109e2))) (q (q (w 0x3e26e84f3001e 0x134c20f8517003d 0x4e4248401388a2 0x13d4006800e802b) (w 0x48c005400f800a 0x2242324017814e 0x56c24f840b083a 0xec11683b908d6)) (q (w 0x3840a68267052a 0x5c00e82510092 0x131c2698441094e 0x11ec10281f9002a) (w 0x13741b1813908a6 0xdd400284f3070a 0x541c68402802b 0x24427a83d7001a)))) (q (q (q (w 0x56194800f09da 0xb7400882c70555 0x7b40d880130152 0x54278840109d6) (w 0xf5c00784ed0122 0x137427a800509e6 0x7b2007c0c5001a 0x24427883f70002)) (q (w 0x1400684dd073e 0x4600784f7018a 0x57405581db0291 0x427883f502f2) (w 0xbcc08982fe8027 0x101400184f109a6 0x4c27081ed036e 0x442768045058a))) (q (q (w 0x14279800d09ba 0xe00784f7018a 0x133c2a582c50135 0x7cc18040038006) (w 0x43c0e080970912 0x13ac0aa84f70362 0x3e27784f309ea 0x460f9830103f9)) (q (w 0xabc032805904e5 0x1b402184c701ca 0x1c00884750882 0x1364005800f09e2) (w 0x2dc06980d101aa 0x6c40f280bd0352 0x55427b83cb06fa 0x137427a81e909d6))))))) (q (q (q (q (q (q (w 0x13cc0628551001a 0xd02007c0050006 0x394008c273056e 0xb5423540138266) (w 0x57c220849908ea 0x1c00984c70086 0x72423840138272 0x56021811d0716)) (q (w 0x4ac06d80330731 0x21404b8015098e 0x4c27885550382 0xdd41be8595001e) (w 0xc27783630796 0x13dc0d8813903ca 0x13d40f484eb02aa 0x3142a8800d09ba))) (q (q (w 0xc4a007c00509e6 0x1364087831900ce 0xe406d84110352 0x25c09583990066) (w 0x704042808d0132 0xd8c27685950aaa 0x6c4279813909de 0x1592009c4dd09d6)) (q (w 0xd1c26c849f0872 0x99c07b822d024a 0xd8c009824d009a 0x13c40d8813903ca) (w 0x55427b83cd07ea 0x154426e81e909d6 0x4e00284f3018a 0xb9417480d50149)))) (q (q (q (w 0x56013824d078e 0x16542aa80430731 0x4c263801509da 0x3c1e683f509e2) (w 0x4e40aa81b109ee 0x3140f4855109d6 0x13d400684dd06c6 0xc277800509e6)) (q (w 0x41409a8092801f 0x111c067837b010a 0x13dc23883f5086a 0xbc41b18057021a) (w 0x6c4267809509c2 0x41402a830e8027 0x138417880e909a6 0x6c427984cf012a))) (q (q (w 0x394127401589ba 0x2140ed80af020e 0x41409a8188802f 0x1c00b80e9002a) (w 0x6c427082f1008a 0xe342758013098e 0x13cc26e84cf012a 0x39420d8010800f)) (q (w 0x13dc01081050262 0x4c26382f1000e 0x13ac270800109e2 0x16542678095071a) (w 0x1e27984dd09da 0x82c28680090379 0x17419d80f30642 0xaa004c131056e))))) (q (q (q (q (w 0xc7c0df82eb078e 0x24139401184a6 0x15f414a81aa8013 0xd4c18d82450676) (w 0x41409880110012 0x13dc1c28021010a 0x131c00383f50796 0x427584f10026)) (q (w 0x25417884e1071a 0x13741b184ed0b2a 0x1427984f5001a 0x3c267800309de) (w 0x44403f84d2800f 0xe1401282810016 0x9cc13480cb0276 0xce419b84eb09ee))) (q (q (w 0x10041cf830b0022 0xdd426e800509e6 0xf1c12682e905ca 0x1022004c0270122) (w 0xfdc27b830701ce 0x13840f682130272 0x24400484f10002 0x137400784cf000e)) (q (w 0x1427984f5001a 0x58a001c00309de 0x40c00140078182 0x64c001400989e2) (w 0x79400084ce801b 0x7fc007c4e10003 0xb4424084bd07ba 0xc00683ff09d6)))) (q (q (q (w 0x2418382570aaa 0x1427984ef045e 0x13640d4809a801b 0xffc27581ed01f6) (w 0xdc40e382c5079a 0x340ab80090006 0x360028009001e 0x79c26e400f8aa6)) (q (w 0x4542694011801a 0xb740058311013e 0x56416280070342 0x13bc16280fb09b2) (w 0x13ac0f184e1070e 0x137400782f30022 0x9ca003c009001a 0x7b2005c2ad0566))) (q (q (w 0x8dc0b284dd0002 0x109411880d504e6 0x24002800b0196 0x5ec00183b3041a) (w 0x1214270400189da 0x136410d80fb00d2 0xb3c0be8001064a 0xecc10684eb0012)) (q (w 0x6001800709da 0x136414a80ad01f1 0xb2c192814f0a3e 0xc1c12682f504e2) (w 0x9405f400d89de 0xf1c1668028801f 0x5cc193800f05d2 0x3400584250422)))))) (q (q (w 0x241948371000a 0x9341d9820d09d6 0x4001800709da 0x2c0b284248003) (w 0xf1c165802b04da 0x93400082eb05ca 0x1c276800306e2 0x40cd84f68003)) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1460180 : (runProg 5 (evenMask 217) (s1460180,get4 s1460180 0) p1460180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  intro h28 h59 h63 h64 h91 h92 h108 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u107 := (R (R (R Z4055 u27 27) u43 43) u91 91)
  have u115 := (R (R (R Z4058 u27 27) u51 51) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s1460180 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1515,(R u124 Z3309 124),(R u1 Z3 1)⟩,⟨(R u65 Z449 65),(R u101 Z1938 101),Z3713,(R u65 Z449 65)⟩,⟨Z773,Z2330,Z4144,Z773⟩,⟨(R u85 Z1106 85),(R u124 Z2690 124),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1628 u28 28) u64 64),Z3380,(R u1 Z102 1)⟩,⟨Z495,Z2025,Z3813,Z495⟩,⟨Z805,(R u107 Z2415 107),Z805,Z805⟩,⟨Z1182,(R Z2802 u117 117),Z1182,Z1182⟩⟩,⟨⟨Z159,(R Z1761 u97 97),Z3509,Z159⟩,⟨(R u107 Z556 107),Z2060,Z3880,(R u107 Z556 107)⟩,⟨Z925,(R (R Z2487 u108 108) u110 110),Z925,Z925⟩,⟨(R u121 Z1271 121),(R u121 Z2939 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z331,Z1844,Z3618,Z331⟩,⟨(R Z639 u5 5),(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R Z4034 u27 27) u91 91),(R Z639 u5 5)⟩,⟨(R u92 Z1017 92),Z2659,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R (R Z3183 u58 58) u61 61),(R u124 (R u92 Z1433 92) 124),(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1542,Z3320,(R u65 Z25 65)⟩,⟨Z462,(R u37 Z1974 37),Z3756,Z462⟩,⟨Z780,Z2342,Z780,Z780⟩,⟨(R u85 Z1111 85),Z2767,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1644 92),Z3427,(R u65 Z118 65)⟩,⟨Z504,Z2031,Z3828,Z504⟩,⟨Z812,Z2435,Z812,Z812⟩,⟨Z1193,(R u63 Z2815 63),Z1193,Z1193⟩⟩,⟨⟨Z174,(R u107 Z1796 107),Z3517,Z174⟩,⟨(R Z588 u28 28),(R u121 Z2100 121),Z3903,(R Z588 u28 28)⟩,⟨(R Z932 u81 81),(R Z2567 u58 58),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1305,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1305,Z1305⟩⟩,⟨⟨Z379,(R Z1869 u108 108),Z3653,Z379⟩,⟨(R Z670 u69 69),(R (R (R u107 Z2220 107) u108 108) u123 123),Z4046,(R Z670 u69 69)⟩,⟨(R u92 Z1029 92),(R u115 Z2674 115),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R (R Z3205 u110 110) u122 122),(R u124 (R u92 Z1439 92) 124),(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,Z3325,(R u65 Z65 65)⟩,⟨Z472,(R u101 Z1996 101),Z3761,Z472⟩,⟨Z789,Z2382,Z789,Z789⟩,⟨(R u21 Z1145 21),Z2790,(R u21 Z1145 21),(R u21 Z1145 21)⟩⟩,⟨⟨Z139,Z1749,Z3436,Z139⟩,⟨Z517,Z2048,Z3854,Z517⟩,⟨Z818,(R Z2459 u64 64),Z818,Z818⟩,⟨Z1200,(R (R Z2856 u117 117) u127 127),Z1200,Z1200⟩⟩,⟨⟨Z191,(R u115 Z1801 115),Z3564,Z191⟩,⟨(R u92 Z594 92),(R (R Z2138 u41 41) u58 58),Z3944,(R u92 Z594 92)⟩,⟨(R u115 Z972 115),(R Z2591 u122 122),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R (R Z1313 u25 25) u58 58),(R u121 Z3138 121),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨Z404,(R u101 Z1891 101),Z3660,Z404⟩,⟨(R Z722 u110 110),Z2238,(R (R Z4056 u27 27) u91 91),(R Z722 u110 110)⟩,⟨(R u85 Z1060 85),(R u124 (R u115 Z2678 115) 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u85 Z1490 85),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z1562 63),Z3333,(R u65 Z70 65)⟩,⟨Z479,Z2017,Z3776,Z479⟩,⟨Z795,(R u63 Z2392 63),Z795,Z795⟩,⟨(R u85 Z1166 85),Z2794,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z151,Z1755,Z3452,Z151⟩,⟨Z543,Z2054,Z3875,Z543⟩,⟨Z898,Z2471,Z898,Z898⟩,⟨Z1218,(R Z2885 u64 64),Z1218,Z1218⟩⟩,⟨⟨Z286,Z1839,Z3613,Z286⟩,⟨(R u92 Z605 92),(R Z2143 u58 58),(R (R Z3965 u27 27) u91 91),(R u92 Z605 92)⟩,⟨(R Z1011 u28 28),(R (R u115 Z2641 115) u123 123),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u92 Z1325 92),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1932 101),Z3668,(R u65 Z434 65)⟩,⟨Z749,(R u101 Z2316 101),Z4067,Z749⟩,⟨(R u21 Z1078 21),(R u115 Z2683 115),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1507,Z3304,Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1516,(R Z3314 u127 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z455,(R u101 Z1941 101),Z3715,Z455⟩,⟨Z775,Z2335,Z775,Z775⟩,⟨(R u85 Z1107 85),Z2753,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1629 u28 28) u64 64),Z3384,(R u1 Z104 1)⟩,⟨Z500,Z2028,Z3820,Z500⟩,⟨Z807,Z2417,Z807,Z807⟩,⟨Z1187,(R Z2803 u117 117),Z1187,Z1187⟩⟩,⟨⟨Z160,(R Z1763 u97 97),Z3510,Z160⟩,⟨(R Z559 u91 91),Z2061,Z3881,(R Z559 u91 91)⟩,⟨Z928,(R u121 (R u115 Z2516 115) 121),Z928,Z928⟩,⟨(R u121 Z1280 121),(R u121 Z2940 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z334,Z1848,Z3619,Z334⟩,⟨Z645,(R u107 Z2207 107),Z4035,Z645⟩,⟨(R u92 Z1020 92),Z2660,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R Z3184 u58 58) u64 64),(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1543,Z3321,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z463,(R u101 Z1986 101),Z3758,Z463⟩,⟨Z783,Z2345,Z783,Z783⟩,⟨(R u85 Z1112 85),Z2768,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1651 92),Z3432,(R u65 Z128 65)⟩,⟨Z505,Z2042,Z3829,Z505⟩,⟨Z814,Z2437,Z814,Z814⟩,⟨Z1195,(R (R Z2829 u51 51) u53 53),Z1195,Z1195⟩⟩,⟨⟨Z180,(R u115 Z1797 115),Z3519,Z180⟩,⟨(R Z589 u28 28),(R u121 (R u107 Z2102 107) 121),Z3906,(R Z589 u28 28)⟩,⟨Z936,Z2579,Z936,Z936⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u124 (R u92 Z3096 92) 124),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z400,(R Z1870 u108 108),Z3654,Z400⟩,⟨Z692,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z4050 u27 27) u91 91),Z692⟩,⟨(R u21 Z1044 21),(R u124 (R u115 Z2675 115) 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R (R Z3207 u110 110) u122 122),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1556,Z3327,(R u65 Z67 65)⟩,⟨Z474,(R u101 Z1998 101),Z3762,Z474⟩,⟨Z790,(R u63 Z2385 63),Z790,Z790⟩,⟨(R u85 Z1156 85),Z2791,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z141,Z1752,Z3437,Z141⟩,⟨(R (R Z538 u27 27) u43 43),Z2049,Z3861,(R (R Z538 u27 27) u43 43)⟩,⟨Z821,(R Z2460 u64 64),Z821,Z821⟩,⟨Z1201,Z2859,Z1201,Z1201⟩⟩,⟨⟨(R Z270 u5 5),(R u115 (R u107 Z1808 107) 115),Z3566,(R Z270 u5 5)⟩,⟨(R u92 Z597 92),(R Z2139 u41 41),(R (R Z3945 u27 27) u91 91),(R u92 Z597 92)⟩,⟨(R u115 Z981 115),(R u115 Z2630 115),(R u115 Z981 115),(R u115 Z981 115)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z3150 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z405,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3663,Z405⟩,⟨(R Z723 u110 110),Z2241,(R (R Z4057 u27 27) u91 91),(R Z723 u110 110)⟩,⟨(R u85 Z1062 85),(R u115 Z2679 115),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1500,(R u124 Z3301 124),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z1563 63),Z3337,(R u65 Z71 65)⟩,⟨Z489,Z2019,Z3778,Z489⟩,⟨Z796,(R u107 Z2409 107),Z796,Z796⟩,⟨(R u85 Z1167 85),Z2796,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z155,Z1757,Z3460,Z155⟩,⟨(R u107 Z545 107),Z2055,Z3876,(R u107 Z545 107)⟩,⟨Z899,(R (R Z2483 u108 108) u110 110),Z899,Z899⟩,⟨Z1224,Z2887,Z1224,Z1224⟩⟩,⟨⟨Z287,Z1840,Z3614,Z287⟩,⟨(R Z613 u108 108),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3966,(R Z613 u108 108)⟩,⟨(R Z1013 u28 28),(R (R u115 Z2642 115) u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u92 Z1326 92),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1934 101),Z3670,(R u65 Z437 65)⟩,⟨Z751,(R u101 Z2317 101),Z4071,Z751⟩,⟨(R u21 Z1080 21),(R u124 Z2684 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1511,Z3306,Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1519,Z3318,(R u65 Z19 65)⟩,⟨Z459,(R u37 Z1960 37),Z3733,Z459⟩,⟨Z776,Z2340,Z776,Z776⟩,⟨(R u85 Z1108 85),Z2764,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1631 u28 28) u64 64),Z3394,(R u65 Z116 65)⟩,⟨Z502,Z2029,Z3823,Z502⟩,⟨Z808,(R u107 Z2421 107),Z808,Z808⟩,⟨Z1189,Z2806,Z1189,Z1189⟩⟩,⟨⟨Z161,Z1765,Z3514,Z161⟩,⟨Z565,(R u121 (R u107 Z2093 107) 121),Z3886,Z565⟩,⟨Z929,(R (R Z2563 u49 49) u58 58),Z929,Z929⟩,⟨(R (R Z1282 u81 81) u91 91),(R u121 Z2941 121),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1865 u108 108),Z3620,(R Z352 u69 69)⟩,⟨(R Z665 u69 69),(R (R (R u107 Z2217 107) u108 108) u123 123),Z4038,(R Z665 u69 69)⟩,⟨(R u92 Z1023 92),Z2663,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u124 (R u92 Z1436 92) 124),Z3186,(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1545,Z3322,(R u1 Z38 1)⟩,⟨Z469,(R u101 Z1987 101),Z3759,Z469⟩,⟨Z784,Z2348,Z784,Z784⟩,⟨Z1129,Z2771,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1712,Z3433,(R u65 Z129 65)⟩,⟨Z512,Z2043,Z3830,Z512⟩,⟨Z816,(R Z2456 u64 64),Z816,Z816⟩,⟨Z1197,(R u115 Z2838 115),Z1197,Z1197⟩⟩,⟨⟨Z185,(R u115 (R u107 Z1799 107) 115),Z3521,Z185⟩,⟨(R Z590 u28 28),(R u121 (R u107 Z2106 107) 121),Z3910,(R Z590 u28 28)⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R Z2588 u122 122),(R (R (R Z962 u17 17) u27 27) u51 51),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z401,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3656,Z401⟩,⟨Z700,Z2234,(R (R Z4053 u27 27) u91 91),Z700⟩,⟨(R u21 Z1046 21),(R u115 Z2676 115),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u92 (R Z1441 u91 91) 92),(R (R Z3209 u110 110) u122 122),(R u92 (R Z1441 u91 91) 92),(R u92 (R Z1441 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z1557 63),Z3328,(R u65 Z68 65)⟩,⟨Z475,Z2011,Z3763,Z475⟩,⟨Z793,Z2386,Z793,Z793⟩,⟨(R u85 Z1158 85),Z2792,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z149,Z1753,Z3439,Z149⟩,⟨Z539,Z2051,Z3868,Z539⟩,⟨Z883,(R Z2461 u64 64),Z883,Z883⟩,⟨Z1202,(R Z2881 u64 64),Z1202,Z1202⟩⟩,⟨⟨(R Z272 u5 5),(R u115 (R u107 Z1811 107) 115),Z3569,(R Z272 u5 5)⟩,⟨(R u92 Z599 92),(R (R Z2140 u41 41) u58 58),Z3946,(R u92 Z599 92)⟩,⟨(R (R Z983 u81 81) u91 91),(R u115 Z2636 115),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u92 Z1316 92),(R (R Z3155 u117 117) u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩⟩,⟨⟨Z406,Z1905,Z3665,Z406⟩,⟨Z724,Z2276,(R (R Z4061 u27 27) u91 91),Z724⟩,⟨(R u85 Z1066 85),(R u124 (R u115 Z2681 115) 124),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1501,(R u124 Z3302 124),Z1501,Z1501⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1601 u91 91) u127 127),Z3339,Z88⟩,⟨Z491,Z2022,Z3782,Z491⟩,⟨Z797,Z2412,Z797,Z797⟩,⟨(R u85 Z1168 85),Z2797,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z156,Z1758,Z3467,Z156⟩,⟨(R u107 Z547 107),Z2056,Z3878,(R u107 Z547 107)⟩,⟨Z922,(R (R Z2484 u108 108) u110 110),Z922,Z922⟩,⟨Z1230,Z2908,Z1230,Z1230⟩⟩,⟨⟨Z288,Z1842,Z3615,Z288⟩,⟨Z619,(R (R (R Z2166 u108 108) u110 110) u122 122),(R (R Z4018 u27 27) u91 91),Z619⟩,⟨(R Z1014 u28 28),(R (R u115 Z2644 115) u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u92 Z1328 92),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1935 101),Z3708,(R u65 Z440 65)⟩,⟨Z754,(R u101 Z2322 101),Z4075,Z754⟩,⟨(R u21 Z1084 21),Z2686,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1512,(R u124 Z3307 124),Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1532,Z3319,(R u65 Z21 65)⟩,⟨Z460,(R u37 Z1972 37),Z3746,Z460⟩,⟨Z777,Z2341,Z777,Z777⟩,⟨(R u85 Z1109 85),Z2765,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1632 u28 28) u64 64),Z3424,(R u65 Z117 65)⟩,⟨Z503,Z2030,Z3827,Z503⟩,⟨Z810,(R Z2432 u127 127),Z810,Z810⟩,⟨Z1191,(R u63 Z2814 63),Z1191,Z1191⟩⟩,⟨⟨Z173,(R (R (R Z1791 u33 33) u43 43) u51 51),Z3515,Z173⟩,⟨(R Z586 u28 28),(R u121 Z2096 121),(R (R Z3902 u27 27) u91 91),(R Z586 u28 28)⟩,⟨(R Z930 u81 81),(R (R Z2565 u49 49) u58 58),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1288,(R u121 Z2942 121),Z1288,Z1288⟩⟩,⟨⟨Z378,(R Z1868 u108 108),Z3644,Z378⟩,⟨(R Z669 u69 69),(R (R (R u107 Z2219 107) u108 108) u123 123),Z4042,(R Z669 u69 69)⟩,⟨(R u92 Z1026 92),Z2666,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z3199,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1548,Z3323,(R u65 Z64 65)⟩,⟨Z471,(R u101 Z1988 101),Z3760,Z471⟩,⟨Z787,Z2354,Z787,Z787⟩,⟨(R u21 Z1130 21),(R Z2776 u53 53),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1726,Z3434,(R u65 Z130 65)⟩,⟨Z513,Z2046,Z3832,Z513⟩,⟨Z817,(R Z2458 u64 64),Z817,Z817⟩,⟨Z1199,(R u115 Z2839 115),Z1199,Z1199⟩⟩,⟨⟨Z186,(R u107 Z1800 107),Z3524,Z186⟩,⟨(R Z591 u28 28),Z2117,(R (R Z3924 u27 27) u91 91),(R Z591 u28 28)⟩,⟨(R u115 Z969 115),(R Z2589 u122 122),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z3137 121),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z402,(R u101 Z1889 101),Z3658,Z402⟩,⟨(R Z719 u110 110),Z2236,(R (R Z4054 u27 27) u91 91),(R Z719 u110 110)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u115 Z2677 115),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1481 85),(R (R Z3210 u110 110) u122 122),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1561,Z3331,(R u65 Z69 65)⟩,⟨Z478,Z2016,Z3764,Z478⟩,⟨Z794,(R u63 Z2390 63),Z794,Z794⟩,⟨(R u85 Z1159 85),Z2793,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z150,Z1754,Z3447,Z150⟩,⟨(R u107 Z542 107),Z2052,Z3874,(R u107 Z542 107)⟩,⟨Z896,Z2469,Z896,Z896⟩,⟨Z1214,(R Z2884 u64 64),Z1214,Z1214⟩⟩,⟨⟨Z284,Z1818,Z3570,Z284⟩,⟨(R u92 Z603 92),(R (R Z2141 u41 41) u58 58),Z3959,(R u92 Z603 92)⟩,⟨Z989,(R u115 Z2639 115),Z989,Z989⟩,⟨(R u92 Z1317 92),Z3158,(R u92 Z1317 92),(R u92 Z1317 92)⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1908 37),Z3666,(R u1 Z417 1)⟩,⟨Z747,(R (R Z2299 u41 41) u61 61),(R (R Z4063 u27 27) u91 91),Z747⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 (R u115 Z2682 115) 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1504,(R u124 Z3303 124),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1606,Z3372,(R u1 Z90 1)⟩,⟨Z492,Z2023,Z3783,Z492⟩,⟨Z804,(R u107 Z2413 107),Z804,Z804⟩,⟨(R u85 Z1171 85),Z2798,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z158,(R Z1760 u97 97),Z3501,Z158⟩,⟨(R u107 Z551 107),Z2058,Z3879,(R u107 Z551 107)⟩,⟨Z924,(R Z2486 u108 108),Z924,Z924⟩,⟨(R u121 Z1268 121),Z2910,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z326 u5 5),Z1843,Z3616,(R Z326 u5 5)⟩,⟨Z621,(R (R Z2167 u108 108) u122 122),Z4019,Z621⟩,⟨(R Z1015 u28 28),(R (R u115 Z2645 115) u123 123),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1339 u122 122),(R (R Z3182 u61 61) u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1937 101),Z3710,(R u65 Z443 65)⟩,⟨Z771,(R Z2325 u110 110),Z4106,Z771⟩,⟨(R u85 Z1103 85),(R u124 Z2687 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1513,(R u124 Z3308 124),Z1513,Z1513⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1460180 ok1460180)
