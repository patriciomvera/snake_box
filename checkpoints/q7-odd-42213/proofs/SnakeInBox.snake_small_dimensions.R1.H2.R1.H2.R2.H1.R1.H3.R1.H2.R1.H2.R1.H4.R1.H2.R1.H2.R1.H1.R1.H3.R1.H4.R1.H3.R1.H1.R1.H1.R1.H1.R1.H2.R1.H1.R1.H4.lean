import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2599396 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449603) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 123709085524113) (lf 139105067180253)) (node (lf 95117487743109) (lf 33538661720085) (lf 68725987057749) (lf 3547567)) (node (lf 100615582834823) (lf 103915996946589) (lf 127008828350631) (lf 85771570872336)) (node (lf 794655) (lf 12101532530700077006856) (lf 1957999) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 1531274456545656852) (lf 141304157634784)) (node (lf 792713258540826760) (lf 101717107957911) (lf 139103053717661) (lf 3342667)) (node (lf 10268893321) (lf 105015911309471) (lf 66528037642281) (lf 86871619387416)) (node (lf 29139809902597) (lf 1794255) (lf 13577312604388730732592) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 15101255881) (lf 3326229)) (node (lf 46732801122323) (lf 136901614297257) (lf 123710025162959) (lf 3457381)) (node (lf 86322065875085) (lf 46734143692805) (lf 136904835899593) (lf 131951596797976)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1859763) (lf 13087703092))) (node (node (node (lf 92918464454791) (lf 15436071014) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 1117015867118911640) (lf 3522857)) (node (lf 117110136316053) (lf 16845889723) (lf 15504023779) (lf 3449251)) (node (lf 122606218076311) (lf 98531217821735768159698950) (lf 68726792429645) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 16712016057) (lf 136351656640566)))) (node (node (node (node (lf 1335429) (lf 116561655005256) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 14430150867) (lf 141304224653501)) (node (lf 112711552966797) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 3211591)) (node (lf 118209782145171) (lf 851282596235411612) (lf 1044962122311188646) (lf 13087408144)) (node (lf 204817) (lf 128107132035269) (lf 110621361574202983892762670) (lf 14228414548))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 1761367) (lf 3187075)) (node (lf 936845489248256136) (lf 105015642841255) (lf 9298154428528259072156) (lf 3391829)) (node (lf 828746454143238280) (lf 516145) (lf 136904835916005) (lf 98966247473176)) (node (lf 95119098552453) (lf 5436448837) (lf 141303419363537) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 14430052505) (lf 3473689)) (node (lf 46732801155093) (lf 136901614280857) (lf 122609976598687) (lf 3309933)) (node (lf 121508719730843) (lf 125907571875973) (lf 136904835670185) (lf 10940022812)) (node (lf 56627600613383) (lf 7449747535) (lf 991335) (lf 136351522422836))) (node (node (node (lf 84122371432581) (lf 1032299) (lf 84122371432581) (lf 84122371432581)) (lf 132503030800529) (lf 14832853203) (lf 3391797)) (node (lf 117110136283269) (lf 1548349) (lf 1603338648727093284) (lf 3187075)) (node (lf 122608365592727) (lf 127008023109831) (lf 132507057823949) (lf 98966650126366)) (node (lf 10920688686960707141640) (lf 62128917192777) (lf 16846119099) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 14430134419) (lf 1139548160517701820)) (node (lf 113810124972175) (lf 846777897163571364) (lf 139103053766813) (lf 3457353)) (node (lf 118209782145159) (lf 1135011022027194524) (lf 57731273498665) (lf 123154966773776)) (node (lf 319523) (lf 647245) (lf 131407143362735) (lf 15033720928))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 14430036119) (lf 3293443)) (node (lf 14161191059) (lf 855785096552530070) (lf 53332690034719) (lf 3539285)) (node (lf 120407194837147) (lf 1614019) (lf 132506789404873) (lf 109961363914776)) (node (lf 125905424130181) (lf 14832771277) (lf 9445818464107210014896) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 15772450916) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 16711852233) (lf 3326245)) (node (lf 86321931657363) (lf 1116994424628641944) (lf 1585320401457348688) (lf 3441009)) (node (lf 846763051944411276) (lf 8412670172896167502018) (lf 1941739) (lf 13087506460)) (node (lf 127005338443943) (lf 16040730831) (lf 1040471) (lf 109963377180726))) (node (node (node (lf 110512261111941) (lf 16107159664) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 14967070875) (lf 3522869)) (node (lf 30238247673875) (lf 4094074925) (lf 1062977070778040516) (lf 3441021)) (node (lf 999903581552459926) (lf 7896134315035445444742) (lf 132507057627309) (lf 123155906297886)) (node (lf 10920940892388331913224) (lf 114912858284177) (lf 208915598770268) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 13422805064) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 51132995510293) (lf 141304224751841)) (node (lf 927837190414786694) (lf 846777897163456660) (lf 123709890863261) (lf 3195211)) (node (lf 7896026205551489900678) (lf 8523341879) (lf 62129454227497) (lf 136349106503696)) (node (lf 1859747) (lf 1695949) (lf 1974385) (lf 16107462768))) (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 15101255893) (lf 3449251)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 69825498701903) (lf 3490145)) (node (lf 981871590655615122) (lf 1613893) (lf 128108608430249) (lf 125354526933016)) (node (lf 125906229436549) (lf 15906480325) (lf 2056419) (lf 136350717116456))) (node (node (node (lf 40134926016521) (lf 15301853284) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 16711950489) (lf 3408169)) (node (lf 117110136283283) (lf 12685107355) (lf 15101305041) (lf 3252619)) (node (lf 990895282651824268) (lf 8412670172895966150788) (lf 1941613) (lf 123155772080156)) (node (lf 100617059360903) (lf 16040845519) (lf 712759) (lf 125356540198966))) (node (node (lf 7379454317793297612932) (lf 12282388627) (lf 1810525) (lf 3350935)) (node (lf 100615582834835) (lf 68723570810909) (lf 1062977070777794724) (lf 3359103)) (node (lf 253981) (lf 12101532530700077023300) (lf 139104127393965) (lf 131951999451166)) (node (lf 128105521160357) (lf 114912724066449) (lf 1711436585126035516) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 132506252353681) (lf 139105067180221)) (node (lf 95118293082253) (lf 169328817643556) (lf 53332555767837) (lf 3178821)) (node (lf 118209782161559) (lf 139100905971885) (lf 131407143297191) (lf 86871082516496)) (node (lf 237593) (lf 13490512069) (lf 62129856897103) (lf 12215148598))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 14295916741) (lf 141304157569248)) (node (lf 936828446616682632) (lf 105015777091751) (lf 139103053652125) (lf 3178833)) (node (lf 12416393367) (lf 105015642808479) (lf 62129453998121) (lf 10200834072)) (node (lf 55528894308389) (lf 1925327) (lf 141303419363565) (lf 1032227))) (node (node (node (lf 10134610055) (lf 15033262176) (lf 10134610055) (lf 10134610055)) (lf 12819226767) (lf 16711950551) (lf 3277079)) (node (lf 29139004497941) (lf 136901614297241) (lf 123710025162911) (lf 3506533)) (node (lf 121506572230805) (lf 97926681115943859833552900) (lf 136904835899561) (lf 136349643374616)) (node (lf 30239724216359) (lf 1695823) (lf 1728691) (lf 117659824472116))) (node (node (node (lf 110510650499207) (lf 16643981419) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 1794139) (lf 3244331)) (node (lf 99516339626117) (lf 12550824091) (lf 8634112179769926238370) (lf 3473785)) (node (lf 105014032031887) (lf 127007486189767) (lf 110016824881924623630434348) (lf 138548935098396)) (node (lf 8486285992611741450374) (lf 62127843434569) (lf 140754200363192) (lf 138550679928886)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 14698586323) (lf 1153060609606910172)) (node (lf 918828892453707908) (lf 103916265447589) (lf 139103322218715) (lf 3342663)) (node (lf 100615985488007) (lf 1135011022429913260) (lf 1071984270166769830) (lf 109960827043856)) (node (lf 794649) (lf 15638012101) (lf 132507192058063) (lf 14362001443))) (node (node (node (lf 11074183301) (lf 14228111444) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 14430134471) (lf 3227907)) (node (lf 936845489248239752) (lf 100617327796375) (lf 1826911) (lf 3424597)) (node (lf 10404368998033204142098) (lf 175926021685296) (lf 128108608659657) (lf 100065759117336)) (node (lf 125905692598437) (lf 6241787981) (lf 141303419363505) (lf 109962437656616))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 16711868569) (lf 3522841)) (node (lf 46732801187861) (lf 136901614182553) (lf 1008928926708973774) (lf 3211631)) (node (lf 103914386137229) (lf 125908377247941) (lf 9150666052579047833768) (lf 92369446043676)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 991319) (lf 12080627764))) (node (node (node (lf 92918464454789) (lf 1925246) (lf 92918464454789) (lf 92918464454789)) (lf 797232803100295312) (lf 16846135515) (lf 3424565)) (node (lf 7822122132367603810436) (lf 4094124085) (lf 13134568226422339960868) (lf 3219847)) (node (lf 122608365592719) (lf 118211393151111) (lf 132507057823917) (lf 109961766567966)) (node (lf 10920940892388331929636) (lf 53331750363153) (lf 1135045110511911098) (lf 14227767363)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 14698569875) (lf 1153060608667254972)) (node (lf 96217938911367) (lf 846777897163571348) (lf 139103322218709) (lf 3490121)) (node (lf 7895918115861830975622) (lf 1564735) (lf 62129454243913) (lf 125353990062096)) (node (lf 1351843) (lf 745549) (lf 1080995317913796782) (lf 15302156388))) (node (node (node (lf 1105927) (lf 14362173526) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 118211661586583) (lf 3326211)) (node (lf 10403111059) (lf 828762948696850582) (lf 53332690001999) (lf 3277149)) (node (lf 102814874558611) (lf 1630403) (lf 132506789404841) (lf 116558433779736)) (node (lf 99517413499013) (lf 15906513101) (lf 8892402629997261095088) (lf 125355600674856))) (node (node (node (lf 40134925950983) (lf 131956697071716) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 16711852185) (lf 3162407)) (node (lf 99516071190675) (lf 1116994424494424216) (lf 15101321437) (lf 3457393)) (node (lf 990878240020267148) (lf 7822338331541218279556) (lf 1958123) (lf 109961632350236)) (node (lf 100616656707719) (lf 14966972615) (lf 1040439) (lf 116560447045686))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 14698569883) (lf 3522871)) (node (lf 30238247673863) (lf 4094074909) (lf 1062977070778040484) (lf 3473789)) (node (lf 999903581552459918) (lf 8486430125394151096454) (lf 139104127590605) (lf 125354929586206)) (node (lf 101716705222823) (lf 132506252353743) (lf 208915598770236) (lf 15033172035)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 186923151433796) (lf 141304224686305)) (node (lf 927837191354310790) (lf 1499191) (lf 139103322218653) (lf 3244363)) (node (lf 1253401) (lf 8523341871) (lf 66527500738633) (lf 138548129792016)) (node (lf 1351717) (lf 1679555) (lf 13577312605488510992432) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 14430150857) (lf 3514795)) (node (lf 1220629) (lf 101717107974297) (lf 53332689936415) (lf 3514795)) (node (lf 981886983952629915) (lf 46734412161093) (lf 136905372803301) (lf 126454038577176)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 2056403) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 7583703057) (lf 16711753881) (lf 3424553)) (node (lf 86321931657349) (lf 16845873339) (lf 17248821469) (lf 3375481)) (node (lf 1302559) (lf 1630279) (lf 68727060930661) (lf 125354795368476)) (node (lf 127005875364007) (lf 16040714383) (lf 2039929) (lf 126456051843126))) (node (node (lf 7379454317793767399558) (lf 12550824083) (lf 53332555817045) (lf 3408193)) (node (lf 87421443301511) (lf 103916399665309) (lf 1892455) (lf 3383707)) (node (lf 253977) (lf 12101424440460528091144) (lf 8855504637150434525356) (lf 136350046027806)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 141304224768237) (lf 16107724912))))) (node (node (node (node (node (lf 1106053) (lf 1032259) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 8855446076609906966728) (lf 139105067049149)) (node (lf 112710479126669) (lf 169328817643540) (lf 68725718556749) (lf 3293509)) (node (lf 100615985488019) (lf 139100905971869) (lf 1071984270166999238) (lf 10939924496)) (node (lf 237585) (lf 13490512009) (lf 62129856897071) (lf 1597603))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 14832804037) (lf 141303889133792)) (node (lf 7674638247921714299016) (lf 105015777091735) (lf 9298167940976811344076) (lf 3211601)) (node (lf 10268876937) (lf 105015844192430) (lf 66527500509225) (lf 10939990040)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 132507192107217) (lf 1335422))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 15101255833) (lf 3408153)) (node (lf 46731190542357) (lf 101716973658265) (lf 123710025097375) (lf 3539301)) (node (lf 103914386186381) (lf 125907840344261) (lf 136905372803241) (lf 138548666662936)) (node (lf 56628003282983) (lf 5436465223) (lf 137454121795762) (lf 123157382692916))) (node (node (node (lf 92919001325703) (lf 16644923512) (lf 92919001325703) (lf 92919001325703)) (lf 132503030833321) (lf 6376104027) (lf 3260715)) (node (lf 117108525670533) (lf 16845856923) (lf 1876069) (lf 3506553)) (node (lf 122606218076303) (lf 127008023060679) (lf 110016824868412175078228012) (lf 10470015004)) (node (lf 1384489) (lf 53331750395977) (lf 16980599003) (lf 12214845494)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 14295916691) (lf 1153060609606910140)) (node (lf 87420906365063) (lf 101716973625493) (lf 123709890977949) (lf 3408201)) (node (lf 118208171532423) (lf 1135011022429913244) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 794641) (lf 13490495625) (lf 132507192058031) (lf 14362632278))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 14430134423) (lf 3252619)) (node (lf 10134659219) (lf 105015642742935) (lf 53332690034775) (lf 3473749)) (node (lf 87421711769747) (lf 565315) (lf 128108608659625) (lf 10201096216)) (node (lf 99517145063557) (lf 7315628109) (lf 141303419117745) (lf 116559507521576))) (node (node (node (lf 13356032135) (lf 15033417824) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 15101239497) (lf 3244315)) (node (lf 46732801122309) (lf 833265998702641304) (lf 1843297) (lf 3285391)) (node (lf 121508719730837) (lf 125907840311429) (lf 893035) (lf 98966515908636)) (node (lf 100617059377319) (lf 14027448519) (lf 991287) (lf 12214362166))) (node (node (node (lf 110510650499205) (lf 136355548954736) (lf 110510650499205) (lf 110510650499205)) (lf 1080961229026328744) (lf 14832853147) (lf 3473717)) (node (lf 7822230218758660702340) (lf 8389107771) (lf 130307766132901) (lf 3391869)) (node (lf 855771350710796430) (lf 127007486173319) (lf 139104396091597) (lf 116558836432926)) (node (lf 10920940888539839889416) (lf 62127843385361) (lf 2072701) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 8043744303020015894674) (lf 1720444884026638398)) (node (lf 113810124955783) (lf 828761849185206420) (lf 123709890928797) (lf 3539273)) (node (lf 7896026205551489900690) (lf 4228341815) (lf 66528037642341) (lf 126453501706256)) (node (lf 1368227) (lf 745551) (lf 1080995317913600174) (lf 15436374118))) (node (node (node (lf 4764803079) (lf 15772336214) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 122609976533143) (lf 3350935)) (node (lf 14161207443) (lf 855785096552431766) (lf 69825498701911) (lf 3318163)) (node (lf 120407060603027) (lf 1728707) (lf 136904835915977) (lf 117657945423896)) (node (lf 125906229502117) (lf 14027432077) (lf 9445818464106941382832) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 136354743648356) (lf 22541666230281) (lf 22541666230281)) (lf 3288670225) (lf 16711950537) (lf 3227943)) (node (lf 99516339626131) (lf 1414164371881811994) (lf 15101321425) (lf 3482023)) (node (lf 990895282651873428) (lf 8412634141899923931268) (lf 1925347) (lf 116558702215196)) (node (lf 127005875314855) (lf 16040714439) (lf 843863) (lf 117659958689846))) (node (node (node (lf 110512261177481) (lf 16644030584) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 16846119067) (lf 3522875)) (node (lf 84023517546408279781031942) (lf 8389107765) (lf 1044961022799544484) (lf 3506557)) (node (lf 999903581552427150) (lf 1646665) (lf 139104127590573) (lf 126454441230366)) (node (lf 101716705222821) (lf 123709085573265) (lf 208915598639164) (lf 15033983072)))) (node (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 186923151433748) (lf 141303956250849)) (node (lf 1187857) (lf 1396149973036613654) (lf 139103053717709) (lf 3260747)) (node (lf 1261021641035644936) (lf 8523341855) (lf 57731139051561) (lf 9664708624)) (node (lf 29140078370853) (lf 1794253) (lf 111225344864161882050265136) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 14362329174) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 16711868629) (lf 3547567)) (node (lf 29138736029715) (lf 136901614297269) (lf 69825498701855) (lf 3391845)) (node (lf 981886983952621714) (lf 55530505183301) (lf 132506789388489) (lf 10201423896)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 2056371) (lf 11275321384))) (node (node (node (lf 79791760533807327459983364) (lf 136354877866086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318524493969) (lf 1008923978503880856) (lf 3457321)) (node (lf 99516339658901) (lf 12819325107) (lf 17248821457) (lf 3408249)) (node (lf 87421577519247) (lf 47834058006599) (lf 68727060930637) (lf 126454307012636)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 25233924200) (lf 12214689846))) (node (node (lf 7379454317793767399556) (lf 6863008549520194945170) (lf 68725718605909) (lf 3440961)) (node (lf 100615985504407) (lf 139100906021045) (lf 61029808136231) (lf 3408255)) (node (lf 6509813785) (lf 12101532526851584983048) (lf 9298240007368015970476) (lf 10604232734)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 141304224768221) (lf 16643981379))))) (node (node (node (node (node (lf 1204357) (lf 1597566) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 8855378520966094717072) (lf 141304224653533)) (node (lf 95118293049477) (lf 169328347742228) (lf 68725718556701) (lf 3342661)) (node (lf 118208171532435) (lf 139100905906333) (lf 1071984270166999206) (lf 92368640737296)) (node (lf 794653) (lf 14027399365) (lf 69826572574767) (lf 13423108168))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 990909030104334484) (lf 3162371)) (node (lf 936845489248256140) (lf 101717107859607) (lf 8265136760400524181660) (lf 3342673)) (node (lf 12416393353) (lf 105015844126878) (lf 132506789404901) (lf 92369177608216)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 132507192107185) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 16711868617) (lf 3424537)) (node (lf 46730922074117) (lf 136901614280873) (lf 122610245099679) (lf 3244397)) (node (lf 121506572230797) (lf 125908377215173) (lf 132506789159081) (lf 10201579544)) (node (lf 30239321546759) (lf 6376005711) (lf 1040505) (lf 126455917625396))) (node (node (node (lf 110512261111943) (lf 16912449643) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833297) (lf 14967087323) (lf 3309867)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 1603340847951945796) (lf 3539321)) (node (lf 105014031999119) (lf 127007083520135) (lf 139104396091621) (lf 92369580261406)) (node (lf 57727649128457) (lf 62127843418185) (lf 16980598971) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 125357748158536) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 14698602707) (lf 1153060609606779068)) (node (lf 96217938927759) (lf 103915996881045) (lf 121510733455517) (lf 3424585)) (node (lf 118209782210711) (lf 1135011022429847708) (lf 1908841) (lf 117657408552976)) (node (lf 303139) (lf 8560226109437932765320) (lf 132507191861423) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 14967038151) (lf 3260675)) (node (lf 10403094675) (lf 855785096552530086) (lf 69825498701915) (lf 3490133)) (node (lf 102815008792731) (lf 581699) (lf 136905372803303) (lf 13087473688)) (node (lf 125906229469349) (lf 14027432133) (lf 9445818464107210014928) (lf 117659019165736))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 16711950549) (lf 3309861)) (node (lf 83418980840616371454885892) (lf 1116994424628740264) (lf 6510338129) (lf 3408241)) (node (lf 121508719730829) (lf 125908377182341) (lf 909419) (lf 100066027552796)) (node (lf 96218610196615) (lf 14966989007) (lf 1040487) (lf 13087719478))) (node (node (node (lf 92919001325701) (lf 138554572243056) (lf 92919001325701) (lf 92919001325701)) (lf 1080961229026328720) (lf 16846151899) (lf 3506485)) (node (lf 1237015) (lf 68723570860085) (lf 130307497435301) (lf 3416479)) (node (lf 999886538786652302) (lf 127008023044231) (lf 139104396091565) (lf 117658348077086)) (node (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 68726792364093) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 138551887888456) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 1744981) (lf 141304224751857)) (node (lf 113811198828687) (lf 846776247694688404) (lf 139103322218701) (lf 3162443)) (node (lf 7896026202252887867526) (lf 4228309039) (lf 62129454227529) (lf 131951059927056)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 1925283))) (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 999917328870719638) (lf 3416479)) (node (lf 14161240211) (lf 855784546461073558) (lf 53332690001951) (lf 3408225)) (node (lf 102815008776339) (lf 1859779) (lf 136904835915945) (lf 123155503644696)) (node (lf 125905692565637) (lf 14832738501) (lf 9445818463007429755056) (lf 131952670539816))) (node (node (node (lf 40133852274697) (lf 138553766936676) (lf 40133852274697) (lf 40133852274697)) (lf 7583703081) (lf 15101141145) (lf 3309863)) (node (lf 117108525670547) (lf 12819341499) (lf 17248821471) (lf 3506545)) (node (lf 990895282651873420) (lf 8412670170696942895236) (lf 2056427) (lf 117658213859356)) (node (lf 127004935774343) (lf 13893165199) (lf 843831) (lf 123157516910646))) (node (node (node (lf 7379382255801213173892) (lf 16912466044) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 9224371956933029675162) (lf 3277119)) (node (lf 87421443301523) (lf 8389107741) (lf 1062975421309026468) (lf 3539325)) (node (lf 8191210140077751713934) (lf 40136939708425) (lf 130307497500845) (lf 15771877406)) (node (lf 101716168319113) (lf 132505178595473) (lf 1711436585126035516) (lf 15302418532)))) (node (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 186922681532436) (lf 141304157634800)) (node (lf 97316510998665) (lf 101717107957927) (lf 121510330736797) (lf 3293515)) (node (lf 10268893333) (lf 96114251522628260181950494) (lf 66528037642313) (lf 85772107743256)) (node (lf 55528357437477) (lf 1695939) (lf 13577312605488242360368) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 14430150809) (lf 3178761)) (node (lf 46730922074131) (lf 101717107875993) (lf 123710025195679) (lf 3424613)) (node (lf 1286173) (lf 55531042054213) (lf 132506789388457) (lf 15771828248)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 1859795) (lf 100067638165556))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 1117010369560772760) (lf 3506473)) (node (lf 99516071190661) (lf 12819325083) (lf 1153045214564942032) (lf 3424633)) (node (lf 105014032031895) (lf 47833655336967) (lf 68727060930605) (lf 131951865233436)) (node (lf 127005875298439) (lf 1712209) (lf 17249018041) (lf 131953610063926))) (node (node (lf 86321394720901) (lf 1482805) (lf 53332555767885) (lf 3522881)) (node (lf 118208171548823) (lf 139100906021021) (lf 128108608413863) (lf 83572547584016)) (node (lf 253969) (lf 12101532530700077023240) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 141304224768189) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x38c0d983010531 0x21ee13882b090f3 0x21f607181ad0531 0x21fe10f822102a1) (w 0x220631c86f10be1 0xcfc28b84eb0d7e 0x14e41c748838ab6 0x1af637786bc910b)) (q (w 0x1bb2443c0c90509 0x222e35b88898dde 0x4f2446c5c10a0d 0x223e0a9815905b2) (w 0x224613d82790649 0x224e06980df002d 0x54237cc6fb0df1 0x203237dc12d01aa))) (q (q (w 0x205244ac45b08b2 0x225644a884908ae 0x1d0c39884550e6d 0x1bbc33d4895912a) (w 0x19ae370866a912f 0x142244cc6ef0d51 0x1aec35c489b83aa 0x227644b86688d73)) (q (w 0x18dc44fc669050d 0x228e37086aa9143 0xb9a452c1d7009d 0x69c10948a78bce) (w 0x1d8422d87529153 0x22b62b386129157 0xe5c33386b50d3d 0x9d414948af840a)))) (q (q (q (w 0x22ce182860e9163 0x84a45ac5d110e9 0x1bbc33448b78432 0x1e743ff80169173) (w 0x128c2b686128fff 0x22f635d866e9177 0x230614388bf8d5e 0x116c41c48c3883e)) (q (w 0x112c40548c58892 0x1ab2462c8c5102a 0x107c463c6c10daa 0x75428548c989d2) (w 0x233618282929197 0x233e31b86a9083d 0xaca468c6bb0d5d 0x179423b48d38b86))) (q (q (w 0x235e23c860e91ab 0x81246cc491074d 0x75c10146678cce 0x126c45948db8a72) (w 0x104c09a847691bb 0x65c1598782826b 0x9c446648df832a 0x40407c8016919b)) (q (w 0x238e40387e511c3 0x23961b483631015 0xa14335c66b0de1 0x1bc2474c5f511cf) (w 0x11ac2e248eb8dc2 0x15fc2d9862291db 0x227644e828491df 0x1caa478c5d31079))))) (q (q (q (q (w 0x1efa479c729057a 0x23ce47982c30592 0x23d606d80d1002d 0x1cac47bc5d30e8d) (w 0x225c37648f983aa 0x23f6377865891f7 0x19ac14148ff8cd2 0x11c623884ca8cd7)) (q (w 0x24060ba816d07a6 0x1712481c34709e9 0x17443a349058bd2 0x24261b28735120f) (w 0x5d4485c1810e41 0x243e370868e921b 0x18aa488c0590dfd 0x244e00186630db2))) (q (q (w 0x13c427a82230af9 0x245e2f585c4922b 0x1caa48cc3030425 0x1b8432d491b8ba6) (w 0x246617e89188cb7 0x174439a491d8526 0x17d2490c43d123f 0x17d2376c6370dda)) (q (w 0x22a414a488b9116 0x248e1a789149153 0x1d1a492c2710529 0xbd42fa49219242) (w 0x106c35586390de2 0x1aa4377868c924f 0x2432495c3791253 0x1d1c48d82a90556)))) (q (q (q (w 0xe9c20785e50b8a 0x1cd4199873f06d2 0x11da486c501120e 0x13c2496c1310922) (w 0xce419f87390ae6 0x1c7c04280a2925f 0x6340c380510dfe 0x1a4c31d865f03de)) (q (w 0x1c9c291825706f2 0xd6c486892f11f2 0x1ccc28084ff0382 0x185c3a083e91242) (w 0x246e0ed891a921b 0x56417f83070426 0x106c05d84830e3e 0x1a3431b86a9083e))) (q (q (w 0x13c439c851706f2 0xec41d983b5125e 0xd6c4868405075e 0x140427f8195099a) (w 0xdd449087330e7e 0x1d1c483873506d2 0x243630b874107d2 0xbfe17f83070425)) (q (w 0x2ec241871f02b2 0x18dc354841f0836 0x1ce428b83790d1a 0xecc1da892f09e2) (w 0x133420283af0762 0x1d041f483750e7e 0x236625188d8876b 0x5c2bc802d0781)))))) (q (q (q (q (q (w 0x4bc05783a70426 0xbfc0ac81570262 0x179409a40af91b2 0x21403f83a7002e) (w 0x61c38f88d9015e 0x8fc04c809b076a 0x6541ad8333121a 0x1cfc28084ff009a)) (q (w 0x1cd41b489210e66 0x13a2057c617120e 0xb7c19243b58346 0x18ca486c17502de) (w 0x9d405c46338c6a 0x24be26686228c6b 0x24c631b86a90835 0xa4c190821f0425))) (q (q (w 0x24ce138887b052a 0xa4c07180d5002d 0x1ca4479871f04e2 0xa6c17482f505ee) (w 0x24de13b85c4926b 0xe9c109840f0bd2 0x1ce427885690ad6 0x106c39f8339067e)) (q (w 0x17d437886390d56 0x65419981e1126a 0xda428084ff009a 0x248439984810e6a) (w 0x2bc3a2890711f2 0x2bc49787471236 0x22c606a88b0815f 0x7aa43ec87d002e)))) (q (q (q (w 0x246e28c88f98346 0x2332490c2770425 0x2424398492f81c6 0x1d1c48f842f015e) (w 0x24262f285c4815f 0x179c1d385790425 0xbfc309860f0bca 0x4bc2f548d991b2)) (q (w 0x1c840b888d90262 0x17140c381810e3e 0x1cac0ed82a3053e 0x10ac218842f11ee) (w 0x13fc0ca83330bc6 0xda4057873f0a02 0x2be3a385d10e6a 0x1bc431c86ab0835))) (q (q (w 0x13a246cc5f50c73 0x1f0a47bc1a30a3a 0xbd444349398bb2 0x1abc31d866f1277) (w 0x324240841d127b 0x19bc17a8284927f 0x10744a0c6af0c76 0x1efa4a2c0c91287)) (q (w 0x8742d749478bb2 0x17643e949498b6a 0x16bc4a4857e9297 0x8d40f981e08aff) (w 0x23ee47d85f283e7 0x7ba4a6c5d30fa9 0x18ec32f894f84ae 0x148c1f4837f0d26))))) (q (q (q (q (w 0x254635d86928c77 0x17643f249538cbe 0x1f4a4abc5d112ab 0x18f432549598ba6) (w 0x2be0c580ae8c97 0x1d324adc33f0835 0x174c3e5474d818a 0x1bd4468841c92bb)) (q (w 0x12044a1495f8bea 0x18ae31580029287 0xbd4474462d8c5a 0x23f647e86a892c3) (w 0x17aa4b1c51d06f9 0x4bc0b849658416 0x25a62ec883c92cf 0x103c482496b8fca))) (q (q (w 0x258e02d8962920b 0x25b63ec833f0fa1 0x6540ed89210561 0x25be13882909243) (w 0x9dc4b8c2e10b89 0x76c0ca82131242 0x198631e866092e7 0x5a339c63d0ce5)) (q (w 0x744109497584ea 0xfa4291837e92ef 0x19c24bdc05b12f3 0x244c102463d8c7a) (w 0x25f60da896e9227 0x227a4bfc2bd1249 0xce427a489f8192 0x1aa444f84210336)))) (q (q (q (w 0x25143d3489f8192 0xcfc49584208f4f 0x21c442c851707d2 0x198c102492b9032) (w 0x1aae44086aa8cc7 0xe5a440c51d10a5 0xbec10949818d36 0x6b44ba49838602)) (q (w 0x22a24bac2990526 0x22a62ab85bd05b6 0xde2369c6d50da5 0x21c24c2c33f0a2e) (w 0xa5a4c3c8770c2e 0x233c34649898b7a 0xcfc20f498b8192 0x263e35e868c931b))) (q (q (w 0x196248dc2571235 0xac14949918d7a 0x265601080789327 0x1f624cbc21f0525) (w 0x1b5434849998ba6 0x1d36064874c8d23 0x1c1a4cdc2bd12dd 0x21ea4cec05b00ae)) (q (w 0x15d4279499f857a 0x68c45086589343 0x269619c841e9347 0x189e31486270005) (w 0x1f8a314c2c710f9 0x174443b487d8bb2 0x19724d4c83b134f 0x23c43ea465d8daa))))))) (q (q (q (q (q (q (w 0x191e370864691e3 0x1f0c4d5c5d10f95 0x1f542e887e4935b 0x7ce0ca81f2935f) (w 0x20dc4d8c5d110e1 0x225e44b86a89367 0x20d24dac5d10fa9 0x17443ab49b78ba2)) (q (w 0x26ee2e8877c9373 0x20aa4dec5d10f79 0x270622889bf8ba2 0x206a4e1c5d90fbd) (w 0x17ec49b49c58ba2 0xfa441b49c78426 0x26d62e989b49393 0x18de31b86690509))) (q (q (w 0x744163891912e9 0x9c448e4669832a 0x1eba48ec19503c2 0x13d24e5c43d137a) (w 0x6e447749cd869e 0xa4c14c8275002e 0xb6c18748ef8bc6 0x260c31449cf844e)) (q (w 0x17ca314c19503a2 0x14740f649d185ea 0x4b40aa49d38346 0x275e04180a693ab) (w 0x23961b489c911c9 0x29a45ec8bd0509 0x17444c349c984ce 0x155c4b2897293b3)))) (q (q (q (w 0x66c14149658b76 0x276e2e887ae92e7 0x277620682790b89 0x16c4b1895313a5) (w 0x27862e8881893bf 0x278e06b812d0171 0x257647982c912b9 0x25724f2c453015d)) (q (w 0x26b24f3c0af0236 0x27a605789ad8896 0x112c4f5c95711e1 0xe8c334891d03b6) (w 0x224c22d844b06e2 0xccc057804d032a 0x164054871a8cd3 0x1eec11a863b00a2))) (q (q (w 0x1c6e0ca81c103c2 0x1c6c31481870ec5 0x205c026833306b6 0x18a42e989868c53) (w 0x3e420a46298fc6 0xb5c16d887b0b8a 0x25fc149821f0426 0x19a4314827103b6)) (q (w 0xf341eb89e91126 0x116c1b883a30742 0xccc0ca89e70896 0x27940578501009a) (w 0x18a44ae85e28c53 0x18a6057811b09fe 0x13aa334c5e71351 0x2ba38dc6bb0d86))))) (q (q (q (q (w 0xfa44c347638896 0x1a341bc87e38ba2 0x174448d8986923b 0xde434986bb0cbe) (w 0x18aa4aec33f0a3a 0x1a6c31d86d900a6 0x3342e88397130e 0x107c23d847f0182)) (q (w 0x247437786a90836 0x18ac29189d88c57 0x18ae43388010f3e 0x1c20a86690b89) (w 0x15ac10981bb04ee 0xce448a84f109ea 0x7044ae88570c56 0x1404199835b032a))) (q (q (w 0x13fc0ed862904fe 0x18ae0ea87bb1076 0x18aa34dc0690145 0xe6441d88170fc6) (w 0xccc1b883c30742 0x271a315c763009a 0x1c27989a1082a 0xd461a88353005e)) (q (w 0x1c354c4150b89 0x15d410981bb04ee 0x1e7e27884f50bf6 0x21643f1c5d1105d) (w 0x1d7c1f4895c9003 0x219e2ed874b1156 0x32c24185d11255 0x16431d486790ce)))) (q (q (q (w 0x1ebc46288370e1e 0x20440088671157 0x17143348213010e 0x7401281290556) (w 0xb0c2ed81950382 0xaac480813c810f 0x17f42e282770552 0xbfc47a815102b2)) (q (w 0x4f60268333032a 0x4f42fec8671001 0x1054043869b1156 0xf3426685db000e) (w 0xd443cf861707ae 0x7041ad862b0732 0x1d8c02683710742 0x9fc0ea81db015e))) (q (q (w 0xccc27f85010c52 0x4cc1934087832a 0x254c48d413d825a 0x20dc472882f130a) (w 0x19a61ad88c50f5e 0x276431d81810ecd 0x5bc094805113c2 0x19a42fe88f5027a)) (q (w 0x238400b82790562 0x185c1a8879f010e 0x9fc2ed81950c56 0xf4c1d0839903b6) (w 0x134199837107ae 0x18a40ea85010ec6 0xb0c27f81c106b6 0x26fc40d4087815e)))))) (q (q (q (q (q (w 0x178c3b18087027b 0x21e05782c309fe 0xdc21a8c45b015d 0xd4404383a30896) (w 0x2bc026833308a6 0xd463b189b5010f 0x1d8c1a8808712d5 0xd460988154810f)) (q (w 0x17f617c80cb11d1 0x1aa2314c0cb1285 0x5bc480812d0552 0x17f43ab462b8666) (w 0xe841eb89650c56 0x112c22d876f06e2 0x140402683330586 0x105c2f680af099a))) (q (q (w 0x253231dc0870902 0x116c1b846698896 0x18ec1e9844b0d53 0x13419985d10cd2) (w 0x61c3aa463b815e 0xf4c1eb89650c56 0x112c22d83710742 0xccc16184530eda)) (q (w 0x2bc2668501009a 0x2562334c0870bda 0x18ec057866908a6 0x9f613e89168c77) (w 0xb8e17282e30b89 0xb8c0b982dd12e1 0x3f407b841504fa 0xe841eb85d10ede)))) (q (q (q (w 0x2794225845b06e2 0x14040268333032a 0x9fc04385ed015e 0xf4c354427d8c76) (w 0xb760268333086a 0xe8c3bb80ff0d51 0xccc31d82dd04fa 0x9f60c080af009a)) (q (w 0x1d9216ec8bd0d5d 0x3f44b2862b0c52 0x20ac2f684cd0a02 0xb940c0877c85cb) (w 0xe841e983d712d6 0x114c225845b06e2 0x134199827d0bbe 0xc2a13ec087015e))) (q (q (w 0xb2449c42d985b2 0x9f4057811b11e6 0x9f44f442e58ec6 0xc2e10f830e84fb) (w 0x7840d9823511dd 0xa4c13a8271002e 0x6ce0ca89750532 0x18a63b181db13d5)) (q (w 0x1052315c1870ead 0xb5c2e28921016a 0x25fc10f821305b6 0x1404199819504e2) (w 0x18ec4ab862a8c77 0xf340d986291306 0xdc41d183990742 0x114c13e889308b6))))) (q (q (q (q (w 0xccc0ca876305ca 0x133428184ff009a 0x21e04385ed015e 0x6ce186820b0621) (w 0x6540f082cb0bc5 0x21c05784ff009a 0x13fc16185e284fb 0x22aa172c087015e)) (q (w 0x176c09380a90ba2 0xf342da85e30896 0xd6c225845b06e2 0x13411f81c10666) (w 0xb9413e823503a2 0x13fc28180af010e 0x21c225896a810f 0x2132043c0af05ca))) (q (q (w 0x17643ec40af88b2 0x137a0e8c82f024f 0x24f420f427d88f2 0xbd447385f285cb) (w 0x1f5a186c55b0192 0x32417243118bb2 0x1f94221896885cb 0x178a1d1c087109a)) (q (w 0xcfc4ef4629857a 0x8c01480a28c77 0x7a2354c3530cd3 0x13d40cd828911fe) (w 0x159c43b82f50d52 0x25242d7824b04d6 0x16c41580c90b6a 0x227a0f4c7bd1032)))) (q (q (q (w 0x7bc32c86ef04fa 0x7a443882570a46 0xf5c02d863b10b2 0x20641cc83d3079a) (w 0x113c22a83711056 0x1ef431487cb0886 0x21341d181d503b6 0xd6c0e080af0e8e)) (q (w 0x140427f804d0666 0x2452057c0870a06 0xdf41b883390732 0x1a4c199835b0886) (w 0x13ca0f4c65f0d76 0x1d1a13ec4f50772 0x254c1be43a388b2 0x18ee02d833f03de))) (q (q (w 0x18ec0f781e910b1 0xd6c12b805b0a46 0x113c415887110d6 0x25520f4c4551032) (w 0x20f40f487bd03aa 0x70422c87470886 0x186428084ff009a 0x2bc043884d0c3a)) (q (w 0x7a624385fc815f 0x156c19f86ab0835 0x17ca2fec4870a03 0x1afc273463b8ab6) (w 0xac2349c6f10dc2 0xa1a354c2c301fa 0x19c637b86810ce2 0x16c2355c48712bd)))))))) (q (q (q (q (q (q (q (w 0x11722d8c5b50766 0x7ba35dc36906c6 0x1d8e29186ef80b6 0x2a23bbc4870839) (w 0x18742f1479f811e 0x82c19348678a5e 0x13842844893840e 0x44a455c529113f)) (q (w 0xe0245ec007000a 0x23ac35f48e19252 0xc3a472c4eb0be6 0x264c4cd48e785ae) (w 0x15438548eb84e2 0x314355405580b6 0x9cc0de829091df 0x13415948f38416))) (q (q (w 0xf542ca48f58096 0x245e4c7837c91ff 0x141a48ec22102b1 0x1b84368492989c2) (w 0x1afe37086be9257 0x237a370c8c709cd 0xd6c28648c78206 0x24e60e0858111bf)) (q (w 0x239619f855b11c9 0x1b02357c71b0d5d 0xb5c18546c18daa 0x1a3a185c2950526) (w 0xe042d0868f9256 0x92236ac05907da 0x76c1574249811e 0x24f609782e68e37)))) (q (q (q (w 0x250e00f80210531 0x18324a4c12f02a9 0x8dc45b494d8ace 0x25660208508916f) (w 0x1422319c6330005 0x13da4aec4e10a4e 0x1641c0495f843a 0x25a601f82b292cb)) (q (w 0x5d24b5c1df0565 0xb5c1934971811e 0x26160dc829492eb 0xaca4c7c241055d) (w 0x264e138887b047a 0x25d24dac68f06fd 0xa524bac87b1326 0x24ac36f4997932e))) (q (q (w 0x95c12a87168dbf 0x23ee2ad88fa8e2f 0x5d233fc6810cfd 0x8fe19182b5047e) (w 0x2aa495c3ed0b41 0x9c0ac49c78806 0x277e10c826c93b3 0xa4c4c9893312e9)) (q (w 0x9643a0493384e2 0x11405049e58dfe 0x2c42e249e7807e 0x464006811493d3) (w 0x46602482ae822b 0x13c2463c29b118d 0x14121a2c569068a 0x1abc20d49eb89c2))))) (q (q (q (q (w 0x27b62e588b48d5f 0x27be40b82f70ea5 0x6f24f8c5b909ed 0x27ce0c980270442) (w 0x165a2f5c5570bd5 0x154c2c945978aa6 0xdce19983728b27 0xdc2271c33709c5)) (q (w 0xcd420a43718666 0xd661988358882b 0xd521a9c33106a5 0xcc41ab43558662) (w 0x7860ca81e086af 0x16520f1c19503c5 0x15442bd45958aa6 0x15462a8857c8af7))) (q (q (w 0x6ea0dec1930379 0x64c0df41bb8326 0x15f630189ce837f 0x23fa45bc193116d) (w 0x15342b245538aa6 0x158e2a685628acb 0xd0a0c8c1910395 0xcbc1b041cb865a)) (q (w 0xd862a785888687 0x236a0c7c18f0349 0x1e9447141a580ce 0x236e15e88ea8b13) (w 0x2392108c21111e5 0x96436a48e38a2e 0x239639789348dab 0xa318c6310005)))) (q (q (q (w 0x199410240038c5e 0xb5633a82d4840b 0xe5a317c697072d 0x1a741cb46658d32) (w 0x1a5e34f83968ceb 0xb521cbc6a1072d 0x1ba432942d58d02 0x18be374862e8ca7)) (q (w 0x1952332c6eb0cc9 0x1b3400146558db2 0x81636682048007 0x1a1233ac6cd0ce9) (w 0x1ad431846818d6a 0x1a1635a86968c63 0x1902328c6790ca1 0xe7c00b46418cf2))) (q (q (w 0xcd619a8016873f 0x5a198c331002d 0xcdc00b43338666 0xe6e1cd8016866f) (w 0x5a1d2c3a5002d 0x1fdc00b46798f52 0x1a663f480168d2f 0x5a34ec7ed002d)) (q (w 0x201c00b469f9006 0x1ad63fd80168d43 0x5a366c7f1002d 0x1fe400b46d98f9e) (w 0x1bae39780168dd3 0x5a397c7f5002d 0x1c2400b47a98f82 0x5e3a880168e13)))))) (q (q (q (q (q (w 0xe9a00ac015074d 0x2c1d347518f0a 0x4600883a68017 0x138a1d3c7970ea1) (w 0x66419b44e38332 0x19e63bf8678866f 0x1a6234bc7930d2d 0x1e2434e46998f0e)) (q (w 0x1a7e3d0869e8d3b 0x1ad2350c7a50d41 0x1e3436646b58f32 0x1b663c186d88d9b) (w 0x1baa374c7950dd1 0x1e4439746eb8e4a 0x1d463c087a88e5f 0x5a382c7050e11))) (q (q (w 0x248415a40178e92 0x1b5629186d48e13 0x13da3a4c72511c9 0x13aa3bfc5f90ab2) (w 0x68c14147858346 0x265c01081bc8f2f 0x22e43cb47a9852a 0x4400a87fe8f83)) (q (w 0x1ffa3e7c8650016 0x17ca3f4c10101f2 0x19ae0d1855b0cd6 0x9ba3f6c30b055d) (w 0x156c49547f1846e 0xcfc40c425b84b6 0x146c42c47f590b2 0x90c050451b9032)))) (q (q (q (w 0xac14847f7846e 0x84610882730ff3 0x10823fdc9f302b1 0xfa41c04421818a) (w 0x7140e489129007 0x7262e3882a838b 0xa4c01582230379 0x184c30785bd0522)) (q (w 0x9cc1088292900f 0x239625181568423 0x1842475c1c9104d 0x153c2cd48f38b7a) (w 0x103c49648ff8a9a 0x2e2489c5e5098e 0x9d4490c411020e 0x190a495c0d5025a))) (q (q (w 0x1592001c0f50006 0x177207ac6850d92 0x2ec20f45658dbe 0x66c14b46439132) (w 0x1b2611a82b68d0b 0x21d236fc23b13bd 0x8640de492d8ba6 0x273e2e38764926b)) (q (w 0xe024fac5c71079 0x131c3e749f78d1e 0x173c42e49f98992 0x16c19f838093f7) (w 0x2c00886a093fb 0x11e420e49ff90d6 0x23404180a09403 0x33e067811c9407))))) (q (q (q (q (w 0x109c1dd802906a9 0x1ffa502c0e702b2 0xb42503c107021a 0xb4614c829704e2) (w 0x922351c62f0d45 0x171c43b42498646 0x282e2b085f09413 0x283614b85bd0c1d)) (q (w 0x109a507c3650a09 0x16c1bf4a118812 0x285601783309427 0x2c00a80110d2d) (w 0x28664a886e4942f 0xada50ac1931429 0xfdc0534a1b821e 0x17244184a1d8122))) (q (q (w 0x9341288666943f 0x16340ed8506849b 0x2c00886cc9443 0xc7a41ac835002a) (w 0x12443e7431f8cee 0x26440f646778946 0x1fc053499189d2 0x289616d82109447)) (q (w 0x236c0de4a278bd6 0x142a514c2bd12de 0x28ae29784310b1a 0x28b60cd82e91335) (w 0x28a2517c33906f9 0x25d64cf89751126 0x27fa518c0111429 0x21624ffc86b002a)))) (q (q (q (w 0x148c4404a338ba6 0x59e0b380a29103 0x28d60cb81930521 0x28de21b85bf0a11) (w 0x29a51cc4811261 0x3641994a3b84c2 0x141412081e0947b 0x175c43041e18a12)) (q (w 0x138a51fc5d30baf 0x173c3ae44e38aaa 0x1fe63fc82928aab 0x28fc3ed85cf0fc9) (w 0x26664cc8858947f 0x29a520c08502b1 0x29161308a43811e 0xa4a523c3230e35))) (q (q (w 0x20c2524c0e71306 0xf442ca4a4b8b9e 0x220e2408882949b 0xcf619e856109cd) (w 0x158636188d10835 0x29a505c8891415 0x141a527c0a9003a 0x10d41b840af815e)) (q (w 0x17aa21ac04b07a6 0x740454a5185c2 0xa4a045c0a70152 0x90c04c4a5381ba) (w 0xe8425f817102de 0x29562b3860a8133 0x96a46cc33f11b1 0x13e212dc3ed13ee))))))) (q (q (q (q (q (q (w 0xfc4ac49f78ab2 0x295e17a863a92b3 0x134120850303c5 0xa544cb81bc94b3) (w 0x29762ba861094b7 0x297e2b581b509e5 0x1aba530c52f0bc5 0x21c28346af867e)) (q (w 0xc8c35440878a0a 0x299627084f294c7 0x4a2533c53b0bc5 0x13c2534c0db00d2) (w 0x1564535c52909c2 0x23c11a80a094db 0x263e122898e94df 0x267a538c1df1155))) (q (q (w 0x299a08cc2710232 0xcfc2104a738c2e 0x29d602481e28843 0x29de29484e1010d) (w 0x232253cc5290bc5 0x1b8420f4a7b867e 0x25f6180897c94fb 0x10720b0c16102a5)) (q (w 0x13842e24a7f88ca 0x19ae17a866a9503 0x1f363e685d31009 0xa6414982751429) (w 0x17444024275884e 0x186c20184de9507 0x2a1e1b18504950b 0xdf204bc09702e9)))) (q (q (q (w 0x32c1424a899432 0xcbc292837c9517 0x88c0dd432f865a 0x286650c85dc951b) (w 0xcbe02d8525065e 0x25a547c4ef084d 0x12843084097898a 0x2a4e31e82849523)) (q (w 0x1b12541ca830fdd 0xb241494a958c7a 0x2a5e1ff85b68593 0x24ea54aca950505) (w 0x159c279493b8c7a 0x2a6e1a984f49533 0x2a7619680c9083d 0x154254fc28b09e5))) (q (q (w 0x138427a4aa18452 0xb7616e841e9547 0x167a552c2270aa1 0xbd42fc4aa784ae) (w 0xffc04280aa8bf3 0x2aae0eb82009553 0x2ab63fe85c71009 0x13c2557c56909e1)) (q (w 0x16fc546c4f5151a 0x2ace0ea82009563 0x178a541c44b1505 0x1b742ee4ab58c2e) (w 0x2ae612a81f0956f 0x2ab255dc1d50565 0x19540c84a839506 0x2ab611081ba8cab))))) (q (q (q (q (w 0x249255ec2b90525 0x1cb255fc2b9035e 0x802197ca83065e 0x213a038c53900e2) (w 0x5434e4ac18baa 0x208e41180110016 0x22961b7808d1149 0x2b0e24c808502a5)) (q (w 0x6ea562c23b0b29 0x13c410f8ac7805e 0x182c2dc84f31593 0x2b2e30b8567115a) (w 0x242a566c4e11135 0x3343194acf8316 0x147c2ee4ad18182 0x4400a86ea95a7))) (q (q (w 0x18d256ac73f0016 0x84a56bc40d01b2 0x7c0fd4ad985ae 0x37c4cb4adb8056) (w 0x6a413181fe95bb 0x15dc27b41ff80d6 0x2b362968acc95bf 0x112c3c5c5d10f15)) (q (w 0x2b8e0ea82ae95c3 0x27a23c5c4430f15 0x86c56d49e985c2 0x1e2e3c587a295b7) (w 0x1e2e3c5818b0f1d 0x1e8c3c58ae10e45 0x1c8c2e3879a8e47 0x7c10047238f46)))) (q (q (q (w 0x76c494478b835a 0x1e6e0da89a08f1f 0x283a3d1c0611149 0xee41a948a589c2) (w 0x283e240841c9253 0x141c570c3d506e1 0x2b9e1d984f095cb 0x2ba61df82290af5)) (q (w 0x1e7a575c49b0c1d 0x9dc49e479f84ba 0x2bbe19c8a6a95db 0x16da578c02f06a5) (w 0x2ada579c56d07f6 0x2a0c3964ab79172 0x2a0e1df8aa08e5b 0x1cb208cc2bd0231))) (q (q (w 0x4343d14a9d953a 0x282e2428a0a8f47 0x3d24fec51d13f9 0x145c12d40f58a9a) (w 0x25d615e897484b7 0x1ee03d800500f9 0xe5a03ec53b1595 0x2a3a550c47b08fe)) (q (w 0x183c3098a0d0b76 0x2a3e07383050942 0x16d42c780151461 0xd540fc81f5070e) (w 0xbc1dc81bd0af6 0x88c21382930426 0x16f42f385e50326 0x283430985570b76)))))) (q (q (q (q (q (w 0x128407383051166 0x154488873083eb 0x7e6574815880ab 0x238420d45578c26) (w 0x238616085e28b1f 0xba420e88bf0511 0x2446305860d08f2 0x22ce2f284911165)) (q (w 0x184a518c5451569 0xedc5784acb8772 0x2a8257ac4f315d3 0x1c8c4ad841f15a2) (w 0x2be62a288e095ef 0x294a428c851142d 0x74c10042c5858a 0x3a451e4a1780ca))) (q (q (w 0x294e23e841a947b 0x20f257dc23106c1 0x1df225bc4bd096e 0x12d625b876f096a) (w 0x171c25bc5cd0fc9 0x17be2f7841c95fb 0x137a57fc49b0c21 0x167a580c3fb0932)) (q (w 0x2af2116c22d0462 0x89456c4abd84e2 0x5bc0a981550486 0xfd4005422582e2) (w 0x1c8c0e24ad987fa 0x189e3918626838b 0x18b2319c7230c65 0x1c8c318462d8e46)))) (q (q (q (w 0x199e39186668c63 0x812331c7230cc5 0x1c8c00142058e46 0x22be39188ae8007) (w 0x2b42126c7230499 0x10fc41c47238e46 0x114c39a4ad18e86 0x2b465688b03887a)) (q (w 0x213e29b8543109d 0x2c1640d844b0e65 0x1ffa583c61715f1 0x2292584c0d101b6) (w 0x2b4458248a58a56 0x22341594b058bb6 0x75429685069617 0x1c8c1cb4b0d89c2))) (q (q (w 0x165e2cb85b2961f 0x2c4611182190b65 0x167a313c6270c7d 0x44397463f87d2) (w 0x2c4e42280150016 0x2b521cbc633072d 0xde258ac4a30922 0x2b2a58bc3e106ba)) (q (w 0x840fe4acb876e 0x16f43054b198406 0x171c2e488608c17 0x8a411381589637) (w 0x142c0ca89768453 0x245e48b84e692ef 0x13e258ec2bb1325 0x83c1844b1f836e))))) (q (q (q (q (w 0xae44b74309840e 0x37c15d89849643 0x2a2e1798a8a9647 0x220a592c33b072d) (w 0x70446f48838346 0x2c9e0e0850c91bf 0x7c2594c04106e1 0x40c1594b2b8346)) (q (w 0x2cbe064811c965b 0x2cc6373864b0239 0x29d61578a750561 0x13c2599c02d06a5) (w 0x21aa59ac4f3158e 0xdc2432c8650b8e 0xaba59bc44308aa 0xcfc1da4b3984e2))) (q (q (w 0x176313805c876b 0x10da313c47d0be1 0x2cee08788d391a6 0x28a59ec05b03e1) (w 0x16144574b3f80fe 0x2d0631886568b0b 0x18da5a1c443136d 0x112c39f46378192)) (q (w 0x1cfe43589b70316 0x1cfc4228b4310d5 0x11e02383728e7f 0x294a422c2f50f2d) (w 0x18c4126486b867e 0x67c12881f0936f 0x94635183ee833f 0x278a351c73f10c9)))) (q (q (q (w 0x1cfe2068279020a 0x18b2432c05b0701 0x16824f1c663038e 0x95c1954a5384ae) (w 0x137c200845e9687 0xeae1d585a0968b 0x1af45a3c33f11ed 0x2d2e19f89309693)) (q (w 0x167a5a6c0cd0c59 0x23721e5c3cb078e 0x1acc244459f8c36 0xd741cb44898cea) (w 0x1954331435d8682 0x19560ef8508872f 0x13a2c3c5870c29 0xd7c1ae4675811a))) (q (q (w 0xeb41d5433b8676 0x9c556435d8912 0xf2c232835c8757 0xd7c029837c86bb) (w 0xeb6340864e86bf 0x6ea1e5c52709e1 0x13841e544658aea 0x84e35182128797)) (q (w 0x1c22244c6a31245 0x1a8c17f464f8d46 0x1a06351898285ff 0x15fa359c6a31229) (w 0x1a8c45b457f8d46 0x22de35189188e13 0x2a46ec6a31265 0x1a8c008400b8d46))))))))) (q (q (q (q (q (q (q (q (w 0x5635180148023 0x2b6248ac6a31491 0x1a8c11249198d46 0x1a8e3518976844b) (w 0x199a491c10b0569 0x5436c4317862e 0x163412446678016 0x1ba2124c1db04c2)) (q (w 0x24ce00580150022 0x14fc0d5856b09e5 0x65c0c9829492ef 0x1dfe19c877e9307) (w 0x1efe3df80c90e55 0x1da639080c90ed1 0x2a8a524c07f0061 0x3243e24aa38a5a))) (q (q (w 0x6243804aad8e6e 0x1c7c065872895b3 0xd8c442474d8e9a 0x156c275436387e2) (w 0x97c132821287e3 0x20c0978212910b 0x2d3e17f815902aa 0x84a0d7c1af1641)) (q (w 0x2c825a8c3230642 0x4b41124b21834e 0x35407186ea844b 0xf40fd4b538e3e) (w 0x2d5e13c8aba96ab 0x1d92333c0110ccd 0x9c455d4b598906 0xbfc4a4821296b7)))) (q (q (q (w 0x2aec2e0889a9293 0x14e444d4b5d8a72 0x22141014b5f8dd2 0x89607b8224910b) (w 0x2c925b0c8b712dd 0x42c3974b258682 0x31c3194b63820a 0x2d7c34c4b65817e)) (q (w 0x4c1124b5f866e 0x2b342a98b0c844b 0xe1413b888496cf 0x151c0ea8b5d1576) (w 0x186c1f984de8a8f 0x2d444b38212910b 0x65c55d879492cf 0x1fb613887ec96bb))) (q (q (w 0x64c3c0897f0f39 0x42c08287fe96d3 0x1f1e2ea87c696d7 0x14dc572cae50a11) (w 0x2dbe2ea86e896db 0xd6c028855b122d 0x219c351820310e2 0x20642ea88610a6e)) (q (w 0xabc11b87f510b2 0x1a0417d81cd131e 0x21d4149899708aa 0x1a8e2e58271157e) (w 0x16243b280c50e8d 0x6b405d829b11ba 0x213248bc87512fe 0x2dce3a38b718316))))) (q (q (q (q (w 0x264c43b85890d46 0x25fc14981ad0d02 0xa6c2e588cd10ea 0x2d419a46a384e2) (w 0x245a466c4e30b8a 0x1f2c05d85cb0d46 0x172c05d8b690ba2 0x2d443408b20922f)) (q (w 0xbdc3554b218646 0xcfc02b825a85ef 0x96e2e886a080af 0x6b44c980f90202) (w 0xb145b4897f0d02 0x44a162c27101ba 0xabc590823716aa 0x2c861388681039a))) (q (q (w 0x2b141cc835906c5 0x142c30c845d0fe2 0x2da43514b558406 0xa3c59046a38b96) (w 0x42c350428f81aa 0x80c2d686229643 0x152422a838f0bc6 0x29ec46488190672)) (q (w 0x2d542f1438f90b2 0x2c1c2ea88610a6e 0x74c47a803d071e 0x69c59081130232) (w 0xa3c4cd81af0336 0x3541388429082e 0x1a82147c7a501c6 0x38c14782b303a6)))) (q (q (q (w 0xb142e886a301aa 0x27b413889170b96 0x1aec1c28370851f 0xb16101850b0c32) (w 0x7340ea88a91199 0xab456d8b50871f 0x16b630e8af8855b 0x18a22c4c29b0b11)) (q (w 0x171440c85ff0a92 0x216413884e314f6 0x14dc16285e28bff 0x1a844c780b50bfe) (w 0x1fb416b88b70e12 0x2afc2148417055e 0x16240cd82710526 0x2afc1c7897f035a))) (q (q (w 0x25fc0d682710526 0x152453d8818858b 0xb5c38488590406 0xb1408c81d3007a) (w 0x2afc4bf82930336 0xb1613885cb16d2 0xe3e05680df0d41 0xe3c07582ad0225)) (q (w 0x236c35042ad815a 0x2b413882af055a 0xe3e2ea8860855b 0xba42ea86ab0eb9) (w 0x17fe2ea885e8b13 0x7342c4c8b70b12 0x245c16282ad03aa 0x10a44f6828f0ba2)))))) (q (q (q (q (q (w 0x236c5b746a3882e 0x105c15681d50d46 0x174416280ad0852 0xab648b89ed051e) (w 0x2b4002810101d5 0x1a8c3d282ac8d47 0x27b448b8417058a 0xc2a156c5d1051e)) (q (w 0x1622162c293116e 0x264c159819516b6 0x27a4350458984e2 0x6bc0d384e30426) (w 0xb142c488db1336 0x264c159819503a6 0x17441568b5b133e 0x9c448b89ed051e))) (q (q (w 0x186457541af9356 0x151c5948202851f 0x154c1ea821304ca 0x14dc446889b048a) (w 0xacc13b85c1056a 0xb1629b85e2855b 0x6bc16082b90f91 0x163428341af8b96)) (q (w 0x151e24687ce89c7 0x16261fa83fd0f9d 0x73e12f81cf0405 0x2212351c4c50f9d) (w 0x18450146bb898a 0x22162ba82128fdb 0x1dca454c5391555 0xa6207bc69701ee)))) (q (q (q (w 0x13a2466c0dd0d02 0x6bc4ab45618ac2 0x245e2ea885a835f 0x13d4279802d1251) (w 0x17542ec87da9253 0x19e03388a88fb7 0xa6413981a70425 0x98c3f641a78526)) (q (w 0x123424c80148fdb 0x156c370841a9153 0x27a61a986b28dc3 0x151a501c8d112b5) (w 0x11543fa45478932 0x18ec37886bf09ce 0x18742e888710ab6 0xab23fac1af05ea))) (q (q (w 0x1fd44d34a7b83aa 0x174442c47f593da 0xce44fb47f58fea 0x4b43ff49f793a2) (w 0x2afe0ea8b6c9557 0x2b340258adb89c2 0x255421485d510c2 0xe3a575c4550ba2)) (q (w 0x2c862e887a514f6 0x2bac4ab84290582 0x18843fac9ed0fea 0x2d562e8884c95d7) (w 0x26ee5aa81811375 0x26ee4dd80fd12ad 0x2dd629b85491021 0x2c824ddc7f51375))))) (q (q (q (q (w 0x255c1658b218852 0x2d524ddc9bb15d6 0x24fc48347f58fea 0x1fd60d789bb0fea) (w 0x2a2a4ddc8f50665 0x1fd44d348bf917e 0x29f62ad8a7c8feb 0x2bae242847d115d)) (q (w 0xd4a370c33f0dc1 0xc8c15b4b7787f6 0x1fd457c89ec96f3 0x1dd24abc95716f7) (w 0xcfc16e4b7d8baa 0x150e2a188e096ff 0x174459080fd0e8d 0x17441d14b218582))) (q (q (w 0x3e41594b8193da 0xcfc349863a9707 0xcfc53e46938ab6 0x14dc5ba884f10b6) (w 0x3244ab85d511c2 0x1fd44f681af1702 0x17cc53687d8909f 0xce431e86f70c76)) (q (w 0x1f6c16e82850fbe 0x3244f682f50bb2 0x2e044ab884f035e 0x213e16082c485bb) (w 0xb7443e85ff8bfe 0xe3a16ec9ed0fea 0x120437049578ba2 0x27842ea884110b6)))) (q (q (q (w 0x2dec4f687f5109e 0x1b842a488e08dc3 0x2b022a4c9ed0fea 0x27b42a18549109e) (w 0xb122a4c2dd0fea 0x1f6c2ec872b0596 0xc42162c9ed0fea 0xb740d782c5127e)) (q (w 0x17fc4f641af8a92 0x6bc43e81af0fea 0x64c0ca81fc835f 0x226c1c28202858b) (w 0x11543e842dd83aa 0x97410943118fae 0x125c3e7454984c6 0xc5418b45ff8916))) (q (q (w 0xc5e1748158862b 0x170413b84e30425 0x2d52370cb51056e 0x6be0d789ed0c32) (w 0x1df23fac2c114f5 0x6bc3f281811642 0x62c2ec89ed0ba2 0x238418841af835e)) (q (w 0x213c430485b96ea 0x6bc2e885d50fca 0x175442d487d93da 0x21f62ec887c90b7) (w 0x230e0d1833f1185 0x29b64208a79107d 0x23060d188c10839 0xf4e1e983cd09bd))))))) (q (q (q (q (q (q (w 0x16441ec83db1219 0x91c48088aa94f7 0x29f62ca8241048a 0x29f21f5c3eb12c9) (w 0x2b840f04a7d94f6 0xd6c0e088aa9583 0xcb61968b2495c3 0x106a4c4c9f31311)) (q (w 0x181e23c860715de 0x13d2577c93d0425 0x13d2232c4f108ca 0x1422590c3490372) (w 0x6c45514b758092 0x13e442a4aa38692 0x2e0611d878e96f7 0x2e1615b81db15dd))) (q (q (w 0x1a625c3c03d00ed 0x2e2600a800b0022 0x84a5c5c45b0e8d 0x21c2c6858b074e) (w 0x15bc2dc85e50bce 0x162c4ff4b8d8ada 0x2e165a88b84971f 0x241c2e8845516e1)) (q (w 0x2e464f089ed08b6 0x84a543c58b150d 0x8642db4aed95da 0x2cd427983871727) (w 0x14ec2708a6b070f 0x2e5e22a8818972b 0x13845358b9515e9 0xe1c2784af58a76)))) (q (q (q (w 0x2e4c27943878a76 0x8642794b93966a 0xb0c22e4b95966a 0x14bc1c74b998bc6) (w 0x185c2668b991737 0x2e7620b842906ea 0x2e72357c1a30d5d 0x49a5cecb910ba2)) (q (w 0x14743574b9f9186 0x185c2ac8b8d11ae 0x22ec5c780868d5f 0x18343b285b90bca) (w 0x32c30b81270d5e 0x13aa357c38f173e 0x14740d1833f152a 0x18cc550856091af))) (q (q (w 0x15343468b1706be 0x68c19f88d70f82 0x30406687cd0a3a 0x15365cf82e9024e) (w 0x17442a68b9b0d5d 0x15365c88b9d128e 0x21621d1c0c90745 0x21341d185619186)) (q (w 0x26ac5c8854d0ba2 0x13cc5658af08a9b 0x185c4a685b909e2 0x28a319c53b0ace) (w 0xa4011800b07b6 0x9ac0cd84f906a6 0x16bc2db89110436 0x126c26c874d0612))))) (q (q (q (q (w 0x2e6416184970916 0x14ec2f185670852 0x105c31986050c2e 0x1f457a87db00fa) (w 0x105c1ba86170ace 0xc265a8817484d7 0x1f457a826b0f8d 0x2e4420b854d0ace)) (q (w 0x2bda135c9bd0c2e 0x25444688b1706be 0x27b22a6c33f0a3a 0x149c532426b84d6) (w 0x62c5c588188b5f 0x1abe0c587468c0b 0x1744302c6051099 0x1f042e88b968f83))) (q (q (w 0x28c11c826c8f83 0x2d4432742398156 0x1f3647e841e8f8f 0x221233dc67b0655) (w 0x2d4457647db8bce 0x270a442c6110aea 0x10a420b85291732 0x214c48b84cd06ea)) (q (w 0x1456048d79186 0x226420f833908ca 0x2e642c08aa70d9e 0x158429484e114ee) (w 0x13341ba8429082e 0x235c1c783e90a46 0x14c5a081908ac3 0x1b5c48d81f1045a)))) (q (q (q (w 0x68c2ec854d0cbe 0x304066885910d2 0xfa429180c90e5a 0x153627d822d84ae) (w 0x1c8c55085d90fb9 0x134420c835f162e 0x1b4436b890f0d72 0x29dc5cc8581154e)) (q (w 0x10a420b854d0a52 0x32439684cd06ea 0x21c41c783e90a46 0x48c53e454d8ac2) (w 0x29dc22e8b990bc6 0x133442c84b50a52 0x10a420b88c3096b 0x139425a456186ea))) (q (q (w 0xdd42148417045a 0xe3c2b084fb10e2 0x1e3a25ac7bd0a9a 0x15d44ff82130b22) (w 0x184c2f285e70ae6 0x126c17f87a50c1e 0x26d42ce454d8f4a 0x22ac2c0855906b6)) (q (w 0x81c0ed878f166a 0x1c722b0c4e10a52 0xf7c1f68b290152 0x15844558591048e) (w 0x15340ed878f1702 0xb3402d81830eca 0x14a422c85e30e8e 0xdd421488c310b2)))))) (q (q (q (q (q (w 0x21341d182570a46 0x184a166c871096a 0xe8e17f860f0fb6 0xb363de82cd071d) (w 0xbfc10985790c25 0x15360ed8b78896b 0xb322b0c35308c9 0x36c4ec42cd8ba2)) (q (w 0x29ac23284f50c12 0x226420f86070672 0x29dc2c08aa70d9e 0x17b44c3852909c2) (w 0x1d1c1c78619109a 0x148c46188590316 0x261c1f481870eca 0x167630c884d0bda))) (q (q (w 0x11ec1af8b17161d 0x25e21afc41908fe 0x12b4592833b00a6 0xd7c20d84d10966) (w 0x1b5c44c890f0d72 0xfa429186cf0da2 0x29dc116433b8182 0x18fc2c0838f09f6)) (q (w 0x148c12b859d0676 0x261c426880510d2 0xb342e886190bda 0x84c13b86a8845b) (w 0x8b44de42cd96a2 0x8b63e0826b0f96 0xe8a135c9531005 0x1744116433b8936)))) (q (q (q (w 0xd7e2c18584845b 0x11ce05b84730829 0xb9a23fc89d0655 0x12b613b893708e6) (w 0x2c8a18cc31908fd 0xae45ad447f84e2 0x160e15f8a168967 0xd8a2c2c61b15e5)) (q (w 0x14c4543407580ea 0x176396805c86c7 0xb720d3ca35034d 0x153c1af42dd8a72) (w 0x14c64c188dc86bf 0x22c21aec8ff06b9 0x73c2bd454f860a 0xee41aa838d0716))) (q (q (w 0x6f451a82730426 0x13bc13a80050446 0x16f430885c3084e 0x39c14c84a10526) (w 0x2a3c0fa41bd860a 0x7d60688224839f 0xc9a112c2ff1109 0x77c08c82b30216)) (q (w 0x84451486a1040e 0xc142a7892f04e2 0x23d45384273857a 0x24bc2a782730d42) (w 0x2132139c271057a 0x60c3a38459030e 0x255411682730eca 0x126c403422d871e))))) (q (q (q (q (w 0x225c1954273860a 0x8b62e8822c84eb 0x181430c84cd10b5 0x21f214cc5d9045a) (w 0x174414c438b8a1e 0x18641c585e28533 0x105c3f282c108ba 0x176408d83750852)) (q (w 0xb2c160872a8717 0xe3e28b887c8597 0x40456d44ef90e2 0x21f428988610fea) (w 0x1f9443888590e8e 0x13bc1ba84290f4a 0xe2c2ec82cb1462 0x27b42e8822d0532))) (q (q (w 0xa662de82b6845b 0x259a165c4bf0d45 0x13c21c5cb5112e2 0x4c40b844ef934a) (w 0x61c0c5871e8a27 0x178e2e888608b3b 0x2832135c26b03e1 0xfd426f46058ff6)) (q (w 0xc1424d86048c0f 0x5644c48afe8c0b 0x186c182849b03f2 0x22dc0d346058c0a) (w 0x197e2e082b08c13 0x1a8e2708ac90b5d 0x2d9a307c5b90c1d 0x113c41546d7848a)))) (q (q (q (w 0x8b42e8884d10ea 0x26fa3e0c9070316 0x5ec3bd47db845a 0x1fee02d88088fbb) (w 0x138430b8567070d 0x200e11689c0870f 0x291a402c35b145d 0x62c3e2485b8b86)) (q (w 0x65c0ca82b28f8b 0x1f062e587c0910b 0x84a42dc85b084d 0x22143e3489783b6) (w 0x1fc07281588f8f 0x57448c80a2913b 0x2440ba48d78262 0x2a247ec4c511bb))) (q (q (w 0x23fe0488175079e 0x13ec1608b5d0559 0x12c44d42ad83aa 0xc7a488c537157e) (w 0x8dc1094205840a 0x124c24d8754863f 0xcdc199889a922f 0x2d440d48ab29233)) (q (w 0x42c0828919054a 0x1b5e36b8b0c928f 0x275246bc07f11ad 0xfd4411494d81ae) (w 0x4400a833092a7 0xe9e1a7834b074e 0x56403f812d0d39 0x1464407495582aa)))))))) (q (q (q (q (q (q (q (w 0x2192440c8811026 0x4d400a48658a46 0x260e2278b7092e3 0x262615f80f916ad) (w 0xdb428683db009d 0x1fc644987f086db 0x1a8a4d2c08d0145 0x26d62b386a38a4e)) (q (w 0x23fc0b6847102e9 0x176436c4471811e 0x26f621284f091ff 0x10941d385e514a9) (w 0x159c53b8a6b0b16 0x1f42dc8a9e884b 0x159c52a8a73115a 0x1540f8407d8a76))) (q (q (w 0xe641a949c18e2e 0x16455c49c388ca 0x986130821293ab 0x2102102c2330409) (w 0x17c09442338b9e 0x12840fc8a9093b3 0x13e4270854a83f3 0xce42ac819b09ee)) (q (w 0x1644b285a103e2 0x142a02cc37504b2 0x171c40c425983be 0x28360c3876492cb) (w 0x285e1d983af09e1 0x42c15b4405880a 0x28c612b8b3c945f 0x2ce2517c1df145d)))) (q (q (q (w 0x213251ac1d50572 0xd3c27b4a658b8e 0x173c3de4a738372 0x2a1e2e7884c94fb) (w 0x2d3a547c5cf10e9 0x114c3e042498492 0x6343804a9193da 0x60c3ac4a95830e)) (q (w 0x6f62ef81bc953f 0x23e41bc89390c7d 0xfa432c868d0d9e 0x2a862e987e09273) (w 0xec426c846d0949 0x11b6055815902a2 0x166a55cc2b903f9 0x171c4314abf84ae))) (q (q (w 0x2b02564c44b1583 0x2b0641988690886 0x210a4f5c58b13d5 0xc7430a4adb8316) (w 0x109630b8424863b 0x2b2439e8ac115b5 0x278a434c83310d2 0x148c31f41c38386)) (q (w 0x278e23b80148c7f 0x2b062ad85190b35 0x162c21888f506e1 0x2b2628385090566) (w 0x206a56dcaa110e9 0x10e44fa4aed8b96 0x2bd60e48af38b96 0xc9257bc5cb13e9))))) (q (q (q (q (w 0x5ec3814b0f848a 0x1dc10147038312 0x88459a40779632 0x130c26f4b1789e6) (w 0x14340ca88969647 0x1543d5489789c2 0x8b43c44b25933a 0x20d411688229653)) (q (w 0xff421c88229673 0x9c45b582b69683 0x2d6e263889296af 0x14125aec6250c25) (w 0x2e25b3c4e10a52 0x2e2e20882790212 0x2e363ea822d0fa5 0x13d202cc3ed00b1))) (q (q (w 0x17445824b918a52 0x9145854b978236 0x193e10381db0c9e 0xcaa5cbcb971055) (w 0x14dc5594b9985ea 0xebc2cb4ab38582 0x1bc48c45978732 0xafc0ea82010b06)) (q (w 0x66428445839312 0x14ec5464b9b832a 0x2e762e986d8951b 0x4c004800f118e) (w 0x231c1618b9c918f 0x1e9400780090026 0x1e342e887a4918f 0x2e62463c79d118e)))) (q (q (q (w 0x1c9247dc2f511f6 0x159c2d74b9d918e 0x2e7e2e387a48b5f 0x2b925d0c5c70d41) (w 0x2b960cc8195001e 0x13ca5d1c5651581 0x13da5d2c1990326 0x3045a64ba78ae6)) (q (w 0x2e765cf8b9c969b 0x6640c9853d1205 0x240e1e683728a7b 0x9f225dc4bb09a1) (w 0x2e7213ec1990326 0x11e44ad4ba98316 0x2ca65488b289757 0x230a5d6c3a10bd5))) (q (q (w 0x15742f84baf8192 0x2ec65cf87fe8abb 0x2ece00780130012 0x1e923bfc77f1261) (w 0x19c42f94bb58b9e 0x2ed65da86e88ce3 0x2ede5d484430f21 0x1e0436786430529)) (q (w 0xcfc2ad866b0b36 0x8b412b86970f42 0x19e428785290bc2 0x1a645b68ae50f12) (w 0x65c2c08455089e 0x1e440cc81950326 0x3c00480131752 0x1c120cbcbb70f1a)))))) (q (q (q (q (q (w 0x113c3c480570152 0xf341eb8ba90f22 0x1e434c850d06e2 0x8341368b9d0236) (w 0x2ca43d085990412 0x1a5c5db878d0a6a 0x65c28385370a52 0x3c00481950332)) (q (w 0xebc05540578026 0x2ed20cbc3530776 0x3c004801300ae 0x6662e587fe80af) (w 0x2ec2104c3d306e1 0x4c004800f00ae 0x836087838a80af 0x1ffa1e9c5c70ffd))) (q (q (w 0x190e22185e19742 0x62c56a844b0bc1 0xe7c1d286431626 0xbfa321c0570736) (w 0x1a6630586130a9a 0x15723c0c5371231 0x31c318455d890a 0x9042ca47a1817e)) (q (w 0x2cba120c5090a0a 0x12042684b2980b6 0x190c2e58834965f 0x15c1d2839b073e) (w 0x2ea62a086b296db 0x2db43e7866b10a2 0xcc41d283370b32 0x17b402b839b073e)))) (q (q (q (w 0x2ce422787ce9763 0x20d45d8869f0b96 0xe941cd839f0c86 0x230434b4bb180ae) (w 0x32434f8ba90902 0x116c34e8b390dd6 0xcc419b859908a2 0xe7c5d88b130c86)) (q (w 0x66402b83a50736 0xe945c48643106a 0x230602b839b073e 0x20d25d8cb6d0ffd) (w 0xe7c1d286430baa 0x23fa5dac0570736 0x20d41998bb516be 0xe6c1cf83a50c86))) (q (q (w 0x230433c8b5f80ae 0x190c2ec88349183 0x15c1d2839b073e 0x9c451385c4976f) (w 0x2ea45db86d9057a 0xcdc2cc8b6d0f9e 0xe945c483350662 0x1d4402b839b073e)) (q (w 0x23062f68b5f1182 0x1ba4513c5cf0d41 0x2ce422887ce96bf 0x20d4460869f0b96) (w 0xe7c1d28b890c86 0x23fa460c0570736 0xe7c32188350f02 0x2dbc02b83a50736))))) (q (q (q (q (w 0xe6c1cf8643106a 0x1baa3c0c057074a 0x113c58984530316 0x15c1d2839b073e) (w 0x2db65da86e89627 0x9042f585291449 0xaf413885c516da 0xcd419983370b32)) (q (w 0x190c5898b390f02 0x15c1cf839b074a 0xe7c321883511fe 0x23fe02b83a50736) (w 0x2472512c87d0cf1 0x87e11484f7043e 0x8b434f866b1449 0xe6c1cf8643106a))) (q (q (w 0x230428b8057074a 0x1aca460c8ff0ea2 0x1ba446088510a52 0xcc419b8599176a) (w 0xe7c3218835045a 0x230602b83a50736 0x1a7a48ec21912bd 0x14a434b8a910cd6)) (q (w 0x1a842e786e90482 0x1d4419983370b32 0x19e4460869d11fe 0xe7c32188350f02) (w 0x2ec402b83a50736 0x171423a80148dd3 0x13da3a8c4e106d2 0xb8a2bec28b0afa)))) (q (q (q (w 0x2d5a3c0cad7081a 0x20e241ac79d16a2 0x2b9c35948b5916a 0x34c06f86cc9183) (w 0x3e408086cc91ff 0x289603189a492bf 0x27fe1fa83fd13fd 0x2b9e116848110ed)) (q (w 0x20aa589c44b0e8d 0x18243114b5788a6 0x1d1c4c188748c13 0x2db61b489ea9307) (w 0x260a5d8c1590ec9 0x260e415887516ae 0x2e6229dc53b155d 0x5ec3a34b5784ae))) (q (q (w 0x1abc21f882a9733 0x2ed64158439109a 0x5420f0cb7503c1 0x2cf25bac0ad0166) (w 0x172c41e4bb78a4a 0x5624c1c983176a 0x72a16cc15305b2 0xb40ac41cb8752)) (q (w 0x16e427b83530052 0x13845c843a98c22 0x11c411a86749723 0x2d9a238c08d1202) (w 0x6ea057c4e1015e 0x171c3e5490190fe 0x91c04d47c98f92 0x1f2e1ff8a448137))))))) (q (q (q (q (q (q (w 0x10c432785531615 0x2ee622187c2976b 0x13425ddc68f14a5 0xb8a445c4811116) (w 0x94c2d0447388e6 0x13410442538a46 0x14a42708b670a0e 0x11d42f5404d88aa)) (q (w 0x10da5b3c2e30b8a 0xf6c04d4bbd821e 0xc7625e831c8137 0x12f62e182ab086d) (w 0x26922e1c52716d9 0xd41a14b6d80be 0x134201ac3790702 0xaca1c0c4b907c2))) (q (q (w 0x2482268c2790212 0x1044d24137826e 0x14cc0ff86e0977f 0xd3c50841ff83aa) (w 0x2f0612285949423 0xa601483bb06a5 0x1a725e1c8991319 0x2f164c484b30202)) (q (w 0x86e16b821b063d 0xae429b878b12fd 0x23ac18fc1ad03aa 0x266c2e388268f17) (w 0x152416b8bc79056 0x14dc47545498f12 0x28d415c854903fa 0x14e45c3454983aa)))) (q (q (q (w 0x2f1a0fdc1fd03f6 0x1e242a481fb0436 0x12cc0ea8a350572 0x4f20fdc78b178a) (w 0x69c056869d0222 0x7ec0d684b30572 0x1e2451a821b046e 0x7ee1fc8a24835b)) (q (w 0x2c9a1fcc5250bb9 0x95c55381ef0b02 0x1526592811c8a73 0x1d023c5c9ed13e9) (w 0x1d0c393852500b2 0x2c9e0878aba964b 0x23b25c3c3670ca9 0x2f0428348ed8826))) (q (q (w 0x9c425682930546 0xa4c1538634978b 0x91415b4bc784e2 0x2f2e0ed878f1793) (w 0x541b883451789 0x142415b83d505ae 0x16ec006827109c2 0x2d40588411081a)) (q (w 0xa8c1494bc58826 0x525e6c27105ae 0xd4c1b1c55106c6 0xa2c27a84f30772) (w 0x1384256887b05fa 0x10342dd820b000e 0x103620980b50822 0x10345e68bc50a0d))))) (q (q (q (q (w 0xdc2206c4e10162 0x154c0848015068a 0x142428382b707aa 0x171417085e9001a) (w 0x83c2708271081a 0x13cc1dc8362868b 0x21ec146892909ea 0xd145e380d9015a)) (q (w 0x179c16d85e905c2 0x82c20685c505c6 0x1d0a171c27109c2 0x1e2c1a2c7610306) (w 0x2eb42ca88a506c7 0x36405889290b8a 0xa5c4cd80d301aa 0x1e6c27982270ad6))) (q (q (w 0x13840ed8213036a 0x1036171801304e2 0xa34279856b1781 0x2f2c15b82b30426) (w 0xb8c0098271015a 0x1034283850907aa 0x89c14b441389c2 0x20e23cdc1b509e6)) (q (w 0x174441648a58ba2 0x22d25e2c84d175b 0xaf4084878b8f16 0x1e6c109898f1796) (w 0xb8c20685070826 0xb8e13884e10026 0x6e459089291309 0x104e12d86cc881b)))) (q (q (q (w 0x64c02b85af0f31 0x27d64fa8838978f 0x1b325e6c5cb0ef5 0x2e1c1984bcf8332) (w 0x1e6c27a802d1252 0xb8c13884e1036a 0x2f4615e878a8f37 0x13840ef850911ea)) (q (w 0x104e171841304e2 0x13842098bd10819 0x14f4572440d84e2 0x42209c0570f32) (w 0x171420583a7155e 0xdc402582b705c2 0x297c10982710a06 0x103420984e11442))) (q (q (w 0x6e45e743a78b16 0x2734198440b83be 0x18a4205450389ea 0x14240ef85030b46) (w 0x104c27082e3074e 0x140c50a84f1081a 0x13841d3850903be 0xe9e206841305c6)) (q (w 0x77c19981b90a05 0xb8c27085070a0a 0x1ad2205c40d0826 0x140c0dc853d8dd2) (w 0x12c5e5855291eb 0x138447a81df0a12 0x103420982e304e2 0x18a40cc44138816)))))) (q (q (q (q (q (w 0xd1c36684f10b46 0x104c1d38b871642 0xb8c270840d0816 0xf4a1d3c43b068f) (w 0x102e5c785a30c52 0xe6c1d284f10a0a 0x23d40dc8a150666 0x103627082e30a06)) (q (w 0x16c2928a8907f1 0x104c55c86788827 0x10fc31487250f3a 0x168c2d3835b0672) (w 0x2e6c3c384f50a0e 0x65402b8799174a 0xb8c20680090326 0x6561d384e1068e))) (q (q (w 0x15421d3c36f0ca9 0x13cc00582fd0b16 0xb450a834d052e 0x1ad2198c4e10662) (w 0x6e4321839b0816 0x241419884f509e2 0x2e6c0ed879b0426 0xb8c13885090a0a)) (q (w 0x13841a383a7032a 0x138c30185508663 0x103c10985c503b6 0xd3414b800b120a) (w 0x6e427a84f31252 0xb8c138879b0666 0xd9427083a7032a 0xb8e1a3833106d2)))) (q (q (q (w 0x240c9827d1535 0x654198836505c6 0x6562708347074e 0x17aa02bc0570f31) (w 0x9f61ce82e10ae6 0x21b4171c5c710e1 0xd1e1468b8a8663 0x65429385290661)) (q (w 0x102e207890886cb 0x6e4005834d174d 0x10ee2e38746881b 0x171c3de44e38826) (w 0x138e4b284e30a07 0x1dec17486fb0ec1 0x19fc0bd832b0306 0x95c02d837d0d2a))) (q (q (w 0x138c3a187b9102a 0x1d0a271c3390052 0xff405446038fba 0x1c9c02c86fe8cab) (w 0xfb451887068cf3 0x1c9633c899d06fe 0x1c94385817f0ed5 0x19844a886d30caa)) (q (w 0x177437386e50dc6 0x4ec2518b5d0c06 0x2d4410986350486 0x6d4145828d0e12) (w 0xb8427184f70336 0x17142b980790626 0x104400a82bb056e 0x103432184d10212))))) (q (q (q (q (w 0x143c13884e10816 0x15c29685290a56 0x65427f835b0a4e 0x90e1b2836906de) (w 0xdfa145c1890e61 0xfb402a828d9432 0x1c9c4ce828c85c3 0xa2e14583ed05c2)) (q (w 0xa2e14581890e85 0x1712018c0e30061 0x42420882b704fa 0x13dc54180310c86) (w 0xce433081f10336 0x95c2ee84130dce 0x1c6438386ff00aa 0x138403d828b0e16))) (q (q (w 0x14a4295850f04e2 0x13fc1b7835b0a5a 0x17aa018c1950a4e 0x35431a85c50266) (w 0x9c427081090822 0xe745a8888e80f7 0x286c4474133810a 0x13dc18083bd0266)) (q (w 0x6e41a680e3052e 0xc4042807b0666 0x149c02b827109c2 0xe741b7819509fe) (w 0x152433c87308063 0x19844a886d30472 0x1b9c37286e30c96 0x2ec00f83450bba)))) (q (q (q (w 0x2a0c2bb83b3052e 0x6e41a684f70afa 0x42421983330b8a 0x138415782b701de) (w 0x14a4295850f04e2 0x13fc29380570a5a 0x90c018836f032a 0x2c9437f403186ca)) (q (w 0x10ac2e2407b8e62 0xc413884e104fa 0x6e41a684f68267 0x104452885c48517) (w 0x1384099828b0c86 0x90c1ce836f04e2 0x13da018c03106ca 0x26143fc802d154a))) (q (q (w 0x138426889bb0372 0x13fc293805704e2 0x60c3a94133832a 0x25441bc87310517) (w 0xf7c1a285dd0dca 0xa3630f830109be 0x11841468153061d 0xa5c23a846b08de)) (q (w 0xce4014802d0b8a 0x2c27b8905081e 0x143c13884e10372 0xd6c29485270a56) (w 0x90c0188369032a 0x1d441a384f6851b 0xa3432183530822 0x654295827109c2)))))))))) (q (q (q (q (w 0xc4099836506de 0xf7c26f41338486 0xb8624385f0851b 0x284a187c7bb0e96) (w 0x17743728951051a 0x205c4f785f2868f 0x1d141708b5287db 0xc3c1f6834705c3)) (q (w 0x177430f86dd1112 0x23b45ad834508c2 0x42400a80d5056e 0x2ac388434784e2) (w 0x284c4bd83df051a 0xc3c1f6805905c2 0x198444489510da6 0x1b7437286e30c3e))) (q (q (w 0x1774235846f0dce 0x7c20783450b8a 0xd1c199800b01c6 0x1544552821d052e) (w 0x4cc2ac84ed1506 0x143c13884e10062 0x15c29685290a56 0x65427f835b0a4e)) (q (w 0x90c1b2836906de 0xaec26886428063 0xeb40e5413388fe 0x284c00d8215031e) (w 0x19844a8832b176e 0x177437386e50cfe 0xadc18982570826 0x90e138827f0212)))) (q (q (q (w 0x103410a85f31051 0x18bc3288463031e 0xf9c1f186830d0e 0x15645db8a130396) (w 0x13dc330888912a2 0xce437386dd0dca 0x139412b84130bba 0x643f5827f09c2)) (q (w 0x209c12183330372 0xc43d688090e66 0xda443483650266 0x143c272842906de) (w 0x15c29685290a56 0x65427f835b0a4e 0xc657688268033 0x11fc15d8b831375))) (q (w 0x60c3ab413384e2 0x2cf210ac735031f 0x1cd440586e70cc2 0x90e2e585dd0f5e) (w 0x146c5290c05 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,212945636025492529259076435972),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,69823915659921075287285941),(20,116561655931021),(24,136353804877908),(26,6653437518339196800118881595760708),(35,1035941177416278159),(38,633900564528076347923328893142),(42,900803498021822473),(43,1966243),(44,4103783616181501405210665080128691321323200529),(46,21761550277852453192908804),(51,8523301086745326813319),(56,69822882502617717389164677),(58,8523328117690751852689),(59,4706014259679983407852216439144582),(61,500950148459655933253255158809574757236760),(62,77380587629366377950445736),(67,9187550532977523703905),(69,62871669684270893469147278),(75,8301967182757513912470),(76,68010157743384189075587206),(77,131402243891334),(87,9187550532977523728510),(103,46528578005512307081399403127746134020),(122,307042076661112988414421516332),(123,68914417101837637952241694),(138,963870386419859607),(140,1121500773102297223),(147,125356540198999),(153,69218345801337105405984921),(154,9224371956933029240979),(155,7932942222692631871635),(158,14363033684),(176,67405731727066671241920652),(179,62871189992352237745176712),(199,117658213859353),(200,10847144912193109417990),(202,1044962122512392373),(203,64080448024510723427205252),(204,1116972980930379863),(207,10920940921525658525704),(210,8523301086745796616327),(211,6936804533563708219540),(214,69823288326490337179934804),(215,1157518019946799189),(217,138551150149788),(221,810742502202318980),(222,9482766001495927595165),(223,1026919682631049348),(225,2150098843603716459575852614696964),(226,2150190453584585897409895756611588),(228,14228070484),(229,11953940565911451246596),(231,1153060607123431581),(232,125358688354404),(240,70126220951332925597876375),(241,1035923583082487942),(244,68725181423645),(249,833265998501306502),(250,8191345248066774179987),(252,626473226597592426628607352980),(253,7564070381166923972743),(255,4888632698092794394395050402521221),(258,311994441502403637526588129310),(260,77379554481079015668506758),(262,549710363957796167558068674705),(264,8412562077158187901096),(265,102266259734690),(266,117658214400086),(269,105016045478050),(271,69219342092158518741409940),(274,5132068668962635871980456785469597),(276,1067474069576982676),(278,16979255381),(281,126458870620256),(284,72543223797123918272233608),(287,8191183131675536384150),(288,8855482117502896029894),(289,529898789303914111552763330596),(292,42041723999407240355317562715971682449),(294,1819512527466668073),(296,2271892347914856037619194541916176),(297,111225344855139287552073769),(300,8781695141206178586759),(301,80273342496855),(304,8892168410377017901201),(309,2292169806059954773563903186337800),(313,633901773084934034738583503005),(314,187470893776944),(318,1130533813967495359),(325,109961632350233),(326,8597223195767259463800),(327,9335178538108174434461),(332,1130507972356915350),(342,9187518997881305768086),(354,1044936280432255139),(356,9187325324955051303060),(357,9150598493085333971064),(358,75262384563062547856744601),(360,74960337607122626161082516),(362,1950092727538901018),(364,76170444013856571673182348),(366,69823804916390844010201257),(369,16107118704),(370,562996687229329433),(379,68725181227028),(383,1139514621251829917),(388,67102135271651103913197710),(389,76169374120719644240347284),(390,4612194980716322660377),(392,1121496369216421942),(394,1819512527802261548),(395,990878239617548349),(396,4685743240939995267092),(398,1720444884026662943),(399,9187518980838741319813),(406,262470492295739760873408970758),(407,66525352976425),(408,16644964464),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(413,77380587539285585618550941),(414,13134644787616005333065),(417,12027736550504854511622),(418,136349912072312),(424,8117553784115361456276),(425,954875284611965060),(426,1026932878649892996),(427,1026937276696404100),(428,1026937276964839556),(430,61147003104702867452716371966354128924),(431,279808000370424893023302664236),(432,13503584176538181550126),(433,136353804419224),(438,69823804943402543954854023),(440,963883583378350214),(441,1035941177416278150),(448,12987079838376689000521),(451,626472924403044530714580517032),(453,549700692145365843257385468049),(455,6235508459202897682505),(459,262474118076966323544475885574),(461,923326993851793540),(463,932334193106534532),(465,77380587539282836839481501),(466,986377388634980484),(467,8560329705974398378119),(468,42041622582407463009924251881691185309),(469,98967322140813),(474,107598235323379624643567657),(485,1085497268072390852),(489,1116972980930379903),(501,99135754568056224505733137),(504,107599010140684363212816420),(508,206716306792489),(514,594281345004146902877802709192),(517,1139534965237276850),(518,76473007717344430653874309),(521,4464440867097980248089),(522,981902380739747986),(528,102762421323924269040902169),(530,76473745654668521815842913),(538,122608969900183),(541,10201538584),(562,626467786025566774630070681732),(566,5111692163522885431019296615661704),(568,4543789646985221825997339110736007),(569,1017931177758515355),(575,1031424932129742981),(580,623994323909329235074650570885),(598,619038331847659695132846284983),(601,1040432131384615062),(602,633901772789696058665725083805),(603,12214845561),(605,12986944727638283509791),(606,8191322751510859112615),(616,968375087236694163),(631,102767402575407293557022740),(640,4612194980716792684617),(641,11275280424),(649,8191340761509711290518),(653,1026930674659958889),(664,828762948898046100),(668,61150491971345420812094143837891797000),(669,9187564042126802657476),(670,131951194325124),(673,1153058409173934249),(675,9150598491985956544632),(676,693306874489584320478529634324),(678,8523220018653901873302),(679,1139511872942481555),(680,1135039063399170220),(681,131957435981998),(682,126454307217436),(683,633901773527669423098173825172),(686,1711436585461522509),(688,42041541452770861791971978035911262340),(689,13429788193594314162220),(690,24764162152),(701,1080994217999302828),(703,633901471333153050184327495884),(705,70126220757662197494333593),(706,9335137996365679403184),(707,14093884491595489198127),(708,9150598490336890331256),(711,31435465893739874790965256),(713,131957436235950),(714,131957436039342),(715,596758434119235746451376439470),(718,10470228065),(719,9335178533710127866013),(726,1121528813467394217),(727,1139543212379906212),(728,9445818464106941358256),(737,1085494519158989007),(747,15436070967),(752,136349240836228),(753,15435874391),(757,138555311210682),(759,12544348980005004877844),(764,1711436585126035509),(766,4612194980716322824221),(767,9335169517714511872120),(769,136350046290040),(770,76472970819332340091953300),(771,9445746397716005118097),(772,5213173547063971396971955467075732),(773,1153060608667254963),(775,1153060608063275196),(787,1711436585126027349),(788,1153058409375260853),(789,117658213949526),(790,1787965337157812228),(792,1823994134176776196),(793,76473745654667421163258044),(795,1878047777884643353),(796,209463139803204),(797,1711436585461653564),(798,3547445),(799,111225344864155832655675433),(800,3350805),(801,968354193227153521),(803,3449113),(805,3547417),(807,8560329682882506645654),(809,3186983),(813,3449129),(814,3481897),(815,1022421581367271574),(816,3547433),(817,1783483730447679532),(818,14499618272979467206722),(819,981897982156128310),(820,936857034120347781),(821,563012082606710825),(824,4612172440176049815572),(825,3547447),(826,59847953106111429574983815),(827,9335169515514481582200),(829,228702579818544),(831,3547457),(832,851279847053607069),(834,846776247694557221),(839,3023177),(840,3481929),(841,37783101295547712356819004),(843,1026900988382969956),(844,42540427899124553931712959405897261206),(845,7674534665130284777605),(846,954843394345042004),(847,1134987379439861884),(848,80273342496894),(849,72846488535441619373424808),(852,9187334333253817720985),(853,562996686692261908),(855,10201579617),(857,76171182117838041390874820),(858,1080944183911415920),(860,3514721),(861,9335137992517053178015),(862,3416421),(863,3449189),(864,3481957),(868,7010587004609852989590),(870,963850593599782998),(873,3481969),(874,4169450589554852831249),(875,8855477612801408032937),(876,819735405523927094),(879,1080995314088083621),(880,4888635188480499354405059534512278),(884,80273342496881),(885,684627416702812184),(886,229256563753020),(887,89464347903039054343880729),(892,3383679),(893,6936791010669057171596),(897,10604380185),(898,657604719426961424),(900,105015844151461),(907,131951059410985),(909,8523251547150365376687),(913,15089819494550180372486),(918,548888),(919,1008886589873487968),(927,959367336615452819),(932,75262384463962462849835032),(934,810733705034899477),(936,4685803659969039927738732335292563),(945,89464679944432381115809817),(948,6641539518845151330325),(955,1531292598487195668),(959,8458705708371945295712828630147132),(960,8338887690853832376467),(962,107598382910851808959569961),(965,2031830),(967,8781695141208258961583),(971,1387164214594281513),(975,7674633757517367353480),(976,14942245541958624911366),(977,8523364128893101547655),(979,54407860551667615931891737),(980,68915560935102388437680265),(991,6715425574331791884309),(992,16979787863),(994,123157382332441),(995,8523224525002106986646),(996,16644472884),(997,8892253977669553758348),(998,163283181535252),(999,1117012568181407864),(1005,16980279383),(1006,136350046027801),(1009,125358687903844),(1012,9150409303414520447096),(1014,6383334645262242160775),(1016,1080968925808935056),(1018,75264155630643656852258966),(1019,860283745827127432),(1020,846777897163571333),(1021,7822320253360564019209),(1023,1116972980930379896),(1024,15302574180),(1025,139104932667479),(1026,12101960436988187844616),(1027,633901773084911518939671339176),(1041,981901280825409620),(1050,614073574520292050723610329208),(1058,1387177411485278249),(1063,1153058409308151977),(1064,1026940575633997924),(1069,4685781376443353282171616854532244),(1074,99136086532888357612363801),(1075,1121528813870391480),(1076,876630),(1077,12544348975607361216585),(1084,828761848849604741),(1085,855785096552554646),(1086,92915712581717),(1087,779213455781740692),(1088,1080989268317118505),(1089,309519165702428380786294431785),(1090,101167352012950),(1091,1387155418501259289),(1092,3416445),(1093,4612122919273994256444),(1094,1071984270166614182),(1095,66498963570875804693971084),(1096,105015374364819),(1097,12819210398),(1098,65977140707352),(1099,71939609694265668510605484),(1100,3416405),(1101,8560329705973257527465),(1102,8117526762517462917253),(1103,1044962122512515238),(1104,229251731456020),(1105,3449173),(1106,136353804181624),(1107,9334908288592877338778),(1108,1013431426018943123),(1109,1121523316177813670),(1110,9445872508951536042172),(1111,262470492037476332793191841836),(1112,846777897163399315),(1113,1153060607526084765),(1114,16644751480),(1115,1139514621721690274),(1116,3416373),(1117,9445872508949925167261),(1118,963857191877664901),(1119,187472437223453),(1120,76171182117838041390915780),(1121,3726625148993387438100),(1122,84120693293128),(1123,10939998328),(1124,3837377677627759034388),(1125,8781695141206178586793),(1126,55617266207344130883035289),(1127,229253879201812),(1128,3514709),(1129,67103315980377507874783382),(1130,9335052421375286984858),(1131,557121078272726585324201902213),(1132,4612140932572992053308),(1133,1121499673590669445),(1134,8191286718314182787217),(1135,1071983720074371111),(1136,1153058409375260841),(1137,37783101282028116576272420),(1138,9334975842585274433676),(1139,1135012122142802076),(1140,563000534983155732),(1141,16644735060),(1143,562996686692261913),(1144,14362787926),(1145,1139540462862303411),(1147,13134536684180303421481),(1148,89464348029142593159110694),(1149,4612194980714779156528),(1150,8301967182756440096913),(1151,7896021699202881994838),(1152,54407860731847339786010756),(1153,1035942826683719814),(1155,10201260056),(1157,86871619936280),(1158,8191174119527405502606),(1159,3449161),(1160,616563963369094323335022846103),(1161,1139531116677685405),(1162,64382089111547529435299997),(1163,1139534415614607388),(1164,574474000446768720772995268740),(1165,10920981453922841731110),(1166,1031448572636569773),(1167,117657945759768),(1168,7932901679850289528979),(1169,7010591510957521100935),(1170,828762948898160788),(1171,563000536661000245),(1172,70126147164364328548991125),(1173,968373436358566035),(1174,16643981367),(1175,9334881264245931221125),(1176,229254349103172),(1177,1035947774888738918),(1178,1026918033095172228),(1179,1126024165750956215),(1180,4638869459754387611310812734440098664469102633),(1181,1950127363832848409),(1182,75564874335441879278280861),(1183,563003285439946777),(1184,187475121578004),(1185,846777897163235461),(1186,563000536660877337),(1187,4706091014078297540169694620868744),(1188,626464157218722869561510830228),(1189,116560447070292),(1190,8117526762517597233299),(1191,10920981455571303841800),(1192,3514697),(1193,68010121088617062100770900),(1194,4462655056205404788154478449705044),(1195,1884247),(1196,1044962122310688903),(1197,1531279404817883209),(1198,1085494519158849702),(1199,7896030706402270937174),(1200,68725651185684),(1201,99135643779503741924089881),(1202,13422764104),(1203,549700692219197857197899096214),(1204,6789226075723526119559),(1205,8523224525002509566087),(1206,8412616117598292582454),(1207,846777897297813668),(1208,75566055071188231870718099),(1209,169335864131637),(1210,75264044810566526567694486),(1211,1085493419445690537),(1212,99136086609449551411879944),(1213,99136086609449551411879961),(1214,8449437548707872874653),(1215,1121496924677243028),(1216,14610298737421724516418),(1217,1032276),(1218,8449437547608159715461),(1219,1157562001888608368),(1220,1040432130579177619),(1221,1481731011212910617),(1222,1531279404348022804),(1223,1076461478293684399),(1224,31435797858550565071781896),(1225,828762948898250902),(1226,7379454324941129851014),(1227,828761849185280148),(1228,15302312036),(1229,1121499673590669476),(1231,1121500773102297238),(1232,9335097462319832473764),(1233,1337624618223345684),(1234,7674561686727914750087),(1235,16912449623),(1236,16913186940),(1237,12080308276),(1238,136901278507060),(1239,14362787894),(1240,16107044951),(1241,16107880560),(1242,76473450461726243993059496),(1243,262463237744567271133242507268),(1244,117658214195228),(1245,60150848751903525773131908),(1246,8707908163813708112085),(1247,14227791956),(1248,732933046185504256289761730596),(1249,42041541452770861791985488834793373828),(1250,117661972291668),(1251,8892344050210917417096),(1252,8892267487367984693388),(1253,136903493222440),(1255,10469974044),(1256,208915598770229),(1257,89464237222577360865640456),(1258,10920940906132227260433),(1259,7674638263315883761806),(1260,6789090952341408063623),(1261,117659019501608),(1262,1126024165952250003),(1263,1080961229026295973),(1264,13422485576),(1265,619037123143192010986097950867),(1266,8855121781692070961176),(1267,792725353370058887),(1268,5111761501465225093730987721425028),(1269,8892375605650516467910),(1270,2031703),(1272,1130533264211607716),(1273,125355601207437),(1274,16644751446),(1275,114856513184054455839531061),(1276,9150589481488032718968),(1277,136354877923448),(1278,99135643833552435346219033),(1279,1013429776952729726),(1280,186931808477204),(1281,1932099771653857353),(1282,564567156693471051244407005341),(1283,9150553421901131186296),(1284,16912449657),(1285,1878069770868924493),(1286,10470015073),(1287,1531292599292960788),(1288,8449599695888791535749),(1289,99135754491495030974652441),(1290,108312969494662),(1291,1044961022799651021),(1293,7932955736241568268447),(1294,8892262985418564313228),(1295,126458199482454),(1296,8892375605650314944687),(1297,7674638254518985408645),(1298,7674750845609181282439),(1299,80273342496871),(1300,75264044833085625088704680),(1301,75264524642103917297320087),(1302,1121496924676399141),(1303,8523251546600273862791),(1305,15301640247),(1306,1040435979809628329),(1307,70126220933327874010955926),(1308,1878069770600489028),(1309,8892267488467496321164),(1310,7859209291242790887558),(1311,1884342),(1312,8117490733720443977873),(1313,7674638264415529607308),(1314,8892267488468435869836),(1315,8523224525002509770911),(1316,59243416400319521383055493),(1317,126458199531606),(1318,131957436063918),(1319,936845489248256133),(1320,138555311210687),(1321,13577312604388730732585),(1322,9445872513900143747292),(1323,1711436585461653557),(1324,131404995559591),(1325,68915560935102388437680260),(1326,9335178527112722612397),(1328,1153058409979633848),(1329,9187302805307445731481),(1330,15033376864),(1331,1153058409979617464),(1332,6789108968389319204997),(1333,1121526065091354820),(1334,77380439942792452984569952),(1335,6457112614357020278920),(1336,9187519006128649724039),(1337,8707894651364685815941),(1338,69520245219352135872135336),(1339,1121527164602982497),(1340,1153058409308528824),(1341,8818584112558756847766),(1342,11275132968),(1343,1531276106215890964),(1344,1126026915805282482),(1345,138554573168781),(1346,9335137992517187502225),(1347,15033229408),(1349,169330495365149),(1350,616566985794377865346520776836),(1351,16643981415),(1352,16980287575),(1353,238048294379540),(1354,10470162529),(1355,77380144848956864352092305),(1356,9335137996365948010660),(1358,186922681524277),(1359,123155772080153),(1360,136351656697976),(1361,1040457421494231173),(1362,1135039063399170237),(1363,13577312605488242360361),(1364,8892253978219175354504),(1365,74959267587872811111186552),(1366,8264952076524132671509),(1368,70126147096801536703266948),(1369,9187518980837935972488),(1370,1139547611097530552),(1371,20737630312),(1373,8523224525002509721750),(1374,846777347407683732),(1375,13577312605488510992425),(1376,111225787599531549271654441),(1377,8301958157414907936913),(1378,131957436039345),(1379,887308094182588581),(1380,4888635188482085900506085136416934),(1381,1153060606586691772),(1382,1040457421293019305),(1383,10604445793),(1384,117106042126360),(1385,206716307120201),(1386,981897982155882520),(1387,959366236768223379),(1388,85771570872345),(1389,16644489336),(1390,6789217068525815013509),(1391,8449626711987856973988),(1392,1121523316176773159),(1393,8523251547150365376681),(1394,1044962121505898659),(1395,567506885604466773),(1396,995412079304810661),(1397,2535563671855448907461402672087084),(1398,117661972242516),(1399,5071072874953927396989990335668381),(1400,954875284611965093),(1401,15101239417),(1402,15100485716),(1403,1753209),(1404,1153058409979240617),(1405,13503584176538181550119),(1406,1491065),(1407,9335178530961348853917),(1408,9445818456959444689053),(1409,136903492550680),(1410,136894969708568),(1411,1139547611097129129),(1412,9150292209824074612856),(1413,71939646596753318401589398),(1414,1071983720276615337),(1415,131404458836150),(1416,8892402627796626940069),(1417,136903627096088),(1418,9335047910074916995096),(1419,71335183677961894102368397),(1420,8560118009301034123397),(1421,1884281),(1422,824258249356419222),(1423,8707908163811694452869),(1425,9445746396616157954207),(1427,69823399011459478643351711),(1428,84627943648308485461057558),(1429,89464348029142593159110664),(1430,7932928714643804045465),(1431,12987070831177568526416),(1432,1697870804890583048),(1433,954875284611965077),(1434,71335183677961894102401192),(1435,1121520016099434630),(1436,9335034403677772824780),(1437,67103315980377507874783391),(1438,89464347903039054343864345),(1439,7674552679528794226821),(1440,68010121102127861117100116),(1441,1441214007326769193),(1442,5192910944804581875748044406980753),(1443,13134536690777708732457),(1444,15385039467770274029609),(1445,1878056576125411401),(1446,14647097636781151133702),(1447,626464157218677831915835392145),(1448,860288145685758111),(1449,6678405983748827086872),(1450,15033172055),(1451,11806479219254102499369),(1452,702630817612669013),(1454,76473708756679523212951740),(1455,126453636186244),(1456,76471347316702669704560802),(1457,8264965591174996852832),(1458,15089819494548301324294),(1459,1135031365005623451),(1460,824248351939559476),(1461,9150409306713055330424),(1462,7674561691126296838279),(1463,1035908187637710935),(1464,15033417753),(1465,15033630846),(1466,846763051743076492),(1467,72846082621492610465308804),(1468,6752310067929776644246),(1469,74962108724252676436459620),(1470,126454441107486),(1471,3726625148993857298452),(1472,8560329707621518287023),(1474,41543060570417834259477853543242899606),(1475,8560329705973458854023),(1476,981897982156275784),(1477,968374535534575763),(1478,1139528367697477686),(1480,1121523316177797284),(1481,5192893616968946859784893688610984),(1482,71335183677961894102442152),(1483,136903425990740),(1484,10201579551),(1486,1335320),(1487,1335417),(1488,80273342496889),(1489,309521583996848025056068370473),(1492,623997044287571273169042481348),(1493,1531345376119529545),(1494,123159664648288),(1495,3726625148993387438105),(1496,8117414150535405092892),(1497,2031779),(1498,594281345077884325831166582950),(1499,89464975092337560468619289),(1500,1121520014353678388),(1501,12138466566639385706537),(1502,8191322758108935544991),(1503,7674741838409926541447),(1504,131957436039359),(1505,1878056575655550996),(1506,15034138720),(1507,139103724937379),(1508,8818367923833254756502),(1509,70126220964835477874401430),(1510,136350045757470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599396,get4 s2599396 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599396 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8609884bf02dd 0x1cd441c84131015 0x14a43c5430f8f5e 0x21b200cc1950032) (w 0x41419943478b96 0x6d45a882b70096 0xd1a1b2c2710372 0x20dc0ca85270a52)) (q (w 0x22d21a3c1950a4e 0xeb60ca85290b96 0x401b8183019d 0x19042cd82310322) (w 0x1a0c34385590ca6 0x66c00d81cb09ee 0x1b4c3b18b3d1426 0x1b8c325866112a2))) (q (q (w 0xce42ee86e70dca 0x202c187825700b6 0xeb43d787351072 0x138427d84e50536) (w 0x14a4295850f04fe 0x6420b835b0a5a 0x149c02b84ff0266 0x2a000c347032a)) (q (w 0x2844539846b077a 0x127c1b2813a8037 0xd2c13e842709ee 0x1e0415b875108ea) (w 0x6c199810915ae 0xda42048a3d0b8a 0x13fc00c800106de 0x149c02b827109c2)))) (q (q (q (w 0x12742f54001832a 0x11d4204834b084e 0x15d42508b5c8033 0x225c2f5813b060e) (w 0x6400a83d90992 0x1e0421b84750872 0x14a4293810915ae 0x10242e28001032a)) (q (w 0x1ad200cc4e104e2 0xef4552401b8c86 0x6e453982970c02 0xf645e040cf9422) (w 0x77c21b850d056e 0x3a406741338222 0x6c06c8018819f 0x10242e28133019e))) (q (q (w 0x654293827109c2 0xc0c14b40198002 0x76c5e4401b836a 0x15c1388213112e) (w 0x33e00081950a4e 0x4ce2f583a10b29 0x184209dc9e11015 0x172c3b741cb893a)) (q (w 0x1ebc4a7883684fb 0xc3e0da8ade8537 0xd1e3938abf0e81 0x65429480190f15) (w 0xd96080896a8033 0xb8a1d6c11112d5 0x2e2a1f6c1950a4e 0x1a02204c41116ce))))) (q (q (q (q (w 0xa5c28682b7048a 0x60c0cd81c10eae 0x102439a82430ec6 0x198412b85cb04e2) (w 0x1dba215cad30dce 0x414219c73502f6 0x10ae2e5842b0212 0x10ac15d80f90a61)) (q (w 0x14b4295850f09c2 0x40ca852700ae 0xd9429e442b87da 0x149c138847f0576) (w 0x444121446b832a 0xa544c2819b0a7a 0x444219424384e2 0xc0411c4433945e))) (q (q (w 0x1ea237c70f06c6 0x43c04d86690e06 0x13dc014802308de 0x10cc29e81b9052e) (w 0x2a9c2cd83df0ab2 0xa9c152850d0b02 0x14ac13884e10486 0x95c2e580190002)) (q (w 0x14a4373866100b2 0x1b4c37289510a1e 0xfb42938ad30dc6 0x10ac23581950a5a) (w 0x1c7c243877e80f7 0x76c3b186810e8a 0xcac18982b70382 0x9c4270829705d2)))) (q (q (q (w 0x95c0ca852700ae 0x2f0415b409b9112 0x7041b682438a1a 0x7c40f5853d00a2) (w 0x9c4270819b0372 0x40ca85270a1e 0xbec18080ce86db 0x1ec1b6809a85f7)) (q (w 0x19fc330842b08d6 0x95c56986e70dba 0xbec14b407b87da 0xdb6138836d0137) (w 0xdb4087817b0ed5 0x1b9c33081830ea6 0x95c23587310bba 0x143c2e5852b1016))) (q (q (w 0x1ec4058409032a 0xfb4295827109c2 0x102203dc1950b96 0x140a1b6c27109c2) (w 0x1ee03d81950a5a 0x14f411d82471445 0x143414b810b0d02 0x7040cd83df0eda)) (q (w 0x14e43aa817b0e1a 0x60c02c8763167a 0x1b8c33089510da6 0x16c56986e70dca) (w 0x9c4270846b0e66 0x149c02b85290a1e 0x95c29588090002 0x65429680190f5a)))))) (q (q (q (q (q (w 0x8ec0848aec8477 0x66c04d423b8032 0x19840c18b3d0eaa 0xaec3998ad30dce) (w 0x202412b823b0a62 0x143c138807b0f5a 0x14b41f680190a56 0x29fc30a407b832a)) (q (w 0x85c2f7887701ea 0x1604189859b0656 0xf8c1f3850d056e 0x1d8c59e85390382) (w 0x19fc12b827100b6 0x1b7444c86e70cc2 0x1b8c36986db0df2 0xcaa04dc32f0bba))) (q (q (w 0x1604189859b0bde 0x2d4c0ef850d056e 0x9c404d87450eee 0x1b9c33f82570176) (w 0x1b8c36986dd1132 0x26e0e489650bba 0x140a07ac0d308d5 0x143c27084e50136)) (q (w 0xfb400c80010a56 0x1ec07a81950a5a 0x5ec08787668137 0x72639385cb0f5e) (w 0x16c3b5810f1015 0x192c077811d02f6 0x2d4a10bc5dd0dce 0x1cd43a281110eee)))) (q (q (q (w 0x177436e8899042e 0x2b4a11dc0bb0b96 0x2024399805b1662 0x26c07781c90476) (w 0x143c03d80bb01ea 0x640ca852d0a56 0x38c29e407b87da 0x3d4298409b81aa)) (q (w 0x3d20e4c2bb01eb 0x14a423f82bb0fd2 0x16ec5c240f5832a 0x4b414b80b9036a) (w 0x149c02b827105f6 0xdb41b1828d032a 0x654294807b01ea 0x77c41a86028173))) (q (q (w 0x149c0dc81b50a7a 0x8ee0ca852901ea 0x8ec14b82fb0689 0x1ec07a82710172) (w 0x2d1205cc1950a52 0x212403f854702c2 0x2dac0c4818b0e32 0x187c0bd877b021e)) (q (w 0x14341a286810b22 0x13844928297054e 0x149c000805704e2 0x1ec07a87430032) (w 0xa3605c81950a52 0xa340dc8b6b0fb9 0x1ec07a87430172 0x13da05cc1950a52))))) (q (q (q (q (w 0x166c05185590052 0x26c2c0803d0086 0xf7c0cd87610a1a 0x2cf40c187190382) (w 0x1b4c02c86ef0a72 0x474324865d0d22 0x21b412b84e101de 0x2ec40a87b900b6)) (q (w 0x29c1a9891c851b 0x165452680830732 0x77c046850d106a 0x1d842a680e30136) (w 0x5ec0c187190ef6 0x1d0c05c828d0312 0x9c4270807b01ea 0x14a4293852b0a1e))) (q (q (w 0x6400081950a5a 0x15d41cc83a880f7 0x212441a849b0b2a 0xc140bd818b0ef6) (w 0x143413882b7048a 0x38c04d823b03be 0x60c3bd87611256 0x149c00084e102f6)) (q (w 0x1d0c03d822d1072 0x64294882701ea 0x8ea05cc1950a56 0x179c14b85c50822) (w 0x2e400d80cf05fa 0x8b441c827109c2 0x14a403d8019104e 0x43c3ee40b9832a)))) (q (q (q (w 0x8b43a188390172 0x654294882701ea 0x2d8205cc07b0032 0x84a07ac1db054e) (w 0x4e427b8575114e 0xa4404d802d054a 0x14342c888b7052e 0x14f40dc840d01ea)) (q (w 0x13842058111021e 0x654293805704e2 0x1fea07ac07b0002 0x3bc10b811d045a) (w 0x85e2ee86e70c96 0x8ee399822d0e69 0x95c5db83050d09 0x31441b880b0eae))) (q (q (w 0x2552146c0bb045a 0x207408583050936 0x62c386876d0eaa 0x209402c817b0306) (w 0x85c05d828d1012 0x2544373866104e2 0x177437186d30dca 0x8b43d742178476)) (q (w 0x85e10b828d8f5a 0x14ac287846b01ea 0x65429685290a4e 0x3d605c807b0032) (w 0x3d408480f9042d 0x14a4293852b0a1e 0x1ec00c81950a5a 0x3e60e480f58172))))))) (q (q (q (q (q (q (w 0x541818acb061d 0x179c26b84c1019e 0x10442e2843708c2 0x3d407c845f0816) (w 0x14ac29480010032 0x1384138807b032a 0x14f40ef82428393 0x3e422f840b081a)) (q (w 0x14a4000801901ea 0x1ec0ca852b0a4e 0x85e0e484e104e2 0x90e2e38abf10e1) (w 0xbee30684db0c21 0xbec2ac82430a05 0x15c2c08591116e 0x1b8c36984370b76))) (q (q (w 0x117c10b84c10bba 0x6403d80f501f2 0x429585270a52 0x2e40ca852d0a1e) (w 0x15438b81ee8487 0x2441fa80a485fb 0x1c9c0c487068607 0xb9c09c830305fa)) (q (w 0x9b404d8025003e 0x15d414b82a3019e 0x14f417d81b90ff2 0x7040ed81df116e) (w 0x1b9c33082430a1a 0x130421b85bb0bba 0x3e422f840b00ae 0x400c80b901ea)))) (q (q (q (w 0x14ac29385290a5a 0x9c403d81950a1e 0x118410b81c909c2 0x14ac294801901f2) (w 0x7a43a54001832a 0x1d7a00cc7ad0f76 0x96412886f03d2 0x1ee413822d1071)) (q (w 0x29aa05ccab70509 0x18fa067c3bf0776 0x1544f289790d1e 0x29207ac7310e82) (w 0x160439380f50dbe 0x154c10785ea81eb 0x4e613b870881f3 0x6561cc839d0995))) (q (q (w 0x159c1e58ae90b5d 0x2be29480ae8373 0x1df20e4c0fb13b1 0x4bc0b9420f8b8e) (w 0x90e5cf88c6842f 0x4da136c10312bd 0x126c542413784f6 0xb9e29389ea852f)) (q (w 0x2d0217dc4a30969 0xee42cb42fd87ea 0xc3e28a86928607 0x15220ffc00903fd) (w 0x32446743638236 0x1660f2805886db 0x1bb21d4c5191271 0x14f21ddc2f50832))))) (q (q (q (q (w 0x137a1dfc2791546 0x14f21f6c48d097e 0x4c409684098016 0x2242b883c0881b) (w 0x126c18281588833 0x14ac1a484f48857 0x7ee04281fa8693 0x10ce1fa83fd1711)) (q (w 0x28ea235c5cf1021 0x2c6c42e446f8806 0xf74122859288eb 0x11fe086836b02ea) (w 0x14f404d807f0855 0x4b40b7449d9256 0x110c2f18830896b 0x25dc109447588ea))) (q (q (w 0x217a260c5c104ee 0xb0457144cb8b9e 0x1c45e8117128e 0x6be28b81ae89c7) (w 0x26a2276c0c91319 0x147459544f58886 0x14565dd89fc8a1f 0x902295c9a30a1d)) (q (w 0xe7420a453986e2 0x16fc5588ba9000e 0x123423b45418a82 0x119c25244778262) (w 0x1aa2252c15702de 0xb74564454984f2 0xfc050457183aa 0x78c02282670106)))) (q (q (q (w 0x197c1598a6316a2 0x15de16185c109c2 0x2ac50a89590605 0x2e54279823f03ea) (w 0xee41db8195075e 0x15dc546802906a6 0x20ea0cac2c314d2 0x18920fac9a70896)) (q (w 0x6f60e781bd089a 0x234433286f50c4d 0x13f41a1898d0d12 0x258c1f383e3006e) (w 0x1684377859b023a 0x191432c868d0d9e 0x14745e1855b04ae 0x20f208ec05b067e))) (q (q (w 0x219c181c8310b9e 0x1fbc419811d106e 0x105c08d845f08ba 0x1864403411d86ea) (w 0x47441d849b060a 0x2ebc3e1845f09ca 0x105c1ba811b08ba 0x23c208ec18f03ca)) (q (w 0x2ebc3e1811d057a 0xdd420b811b08be 0x11f42428250823b 0xabc0e08990831f) (w 0x265c0cd88bd16a2 0x9c44bf853114b6 0x13940f2878d057a 0x1b04379863a8687)))))) (q (q (q (q (q (w 0xf140c48250875f 0x282c4a8886b13fa 0x104c36e86e51132 0x94619f851d0bba) (w 0xf9e12681c30ddd 0xe4c23e83ef0b1d 0x14740bd812b072a 0x1a9c062805b067e)) (q (w 0x2fc316864d16ca 0xcac12a8257018e 0x20cc18a83e705aa 0x19840cf867f0316) (w 0x31c05f851d00b6 0x942095c7ef0f42 0x1f541a18839061e 0x147441987ef0256))) (q (q (w 0x62c02d811b067e 0x4ae05d8baf0f86 0xd0c41c8ba304a1 0xf9c37782310faa) (w 0x4ac176824d0cc6 0x20cc3f787a10c5a 0x1f0c0c5811b067e 0x16c330819f175e)) (q (w 0x31c05f80bb0a3a 0x166401d829a817f 0x20cc3f782510826 0x16c19f851d03ca) (w 0x1bba063c6610316 0x3cc0e3829d0652 0x31c41c83430faa 0xcfc28e80bb017e)))) (q (q (q (w 0x2ebc3e1805b0236 0x2fe08e86610ce6 0x2ec06286050ead 0x79405f883b023a) (w 0x2ebc3e1818b105a 0x181441640bf89ca 0x3143e187570316 0x13940f280bb0192)) (q (w 0xfba062c83b023a 0x1a94273855b0312 0x21ac1e2833d0cca 0x1ac436289fd12c6) (w 0x31405f818b0d2a 0xcfc28e88330fde 0xbb4575841a817f 0x139c36183af11a2))) (q (q (w 0x1bbc0cf8ac10462 0x156c28c86590d9e 0x2e42062c05b04ae 0x7040cd88ab100a) (w 0x243c32d81ef167a 0x174405740c780b6 0x3ce1338260815f 0x1b4208ec9ab1771)) (q (w 0x29dc2c08aa7018e 0x4ae291825707d2 0x26b4394811d0f89 0x1c60d48070823b) (w 0x1f220cfc0831391 0x8c58f411d823a 0x71e2af82528353 0x206a023c3d7008d))))) (q (q (q (q (w 0x514522424d817e 0x14c2128c08f02e6 0x3ec07b42538576 0x11c434b40f782b6) (w 0x5b4097812d0426 0x3ee04180f70f26 0x56e213845106a9 0x98625f84c510a1)) (q (w 0xa7626484c710a1 0xd4216acb511331 0x62c41f42ed891e 0x2152187c08504c2) (w 0x3ea18ac82f0b96 0x23c15a8697007e 0xc5416682c30a92 0x984041879316a2))) (q (q (w 0x1ce407b8085053a 0x20bc093807f061e 0x24f207bc085053a 0x17a409a827b029e) (w 0x23442882130d2e 0x20c3c98091011e 0x3ee07b807f010a 0x1a5c085810d03a1)) (q (w 0x3ec0b98175025a 0x20c16a80f700fe 0x24fc42b40f78f26 0x124445480fb907e) (w 0x35408e80d10e72 0x2152093c0d7103e 0x17442e3882f0886 0x216442b893f107e)))) (q (q (q (w 0x4b4428812711aa 0x207c058816b0122 0x474068873901ae 0xe341ab40b181aa) (w 0x2ac10982270782 0xff40ab821b05ae 0x24fc08e41279152 0x215c17f88e4826b)) (q (w 0x2c4093883f026a 0x34406a881f0e72 0x4b407b879301ae 0x1f8a058c08f0122) (w 0x2c442c88911242 0x2142058c12d011e 0x119c05383b1079e 0x1e4c0a881530436))) (q (q (w 0x1294116882e824f 0x5bc07b8261053a 0x4d442b416b903e 0x5ac24c84a3107e) (w 0x3dc0b78127029a 0xff41304135903e 0x86c053818b107e 0x35439c813502ae)) (q (w 0x5bc09380d701a2 0x4b407b87930162 0x41408381d08163 0xc52058c0b1020f) (w 0x28cc3ec8b8b0a92 0x127c40f893f0e72 0x119c4548851107e 0x4740488171029a)))))))) (q (q (q (q (q (q (q (w 0x23c17f88570d02 0x49e3c9812d02da 0x24fc41f84c31001 0x35c068881f0e72) (w 0x47442b812702a6 0x5b4047868105fe 0x3dc3c9810702e2 0x3ea083c0b1025a)) (q (w 0x207c39c88a90946 0x35c068809110a2 0x5c40b68467023a 0x2dd40ab86fb02a2) (w 0x3dc09680b1020e 0x75436b82ae8163 0x296c069853c81f7 0x39406b853c820f))) (q (q (w 0x3962d38b9481af 0x14f2093c4bf08ed 0x287a09ac1110212 0x172c3ab414d8b96) (w 0xfc01e82b482d7 0x9862e5882e83a3 0x2e44279834b0aa1 0x9ee0dd852909c2)) (q (w 0x2a0c2a883bd05b1 0x62c395429d966a 0x6e403e42cd8896 0xc3e22189ae85ab) (w 0xbc5bb43158fae 0x26bc16683148653 0x10941c382d4862b 0xcae175888685ab)))) (q (q (q (w 0x15c219ec18b0e89 0x7d419e43438982 0x16ac16283428697 0x14a451082c10a86) (w 0x114c48342c589c2 0xd465cb87328687 0x2ec21a1cb050686 0xbc1a983b70ba2)) (q (w 0x13c427986a3162e 0xb0c22d8a790b46 0x105c2708529010e 0x120447480bb03d2) (w 0x241c000811d05ea 0x2c5c4ca846c86ab 0xe3627084f30d46 0x15a410684c715a9))) (q (q (w 0x63437f838d0ad6 0x60422383a70e42 0x3942c5871f0e6a 0x2ec0f48417173a) (w 0x47417a848111d2 0x62c000834306aa 0x14a42708087058a 0x574480438d8696)) (q (w 0x275c3b78195005e 0x1c3c27884f3166a 0x6342d185a90302 0x116c2258a790eae) (w 0x2ec1aa838d0586 0x105c24081e911d2 0x3940c58b9d0686 0x14a404384cd058a))))) (q (q (q (q (w 0x4741a582f509c2 0x4ac3d740e58002 0x1b3c1dd893082bb 0xbd4398863f11d2) (w 0x656399848104ae 0x29e21a1c4170685 0x117416183558c46 0xd0e07284cd0686)) (q (w 0xab21c6c1f50e89 0x4cc4ee43939222 0x9ec105820709c2 0x154c53843af8002) (w 0x9ec10383af0a7a 0xe4c1a1811b08ba 0x138404384cd0002 0x2cd213dc0e50a52))) (q (q (w 0x5dc56743438aa2 0x14241ec83db0546 0x15045e583830b2a 0x138404380b5016e) (w 0x114413c845b0a52 0x394311884f14f2 0xd0a05ac001099a 0x3e410582410732)) (q (w 0x405a85c50bd6 0x9e429484e1010e 0x13340728623109e 0x9041c186b2816b) (w 0x14f405a83a1073a 0x14a4270827b170e 0xe642ca40b581ca 0x14f413c8bcb13d2)))) (q (q (q (w 0x111c21e83a7026a 0x14a42708087016a 0x24fc41240b581ca 0x62c07a40b790de) (w 0x1654120824706b6 0x101406780870896 0x138429484cd0732 0x2e440d8802101ca)) (q (w 0xe6429c80b5069a 0x14072852909c2 0x2dc3a040cf816a 0xe340ca8726816f) (w 0x21c2c080b70316 0x28540118ab30912 0x14a427080cf0d66 0x2d4002800701ca))) (q (q (w 0x17e207ac001023a 0x7d45cb84810c72 0x2854279855901ea 0x33c35984890672) (w 0x14a42708001023a 0x2d4002800701ca 0x7a414e871e819f 0x1cca07ac11d127e)) (q (w 0x6dc01580f50316 0x2a8c22383491352 0x2d4067845b08a2 0x429484e101ca) (w 0x33e0c5823a816b 0xe4a072c0b5088e 0xb040ea8acd176a 0x2ed207ac52909c2)))))) (q (q (q (q (q (w 0x1f1c56740f994b2 0x5de2fd8a81085a 0x29e450a84f31342 0x1c266845d074e) (w 0x2d407a80010ac2 0x5da0cac4e10a52 0x12f40ca8a6b0aea 0x1424120839907b2)) (q (w 0x133453c845d01f2 0x2d429484e1010e 0x259c56740f981ea 0x29ac2ba81778b3a) (w 0x5da0cac0b5178e 0x10440ca8a151342 0x76c15383d9086e 0x2f1c04385090482))) (q (q (w 0x13841d380f9016a 0x5d456741778a52 0x2c20582a1085e 0x91c59a85730ac2) (w 0xda42a98bc1040e 0x14a4270808702ee 0x3e400080f5016a 0x8ec095880a81f3)) (q (w 0x39407a80f9051a 0x1d02072c0b50f82 0xc5407280f98316 0x16540db89c281cb) (w 0x3f43e3864f1342 0x3d411681810ede 0xb0c22d844b172e 0x1384043800101ca)))) (q (q (q (w 0x39618a80b50a52 0x20dc07a815d1015 0x10f405a87c10e6a 0xc54072845308a2) (w 0x185c58382d481cb 0xc5400080b501ca 0x2c1c4da8632816b 0x1b5440440e58002)) (q (w 0x4ae3d688250e1a 0x6ec1cc80050a71 0x29ac5c886b30446 0x1bc20aec52909c2) (w 0x95c4e88523018e 0x211c39b880d1096 0x47422584430f62 0x453584470ab2))) (q (q (w 0x5de0c48710818f 0x110c39b8405014a 0x84c5c0878f048e 0x2c2f2840f126e) (w 0x112c02b84e10ae6 0x6ec01084470756 0x2e440008a6b0446 0x31e06383690a52)) (q (w 0x29422181770e6d 0x277c1208a4d07b6 0x31c284850503b6 0xeac11181bb0042) (w 0x42708a6b1722 0x1d8a063c5290896 0xd6c28481c10f9a 0x16c291898b06fa))))) (q (q (q (q (w 0x207440682570192 0x10f43d888470e6e 0x14a42708443088e 0x47422580c70672) (w 0x31e18a80b50002 0x5de41687c10c45 0x6563e086191059 0x2cda0d8c4f51095)) (q (w 0x1b5401241f587aa 0x7a44f087010032 0x136c0958175111e 0xaac15480a514f2) (w 0x2a042ac821d053e 0x8c099841509e6 0x2ccc1058007005e 0xf441ed834313d2))) (q (q (w 0x76c1cc83a107b2 0x14a427085090482 0x5740148339023a 0x6622a844f0002) (w 0x81c59a83b90685 0x11540ae80190aa6 0x66000852909c2 0x6241c282390e21)) (q (w 0x2a0c1dc83b302ba 0x154c1038b350686 0x1712011c52909c2 0xb94099881d0846) (w 0x1acc1a183390416 0x9040ed829f0732 0x188c53680230a12 0x13ec05780190e6e)))) (q (q (q (w 0x6c429484e109ca 0x2d40638001023a 0x2b841be4019862a 0x18dc32c868d0536) (w 0x20dc3d7852300b6 0x8c19c815c8047 0x113c22a881b1016 0x6439a882d05ea)) (q (w 0xc540638001023a 0xd5200cc0b50362 0xc5400c82c308b2 0x2e5c116882c8033) (w 0x562012c45908a6 0x2b2c3ab8b330936 0xa401182e905e6 0x8e405881b0672))) (q (q (w 0x22e424d83170511 0x7c40c186590eae 0x11940cd83ab0056 0x16c29180231722) (w 0x115440d880b0192 0x1cd44168257089e 0x1f040ca88370f5e 0x13840638019004a)) (q (w 0x2d4000811d0a52 0x26f40724019862a 0x185c2b3807d070e 0x8e000852909c2) (w 0x96227843d1789 0x2ab403ec44b1759 0x274437b863d0512 0x474426881d05ea))))))) (q (q (q (q (q (q (w 0x2be2e88b98814b 0x2be057817b0e69 0x2bc3b687690ce1 0xb9a057c11d05ea) (w 0x123410b800b07ae 0x3962f484ac818f 0x134c06381b30952 0x19c2063c00109c2)) (q (w 0x4ae08e82f50e9a 0x4ac3aa81830e65 0x2bc5a880c705b2 0x84c05284590886) (w 0x64c0cd83ab0056 0x2a3429d85590ad6 0x28840008a6b1722 0x8c0d884e10a52))) (q (q (w 0xca45c940a5804a 0x169402640af89e6 0x31e30e844309b2 0x142400582a301c9) (w 0x13410481b307b2 0x14a427082d909be 0x219c01180050002 0x15a41a98b330052)) (q (w 0x2bc2b58213018e 0x2b9451080010c3a 0x1384221852908aa 0x17a42348a80809b) (w 0x24dc16d8150818f 0x13406384150952 0xd4c13b800708e6 0x15ac2b482131666)))) (q (q (q (w 0x18740148ae5015e 0x288400084550886 0x13601184e10a52 0x20b4052802516aa) (w 0x2be0528025009a 0x13cc494856b05b1 0x8644ca8196818f 0x1c440638ac7005e)) (q (w 0x111c39b80290312 0x11e4057844b074e 0x20740f48759124e 0x940528339009a) (w 0x1384000811d0a52 0xc5400c80230362 0x2e1c1df4019816a 0x2c3416280f501f6))) (q (q (w 0x14a418a80190582 0xf54562401989c2 0x14dc44d850705ba 0xcda011c1d50582) (w 0x8644498067020a 0x170457181d500e2 0x22f41ac8074804b 0x15c0128b5104de)) (q (w 0x263c57185950732 0x18240df40258b82 0x2b4449804d80ae 0x7f40d28337020a) (w 0x7544c780251632 0x238422a845b08a2 0x17045718447055a 0x9616085370046))))) (q (q (q (q (w 0x2b410c82370099 0x138c48c8ab30406 0x944658367070a 0xab401185c115c6) (w 0x238422d8455088e 0x754160853700ae 0x226c21883928047 0xb0415782b50b82)) (q (w 0x542012c53703aa 0x2acc25380270056 0x1ac16f857b0c22 0x1fc419388930c46) (w 0x2cec09a8b190436 0x75402b843d0886 0xf641d0839911c2 0x170455d85b91782))) (q (q (w 0x9412285531136 0xb0429b80190046 0x1360c587348057 0x188c0bb80678f82) (w 0x232428b89b080e3 0x145c4644075867e 0x4ec19f8075106e 0xa4405d819b1002)) (q (w 0x1c422781ad034e 0x170401580570436 0x9412285531136 0x6401188e10582) (w 0x9d44c640758a6e 0x24645ba874d13c2 0x6fc559803d013e 0xc4c45e87f11126)))) (q (q (q (w 0x9402b821b0496 0x186427a811d05ea 0x27e29b802311c2 0x2b62052c6ab0e3d) (w 0x5543a680a503d2 0x251c19b801f00d6 0x27c085810502be 0x86c16085c11576)) (q (w 0xbd426d802500ae 0x238430c84f5023a 0x113c4df85370046 0x27c47d8836813f) (w 0x13d412580250626 0x14dc01188e10c32 0x1d404fc801023a 0x154c44d88e100e2))) (q (q (w 0x640118025048a 0x69a015c02b0a6e 0x224c10981bf05ae 0xf448c8105015a) (w 0xac58c81fd0406 0x170455d81d500ae 0x9412285531136 0xb0429b80190046)) (q (w 0x1fc4013869a8057 0x48408082031232 0xac2c1898901fa 0xf6c44d85c11576) (w 0x9145e08553149a 0x14dc0ea82c100ae 0xae00c8023004a 0x80c01380a30fe1)))))) (q (q (q (q (q (w 0x262407e81211376 0x1c60ea80570b06 0x238404f8acf02ed 0x44c0568abd0a6e) (w 0x8c01280570436 0x27c54a817680eb 0x1ac00e899702a2 0x251c5a889bb003e)) (q (w 0x86c03a810502be 0xf5c03888e100ae 0x12c2188371079a 0x14dc1608023004a) (w 0x20dc471881a803b 0x6bc4384075905e 0x200403a89bf0ba2 0x188c27a815b0276))) (q (q (w 0x22c053854f029e 0x6fc14982e90582 0x66c08280ad1126 0x2c640fe80770666) (w 0xb0402b8071003a 0x16fc01288e103aa 0xdc41eb83cd0732 0x12c01185370862)) (q (w 0x232c2838b0b111a 0x6416081d50056 0x2534374401d8a6e 0x21f43ea4023913a) (w 0x96229844b0fa6 0x116c01285170fa1 0x1f7c3eb818b0e56 0x9600c801d0fb2)))) (q (q (q (w 0xc443e9838f0fa9 0x94266844f0886 0x743ef80190fb2 0x962408500803b) (w 0xae3df896d083d 0x472038c5190a29 0x1bd42f940758cd6 0x1ba203bc98d11a2)) (q (w 0x37c069826d12d6 0x17f439c408b84e2 0x13342ed88950032 0x27e227835108b2) (w 0x8ac0cd86811335 0x1b2c57d836103d6 0xd1c2d083c90cca 0x1cb402b86590d9e))) (q (q (w 0x29639382570e7a 0xfc405d819b12fd 0x2be19f86bd1786 0x11f405785d10149) (w 0x1c9c28c8501090a 0x1c7c39380750ab6 0xd4439c8735013e 0x113c44a84590886)) (q (w 0x7400c84fb0bb6 0x1da04fc4cd062a 0x272c3d640778ab6 0x2002052c66b061a) (w 0x7400c80a50886 0x110c4ed40a5813e 0x1fdc4e040b58f7a 0xc4c5a1867d0cb6))))) (q (q (q (q (w 0x27cc17486810e36 0x25fc14987a90336 0x1154440805704e2 0x1fdc1b140c7857a) (w 0x39605d814b0d02 0x27cc38480a11381 0x3944b782110336 0x2d0c33e865b0c8e)) (q (w 0xc4c440811b00ae 0x1c24050870281cb 0xba44b7821113e6 0x26c08c82bd01ca) (w 0x42c02180ef007a 0x2d4063809b12d6 0x47415e827108aa 0x7418a8019014a))) (q (q (w 0x28a2052c09f0236 0x25ac085889311ce 0x2d613882bd0232 0x1d4c3aa833f07e1) (w 0x196435e81830eb6 0x66c15781c103d6 0xaf42f6897f0616 0x26fa063c25704e2)) (q (w 0x23bc3a940e580ee 0x46c10a80e51012 0x207c477875a81cb 0x31c05d844301ca) (w 0x29422a8881089e 0x236c1748019013e 0x26343aa40e5862a 0x19640c188990eb6)))) (q (q (q (w 0x2b415981c10dde 0x2ec14580e501d6 0x220412b844f018e 0x29404f811b0032) (w 0xc5415e845504e2 0x13ac51685f6818f 0x1ab446886c10dea 0x1eb419f84870842)) (q (w 0x156c28b844f0f56 0x31c3d9874b0f56 0x7418a801908aa 0x2a4a063c0a5013e) (w 0x295a061c2f90186 0x1ecc3a580c30dee 0x60c335875a8187 0x7400c80c3023a))) (q (q (w 0x31c08e80a5013e 0x296221880a813f 0x29402d82570a55 0x324221881a814b) (w 0x11643e0811d014a 0x110c41740a588aa 0x29622c87c1014a 0x29605284430519)) (q (w 0x6405284430475 0x27c27a8459003a 0x1d541168756814b 0x29415e844304e6) (w 0x186418a801d0032 0x8ea052c09f09ea 0x30e22c84430306 0x8ec40d8baf1015))))))))) (q (q (q (q (q (q (q (q (w 0x292063c28d105e 0x113c04f84f50186 0x29622c8740813f 0x214c08e8813175e) (w 0x113c41284550f6e 0x14f4085896a8187 0x291c34088db1162 0x39613882bd00ae)) (q (w 0x1d7c072817b0ef1 0x27c05280c30306 0x27e18a801d0032 0x37c29881031365) (w 0xaf41388365020e 0x62c42340a58e82 0x2a4441240a5814a 0x114c07c40c3845a))) (q (q (w 0x204c501866e81d7 0x2dc17a845b0f2e 0x21bc07588250902 0x1edc42388530186) (w 0xc5404f80a5023a 0x256a05bc019003a 0x30e33788d10902 0x204c5d7844b0e81)) (q (w 0x10f441240eb888e 0x4743db885301d6 0x7418a809f014a 0x29605b88370032) (w 0x1cd433587c10e89 0x29400c818b0e72 0xc5415e811d0586 0x3ae0c58726816f)))) (q (q (q (w 0xc54161801d016e 0x3be21e8350816f 0x33407740f58182 0xcfc223873081df) (w 0x9aa07cc43d06a2 0x1464223873100a6 0x1ce412b81a30e72 0x3e607c873881f7)) (q (w 0x644118863f00b9 0x1984367891b03e2 0x195c27486c50d7a 0x13ec07c80fb0c62) (w 0x95c28c81a30e5a 0x6439c80ef01ea 0x2dc00e8727014a 0x63416182bd023a))) (q (q (w 0x132421b405d862a 0x15345a78b1506d2 0x1cc2077c5c10b7e 0xd4422380f59186) (w 0x10a458140f98e72 0x64393805d01f2 0xaf408e82c3003a 0x1760c580b7062a)) (q (w 0x2de407866b102d 0x740c5844b0e4d 0x111c012873081f3 0x3942ce40fb8e72) (w 0x14c2080c72101cb 0x40408cc1030116 0x2d2c1d441018852 0x1545a780ef08f2))))) (q (q (q (q (w 0x3d413580bb0e9a 0x4740d1851904ae 0x1d14398833f021e 0x111c1038b0501f6) (w 0x1ce4390810f0f8e 0x640c081010896 0x174052831500ae 0x1560c580f90852)) (q (w 0x3be1168a9106a1 0x2c1205bc80b016e 0x1d1207ac3511522 0x29407a866b08a6) (w 0x1ce207ac18b06a2 0x62c1a880f508a6 0x2c437440f58032 0x1dcc07e81c914d2))) (q (q (w 0x63405d87130302 0x1d6c17a848111d2 0x20bc116818710ae 0x6043b740f98e72) (w 0x2ec09480fb81fa 0x95c13580511186 0xcfc4d4822d0476 0x105c07c81a31106)) (q (w 0x62c05b888101ea 0xc54052805d00aa 0x251439c40b78032 0x8b442b848108b6) (w 0x3d64178451103e 0x3d433588031351 0x640528055016e 0x2dc22d804c81eb)))) (q (q (q (w 0xa32026c0f500aa 0x3aa05bc7af1522 0x3d600e804d08a6 0x3e6240827f0f4d) (w 0x1eac07c845b0e4d 0x1eec07a87ad004a 0x6402687b3016e 0x13602a80a5003a)) (q (w 0x39c06c80b50dd1 0x44a05ac27114b6 0x14074853101ca 0x2a4422980b5000e) (w 0x176c0c58ad0816b 0x3ec29840b5816a 0x22e0c587350116 0x4ec2e8850110b1))) (q (q (w 0x2e5c07789a70902 0x2d4045811b08b6 0x18a43ed8622816f 0x117405a808b0a6a) (w 0x13408e80b5016e 0x7400c805d00aa 0x136052809f062a 0x1561388365020d)) (q (w 0x264c08181830e6d 0x236c49788b70eb2 0x26c54f405d80ae 0x296c02a896b0e6e) (w 0x2f14138805d026a 0x2bc1f180c480ab 0x156c19f851900e2 0x17408c873680bb)))))) (q (q (q (q (q (w 0x10f440e80550362 0x2f142148447101a 0x1ec442187f3107e 0x1ec441f807500ab) (w 0x2ebc225873680bb 0x20b4038c447101a 0x20fc02e884b045a 0x15602a811d0f62)) (q (w 0x29402a84531039 0x27c00c801d062a 0x1740524075809a 0x27c00c801d062a) (w 0x10f4416405d809a 0x1d402e884b0f82 0x29418a8055103a 0x7404f804d0032))) (q (q (w 0x2ebc223880c80ab 0x1f04416843d103a 0x1cdc08e866b1096 0x1ec402a82c3057a) (w 0x27c052804d107e 0x7600c801d062a 0x20fc038843d1039 0x2462026cbc50032)) (q (w 0x1c443d1810f03fe 0x1cdc0bd81890ee2 0x14bc268844b0f22 0x745e282c103aa) (w 0x13602687b10fae 0x75428385ab0ae1 0x2af405689ba80ab 0x9c42d5821b1196)))) (q (q (q (w 0x2eb202ec4b3146a 0x80c01e83370212 0xc7c259805500ba 0x2134138879103aa) (w 0x1762978629057a 0x6242d480a90e21 0x77c01e80430a16 0x47c39789bb0e6e)) (q (w 0x1e4400c8a5b015a 0x14bc31482bd04e2 0x1f5c026811d00ba 0x2a7c39b403d803a) (w 0x1c606f80e30087 0x1d640c1807d0e6d 0x28ac5d64075909a 0x236c03a868103b6))) (q (q (w 0x4744268791007a 0xf600e87d7009a 0x1cbc06980d50085 0xaf4298896b00e2) (w 0x26ec12c404384e2 0x1e4452d80ad0e5e 0x1a0403a407184e2 0x1c446d821b0e36)) (q (w 0x174021803d0b56 0x47415e82710c52 0x643c887d7009a 0x15fa01ec01d0a5e) (w 0x10e59b839907e6 0x1cd2026c8670039 0x176417880b175e 0x10e30e81f50085))))) (q (q (q (q (w 0x4f4038c5d100b9 0x18a408e804d0586 0x74297861d089e 0x2a026c4430032) (w 0x13203ac499091a 0x110c08b404d88aa 0x48c08b407d88b2 0x1c30e8a610886)) (q (w 0x74026808b800a 0x110c42789da809b 0x1f400e804d0c3a 0x72026c005000e) (w 0x213c3de407d8116 0x1f4026801d0c3a 0x20645d787468117 0x116409e809f90b2))) (q (q (w 0x113c00c844308aa 0x1f4314811d009a 0x22c00e852f0c3a 0x1f604f87bc809b) (w 0x115422c884f027a 0x64314811d0886 0x74297861d089e 0x1240f9408b8fca)) (q (w 0x135421a85b50a16 0xfcc26c89e2813f 0x7cc05985b50b62 0x10a024c0490db2) (w 0x12428540438096 0x25040154049813e 0x2bba015c11d0f7e 0x2c0424c841902d2)))) (q (q (q (w 0x1a04093866707f6 0x163401581830e9e 0xd5c02180490b16 0x17042df8a6108aa) (w 0x643c1804d0b72 0x13d439587d3022a 0x14bc30e844f171a 0x782024c03d003a)) (q (w 0x1154021802b058e 0x14bc22787d30032 0x7443384f5003a 0xf42278b8d0092) (w 0xf422c803d0886 0x22c03889da8057 0xb041618629023a 0x113c2218455027a))) (q (q (w 0x6400e852f0c3a 0x4743e080c68087 0xac02188668093 0x1f2015c03d003a) (w 0x4f444287f500e2 0x115422784590886 0x14bc30e8629023a 0xf400e802b0032)) (q (w 0x4f43fa807d13b6 0x6422a88850886 0x474227802b08b2 0x14bc01e861d0c52) (w 0x2dfc3d5402b803a 0x10e17a80c90f66 0x18a408e801900f9 0x174400e852f0c3a))))))) (q (q (q (q (q (q (w 0x4f408e804300ba 0xac160804909ea 0x1874227862908b2 0xf400c801d0a5e) (w 0xf4221803d08aa 0x1164221891e8057 0x11640158747007a 0x1a040ac402b807a)) (q (w 0xf4015830e8087 0x1bc435f88f68057 0x174416687d4807b 0x213c024c7e50056) (w 0x1ebc3cb882e8097 0x17d437b863d0ba2 0x20a2026c2f50902 0x215c3dd838d175e))) (q (q (w 0x2eac124890a80bb 0x254446883eb0dfe 0x23dc05d874d0d86 0xcfc28e811d1186) (w 0x62c5ce87270e72 0x2984161804b0056 0x7429780490c52 0x62c1a840718032)) (q (w 0x10f4015805d00e2 0x124314811d0096 0x17600c801d0a5e 0x174038c18b0e61) (w 0x7453082c30056 0x19c015405d8092 0x12400e8a610586 0x176015805d0696)))) (q (q (q (w 0x114422380cf1351 0x2984161802b00ba 0xaa02ec049003a 0xf42fa40678316) (w 0x1f60618796807b 0x1cd422382f50e62 0x19c3938739160a 0xb0c025802b0032)) (q (w 0x18a408e805d14c2 0x241c00e852f0092 0x740248a610586 0x142a025c02b0316) (w 0x117202ec58b06d2 0xcca045c02b099a 0x226c1d385ab1632 0xac00e852f010e))) (q (q (w 0x12416084d10096 0x27e07d82b2810f 0x9c41c9804d0239 0xac02480190b82) (w 0xb24340862a809b 0xbd401e40a591fe 0x90c24080a5023a 0xcfc16183650056)) (q (w 0x1240ea87af03b6 0x124161809f0896 0x202c225804d0056 0xf600c844b105e) (w 0x1f2026c4170115 0x236203ec11d05ea 0xaf413883ad0e92 0x1204024818b00fa))))) (q (q (q (q (w 0x1f601580eb0056 0xc7c1d6833700a9 0x12c00e852f04e2 0x12416081d509a2) (w 0x2c9c2e0808680ab 0x60449f8721173a 0xb040ea8055023a 0x1ce202ac0490056)) (q (w 0x13402a807d0316 0x1c400c802b007a 0x2c1201ec02b007a 0xcf201ec03d00ce) (w 0x12c30b883b0896 0x174401e802b003a 0x1360c3802a807b 0x14c44b5818b16a5))) (q (q (w 0x116c02682710056 0x15601e8049057a 0x174436680e30ead 0x291c5674067815a) (w 0x1c4340859c80e3 0x9c413f829316d2 0x19c0858ace80e3 0x116c026805500e2)) (q (w 0xac2ed82bd088e 0x1cd2026c03d0092 0x24fc2e885db118a 0xac22389a9138a) (w 0xdd400e804b0c2e 0x1144026811d007a 0x34c350403d807a 0x9c42988add06ca)))) (q (q (q (w 0x1f1c3de8845023a 0x6043be80fd0fea 0x2b9c4ad86b10c7a 0x116c5cb883d1032) (w 0x1e9402484530896 0x21640158599130e 0x177c00e803d0032 0xac01e86af0096)) (q (w 0x7641e85d90033 0xae06482f500ed 0x1aba01ec4430039 0x213400e80498896) (w 0x6600c85d3007a 0x123400ec0110811 0x20ba01ec4991152 0x5400e404b849a))) (q (q (w 0x54c03f8406803b 0x72026c005081a 0x11aa02ac4910946 0x642eb40678032) (w 0x173c39d40718ba6 0x1ed203ec01900ef 0x293a043c01914fa 0x293c03c408b81e6)) (q (w 0x104481409f8152 0x11c04189d70142 0x296073811c808f 0x472056c0dd0239) (w 0x86c05040af933e 0x39c02140b382e6 0x2ef42dd86108087 0x2d622f83250c3e)))))) (q (q (q (q (q (w 0x22ec0428a4505fd 0x186c35d83ed1046 0x4fc48b87890806 0x206c30c89ec816f) (w 0x23aa061c91307da 0x289404d40c58c32 0xc8c5a88b4f0106 0x110440d85d90fa6)) (q (w 0x31e09f89170f12 0xbf4067c0c509bd 0x4fc48b84c31226 0x3761fe895281b3) (w 0x21400c8b6d08bd 0x13142e7801d1042 0x37406780e581ba 0x20ac05b813f122e))) (q (q (w 0x137406140e781b2 0x39e08e80e71166 0x72074c09b12a9 0x1f4c08588fd05c2) (w 0x10040fd80c70bb2 0x206c074808d01ce 0x245c08e830501b2 0x1f4a063c0b7027e)) (q (w 0x8d416985d91246 0x2a45a782370f3e 0x115c031881b01da 0x1e2422084550802) (w 0x31c13f813f122e 0x160468005001a 0x137c26180e51055 0x4fc48b80c3018a)))) (q (q (q (w 0x252a002c005016e 0x244c170881b0216 0x16046800501ba 0xbfc00f808f0165) (w 0x14f4147807f009a 0x179457a8971104e 0x100426a80dd081a 0x245c3c483fd07ea)) (q (w 0x1600280b7027e 0x1409f8917019d 0x14261813c800b 0x36180811c800b) (w 0x472031c2950239 0x21ec08e40b390f2 0x30e149811c816f 0x472062c2bd0239))) (q (q (w 0x9fc07640c781c2 0x366071811c819f 0x47206ac0d50239 0x37c08e40d381a6) (w 0x37e15c811c81bb 0x472070c2bb0239 0x6d408e40e384e2 0x39e13f82d281cb)) (q (w 0x6ea074c27f059d 0xc1408e40eb84fe 0x3be4cd811c81db 0x47207ac6810239) (w 0x265c08e40f99286 0x406298811c81f7 0x472083c9930239 0xb4408e41139256))))) (q (q (q (q (w 0x45e502811c822b 0x47208cc9150239 0x25f408e411f92ea 0x4ae0e7811c8247) (w 0x472099cb1d0239 0x2d4c08e41358b3e 0x4f6458811c8277 0x4720a7c8cd0239)) (q (w 0x9fc16c415b8c0a 0x6e00d811c82bb 0x47204dc09b0239 0x10ac08e40018002) (w 0x5a624e811c82bf 0x4720bbc1bd0239 0x94c08e419191fe 0x10e021811c832b))) (q (q (w 0x47641380191041 0x6960f788df06fd 0x1b320d3c0db1491 0x28a0d6c10b020a) (w 0x2a3c42e41af80da 0x6ce096853c8363 0x10da0b5c16b0ec1 0x100c04f41b589ae)) (q (w 0x36c068839a813f 0x7e42dd81168377 0x3b405284a102ee 0x5de00c8302822f) (w 0x173c418801913e9 0x6fe0bb8838837b 0x28e20dec1bd1079 0x73e24089610776)))) (q (q (q (w 0x1ee20edc5c90eb9 0x1b9a043c503010e 0xc6c2c341df9276 0x1fc06c815883c3) (w 0x7be1f48b2e83d3 0xbfc2a686250c15 0x13ba0f9c01916ba 0x8f428641f58192)) (q (w 0x1044084843683f3 0x7f65a6841c8213 0x7fe30d80ed0c25 0x24ca104c4c50c0d) (w 0x2de2108c7cf0032 0x1b7210ac11103b2 0x10ec3a1421b839e 0x20ac116883c8447))) (q (q (w 0x1bdc4fb841e8457 0xa14337863d11a2 0x2292116c2f50192 0x1140ba4237888a) (w 0x14c01d837c8473 0x19603280868477 0x2aaa100c201010d 0x5c60ba8171011a)) (q (w 0x90608785d50e69 0x1dba121c5d50edd 0x2fc4054245979a 0x1c3c2e58718817f) (w 0x90e1218774848f 0x2b3c3b8817b0e6d 0x1cbc0c38016849b 0x3840568100802f)))))))) (q (q (q (q (q (w 0x5ac0bc824484a7 0x25a20bcc459088a 0x3840bc80fd01c6 0x1ec17b8872848b) (w 0x31c0b58031029a 0x91409484590176 0x384071896b088a 0x642018c17901fa)) (q (w 0x34c22287ff0b96 0x384094845901ba 0x4940ca40c781fa 0x5e407e8031018e) (w 0x31e09082530063 0x31c094810315ed 0xc60708031015a 0x1164018823710e9))) (q (q (w 0xc40c08b548063 0x1dec00c8b7c818f 0x40c0df80fd018e 0x31c0c08a64818f) (w 0x3f4063827d0062 0x6143ac40c78206 0x4cc0a78a950e22 0x37409480690042)) (q (w 0xc408d8b9d01c2 0x31c0ca40dd818e 0x5c4b5823281fb 0x213412980fd01a6) (w 0x31c01880e101c6 0x25ac0ed40fd81ba 0x48605680e101c6 0x4843b0844b1371)))) (q (q (q (w 0x2b40698765002e 0x61c06e80c70062 0x3f407080c70202 0x83c0bd843b002f) (w 0x2b620084328063 0x12c0568a25017d 0x542025c81b105e 0x2b603f80f911ae)) (q (w 0x2c6a05fc03f1349 0x26ec5de8335075a 0x221405b8b510166 0x2bdc08784c30226) (w 0x1c42063c0e30062 0x1cda069c6ff0316 0x299206ec189031a 0x31c21d80e18316))) (q (q (w 0x1c244f340c7802e 0x3d4041872f01de 0x2d4419080d901aa 0x2bc08082b3020e) (w 0x3e607187911092 0x1fb44f3893501dd 0x4ec07a81230106 0xacc0838b5101b2)) (q (w 0x2e743a180af0202 0x4fc07180f90316 0x374069824d018e 0x29bc15740f9802e) (w 0x1fc5a880f50042 0x18e07d80c300c6 0x38c5ce813b0dd6 0x36403140c3827e))))) (q (q (q (w 0x30c0c5879116c6 0x34c07c810b020a 0x5c071824d01ba 0x100401e804c80c7) (w 0x293c23783f507fa 0x30e04780d900fe 0x2dac29e8455013d 0x42c0e682350186)) (q (w 0xc8c157808f020a 0x364056409f81c6 0x2ce45288a74815b 0xcdc00c85ad0b8a) (w 0x14f419a839b073e 0x3d40568b6b074a 0x42c08780e30232 0x1e40b340ad820a))) (q (q (w 0x3bc0a58af914ea 0x100c22a861d0032 0x64c02b879d16d2 0x42c04f80ad0012) (w 0x173c3be409f81c6 0x180c0bd80190eea 0x5c0638063013e 0x1d1c03e8602815b)) (q (w 0x31c031809f015a 0x904390409f802e 0x1bfc00c817f0e76 0x27c06380170e86) (w 0x1c3c2ea8714815b 0x1c0c38c810f0032 0x31c04f80ad0312 0x13f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008962437172),(1,212945636025492529259076435972),(2,76472860080309007312625748),(5,119860593524869),(6,103915459944500),(8,119860593524871),(10,119860593524883),(11,12282175540),(12,2040039),(13,9335083923479846879284),(14,131956026753228),(17,544757999522153730336105742449),(18,4612194980717128228937),(20,116561655931021),(21,37783101282028116576215065),(24,100615918133300),(26,6653437518339196800118881595760708),(30,1080987620459790493),(33,66498779175495411019382836),(35,69520614221783755847344273),(36,136903627096161),(37,2542591242988523728480964722845346520818327577),(38,39881302521181483182778977934707425413),(42,1139542661952815261),(43,1966243),(44,500950148459655933253254766961217501470737),(46,8892375605649576943782),(49,1008907483882954804),(50,84121834545192),(51,136902620471368),(56,2039863),(58,1013431426018943109),(59,126454038781976),(61,1139547059529613432),(62,136899399245848),(67,1376296),(69,72845455315074671814230149),(75,8301967182757513912470),(76,68010157743384189075587206),(77,1080950232232017972),(79,828762947287441460),(82,117108525670452),(87,1121500773102043188),(88,68914638489795267929342052),(89,828757449729155124),(90,1575591013567191825225592857625323109738547470434219319448),(91,855785096552300596),(92,544992733543440404),(95,7674597723221850685575),(98,136901614297140),(99,828762947287195700),(103,7822104116319625445429),(106,86321663205428),(107,1080981019094589574),(108,86321663090740),(111,101717107875892),(112,15033376793),(113,12282388532),(114,125905692565556),(115,1116994423688986677),(116,1116994424628641845),(117,774711505958502453),(118,139100905775156),(119,1121499673590530100),(121,1085469776657268881),(122,851275997957562420),(123,8412431456273702166628),(128,828762946817654836),(131,828762948495392820),(132,999917328065290387),(137,968361341596360756),(138,74960337548573631176671284),(139,9335133490566223077428),(142,116556286443604),(143,75264044810559379070959668),(145,8449437548707335872564),(147,9224385467181551575197),(149,1153060607123234868),(154,9335178533710127669300),(155,968376734893375635),(156,860288146155643045),(157,5608481308422950846488),(158,846777895552704564),(173,76472970819325192528101428),(174,76170443977819527712964661),(175,9335065897534787518516),(176,67405731727066671241920652),(180,5132043908952739769223854485979188),(184,5030587284512900177438913567162488),(187,16711860310),(199,20771459326487225480858085001590751248),(203,64080448024510723427205252),(204,1116972980930379863),(207,8892267487368790024334),(210,446499651663900788226638423720145010892808),(211,59243416400322270162124933),(212,8707908163810150654085),(214,7896030709700805820502),(215,7674750837912398561413),(216,16644882552),(217,8855153314043402436740),(218,9482639882014462361750),(220,76473450461726246140805320),(221,7563894739682481840262),(222,1753174),(223,14362280022),(225,2150098843603716459575852614696964),(226,2150190453584585897409895756611588),(227,111225787599515054718165033),(228,6789117975588439728263),(229,9335178530960543686844),(231,1878069770600489013),(232,855785096552194183),(239,1697925784700100633),(240,1720444884227964975),(241,1035923583082487942),(244,8117414155483543019572),(247,106390084321065885277790281),(249,344405636951083934969029572730781447725206),(250,841870561897736548819130556441),(252,8781690634857772212399),(253,7564070381167729320071),(254,119998431797099967476572166),(255,76473450484242045186842676),(256,8560118003803140194344),(258,311994441502403637526588129310),(260,9445746396615620681873),(262,549710363957796167558068674705),(264,981897982155620454),(265,102266259734690),(266,7932924208295196221575),(267,8191210155471250104462),(269,1697925785505669173),(271,69219342092158518741409940),(273,16644243480),(274,5132068668962635871980456785469597),(276,1067474069576982676),(277,139102583947390),(278,70126146885093315177783321),(281,126458870620256),(284,8191210144476133769351),(285,99135754459967082857816071),(287,8191183131675536384150),(289,126458199785502),(291,136353804320784),(292,42041723999407240355317562715971682449),(296,4888610422728648514998616997470353),(301,80273342496855),(304,125358687854692),(309,2292169806059954773563903186337800),(331,9335137992517186986129),(332,1130507972356915350),(357,9150598493085333971064),(368,8302021208909404094606),(369,16107118704),(374,8080633274370178130068),(381,77380587431177754084917405),(383,1139514621251829917),(388,67102135271651103913197710),(394,16711598134),(396,4685743240939995267092),(398,1720444884026662943),(405,1387155418434150425),(406,262470492295739760873408970758),(407,66525352976425),(408,16644964464),(409,896305396087570564),(410,950348591616016516),(413,77380587539285585618550941),(418,136349912072312),(424,136903425425432),(425,954875284611965060),(430,61147003104702867452716371966354128924),(431,279808000370424893023302664236),(438,1878047778421514265),(441,1035941177416278150),(448,12987079838376689000521),(453,549700692145365843257385468049),(459,262474118076966323544475885574),(461,923326993851793540),(463,932334193106534532),(465,77380587539282836839481501),(466,986377388634980484),(467,8560329705974398378119),(470,8523364137141049639047),(474,107598235323379624643567657),(485,1085497268072390852),(489,1116972980930379903),(502,9445746396065931976861),(508,206716306792489),(521,4464440867097980248089),(528,102762421323924269040902169),(541,10201538584),(567,8892344049661161619596),(570,15436882022),(575,4868347824397788202099940827185287),(602,8191070527389523140750),(603,12214845561),(605,12986944727638283509791),(613,138553901179004),(616,968375087236694163),(630,12544240880419003080729),(647,89464237222577361335427080),(649,8191340761509711290518),(653,1026930674659958889),(670,131951194325124),(675,9150598491985956544632),(682,126454307217436),(683,633901773527669423098173825172),(686,1711436585461522509),(689,13429788193594314162220),(690,24764162152),(706,9335137996365679403184),(708,9150598490336890331256),(714,131957436039342),(726,1121528813467394217),(727,1139543212379906212),(737,1085494519158989007),(752,136349240836228),(767,9335169517714511872120),(769,136350046290040),(775,1153060608063275196),(795,1878047777884643353),(798,3547445),(799,111225344864155832655675433),(805,3547417),(816,3547433),(821,563012082606710825),(826,59847953106111429574983815),(827,9335169515514481582200),(829,228702579818544),(831,3547457),(844,42540427899124553931712959405897261206),(846,954843394345042004),(847,1134987379439861884),(848,80273342496894),(860,3514721),(861,9335137992517053178015),(862,3416421),(864,3481957),(868,7010587004609852989590),(870,963850593599782998),(873,3481969),(880,4888635188480499354405059534512278),(885,684627416702812184),(887,89464347903039054343880729),(892,3383679),(898,657604719426961424),(913,15089819494550180372486),(918,548888),(919,1008886589873487968),(927,959367336615452819),(962,107598382910851808959569961),(995,8523224525002106986646),(997,8892253977669553758348),(999,1117012568181407864),(1023,1116972980930379896),(1069,4685781376443353282171616854532244),(1074,99136086532888357612363801),(1076,876630),(1087,779213455781740692),(1090,101167352012950),(1092,3416445),(1093,4612122919273994256444),(1100,3416405),(1103,1044962122512515238),(1104,229251731456020),(1105,3449173),(1110,9445872508951536042172),(1111,262470492037476332793191841836),(1114,16644751480),(1119,187472437223453),(1120,76171182117838041390915780),(1121,3726625148993387438100),(1122,84120693293128),(1129,67103315980377507874783382),(1134,8191286718314182787217),(1145,1139540462862303411),(1148,89464348029142593159110694),(1150,8301967182756440096913),(1158,8191174119527405502606),(1159,3449161),(1161,1139531116677685405),(1165,10920981453922841731110),(1172,70126147164364328548991125),(1174,16643981367),(1183,563003285439946777),(1186,563000536660877337),(1188,626464157218722869561510830228),(1192,3514697),(1195,1884247),(1198,1085494519158849702),(1200,68725651185684),(1202,13422764104),(1203,549700692219197857197899096214),(1205,8523224525002509566087),(1209,169335864131637),(1213,99136086609449551411879961),(1216,14610298737421724516418),(1217,1032276),(1222,1531279404348022804),(1232,9335097462319832473764),(1234,7674561686727914750087),(1243,262463237744567271133242507268),(1251,8892344050210917417096),(1255,10469974044),(1257,89464237222577360865640456),(1258,10920940906132227260433),(1259,7674638263315883761806),(1263,1080961229026295973),(1267,792725353370058887),(1272,1130533264211607716),(1273,125355601207437),(1276,9150589481488032718968),(1277,136354877923448),(1279,1013429776952729726),(1280,186931808477204),(1283,9150553421901131186296),(1284,16912449657),(1286,10470015073),(1287,1531292599292960788),(1291,1044961022799651021),(1293,7932955736241568268447),(1294,8892262985418564313228),(1296,8892375605650314944687),(1298,7674750845609181282439),(1299,80273342496871),(1307,70126220933327874010955926),(1311,1884342),(1312,8117490733720443977873),(1313,7674638264415529607308),(1314,8892267488468435869836),(1317,126458199531606),(1321,13577312604388730732585),(1322,9445872513900143747292),(1326,9335178527112722612397),(1330,15033376864),(1331,1153058409979617464),(1332,6789108968389319204997),(1341,8818584112558756847766),(1347,15033229408),(1349,169330495365149),(1351,16643981415),(1355,77380144848956864352092305),(1356,9335137996365948010660),(1358,186922681524277),(1360,136351656697976),(1363,13577312605488242360361),(1364,8892253978219175354504),(1370,1139547611097530552),(1377,8301958157414907936913),(1384,117106042126360),(1385,206716307120201),(1389,16644489336),(1400,954875284611965093),(1401,15101239417),(1403,1753209),(1406,1491065),(1407,9335178530961348853917),(1412,9150292209824074612856),(1415,131404458836150),(1416,8892402627796626940069),(1417,136903627096088),(1421,1884281),(1425,9445746396616157954207),(1428,84627943648308485461057558),(1430,7932928714643804045465),(1433,954875284611965077),(1436,9335034403677772824780),(1437,67103315980377507874783391),(1439,7674552679528794226821),(1441,1441214007326769193),(1442,5192910944804581875748044406980753),(1443,13134536690777708732457),(1444,15385039467770274029609),(1446,14647097636781151133702),(1447,626464157218677831915835392145),(1448,860288145685758111),(1451,11806479219254102499369),(1452,702630817612669013),(1455,126453636186244),(1461,9150409306713055330424),(1462,7674561691126296838279),(1463,1035908187637710935),(1464,15033417753),(1465,15033630846),(1469,74962108724252676436459620),(1486,1335320),(1488,80273342496889),(1495,3726625148993387438105),(1497,2031779),(1499,89464975092337560468619289),(1502,8191322758108935544991),(1503,7674741838409926541447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599396 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c7400c85cf0e29 0x2b606381890e32 0x226422a898d0e61 0x1ce428881eb0cb2) (w 0x21c091819b04aa 0xd440e98b5101de 0x4ec39081c101ea 0xacc08380bb014a)) (q (w 0x2bc080817f0e76 0x2e743a186ff0032 0x4fc00b80e3015a 0x2b604f8063018e) (w 0x1d0c03ec07d0e8d 0x90a061c0c7002e 0x2840418b510886 0xfc02281d313be))) (q (q (w 0x35406c80190a7a 0x2fa01fc0f501de 0x299c0f1811f13e6 0xfc201861d0b5a) (w 0xacc08380f501de 0x640578101110a 0x2b404f806301c6 0x269201fc0c302f6)) (q (w 0xe2c0e882cb010a 0x1e74046819f16a2 0x4f43ff40458806 0xc8c5a880f50166) (w 0x27ea031c0b70f3a 0x1dec43a806312d6 0x27c061817b007e 0x273a01fc0e3018e)))) (q (q (q (w 0x10ec01f80638306 0x1f41a2409f802e 0x1f600b803f013e 0x60c3b280190aa9) (w 0xfc04f834500fa 0x18c1a2403f802e 0x10ec00b803f018a 0x5c01f80c5068a)) (q (w 0x126c2b781fe80c7 0x31400b822280fb 0xdac1ee409f807e 0x26c1ef8581012a) (w 0x8a4529859b003a 0x244c12b85590af2 0x5a40418bbe8143 0x244c03e871d13fe))) (q (q (w 0x6242dd8bbd0b8e 0x2b603184c3013e 0x2b457f85650141 0x3b406f80870a42) (w 0x130c01f807d0936 0x87405a40a180c6 0x2694046804113ae 0x5a4220808309be)) (q (w 0x244c05087190b12 0x31400b84c30872 0x126c076809f0312 0x18c03e820b040e) (w 0x2945a74041807e 0x45a050c71900f6 0x292a056c0a50036 0x172c098804b0002))))) (q (q (q (q (w 0x2d3c041809b02ae 0x10405082470456 0xfc06f8087018a 0x126c076809f0312) (w 0x18c03e80ad040e 0xfc062833101c6 0xada020c06300fa 0x2be08584c30472)) (q (w 0x2342e582e10095 0x2bc05082470106 0x38c0ad809b0216 0x1f4103849b010e) (w 0x91c0418a248143 0x2684057854b0712 0x6c4f885b90136 0x89400080e50aea))) (q (q (w 0x1f405680410142 0x31406f80e3040e 0x126c04f8189007e 0x2bdc03d400180c6) (w 0xa642b981ca8037 0x252404b81d9003a 0x3b400d80a505da 0x6e5a8810b0936)) (q (w 0x172c0b681410095 0x1ec1c5808d097e 0x6c0ad8117048e 0x6e5a880870216) (w 0x4540aa80270365 0x126c076809b02be 0x130c10a89668083 0x38c020810b0036)))) (q (q (q (w 0xccc2618bbc8037 0x2c59c80150022 0x16ec2f2856d0256 0x4d40ff861b0d76) (w 0x37c00b80010036 0x27c0c4803f018a 0xa5a000c0630936 0x172c382878d0986)) (q (w 0x2400780570f3a 0xfc06280010026 0x604f818900c6 0x364106808302a5) (w 0x123409883a50132 0x6e2618113021e 0x23403c807503d1 0x340cf80ab143a))) (q (q (w 0x834041840304ce 0x1c62020c4410986 0x104025c71d0b8e 0x37c06280171766) (w 0x27c0c48063007e 0xe2c00681e88083 0x2fc3ff400d82e2 0x21452280f503d2)) (q (w 0x23f42a3800d0596 0x3620180e3056e 0x28740b1854702ad 0x3d40418267033e) (w 0x1d6201832316a2 0x1d40f48b6b0019 0x11bc04282ca801b 0x100c07a8251011e)))))) (q (q (q (q (q (w 0x2dac10b808a80f7 0x151c16588fd0122 0x55203ec4030932 0x1f4006812d01aa) (w 0x3638c807500f6 0x1d60b982a502dd 0xc8c5a880890085 0x31457b800c80f7)) (q (w 0x27c0c48063007e 0xfc0628bb30082 0x59436480a6801b 0x2b0c03d804302c2) (w 0x137c1f6801d010a 0x824052805701c6 0x430f8063092a 0x106006803f018a))) (q (q (w 0x4c425f808d00e9 0xff4026801d0a7a 0x1cfc22682090082 0x187c0318495014a) (w 0x401f80c5001a 0x1d4046801a8083 0x31409884bf168a 0xff4591845e8037)) (q (w 0x31401e801b003a 0x86408a401b80ae 0x50c22f80a7041a 0xfd403a8149028e) (w 0x6c26280910412 0x15c03180df002e 0x314000800d0c3e 0xe7a00dc041007e)))) (q (q (q (w 0x51c0518a2500da 0x2441048075025a 0xe6a020c401098a 0x54c0968165035e) (w 0x137c04281fb0136 0xfb4020803d003a 0x15c031801b0802 0xfc062800d0c3e)) (q (w 0xfc062804b0002 0x2122000c09f0312 0xfc062800114ca 0x180a000c09f0316) (w 0xfc06280010062 0xcbc3f34001802e 0x5e4f88610801b 0x2dba00dc01916bd))) (q (q (w 0xf4a018c6cd0032 0x289c35087950032 0x1b3421e85e0807b 0xcfc1b6403f84b6) (w 0x110c0c5872e8083 0xfc59c844b0dd6 0xf41cf839b074a 0x110c397403f8d3e)) (q (w 0x4e009803c8087 0x2c201ec10f0359 0x1a40d34007800e 0x136240818e8097) (w 0x9aa02bc09508fd 0x151404340638a46 0x1b6131808680d3 0x21a03ac265010d))))) (q (q (q (q (w 0x14b4043407b8a7e 0x226299808680fb 0x21a045c2c1010d 0x97c043409784d2) (w 0x26e12e80868133 0x21a039c073010d 0x1ac043406f80de 0x186030808680d7)) (q (w 0x21a04fc2bf010d 0x75404340a183ae 0x29e0d58086814b 0x21a056c1f7010d) (w 0x80c04340af83a6 0x2c60f281e2810f 0x152a059c1e501d5 0x79403c40b583ca))) (q (q (w 0x2de0f280e680f3 0x16205fc1e501d1 0xfc2f040598b32 0x30e10d85dc807f) (w 0x1a842e785c70421 0x3161cf83a50736 0x312063c053136d 0xfa062c11b173a)) (q (w 0x10c06286eb127e 0x1a7201fcba10ffe 0xfe2f0803f087a 0xfc36681990062) (w 0x2e8400d87fe8063 0x1dcc00387128037 0x134400d40078eb6 0x8601080ad007f)))) (q (q (q (w 0xfe04f806f007d 0x2aa021c09f1659 0x206040806d00d6 0x1d603a80990425) (w 0xe5a031c25700c5 0x18fc1af80530462 0x68c12b80631236 0xbc417586cf0cb2)) (q (w 0x2660c0877a80c7 0x23e2056c79d0492 0x31628e89d3018e 0x11ec03180ad10d9) (w 0x1d8405d833f08f2 0x68c4ea87190196 0x1f8417a88730a3a 0x3140e2885d0386))) (q (q (w 0x30417582f10cb2 0x31e46180cd10c6 0x21b41e186770159 0x2ec19f80631302) (w 0x275438c80cb0ec2 0xbd4439851d0346 0x71442e81c30fc2 0xbac1788659018a)) (q (w 0x230c06688630182 0x1b042b1878480c7 0x106c01a86ad07d2 0xcfc0638063072a) (w 0x71417a868d0a3a 0xbac1788659018a 0x1b1c06688630182 0x230c391868b169a))))))) (q (q (q (q (q (q (w 0xe441f2803480c7 0xcfc391868b00c6 0x3140e2868d0a3a 0x30417582f10cb2) (w 0x8ec46180cd10c6 0xcfc43182eb018a 0x230c06680c10a3a 0x2d1a01ac68d0cb2)) (q (w 0x68c141866d0d82 0x2d2408d872d006a 0x2b4441388c5006b 0x6fc22288490236) (w 0x26e04d8a4280c7 0x884013c0270165 0x1e2056c4f70782 0x44415a401f803e))) (q (q (w 0x2f414340c5815e 0x21c13b8074817b 0xfa021c09f0086 0x4e4043403f814a) (w 0x227a043c2b50566 0x802063c0a500fa 0x3c0094087810e 0x5400d40098012)) (q (w 0x122c005c00b0022 0x1614578400f892e 0x16e403a84f11532 0x244568a5505b6) (w 0xc2008c07b0ace 0x28a009c06500de 0x12ea00ac07f00d6 0x244005403187c2)))) (q (q (q (w 0x27c01f808680cb 0x13841d380a50206 0x1b4055403f80fa 0x43433a406f8106) (w 0x1d61b780a100c2 0x22bc029824f03e1 0xc4258898103fa 0x6ec5204031953a)) (q (w 0xbbc140803080ff 0xfa40e385f5141e 0x1b9c330855d03de 0x1ae436e88891132) (w 0x177437186d30dca 0x70a018c4810a42 0x21e3778b2901e2 0x19ea029c0530659))) (q (q (w 0x17d2051c1cf05ea 0x1ac29e40ab85de 0x11c5de406180c2 0x20ac545876480d7) (w 0x20aa065c6e70c7a 0x2bc46940cd96b2 0x36c35040d386d6 0x134400940d181a2)) (q (w 0x10e04480a50086 0x35604f81030251 0x19655480650151 0x13c5a8806d008d) (w 0x1d404680c5015e 0x3fc04f80d501a2 0x2a023c00900e6 0x25c554806507ee))))) (q (q (q (q (w 0x1c7402384b680cb 0x1d1c0c0818d0efa 0x6c06d80d4808f 0x31415882790026) (w 0x171c0234013813e 0x2a60878720808f 0x2832023c18b008d 0x832023c0470b8e)) (q (w 0x279c05840af8992 0x244c057801c818b 0x7600485730aea 0x1df42ac8a0103e5) (w 0x2264266818114a6 0x177437186d30dba 0x2440c887107d2 0xa8c28640af8206))) (q (q (w 0x13241b4812911ba 0x7cc0d2805500a2 0x2a9c3be85590b02 0x13340c0825714a6) (w 0x1b944a886e70cc2 0xfa42ee86e30da6 0x24081881910e2 0x1c7427080af0176)) (q (w 0x21c437186d300b2 0x176c40c86e512a2 0x2be2ee86e70cc2 0x13dc001819b0179) (w 0xe419c8341003a 0x2ca44bd88650efa 0x1c74057874702fa 0x192c00685db00b2)))) (q (q (q (w 0x2544373863d0cc2 0x177437186d30dca 0x21c41f487e50852 0x2d5a001c4e11032) (w 0x2ac0188aa7040a 0x19fc43b8481038e 0x1b4c36e88890dce 0x21a402385dd0dc6)) (q (w 0x206443883e90852 0xc1da88588063 0x1b7435e88190062 0x171c58d80470bba) (w 0x16ec183860c8007 0xe600486988063 0x1662ee85c70195 0x1f2c00540038006))) (q (q (w 0x8340b684c9028a 0xbfc1838323011e 0x2ae0048913021e 0x2440cf84c90611) (w 0x2be004810f07ee 0xffc5208b6d01a1 0x2ac00584a3010a 0x21da05ec0af1226)) (q (w 0x62c3a380bd0186 0x63438e81810efa 0xe2e380030fca 0xa410f8027002d) (w 0x9e30881590b72 0x14e1bc805306fd 0xa417f81bb02b1 0x149c1e58a21074e)))))) (q (q (q (q (q (w 0xa6004856d09c2 0x159c0148af10795 0x66c02540298b5e 0xcc01d833503da) (w 0x106c19c832d06ee 0x14c1ad84370212 0x40c25584af099e 0x6e401440338012)) (q (w 0x2db4251807e8053 0x2ac48980f70016 0x240148773015e 0x173400180588077) (w 0x62c58988748007 0x1fe225873a80b3 0x40c05440ab8032 0x2ae2e780aa8153))) (q (q (w 0x27e43e780d31611 0xbfc1d182fb0aae 0x244c00983230642 0x2ac3a1877b0c4a) (w 0x133423c818b0152 0x1182009c00900b2 0x1334009808b013e 0x4e0c08375082e)) (q (w 0x4c40c844710e9 0x111c22487428153 0x2ac03388148157 0x4e00980a90316) (w 0x174c3f0844b0e55 0x4e00980590316 0x1a455a808b147d 0x244c03240598032)))) (q (q (q (w 0x60438c877b00e6 0x240214065831a 0x62c03287428087 0xe8a009c01300b2) (w 0x62c3a140598c4a 0x4c032c827087e 0x1a62e7811c80cf 0x19c21e80131056)) (q (w 0x19e0c387608027 0x120c2aa408b8026 0x33403480cd0032 0x22c21e808b0026) (w 0x21cc24080648027 0x120441540698026 0x173c034808b887a 0x1a421e8481023a))) (q (q (w 0x2ae00c84ca8153 0x2d4410982770561 0x2ac43b40bd8012 0x4e00980690152) (w 0x10f408e85cf0115 0x1c62034c48100ca 0x10a401a408b8312 0x6a054c815006b)) (q (w 0x2fc09681c914d2 0x15cc04281f302a6 0x7e2055c00901fe 0x1f3c0ba83690b22) (w 0x2d3c04780ab13f2 0x24270891301fe 0x2a442a80990157 0x11e405d818d0e32))))) (q (q (q (q (w 0x1d0c0348873099a 0x19424187610316 0x77402c40a98026 0x2c241b7805f0cea) (w 0x3fc0c687190156 0x230c42a81810ef6 0x133423c88150152 0x1d0c03488730026)) (q (w 0x19424187610316 0x62c3a184490012 0x10a4031405990ba 0xbc18380b280bf) (w 0x16bc2b383cb004e 0x105c439805f10aa 0x4c23c84490176 0x1d840c5874300d2))) (q (q (w 0x1f8202fc0650906 0x1c642e9831d0076 0x285c588818d0b02 0x22841a980b30dfa) (w 0xf2c0cd8875005e 0x13842d785270ace 0x4c40a88c310aa 0x62c3a1806910e6)) (q (w 0x1942418761082e 0x1d0c02c844900be 0x4e547885d0316 0x4c00c818b00fd) (w 0x4c2e78048805f 0x11d44204013805e 0xbc2218a86805f 0x2a017c0130032)))) (q (q (q (w 0x1ac106403b8ae6 0x126004840f098e 0x1661fa83fd0015 0x212402fc439104d) (w 0x180a032c013005e 0x62438c82970986 0x86406240698e86 0x23cc2dc89290566)) (q (w 0xc1c0418a5d169e 0x43c00e820d047e 0x2d40c487e10e32 0x215420b84fb0ba6) (w 0x1ae0048815175e 0x1c640db8219032d 0x13fc0c489a109e2 0xeb415981b5003e))) (q (q (w 0xcec47980270b76 0x8fc183857514ba 0x2dc3a1810f0f8e 0x1fe00484e10986) (w 0x4bc11e8b0f0a19 0xdbc0b78175121a 0x2a6261810d011a 0x55c016812d019d)) (q (w 0x15cc04280ad004e 0x281c00f8b3e804f 0xf742c88a7b169e 0x9c00583690122) (w 0xba438c85890152 0x1fc3f083190312 0x244c035885d09c2 0x2dc06484170986)))))))) (q (q (q (q (q (q (q (w 0x2154034886d04ae 0x243a18815175e 0x194220801f8c06 0xbc23c80131092) (w 0x281c25a801a804f 0x24402b8015802a 0x33c0408212805b 0x2d3c0ab812d025e)) (q (w 0x2c042809b05fe 0x244898589005a 0x15e01789fa805b 0x84a00ac4c30029) (w 0x4b4097806100de 0xbfc005808502ae 0x162400a808f0122 0x22c004891300ea))) (q (q (w 0x9c02b86030017 0x4c424847900d2 0x2cea00ac02f0e86 0x11405780b106e6) (w 0x130c087823f0882 0x149c0d48078804f 0x9c2b5808d138e 0x8340cf82670106)) (q (w 0x174c38c87e10806 0x20545d7818910aa 0x4c42484c30882 0xbc05b80650e86) (w 0x9e01786030012 0xacc59984ff1181 0x16f40a9808d06e6 0x4c41708bbd0b72)))) (q (q (q (w 0x8241fe840f024e 0x62438c85890106 0x137c220823f017a 0x215420b84c3021e) (w 0x180c439886d0cd6 0x187c12b83190fc2 0x11e405b802710da 0x19406480131092)) (q (w 0x5443982f50e86 0xf1c0264027805e 0x1a3437e837b0c2a 0x2dea022c2f50c6e) (w 0x16040228339067e 0x55c18982270b66 0xd6c13c812d1436 0x28dc01080510036))) (q (q (w 0x29403780810106 0x1ff4431810f041a 0x100c04e88150986 0x15c03a8089012e) (w 0x4c42484410116 0x54439859908f2 0x9c017874300ca 0x180c0178aa10012)) (q (w 0x1f4494401b805e 0x29c2dc81530092 0x49c098806d0106 0x1f842c4820d081e) (w 0x62442a85d30e32 0x110426f88150056 0x4c42484790986 0x21cc3a18065082e))))) (q (q (q (q (w 0x6c30f886d004e 0x180c004802f002a 0x560178875005e 0x5400984451091) (w 0x11140178345005e 0x4e009802f1092 0x563a1818b1091 0xbfa00dc3690075)) (q (w 0x2437040218012 0xae004838a804f 0x3ca017c0090419 0x17c00a40098012) (w 0x2c016808a8077 0xd1424d87430986 0xec3018417002a 0xb621c80148017))) (q (q (w 0xb60168945104d 0x4c005804590e6 0x25c38c400b8e86 0x17fc1f981890b6e) (w 0x186c2b384390022 0x2c03d8743002a 0x1263a18013008a 0x1d0c40a88bf0841)) (q (w 0x1d8402488550076 0x1a400a40498026 0x4c0058049008a 0x7c43a400b8e86) (w 0x541a2849b0076 0x4c016400b8016 0x110400588730e86 0x19c424400b802a)))) (q (q (q (w 0x54222800a802b 0x1f8404f8042802b 0x7e0d8800b125a 0xb64fc85130f9d) (w 0x842ca860f0a19 0x13c04a809300aa 0x494584836f0142 0x1cc0c687188077)) (q (w 0xec04c40438016 0xec06a8aa08077 0x2c00a86250362 0xee42488750086) (w 0x943f0803f10a9 0x209c01d88730ba6 0x20540d8800b087e 0x9643a886d1092))) (q (q (w 0x2c01280ff0131 0xaa00fc01f1092 0xda426484370062 0x189400e803900aa) (w 0x1c6400a892d0fc2 0x10a40318855031a 0x2c07f81b11092 0x228c4878032803b)) (q (w 0x1bdc37884b90cc2 0x1f8443a85f51116 0xbd44b080c1125a 0x54431801d10e6) (w 0x10fc413852307d2 0x21b4005818d0e32 0x212404c80131092 0xb200ec01f102a)))))) (q (q (q (q (q (w 0xa456d402581fe 0x10fc00e81b110aa 0x2a014c00b002a 0x212440a801f006a) (w 0x10fc4138029005b 0x79c1bd40298016 0xd6c19c83df00a6 0x21fc21b84f90b6e)) (q (w 0x118c20781310ad6 0x218c4fc87cf0056 0x15a454b402b8496 0x12a015c24b0056) (w 0x5743ff83b712e6 0x16dc0048267026e 0x942b483ff010a 0x18f401580a30626))) (q (q (w 0x17d41c086210dee 0x1a342e180c101fe 0x1f841d381cf0d6e 0xbd40c68719125a) (w 0x4c42489610176 0x2c00a843f104e 0x6c429384e110e6 0x209c016885510ea)) (q (w 0x20540058029087e 0x2122004c01d003e 0x1114004877b0302 0x2600584490016) (w 0x2400c818b00ed 0x2422180190466 0x112c004844316e6 0x110442640098012)))) (q (q (q (w 0x20ac5d788588017 0x2445a40139032 0x760528026802b 0x240bb801912ad) (w 0x562e68009802a 0x2200cc5c70011 0x2421d801f81c2 0x9e2e48008804b)) (q (w 0x22014c43b0011 0x10e4012402b8b96 0x1db4002870c805b 0x6c0fa40058eaa) (w 0x2264270807d018e 0x164037401b8dba 0x244c00d8713005e 0x1c030402f8986))) (q (q (w 0x244c017801b0e26 0x20ac3b2877d09da 0x171c57e8b1b10ee 0xb40c1817b0312) (w 0x2b4c36e8899004a 0x1e0048af70012 0x15641748339002d 0x166c5a1841f0026)) (q (w 0xd74118822f03c2 0x21c500841d072e 0x324594832b006e 0x192c33f84cd000a) (w 0x21a436e88990c7a 0xdd400686db0df2 0x66c37786e30da6 0x19845db81a1033a))))) (q (q (q (q (w 0x95c0c4817b0306 0x2456986e70a3e 0xc1c2de8a5c800b 0x82006c7c70566) (w 0x8c06b834f10b6 0x1f54006810b007a 0x1d5c3b7870f0ba6 0x124c21c883d04c2)) (q (w 0x5ec0c48475000a 0x1bbc28781c10306 0x147c2ed8257016e 0x1c02d86e70cc2) (w 0x2824004802515a6 0x2bcc00440058012 0x360ef882a800f 0x9400280070032))) (q (q (w 0x172c013800915a6 0xb8c00440058012 0x16004843b000a 0x20ac42680031079) (w 0x543f240038012 0x10442c40078032 0x10e400780111056 0x20f443b805d0c36)) (q (w 0x2dc44308089014a 0x141ba80070032 0x1e00485dd0dba 0x42007c4390379) (w 0x2132008c61b0372 0x260c20b822b008e 0x5e004837510ee 0x21dc00780110a35)))) (q (q (q (w 0xdd40048861002e 0x2400280070b8e 0x2572003c0090b96 0x7b420981c106b6) (w 0x16bc1e5819b0672 0x198402d85250ace 0x4a007c3f90dce 0x241ba800f0872)) (q (w 0x218443b801f107a 0xac00380050032 0x213449f8982800f 0x46053822c801f) (w 0x324008851b0171 0x10e4087882b003a 0x3c41e80150fca 0x218404482f506ea))) (q (q (w 0x5ec3be400f8012 0x10e4006400f801e 0x2400783f916e2 0x640038005107a) (w 0x242e480090b96 0x2a002c0090876 0x1400c88190316 0x1e00c883c800b)) (q (w 0xa400485cb000a 0x29940038445000b 0x1e00485cb0012 0x11a005caf70011) (w 0x24003800b0892 0x171c0014007800a 0x10a4002843f0892 0xe00284450012))))))) (q (w 0x1494002844912c9 0x2c00480070006 0x1657e8ada8007 0x1600280710629) (w 0x280030001 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h108 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599396 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,Z2055,Z3192⟩,⟨Z285,Z1305,Z2341,Z3620⟩,⟨Z546,Z1543,Z2636,Z3896⟩,⟨(R u32 (R u16 Z787 16) 32),(R Z1844 u44 44),Z2806,Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),(R (R Z3313 u96 96) u127 127)⟩,⟨(R Z400 u80 80),Z1370,Z2374,Z3670⟩,⟨(R u108 Z600 108),Z1591,Z2665,Z3919⟩,⟨Z897,(R u101 Z1895 101),(R Z2885 u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u108 Z2254 108),Z3420⟩,⟨Z469,Z1429,Z2413,Z3780⟩,⟨Z702,Z1727,Z2687,Z3936⟩,⟨Z936,Z1957,(R u121 Z2943 121),Z4037⟩⟩,⟨⟨⟨Z173,(R Z4153 u127 127),Z173,Z173⟩,Z1218,(R u108 Z2275 108),Z3515⟩,⟨Z501,(R u85 Z1488 85),(R u121 Z2516 121),Z3861⟩,⟨Z763,Z1791,Z2770,Z3958⟩,⟨Z983,Z2016,(R u108 Z3098 108),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u121 Z2093 121),Z3199⟩,⟨Z293,(R (R Z1314 u28 28) u58 58),Z2353,Z3644⟩,⟨Z554,(R Z1547 u96 96),(R Z2644 u123 123),Z3905⟩,⟨(R u32 (R u16 Z794 16) 32),Z1856,Z2832,Z3996⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2170,Z3318⟩,⟨(R Z404 u80 80),Z1378,Z2380,Z3708⟩,⟨(R Z612 u80 80),(R u32 (R u16 Z1614 16) 32),Z2675,Z3923⟩,⟨Z921,(R u37 Z1906 37),Z2893,Z4021⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R u108 Z2258 108),Z3436⟩,⟨Z475,Z1436,Z2426,Z3816⟩,⟨Z707,Z1754,Z2693,Z3942⟩,⟨Z946,(R u37 Z1961 37),(R u59 (R u57 Z3001 57) 59),Z4047⟩⟩,⟨⟨⟨Z178,(R Z4160 u127 127),Z178,Z178⟩,Z1227,(R u101 Z2307 101),Z3564⟩,⟨Z505,Z1500,(R (R Z2565 u49 49) u58 58),Z3866⟩,⟨Z769,Z1808,Z2791,Z3964⟩,⟨(R Z1010 u28 28),Z2028,(R u121 Z3150 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨Z335,(R Z1336 u122 122),Z2365,Z3656⟩,⟨Z558,(R Z1552 u96 96),Z2651,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z2851,Z4000⟩⟩,⟨⟨⟨Z87,Z4126,Z87,Z87⟩,(R u21 Z1142 21),(R u108 Z2205 108),Z3325⟩,⟨(R u65 Z441 65),(R Z1390 u123 123),Z2386,Z3715⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),Z2679,Z3928⟩,⟨Z925,(R u101 Z1933 101),Z2907,Z4025⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,(R u32 Z1193 32),(R u108 Z2263 108),Z3496⟩,⟨Z486,(R Z1445 u96 96),(R (R Z2456 u44 44) u64 64),Z3828⟩,⟨(R Z718 u80 80),Z1759,(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z969,(R u101 Z1987 101),(R u59 (R u57 Z3011 57) 59),Z4053⟩⟩,⟨⟨⟨Z183,(R Z4164 u127 127),Z183,Z183⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3570⟩,⟨Z515,(R u32 Z1511 32),(R Z2588 u122 122),Z3876⟩,⟨(R Z773 u80 80),Z1813,Z2795,Z3972⟩,⟨(R Z1015 u28 28),Z2044,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4113 u127 127),Z35,Z35⟩,(R u85 Z1103 85),Z2135,Z3302⟩,⟨(R Z349 u69 69),(R Z1340 u122 122),Z2370,Z3663⟩,⟨Z563,(R u32 Z1560 32),Z2660,Z3915⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2859,Z4010⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),(R u108 Z2250 108),Z3333⟩,⟨Z455,Z1422,Z2390,Z3762⟩,⟨(R Z666 u69 69),Z1712,Z2683,Z3932⟩,⟨Z929,(R u101 Z1937 101),(R u121 Z2939 121),Z4031⟩⟩,⟨⟨⟨Z160,(R Z4147 u127 127),Z160,Z160⟩,Z1201,(R u108 Z2268 108),Z3509⟩,⟨Z495,(R u85 Z1481 85),(R u108 Z2472 108),Z3854⟩,⟨(R Z723 u80 80),Z1763,Z2753,Z3952⟩,⟨Z979,(R u101 Z1998 101),(R u59 (R u57 Z3015 57) 59),Z4057⟩⟩,⟨⟨Z191,(R u121 Z1277 121),Z2329,Z3613⟩,⟨Z541,Z1519,(R Z2593 u122 122),Z3880⟩,⟨(R u32 (R u16 Z780 16) 32),(R Z1839 u44 44),Z2799,Z3977⟩,⟨Z1030,Z2050,(R (R Z3184 u58 58) u64 64),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1040,Z2057,Z3193⟩,⟨Z287,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2342,Z3632⟩,⟨Z548,Z1544,Z2639,Z3897⟩,⟨(R u32 (R u16 Z789 16) 32),(R u108 Z1846 108),Z2812,Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u108 Z2145 108),(R (R Z3314 u96 96) u127 127)⟩,⟨(R Z401 u80 80),Z1372,Z2375,Z3689⟩,⟨(R u108 Z601 108),Z1596,Z2666,Z3920⟩,⟨Z898,(R u101 Z1896 101),Z2887,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1169 85),(R u108 Z2255 108),Z3427⟩,⟨Z471,Z1430,Z2415,Z3782⟩,⟨Z704,Z1737,Z2688,Z3937⟩,⟨Z941,Z1958,(R u121 Z2944 121),Z4040⟩⟩,⟨⟨⟨Z174,Z4156,Z174,Z174⟩,Z1220,Z2276,Z3521⟩,⟨Z502,(R u85 Z1490 85),Z2537,Z3862⟩,⟨Z764,Z1797,Z2777,Z3959⟩,⟨Z985,Z2017,(R (R Z3100 u122 122) u123 123),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨(R Z298 u69 69),Z1325,Z2358,Z3651⟩,⟨Z555,(R Z1548 u96 96),(R Z2645 u123 123),Z3906⟩,⟨(R u32 (R u16 Z796 16) 32),(R u108 Z1858 108),Z2838,Z3997⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u108 Z2198 108),Z3321⟩,⟨(R Z405 u80 80),Z1381,Z2382,Z3710⟩,⟨(R Z640 u5 5),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2676,Z3924⟩,⟨Z922,(R u37 Z1907 37),Z2894,Z4022⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u108 Z2259 108),Z3439⟩,⟨Z478,Z1440,(R Z2429 u127 127),Z3820⟩,⟨Z714,Z1755,Z2698,Z3943⟩,⟨Z962,(R u37 Z1972 37),(R u59 (R u57 Z3002 57) 59),(R Z4049 u127 127)⟩⟩,⟨⟨⟨Z179,(R Z4161 u127 127),Z179,Z179⟩,(R Z1229 u96 96),(R u101 Z2310 101),Z3566⟩,⟨Z507,(R u32 Z1501 32),(R Z2567 u58 58),Z3868⟩,⟨Z770,Z1809,Z2792,Z3969⟩,⟨(R Z1011 u28 28),Z2029,(R Z3155 u127 127),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨Z343,(R Z1337 u122 122),Z2367,Z3658⟩,⟨Z560,Z1553,Z2653,Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R Z2854 u127 127),Z4002⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R u21 Z1144 21),Z2211,Z3327⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),Z2387,Z3746⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2680,Z3929⟩,⟨Z926,(R u101 Z1934 101),Z2908,Z4026⟩⟩,⟨⟨⟨Z151,Z4144,Z151,Z151⟩,Z1195,(R u108 Z2265 108),Z3498⟩,⟨Z488,(R Z1446 u96 96),(R u108 Z2462 108),Z3829⟩,⟨(R Z719 u80 80),Z1760,(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨Z970,(R u101 Z1995 101),(R u59 (R u57 Z3012 57) 59),Z4054⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3579⟩,⟨Z520,(R u32 Z1512 32),(R Z2589 u122 122),Z3877⟩,⟨(R Z774 u80 80),Z1814,Z2796,Z3973⟩,⟨Z1020,Z2045,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3304⟩,⟨(R Z352 u69 69),Z1341,Z2371,Z3665⟩,⟨Z565,(R u32 Z1562 32),Z2661,Z3916⟩,⟨Z883,(R u101 Z1890 101),(R Z2881 u64 64),Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u108 Z2251 108),Z3337⟩,⟨Z459,Z1423,Z2391,Z3763⟩,⟨(R Z668 u69 69),Z1723,Z2684,Z3933⟩,⟨Z930,(R u101 Z1938 101),(R u121 Z2940 121),Z4032⟩⟩,⟨⟨⟨Z161,Z4150,Z161,Z161⟩,(R u32 Z1202 32),(R u108 Z2269 108),Z3510⟩,⟨Z496,(R u85 Z1482 85),(R u108 Z2473 108),Z3858⟩,⟨Z724,Z1765,Z2764,Z3953⟩,⟨Z980,(R u101 Z2000 101),Z3052,Z4058⟩⟩,⟨⟨Z192,(R u121 Z1280 121),Z2330,Z3615⟩,⟨Z543,Z1532,Z2594,Z3881⟩,⟨(R u32 (R u16 Z783 16) 32),(R Z1840 u44 44),Z2802,Z3978⟩,⟨Z1036,Z2051,Z3186,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4101 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2058,Z3194⟩,⟨Z288,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2346,Z3639⟩,⟨Z550,Z1545,(R Z2641 u123 123),Z3899⟩,⟨(R u32 (R u16 Z791 16) 32),(R u108 Z1853 108),Z2813,Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R u108 Z2154 108),(R (R Z3315 u96 96) u127 127)⟩,⟨Z402,Z1373,Z2376,Z3690⟩,⟨(R u108 Z606 108),(R (R Z1601 u96 96) u127 127),Z2667,Z3921⟩,⟨Z908,(R u101 Z1898 101),Z2888,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u108 Z2256 108),Z3433⟩,⟨Z472,Z1434,Z2417,Z3783⟩,⟨Z705,Z1750,Z2691,Z3938⟩,⟨Z943,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4041⟩⟩,⟨⟨⟨Z175,Z4157,Z175,Z175⟩,Z1221,(R u37 Z2278 37),Z3522⟩,⟨Z503,(R u85 Z1493 85),Z2541,Z3863⟩,⟨Z765,Z1799,Z2778,(R Z3960 u127 127)⟩,⟨Z989,Z2022,(R u121 Z3137 121),(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z331,Z1328,Z2359,Z3653⟩,⟨Z556,(R Z1549 u96 96),(R Z2646 u123 123),Z3907⟩,⟨(R u32 (R u16 Z797 16) 32),(R u108 Z1859 108),Z2839,Z3998⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R u108 Z2200 108),Z3322⟩,⟨(R u65 Z434 65),Z1384,Z2383,Z3712⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2677,Z3926⟩,⟨Z923,(R u37 Z1913 37),Z2905,Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4140 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),(R u108 Z2260 108),Z3445⟩,⟨Z479,(R Z1441 u96 96),Z2435,Z3823⟩,⟨Z716,Z1757,(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z967,(R u101 Z1985 101),(R u59 (R u57 Z3003 57) 59),Z4051⟩⟩,⟨⟨⟨Z180,Z4162,Z180,Z180⟩,(R Z1230 u96 96),(R u101 Z2311 101),Z3568⟩,⟨Z509,(R u32 Z1504 32),Z2580,Z3874⟩,⟨(R Z771 u80 80),Z1810,Z2793,Z3970⟩,⟨(R Z1013 u28 28),Z2030,Z3158,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),Z2112,(R (R Z3235 u61 61) u64 64)⟩,⟨Z344,(R Z1338 u122 122),Z2368,Z3660⟩,⟨Z561,(R u32 Z1554 32),Z2658,Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R Z2856 u127 127),Z4004⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2214,Z3328⟩,⟨(R u65 Z447 65),(R Z1392 u123 123),Z2388,Z3756⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2681,Z3930⟩,⟨Z927,(R u101 Z1935 101),Z2910,Z4027⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,(R u32 Z1199 32),(R u108 Z2266 108),Z3501⟩,⟨Z491,(R (R Z1470 u25 25) u61 61),(R u108 Z2466 108),Z3830⟩,⟨(R Z720 u80 80),Z1761,(R u101 (R u85 Z2745 85) 101),Z3950⟩,⟨Z971,(R u101 Z1996 101),(R u59 (R u57 Z3013 57) 59),Z4055⟩⟩,⟨⟨⟨Z186,(R Z4166 u127 127),Z186,Z186⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3596⟩,⟨Z538,(R u32 Z1513 32),(R Z2591 u122 122),Z3878⟩,⟨(R Z775 u80 80),Z1818,Z2797,Z3974⟩,⟨Z1026,Z2046,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3307⟩,⟨Z353,(R (R Z1362 u25 25) u28 28),Z2372,Z3666⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1563 32),Z2663,(R Z3917 u127 127)⟩,⟨Z894,(R u101 Z1891 101),Z2882,Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4132 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u108 Z2252 108),Z3339⟩,⟨Z462,Z1424,Z2392,Z3776⟩,⟨(R Z670 u69 69),Z1724,Z2685,Z3934⟩,⟨Z932,(R u101 Z1939 101),(R u121 Z2941 121),(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z163,Z4151,Z163,Z163⟩,Z1214,(R u108 Z2271 108),Z3512⟩,⟨Z497,(R u85 Z1484 85),(R u108 Z2478 108),Z3859⟩,⟨Z761,Z1770,Z2767,Z3954⟩,⟨Z981,Z2009,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4059⟩⟩,⟨⟨Z193,Z1282,Z2335,Z3616⟩,⟨Z544,Z1533,Z2613,Z3882⟩,⟨(R u16 Z784 16),(R Z1842 u44 44),Z2803,(R Z3980 u127 127)⟩,⟨Z1037,Z2052,Z3187,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2060,Z3198⟩,⟨Z290,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2348,Z3641⟩,⟨Z551,Z1546,(R Z2642 u123 123),Z3900⟩,⟨(R u32 (R u16 Z793 16) 32),(R u108 Z1855 108),Z2815,Z3994⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R Z2168 u122 122),Z3317⟩,⟨(R Z403 u80 80),Z1375,Z2377,Z3696⟩,⟨(R u108 Z611 108),(R (R Z1603 u96 96) u127 127),Z2674,Z3922⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),Z2889,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u108 Z2257 108),Z3434⟩,⟨Z474,Z1435,Z2421,Z3813⟩,⟨Z706,Z1752,Z2692,(R Z3939 u127 127)⟩,⟨Z944,(R u37 Z1960 37),(R u59 (R u57 Z3000 57) 59),Z4043⟩⟩,⟨⟨⟨Z177,Z4158,Z177,Z177⟩,Z1224,(R u101 Z2304 101),Z3524⟩,⟨Z504,Z1496,(R (R Z2562 u49 49) u58 58),Z3864⟩,⟨Z767,Z1801,Z2790,Z3963⟩,⟨Z1008,Z2023,(R u121 Z3138 121),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨Z334,Z1331,Z2362,Z3654⟩,⟨Z557,(R Z1550 u96 96),Z2647,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,Z2842,Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u108 Z2201 108),Z3323⟩,⟨(R u65 Z437 65),(R Z1389 u123 123),Z2385,Z3713⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),Z2678,Z3927⟩,⟨Z924,(R u101 Z1932 101),Z2906,Z4024⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,Z1189,(R u108 Z2261 108),Z3495⟩,⟨Z484,(R Z1442 u96 96),(R u16 Z2444 16),Z3827⟩,⟨Z717,Z1758,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z968,(R u101 Z1986 101),(R u59 (R u57 Z3010 57) 59),Z4052⟩⟩,⟨⟨⟨Z181,Z4163,Z181,Z181⟩,(R Z1232 u96 96),(R u101 Z2316 101),Z3569⟩,⟨Z512,Z1507,Z2586,Z3875⟩,⟨(R Z772 u80 80),Z1811,Z2794,Z3971⟩,⟨(R Z1014 u28 28),Z2035,Z3178,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4112,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),Z2117,Z3301⟩,⟨Z346,(R Z1339 u122 122),Z2369,Z3661⟩,⟨Z562,(R u32 Z1558 32),Z2659,Z3914⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127),Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R Z2222 u123 123),Z3331⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),Z2389,Z3759⟩,⟨Z656,(R u101 (R u65 Z1704 65) 101),Z2682,Z3931⟩,⟨Z928,(R u101 Z1936 101),Z2911,Z4030⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,(R u32 Z1200 32),(R u108 Z2267 108),Z3505⟩,⟨Z492,(R u85 Z1475 85),(R u108 Z2467 108),Z3831⟩,⟨(R Z721 u80 80),Z1762,(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z972,(R u101 Z1997 101),(R u59 (R u57 Z3014 57) 59),Z4056⟩⟩,⟨⟨⟨Z189,(R Z4167 u127 127),Z189,Z189⟩,(R u121 Z1274 121),Z2325,Z3610⟩,⟨Z539,(R u32 Z1516 32),(R Z2592 u122 122),Z3879⟩,⟨Z776,Z1822,Z2798,Z3976⟩,⟨Z1029,Z2047,(R (R Z3183 u58 58) u61 61),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3312 u96 96) u127 127)⟩,⟨Z391,Z1369,Z2373,Z3668⟩,⟨(R u108 Z595 108),Z1579,Z2664,Z3918⟩,⟨Z896,(R u101 Z1894 101),(R Z2884 u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u108 Z2253 108),Z3351⟩,⟨Z463,Z1428,Z2412,Z3778⟩,⟨Z671,Z1726,Z2686,Z3935⟩,⟨Z934,(R u101 Z1941 101),(R u121 Z2942 121),Z4034⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1215,(R u108 Z2273 108),Z3514⟩,⟨Z499,(R u85 Z1487 85),(R Z2485 u80 80),Z3860⟩,⟨Z762,Z1774,Z2768,Z3957⟩,⟨Z982,Z2011,(R u108 Z3097 108),Z4061⟩⟩,⟨⟨Z284,Z1288,Z2340,Z3619⟩,⟨Z545,Z1536,Z2630,Z3895⟩,⟨(R u32 (R u16 Z785 16) 32),(R Z1843 u44 44),Z2804,Z3982⟩,⟨Z1038,Z2053,Z3188,Z4098⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
