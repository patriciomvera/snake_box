import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2730164 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12282388627) (lf 128108474179749) (lf 3457381)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 139104127590573) (lf 786467)) (node (lf 105014031999119) (lf 1679555) (lf 8523849851) (lf 139653278580836)) (node (lf 22542605918217) (lf 122060220711062) (lf 3547567) (lf 22542605918217))) (node (node (lf 9463472261) (lf 846777897163571348) (lf 1071984270166999238) (lf 3391859)) (node (lf 5704687637) (lf 4228309023) (lf 140203907735759) (lf 116560447045686)) (node (lf 88521357631633) (lf 8707854109071898083468) (lf 14020088513050675216444) (lf 88521357631633)) (node (lf 1532067) (lf 991329) (lf 3424553) (lf 1532067))) (node (node (lf 11208302727) (lf 855785096552530086) (lf 132506789404901) (lf 3473791)) (node (lf 118209782145171) (lf 175926021586976) (lf 9445818464107210014896) (lf 14227767368)) (node (lf 88255274414894044026257412) (lf 8781650092566125265038) (lf 14093884496544902529118) (lf 88255274414894044026257412)) (node (lf 7449485359) (lf 68725987057693) (lf 3408183) (lf 7449485359))) (node (node (lf 86321394720901) (lf 12550824091) (lf 1941613) (lf 126454307012636)) (node (lf 102815008792731) (lf 954875284410613892) (lf 1728691) (lf 131955623329876)) (node (lf 56627600613383) (lf 14698602707) (lf 1148555359906676926) (lf 56627600613383)) (node (lf 3288670225) (lf 140202699579599) (lf 3342661) (lf 3288670225)))) (node (node (node (lf 1597573) (lf 29140480991253) (lf 1044961022799544484) (lf 3424615)) (node (lf 12013707411) (lf 103915996946589) (lf 9298240007368015970476) (lf 13087604776)) (node (lf 8191210140077751713934) (lf 1794243) (lf 8523833403) (lf 138555109113976)) (node (lf 10920940892388331913224) (lf 712789) (lf 3408153) (lf 10920940892388331913224))) (node (node (lf 10000375941) (lf 1499191) (lf 1071983720075411622) (lf 3187075)) (node (lf 99516339626117) (lf 34638307647519) (lf 131407143362735) (lf 131953610063926)) (node (lf 1351843) (lf 6375989319) (lf 141304224768221) (lf 1351843)) (node (lf 7315267629) (lf 16846135515) (lf 3195179) (lf 7315267629))) (node (node (lf 13355835527) (lf 855784546461073558) (lf 136904835915945) (lf 9664266256)) (node (lf 118209782145159) (lf 680003) (lf 958515) (lf 15435874376)) (node (lf 125906229469349) (lf 53331750363153) (lf 14093884494345342271550) (lf 125906229469349)) (node (lf 7449468943) (lf 139103053766813) (lf 3522871) (lf 7449468943))) (node (node (lf 112711552868493) (lf 4094124085) (lf 68727060930605) (lf 139648446742556)) (node (lf 33537051025429) (lf 98530627489893313900199942) (lf 7852564533) (lf 14362083414)) (node (lf 100617059377319) (lf 121510330785989) (lf 141304224751857) (lf 100617059377319)) (node (lf 132503030833297) (lf 1144036915530088654) (lf 3342663) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 11363716796102272647188) (lf 108203214782563847118798918) (lf 3309933)) (node (lf 14161240211) (lf 851282596235411612) (lf 62129856897103) (lf 11275075624)) (node (lf 2214846481) (lf 7315497029) (lf 16980598971) (lf 2214846481)) (node (lf 6789194545579406164104) (lf 8120885321) (lf 3359007) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 11437512780695877238806) (lf 57731273498665) (lf 3416479)) (node (lf 810733704834072708) (lf 140200551866527) (lf 1974385) (lf 14227767363)) (node (lf 1351717) (lf 7449731087) (lf 141304224653533) (lf 1351717)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 3326251) (lf 15906250925))) (node (node (lf 1122313) (lf 136901614280873) (lf 1080992019110461608) (lf 10940022812)) (node (lf 270359) (lf 1728707) (lf 1007667) (lf 16643981384)) (node (lf 125906229436549) (lf 132505178579089) (lf 141304358756543) (lf 125906229436549)) (node (lf 12819226791) (lf 139103053652125) (lf 3440961) (lf 12819226791))) (node (node (lf 87420906365063) (lf 4094074925) (lf 110016824868412175078228012) (lf 117658348077086)) (node (lf 121506572181645) (lf 127008023044231) (lf 7986798647) (lf 15435874400)) (node (lf 127004935774343) (lf 117112082825364) (lf 3195139) (lf 127004935774343)) (node (lf 3959857203) (lf 6913040483) (lf 3293515) (lf 3959857203)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 131407277777123) (lf 3457393)) (node (lf 3556941843) (lf 1564735) (lf 69826438291503) (lf 139649252048936)) (node (lf 2214830097) (lf 15906480325) (lf 9372081034554964132026) (lf 2214830097)) (node (lf 10994736881380318609442) (lf 794709) (lf 3309861) (lf 10994736881380318609442))) (node (node (lf 2617434119) (lf 105015777091751) (lf 62129454227529) (lf 3359103)) (node (lf 3691175943) (lf 140200551768223) (lf 13577312604388730732592) (lf 1597536)) (node (lf 55528088969221) (lf 16040714439) (lf 1153060609606779068) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 68725718605909) (lf 3473717) (lf 8707709976289488437388))) (node (node (lf 2751602697) (lf 12685107355) (lf 1941739) (lf 10469572636)) (node (lf 32437673631771) (lf 125908377247941) (lf 2056403) (lf 14227865684)) (node (lf 30239724216359) (lf 6107586579) (lf 1153061709118554334) (lf 30239724216359)) (node (lf 3288719401) (lf 69825498701903) (lf 3547567) (lf 3288719401))) (node (node (lf 6493974569610265067656) (lf 8389107757) (lf 139104396091597) (lf 589859)) (node (lf 86441664369572614550765582) (lf 4899528713) (lf 140754200363192) (lf 16643981408)) (node (lf 127005875298439) (lf 118211661586583) (lf 3326211) (lf 127005875298439)) (node (lf 12282405043) (lf 107598678076773038304280644) (lf 3514795) (lf 12282405043))))) (node (node (node (node (lf 1106053) (lf 12550824083) (lf 130307497435301) (lf 3539301)) (node (lf 7674638256168252833928) (lf 103916399665309) (lf 130307497500845) (lf 1335392)) (node (lf 8191210140627843104918) (lf 1794253) (lf 8389615707) (lf 131956831289446)) (node (lf 10920940892388331929636) (lf 999917328870719638) (lf 3383707) (lf 10920940892388331929636))) (node (node (lf 10000343173) (lf 828761849185206420) (lf 1071984270166999206) (lf 3539315)) (node (lf 99516339626131) (lf 8523341879) (lf 140203907735727) (lf 12214599734)) (node (lf 10805821596) (lf 1695823) (lf 14020088513050138345532) (lf 10805821596)) (node (lf 1053944579064430754) (lf 991305) (lf 3457321) (lf 1053944579064430754))) (node (node (lf 13355786375) (lf 855785096552530070) (lf 136904835916005) (lf 3539327)) (node (lf 100615985488007) (lf 175925887369248) (lf 8892402629997261095088) (lf 14362001480)) (node (lf 99517413531813) (lf 62128917192783) (lf 14093884496544902529086) (lf 99517413531813)) (node (lf 4228243495) (lf 68725718556749) (lf 3424567) (lf 4228243495))) (node (node (lf 112709673787525) (lf 16845856923) (lf 68727060930661) (lf 131951865233436)) (node (lf 120407194837147) (lf 1026932878448541828) (lf 137454121795762) (lf 136353669906516)) (node (lf 56628540203047) (lf 14430134419) (lf 141304359002361) (lf 56628540203047)) (node (lf 7583703081) (lf 122609976598687) (lf 3211591) (lf 7583703081)))) (node (node (node (lf 1204359) (lf 11363464594523139899412) (lf 1062975421309026468) (lf 3457383)) (node (lf 14161191059) (lf 139100905971885) (lf 9298226494919463764140) (lf 11274879016)) (node (lf 1318945) (lf 1053962173398220994) (lf 8255135803) (lf 139654889193596)) (node (lf 101716168335525) (lf 6510272585) (lf 3424537) (lf 101716168335525))) (node (node (lf 13221601413) (lf 11437260579116744491030) (lf 1908841) (lf 3219847)) (node (lf 117108525670533) (lf 69823216672799) (lf 140203773255855) (lf 138550679928886)) (node (lf 1368227) (lf 7449731143) (lf 141304224768189) (lf 1368227)) (node (lf 11879686309) (lf 16846151899) (lf 3244331) (lf 11879686309))) (node (node (lf 11208417415) (lf 101717107974313) (lf 136905372803301) (lf 9664462864)) (node (lf 819742003734659206) (lf 811075) (lf 1007735) (lf 876616)) (node (lf 125905424130181) (lf 62127843385361) (lf 141304358985967) (lf 125905424130181)) (node (lf 11879702695) (lf 139103053717709) (lf 3350935) (lf 11879702695))) (node (node (lf 95118293049477) (lf 4094124061) (lf 68726792429613) (lf 92369580261406)) (node (lf 121508719730843) (lf 127008023109831) (lf 7852433461) (lf 15772336214)) (node (lf 127005338443943) (lf 117112149942421) (lf 141304291885296) (lf 127005338443943)) (node (lf 1080961229026328744) (lf 1144036915530023070) (lf 3162443) (lf 1080961229026328744)))) (node (node (node (lf 1597587) (lf 11363716799950764670996) (lf 108203214782563847118798886) (lf 3285391)) (node (lf 7748434236364146507923) (lf 1135011022429913244) (lf 62129856897071) (lf 125355600674856)) (node (lf 6509830175) (lf 14027432133) (lf 17114816731) (lf 6509830175)) (node (lf 8560118009301034123428) (lf 712777) (lf 3490079) (lf 8560118009301034123428))) (node (node (lf 1105927) (lf 11437512784544503480342) (lf 62129454243913) (lf 3441021)) (node (lf 1237015) (lf 105015642808479) (lf 62129856946225) (lf 14228676692)) (node (lf 29140078370853) (lf 14027448519) (lf 141304224522429) (lf 29140078370853)) (node (lf 12684992677) (lf 1810525) (lf 3375413) (lf 12684992677))) (node (node (lf 2751537159) (lf 101717040857256) (lf 893035) (lf 92369446043676)) (node (lf 188425) (lf 1859779) (lf 811059) (lf 16912449608)) (node (lf 6641602578041397330052) (lf 131955422773452) (lf 140204578824415) (lf 6641602578041397330052)) (node (lf 16040452263) (lf 1135028616763637916) (lf 3473729) (lf 16040452263))) (node (node (lf 96217938927759) (lf 4094074909) (lf 139104396091621) (lf 10603986974)) (node (lf 6936696433977169445004) (lf 963883583311200390) (lf 2039929) (lf 876640)) (node (lf 100617059360903) (lf 990909030104334484) (lf 3227907) (lf 100617059360903)) (node (lf 3557187603) (lf 15504023779) (lf 3342667) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 103916265447573) (lf 128108608413863) (lf 3482023)) (node (lf 1946329093) (lf 4228341815) (lf 140203907735783) (lf 12080185396)) (node (lf 6509830173) (lf 13758931085) (lf 2072701) (lf 6509830173)) (node (lf 1433773) (lf 696393) (lf 3211559) (lf 1433773))) (node (node (lf 4764917767) (lf 105015777091735) (lf 62129454227497) (lf 3383707)) (node (lf 5838921751) (lf 1144019321196232862) (lf 141303419363565) (lf 16644595832)) (node (lf 55528894341157) (lf 13893165199) (lf 1139548160517701820) (lf 55528894341157)) (node (lf 3288719399) (lf 68725987057749) (lf 3506485) (lf 3288719399))) (node (node (lf 4899086345) (lf 16845873339) (lf 1958123) (lf 116558702215196)) (node (lf 50029859676187) (lf 117111747289221) (lf 2056371) (lf 125358553464916)) (node (lf 56628003282983) (lf 14430150867) (lf 1153061709118554302) (lf 56628003282983)) (node (lf 7583703087) (lf 69825498701855) (lf 3178821) (lf 7583703087))) (node (node (lf 7674566190327676371080) (lf 8389107741) (lf 139104396091565) (lf 1335368)) (node (lf 105014166282391) (lf 5436416009) (lf 17181909176) (lf 16912449632)) (node (lf 6715398561535624495238) (lf 122060220809414) (lf 3350935) (lf 6715398561535624495238)) (node (lf 12550840499) (lf 107598678076773038304280612) (lf 3375461) (lf 12550840499))))) (node (node (node (node (lf 1204357) (lf 6863008549520194945170) (lf 1062977070778040516) (lf 3359079)) (node (lf 1543675923) (lf 139100906021045) (lf 139104127393965) (lf 1925283)) (node (lf 8191210140627843104910) (lf 1695939) (lf 8389615675) (lf 138554572243056)) (node (lf 10920940888539839889416) (lf 6510272597) (lf 3326223) (lf 10920940888539839889416))) (node (node (lf 11074084997) (lf 846776247694688404) (lf 1044962122311188646) (lf 3252619)) (node (lf 117108525670547) (lf 8523341871) (lf 140203773452495) (lf 125356540198966)) (node (lf 303139) (lf 5436465223) (lf 14020088509751603462204) (lf 303139)) (node (lf 3288703013) (lf 14967087323) (lf 3522857) (lf 3288703013))) (node (node (lf 10134610055) (lf 828762948696850582) (lf 128108608659625) (lf 86871082516496)) (node (lf 118208171532423) (lf 565315) (lf 974965) (lf 786504)) (node (lf 125905692598437) (lf 62128917192781) (lf 14093884496544902398014) (lf 125905692598437)) (node (lf 3154436111) (lf 139103053766869) (lf 3473719) (lf 3154436111))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 62129722662957) (lf 136349911810076)) (node (lf 981886983952629915) (lf 1630279) (lf 8389566565) (lf 138552693194836)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 141304359002353) (lf 56628540137479)) (node (lf 7583703057) (lf 140202699579551) (lf 3227975) (lf 7583703057)))) (node (node (node (lf 1335431) (lf 11363716799950764785700) (lf 1062977070777794724) (lf 3539303)) (node (lf 12013723795) (lf 139100905971869) (lf 1957999) (lf 116559507521576)) (node (lf 2214846493) (lf 1679437) (lf 17114833147) (lf 2214846493)) (node (lf 101716705222823) (lf 8120967255) (lf 3490073) (lf 101716705222823))) (node (node (lf 11074183301) (lf 11437512784544503578662) (lf 62129454243941) (lf 3375485)) (node (lf 117110136348821) (lf 105015911309471) (lf 8855513644349823500462) (lf 589891)) (node (lf 1466531) (lf 5302181903) (lf 139105067180253) (lf 1466531)) (node (lf 12685025453) (lf 14698569883) (lf 3260715) (lf 12685025453))) (node (node (lf 13355901063) (lf 136901614297269) (lf 136904835899561) (lf 131951059927056)) (node (lf 2214780949) (lf 1614019) (lf 974899) (lf 1925192)) (node (lf 99517413499013) (lf 62128917192721) (lf 141304358985951) (lf 99517413499013)) (node (lf 12819243183) (lf 121510330736797) (lf 3375425) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 8389107771) (lf 110016382146554406048989228) (lf 10603790366)) (node (lf 88521223348365) (lf 118211393151111) (lf 8523800679) (lf 136353804124246)) (node (lf 100616656707719) (lf 120960574963908) (lf 3162371) (lf 100616656707719)) (node (lf 1466419) (lf 53332690051153) (lf 3195211) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 101716973740197) (lf 108203214755541699262988326) (lf 3375473)) (node (lf 1220629) (lf 1135011022429847708) (lf 69826572574767) (lf 131952670539816)) (node (lf 270365) (lf 14832771277) (lf 17114816699) (lf 270365)) (node (lf 8560081976655523119240) (lf 991319) (lf 3522847) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 101717107957927) (lf 62129454243881) (lf 3473789)) (node (lf 3691175955) (lf 140200551833775) (lf 13577312605488510992464) (lf 14362894422)) (node (lf 55528357437477) (lf 14966989007) (lf 1153060609606910172) (lf 55528357437477)) (node (lf 15906218149) (lf 68725987057755) (lf 3391797) (lf 15906218149))) (node (node (lf 4899020807) (lf 4228358203) (lf 909419) (lf 100066027552796)) (node (lf 1261025489326342152) (lf 1613893) (lf 111830139851395718072385586) (lf 17046683720)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 140204578824383) (lf 8412490009117514285188)) (node (lf 16040583343) (lf 1826911) (lf 3506497) (lf 16040583343))) (node (node (lf 113810124972175) (lf 8389107765) (lf 132507057823949) (lf 11275624488)) (node (lf 1302559) (lf 1035941177349128326) (lf 141303956185273) (lf 1925216)) (node (lf 127005875364007) (lf 120960574849172) (lf 3252619) (lf 127005875364007)) (node (lf 3959873587) (lf 8634112179769926238370) (lf 3318163) (lf 3959873587)))) (node (node (node (lf 2483200005) (lf 101716973625493) (lf 127008828350631) (lf 3539313)) (node (lf 3557007381) (lf 8523341883) (lf 132507192058063) (lf 12080382004)) (node (lf 270353) (lf 15906611405) (lf 14020088513050675347548) (lf 270353)) (node (lf 1532077) (lf 991317) (lf 3375401) (lf 1532077))) (node (node (lf 4765048839) (lf 101717107859607) (lf 57731139051561) (lf 3408255)) (node (lf 100615985488019) (lf 175926021685296) (lf 141303419363537) (lf 16912449603)) (node (lf 55528894275589) (lf 16040845519) (lf 1153060608667254972) (lf 55528894275589)) (node (lf 4228259887) (lf 68725987057741) (lf 3522869) (lf 4228259887))) (node (node (lf 4899282953) (lf 12819325107) (lf 1925347) (lf 10469769244)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 1859795) (lf 126458065109076)) (node (lf 30239321546759) (lf 14698586323) (lf 1153061709118423230) (lf 30239321546759)) (node (lf 3288703017) (lf 140202699612375) (lf 3227973) (lf 3288703017))) (node (node (lf 7674638247921714299016) (lf 33538661785629) (lf 132507057627309) (lf 14228414548)) (node (lf 122606352326799) (lf 12175328519692063703106) (lf 16712007864) (lf 17046683744)) (node (lf 8486285992611741450374) (lf 122060220809366) (lf 3416479) (lf 8486285992611741450374)) (node (lf 12148170899) (lf 107598678058756990325784612) (lf 3391845) (lf 12148170899))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 1062977070778040484) (lf 3408231)) (node (lf 10134659219) (lf 139100906021021) (lf 8855504637150434525356) (lf 16644333688)) (node (lf 8191210140627843072142) (lf 1794255) (lf 8523833435) (lf 139654083887216)) (node (lf 10920940892388331929608) (lf 8120885333) (lf 3375385) (lf 10920940892388331929608))) (node (node (lf 13221568645) (lf 846777897163456660) (lf 1071984270166769830) (lf 3449251)) (node (lf 117110136283283) (lf 8523341855) (lf 140203773452463) (lf 126456051843126)) (node (lf 319523) (lf 7449747535) (lf 141304224768237) (lf 319523)) (node (lf 4094042157) (lf 14832853203) (lf 3162411) (lf 4094042157))) (node (node (lf 11208351879) (lf 855785096552431766) (lf 136905372803303) (lf 92368640737296)) (node (lf 118209782210711) (lf 581699) (lf 1007733) (lf 15301640264)) (node (lf 99517145063557) (lf 62128917192777) (lf 14093884496544365527102) (lf 99517145063557)) (node (lf 7449600047) (lf 121510733455517) (lf 3506487) (lf 7449600047))) (node (node (lf 112710479126669) (lf 1548349) (lf 68727060930637) (lf 138548935098396)) (node (lf 1286173) (lf 56629748359175) (lf 8389566517) (lf 139652204838996)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 141304358969585) (lf 88859811120685952352403462)) (node (lf 132503030849681) (lf 140202699514015) (lf 3293511) (lf 132503030849681)))) (node (node (node (lf 1597575) (lf 11363716799950764785684) (lf 1892455) (lf 3178861)) (node (lf 14161207443) (lf 139100905906333) (lf 69826572574823) (lf 117659019165736)) (node (lf 270367) (lf 7315529805) (lf 16980599003) (lf 270367)) (node (lf 128105521225897) (lf 794711) (lf 3277083) (lf 128105521225897))) (node (node (lf 13221666949) (lf 11437512784544503578646) (lf 57731273498697) (lf 3391869)) (node (lf 117110136283269) (lf 140200551866551) (lf 9372026984762365821102) (lf 1597512)) (node (lf 1859747) (lf 7449862223) (lf 139105067180221) (lf 1859747)) (node (lf 11879686285) (lf 16846119067) (lf 3309867) (lf 11879686285))) (node (node (lf 13356032135) (lf 136901614297257) (lf 136905372803241) (lf 86871887822876)) (node (lf 188437) (lf 1630403) (lf 1007715) (lf 16107044936)) (node (lf 125906229502117) (lf 132505178595473) (lf 141304358887647) (lf 125906229502117)) (node (lf 11879702671) (lf 139103053717661) (lf 3408193) (lf 11879702671))) (node (node (lf 9961593105863934074886) (lf 68723570860085) (lf 110016824881924623630434348) (lf 116558836432926)) (node (lf 121508719763613) (lf 127007486173319) (lf 8523800631) (lf 15301640288)) (node (lf 127005875314855) (lf 120960574963860) (lf 3187075) (lf 127005875314855)) (node (lf 3691421747) (lf 12986944728738600452128) (lf 3244363) (lf 3691421747)))) (node (node (node (lf 1089541) (lf 101716973740181) (lf 108203214782563847118569510) (lf 3408241)) (node (lf 1946329107) (lf 1135011022027194524) (lf 69826438291535) (lf 138549740404776)) (node (lf 6509830173) (lf 14832738501) (lf 16846119099) (lf 6509830173)) (node (lf 8560118005452542083208) (lf 8120967253) (lf 3178789) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 101717107957911) (lf 57731273269289) (lf 3539325)) (node (lf 3691241495) (lf 140200551833759) (lf 13577312605488242360368) (lf 786499)) (node (lf 55528894308389) (lf 14966972615) (lf 1153060609606910140) (lf 55528894308389)) (node (lf 15906349229) (lf 53332555816989) (lf 3424565) (lf 15906349229))) (node (node (lf 2751537157) (lf 12819341499) (lf 1007723) (lf 13087506460)) (node (lf 17044376608787) (lf 97926090784102505085681668) (lf 2056419) (lf 117661971955796)) (node (lf 1368103) (lf 5704933395) (lf 140204578693311) (lf 1368103)) (node (lf 1450033) (lf 69825498701915) (lf 3522881) (lf 1450033))) (node (node (lf 927837191354310790) (lf 4094009373) (lf 132507057823917) (lf 1597603)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 17181909224) (lf 16107044960)) (node (lf 127005338427527) (lf 1761367) (lf 3293443) (lf 127005338427527)) (node (lf 3691405331) (lf 1876069) (lf 3408225) (lf 3691405331)))) (node (node (node (lf 4630683653) (lf 846777897163571364) (lf 131407143297191) (lf 3359091)) (node (lf 3556941829) (lf 4228309039) (lf 132507192058031) (lf 12214403126)) (node (lf 794657) (lf 14832738445) (lf 14020088513050675347516) (lf 794657)) (node (lf 1532079) (lf 794697) (lf 3408169) (lf 1532079))) (node (node (lf 10134560903) (lf 105015642742935) (lf 62129453998121) (lf 3441023)) (node (lf 118208171532435) (lf 175926021685280) (lf 132507057856689) (lf 17046683715)) (node (lf 88255274378863047984037892) (lf 14966972559) (lf 2089087) (lf 88255274378863047984037892)) (node (lf 3288719375) (lf 53332555702301) (lf 3359031) (lf 3288719375))) (node (node (lf 92368171745412) (lf 16845889723) (lf 2056427) (lf 125354795368476)) (node (lf 87421711769747) (lf 125908377182341) (lf 1859763) (lf 14227955796)) (node (lf 56628540153895) (lf 14295916691) (lf 1153061708313116862) (lf 56628540153895)) (node (lf 7583703085) (lf 122610245099679) (lf 3293509) (lf 7583703085))) (node (node (lf 7674638256168252850316) (lf 68723570810925) (lf 139104127590605) (lf 14362632278)) (node (lf 105014032031895) (lf 1695949) (lf 2056315) (lf 138553766936676)) (node (lf 1384489) (lf 118211594469526) (lf 3449251) (lf 1384489)) (node (lf 12550856883) (lf 130307766132933) (lf 3424613) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43608682a1057d 0xe3636b838d0db1 0xe341cb83870dd1 0x5341448226871b) (w 0x7e412143978152 0x2a40a382268e1b 0x1c4628085448e1f 0x17f2389c4ef0556)) (q (w 0x1c5630b85fd8c62 0x7bc27580a1041d 0x1c661f0837a8e2f 0x1c4a38dc63b0b7d) (w 0x18c4317471387b6 0x1c7e26f84228e3b 0xb8a390c48f0a85 0xdb41b78473005e))) (q (q (w 0x1c8e1ae850f0a6a 0x1c962a284d1045d 0xdbc01780a50029 0x143429a472786da) (w 0x1cae31d86388e53 0x28c079472d8c5a 0x1c7430b472f81be 0x83a398c4b50a3a)) (q (w 0x158c3944733813a 0x1b9423986da8e6b 0x94427e47378dc2 0x1cee31885ce8e73) (w 0x135239ec50d0a71 0x13da30fc5830c3e 0x189c2db473f8ac6 0x1d0e2c185b28e83)))) (q (q (q (w 0x14da3a2c73b0b69 0xa8c2a247478a1a 0x1d2e31d85cc8e93 0x8b23a6c71b0b99) (w 0x1324105474f8b7e 0x18ec30a420b8426 0x17c23a8c6050427 0x66417e85af0bea)) (q (w 0x29c0fe82208ea7 0x1d5e05380148eab 0x16c60cc857b0b61 0xff23acc35b06dd) (w 0xf3c1b7475b89a6 0xf1c1e6830a8ebb 0x6ae0d581a28ebf 0x523b0c6310b69))) (q (q (w 0x14f2343c6870d76 0x68a35dc3d108f2 0x1d2c31c42af855e 0x1d8e3a282c28e97) (w 0x17ec3b2c63b0c09 0x1da628385448ecf 0x10523b5c4e10489 0x16bc0cc47678ece)) (q (w 0x84e10986388b5f 0x8ca3b6c2eb0d85 0x1b542df84ef0546 0x9742d985610b06) (w 0x1a6c102809d041e 0xafa12ec1ed0d3e 0xa8c118876f8e9a 0x7442b086d509de))))) (q (q (q (q (w 0x9ec12e825102f6 0x5416f86c709ca 0x138c08b81ed011a 0xf141d486590da6) (w 0xdc418b830b078e 0x1b340ab812b06de 0x97611e869f0166 0x1b5429085630da5)) (q (w 0x8ac11882a30996 0x160c2bf85bf0c66 0x9cc10785b30b6e 0xecc36384e903de) (w 0x19641b6869b0812 0x2ac01780af005a 0x97404a8087002a 0xdf4059823d0d3e))) (q (q (w 0x13f41ad81570256 0x1d04319425d89ee 0xa04290820f0aff 0x1d06273809d0782) (w 0x8b2393c75f0e4d 0x16fc336875f8542 0x16cc36a858307ca 0x1d0410784cb0a02)) (q (w 0x18ca2dfc28103de 0x15fc29047418c4e 0x13fc3b8c20b0aff 0x8d434584e3026e) (w 0xa042df869f049e 0x1d5a2dfc4e502ae 0x2542df869b015e 0x1b4c20283710d8e)))) (q (q (q (w 0xc2c1e5831d062e 0x196427e83b3074a 0x4ac366835b0e4e 0x16fe1e085be8eaf) (w 0x4dc0f187630415 0x62c0dc81a28ec7 0x1d8c345816b031a 0x144429586cf04e6)) (q (w 0x1b1c2df86d30ad2 0xc2c16c83190636 0x22434d84e30756 0x2540178015014e) (w 0x45c3ab836f06da 0x13dc12e87270cb2 0xbcc360835b09fa 0x13c09582cf0d9a))) (q (q (w 0x45e20e841f0836 0x45a12ec3c10a41 0x45e1cf83990eda 0x1484116871b0c59) (w 0x14ae28082a309de 0x8b22dfc2a30459 0x1d5e27782a30ede 0xafc39dc73b0c5d)) (q (w 0x168431385d08edf 0x1dd628b84e28ee7 0x5208bc38f022d 0xdbc1be802f010e) (w 0xd6c1d483ab06da 0xbcc1ad87268eef 0x1c9e027812b059e 0x170a2acc50d0ab1)))))) (q (q (q (q (q (w 0x15ca2e1c63f0c4e 0x42d587798c4a 0x10240da84888ef7 0xa2c0d1477d880a) (w 0x1dfe31385a08517 0x17ba145c2850515 0x1de617e80010ef2 0x8323c0c2df0ef9)) (q (w 0x18bc28f478383de 0x1e1e0fc82228f0b 0xec22c1c5830e9d 0x16fa071c0e30792) (w 0x134c11643b189de 0x1e260f7822c8e9f 0xa3c0d1478b89de 0x15ec2bc4287850e))) (q (q (w 0x15ee0fe80928af3 0x88415681b30345 0x1e360fc870d0446 0x60a3c7c1ff09c5) (w 0x1e2a3c8c43b026e 0x143c271478b8546 0x4dc21e83fc8f27 0x1a9423186a88f2b)) (q (w 0x1e663b785208f2f 0x83c3a2c745057d 0x1e760f182c08f37 0x6360e5818d02f5) (w 0x147a3cfc5150345 0x139c16187a18e76 0x11a428f47a384ea 0x1e162be87848f4b)))) (q (q (q (w 0x23d3c4b30a3d 0x40a2b9c5750ae6 0x118c367410381c2 0xa8c3ce45758d8e) (w 0x1a2c34f86cf023e 0x1dd61b087748f3b 0x1ea6329805d0cb1 0x16923d5c1f9043d)) (q (w 0x16042e445a58b02 0x1eb60b581a28b93 0x6622c0c5810b79 0x9343c345bd8ef6) (w 0x16ae2d581988ef7 0xbf23c3c4cf07f1 0xa0c0d145ef8bde 0x1cec29242838512))) (q (q (w 0x186630d86188f5f 0x1ec62b185670e09 0x1ec438585690e0d 0x1e460f187908f63) (w 0x8823d9c02d0441 0xd3432441b38366 0x9343d547b5868e 0x17402d86468f6f)) (q (w 0x1ee6126870c80b7 0x8ca3ddc481080d 0x15123dec4ef016e 0x16fe2df87bf89a2) (w 0x15b62b7856d0001 0xb0a2b7c2ab0f79 0x186c2d147bd8b9e 0x1e7e22f879e8b47))))) (q (q (q (q (w 0x156a2c5c6270b15 0x4ac0c647c18a1a 0x8cc266822a831b 0x8ce0f782308457) (w 0x1f0e04a83b306dd 0xdbc18b83c50615 0xb3c179835b06e2 0x1ce620d87388f8b)) (q (w 0x1e623e3c2df0811 0x14043ab82a30992 0x139c13a851e8f93 0xbce16782f28f97) (w 0x83c3e6c4d10a41 0x15f62be85b50c5e 0x15840f682990f35 0x18be1ae851309c6))) (q (q (w 0x1f3e336805d0cd5 0x1f461af820109c5 0x16723e9c2b10ac1 0x1d1410647d58c76) (w 0x1f5e231851c8e8b 0x138a3ecc35b06f9 0x1f4a130c26304c2 0x78416142638a2a)) (q (w 0xa4c0ce82968fa7 0xb043a6822a8527 0x1d3620d84f6852f 0x1b643edc39b0d89) (w 0x13e612684f88fbb 0x10243efc319080d 0x1f8e16a83748fc3 0x1b123f2c1170df9)))) (q (q (q (w 0x1fa637487e78726 0x1b623f5c11705d6 0x274050865d0e4e 0xdc23f6c1170dea) (w 0x45416147ef86b6 0x189c32e85d104f6 0x61c36c85a10e4e 0x1b1402e843f0736)) (q (w 0x1fac0f186f502ae 0x158c37d85670dee 0x16863a687e5022e 0x1a423f5c1170fd1) (w 0x1ce608b85a10e72 0x1a428f84610371 0x158418581a309fe 0xf94325862f04c6))) (q (q (w 0xb0c339829903ca 0xa4c08a810d057e 0x6340c587270cba 0x18cc1cd84fd0db2) (w 0x16dc31886270b9e 0x7bc3f6820f0b6a 0x1ce434e84e704ea 0x106c02782cf0256)) (q (w 0x159c37b841f083a 0x5ac2b186fb0dea 0x1684348816f0d46 0x1f943f586c505d6) (w 0xfea0b7c1170e9a 0x6e6108818b89a6 0x12da131c48f0a81 0x189c31f42138426))))))) (q (q (q (q (q (q (w 0x110c1f984248527 0x134e3a085fe883b 0x1ecc3db45a18a3e 0xd8c1bf45b583f2) (w 0x16432445b78182 0x55410f462f80ba 0x912393c19d03f6 0x12ba39cc04d009e)) (q (w 0x12643a947418672 0xfcc211474d892e 0x1f9626784108f67 0x18e22ffc6270bfd) (w 0xa4c30446398e86 0x182e30d860a8527 0x147a302c7d50c09 0x106c122474388c6))) (q (q (w 0x186c30047d586fe 0x186e22184fc8c03 0x14da070c0e104c9 0x123c36e47eb88e6) (w 0x7340d546dd8dc2 0x15e62bc80008357 0xaea3f6c073020d 0xad415742bb84ae)) (q (w 0x1fc60a88222855f 0x7e438681d10489 0x1fd61f884128fe7 0xaee38687f30575) (w 0x91a0d9c1b30445 0x19323fbc1570532 0x138a3fcc1e303c2 0x17642eb47fb84b6)))) (q (q (q (w 0x1ff61a584b88baf 0x8843f9878d0575 0x140429042bb83f2 0x10402380788f1b) (w 0x20061c986d08fff 0x1082304c6270c11 0x17642ca462787e6 0x1574251879e8b2b)) (q (w 0x9ec32c45d98abe 0x4b410248038da6 0x117e22f8518840b 0xbd2256c45b0959) (w 0xb4c1fa42f5859e 0xd96168836485a7 0xb8a170c2cd05c1 0x4ac0bd42e3859a))) (q (q (w 0x5f6095817c82f7 0x121a1fac45b095d 0x1164244448788b2 0x116622c848a8913) (w 0x54a0aac12902a9 0x4a40d541538252 0x116e22d87408357 0x11ba238c45308e1)) (q (w 0x114c236446f88a6 0x49e093816688db 0xb5a0b3c2c705d1 0x49409f42c5858a) (w 0x4960928140827f 0x1c820a0c24d0b69 0x13bc3a442c789da 0xba6274879485af))))) (q (q (q (q (w 0x1c8a0d0c1a10e4d 0xc243bb448b8612 0x146622a874c895f 0x22bbc5770001) (w 0x169c0cc40018ae2 0x169e2d481988ae3 0xbf20ccc5ad0331 0x17b417e45a98bd6)) (q (w 0x16d62f882fc8b5b 0x135217ec5f305f9 0x188c26a45eb8c42 0x164631d859089ab) (w 0x16322f5c6310bd5 0x17e42c9458d8bf2 0x15c631485708b27 0x22d4c6290b51))) (q (q (w 0x18ac2d340018c56 0x16b631585ac8b4f 0x17922eec6250bb9 0x184c0cc45e58c4a) (w 0x177e2fa85de8333 0x15da2f3c5f50bcd 0x17d42da45778bea 0x16162e585848b6b)) (q (w 0x52182c3050029 0xb3400a42d185a2 0xb3e1678014859b 0x52180c3010029) (w 0x1a2400a43098612 0x17b635780148b97 0x522f8c6b30029 0x1ae400a45f38d6a)))) (q (q (q (w 0x5632b80148beb 0xc2a009c0130615 0x2418545f98cee 0x3e007830a8013) (w 0xb4a185c6850bf1 0x19d42e542d3825e 0x17b633d85ec8b97 0x17ca2f8c67d0be1)) (q (w 0x1a0c2fa45f38cfe 0x5632880148beb 0x6e2245c3030915 0x1d6c10641b9826e) (w 0x9d433345f9826e 0x7c42de461384e6 0x940aa41f383e6 0x17e20aac2230366))) (q (q (w 0x17e627487610bfa 0x16042ff818b0419 0x118c28f86370c66 0x62e27381370876) (w 0x14e22ffc4e50e85 0x882243c487036e 0x136c28a81b3052a 0x188615782428a2b)) (q (w 0x188e0f284630ff9 0x114c0d483110ea5 0x14d2312c3fb07fa 0xa8434f4487890e) (w 0xc6424346298cda 0x18041fd448786da 0x62c10684cf0b72 0x118c09b84e90876)))))) (q (q (q (q (q (w 0x1b420c5c18b09a2 0xb410f462b873e 0xb120d0c1a103f6 0x16a409c821f8bb6) (w 0xd1c1a183fb07f2 0x133c28183bb077a 0x18642ff85250972 0x173c2e985fd0e3a)) (q (w 0x118c272843b0586 0xd543bc43bb83c6 0x47c1dd45db86ae 0x56c0b085bc8777) (w 0x18c6286855c82b7 0x6860fd81a10441 0x16ba2b9c0b50ae5 0xf5c3b44633826a))) (q (q (w 0xd0c1a282fc8c77 0x195e26c837e8ca3 0x38233ac15f0fe9 0x78c16140e183f6) (w 0xf7c1b080e28cef 0x2fc04940e38a1e 0x28c06f81fd06c6 0x16d430884708127)) (q (w 0x2d40fb822e81bf 0x19fe01882e288e3 0x1522342c15f0829 0xdba344c2ab07b6) (w 0x1ace1e786af815a 0x15da35ac0af06dd 0xe843154097812e 0xfc424784108d73)))) (q (q (q (w 0x2e605c85728e47 0x1c922b9c0b7045d 0x118c1fc47258e56 0x1d0628085fe8e4f) (w 0x148222bc4570a39 0x183c237451d8a0a 0x11ba2d4c4530b52 0x15942ac446f8352)) (q (w 0x115e22984568e87 0x14723a4c1a70a49 0xec20a474d84da 0x7040dd87f48077) (w 0xe601c803a8377 0xdca01dc3f107f1 0xa7415f41c186b6 0x1dde3c3851e8ed3))) (q (q (w 0x6123bcc0310599 0x6a43a44787803a 0x4e402b81888e93 0x1de609487788f2b) (w 0x1fd617283d50701 0xf4a3fec5090a85 0xd02402c371062e 0x1d41a7849d05d6)) (q (w 0x1844236434187c6 0x9b43b4446d8b6a 0x7640ee85ae8b6b 0x127c0ba84228c23) (w 0x2400785f28ed3 0x61a375c6eb0026 0xa7c3b9c2c10ee6 0x175c15f415982b2))))) (q (q (q (q (w 0x15242658546900f 0x1526160874b0a8f 0x151a308c5770c21 0x202627786750526) (w 0x1734392c71b0e49 0x203627886749017 0x612302c605030d 0x134c1fc480f82be)) (q (w 0x19d4195841489a7 0x57c27883f10862 0x7dc15485bc8657 0x2dc3af822b03ea) (w 0x60c0d483fa83ef 0x1d7c0fb84c9026a 0x181c2e485a50bfa 0xb941c041358c1a))) (q (q (w 0xaa62f385ae83ef 0x179e2b785c30e25 0x502000c0d70001 0x12bc167845f04b6) (w 0xdec27180c90182 0xd6c2b4856706fa 0x50612681f909f6 0xeac22f825b0341)) (q (w 0x159c22382d309c6 0x13ec1ad84fd0ad2 0xdc418b82e28343 0x1405384af86de) (w 0xf4c090807a8ceb 0x1c4e1838075069e 0xa8c3afc76f0f19 0x200c2b386d50edf)))) (q (q (q (w 0x2422383c709ee 0x146c272871305ea 0x14da389c3b30d9a 0x12fc0d1828b0a22) (w 0xd3c03e81e903ce 0x15a43e284f700ea 0xc5c01587130da6 0x17b4057836f06e2)) (q (w 0xdec02686750196 0x19ec363835b06fa 0x18420f3c69f0d9a 0x17242da82c108e2) (w 0x13bc38886430bae 0xb4c0a041e98546 0x93427e81a1088e 0x6fc037414183f2))) (q (q (w 0x17a407c82c10b0a 0x1c6c0b385930b9a 0x8ac20a832b0b8e 0xfc4278815f026a) (w 0x13dc21584470d92 0x19e40f486d50ace 0x3da037c6ad0d96 0x59c2c985e30002)) (q (w 0x8ac20a832b0b8e 0xfc4278815f026a 0x1ea421584470d92 0x1b4c2b486b309ee) (w 0x5fc3e7862900de 0x19e402c805300ae 0x1a7c1ad86ad0d96 0x9ac154400180ba)))))))) (q (q (q (q (q (q (q (w 0xb0415f816703ba 0x1c6c30585cd082a 0x8ac24b84990b8a 0x1b241f8815f1012) (w 0x13dc3d4842b088e 0x7a436985690d66 0xf9436a84ef0546 0x1a7c0f383d50002)) (q (w 0x34c360835b0282 0x19ec36686ad0732 0x18bc36386790d96 0x14402e805700a6) (w 0x32a000c6b902fe 0x19d41be837b009a 0x155c271405986b6 0x4d600482e280df))) (q (q (w 0xdbc11283170cfd 0xdc418b81348343 0x9ec3cc413586de 0x1e8415f41bf8782) (w 0x5660ec81588553 0xf5e1ec83d70bdd 0x12fe24e876d084d 0x150a29bc5830b39)) (q (w 0xf94337458389de 0xf9436a45858dce 0x1cac2df45b58c52 0x19b22dfc4ef0e36) (w 0x13da2f4c6d507ca 0x19fe2b38611888e 0x13da389c6d50d92 0x14040df476d8ace)))) (q (q (q (w 0x1e66369865909ca 0x13dc09a8569015a 0x19b422383df07c6 0x1e861ad86cd0d92) (w 0x13c40af86050829 0x1e62302c43107e2 0xa8c09a87c5078e 0x1814364871305d6)) (q (w 0x9c0f3864903c2 0x17b405783710eb2 0xdec02c80c505ca 0xd6c33a86c706fa) (w 0x1b3433d81410d3e 0x163406a41e782fe 0x8ac04a87998b8e 0xf8405b815f026a))) (q (q (w 0x16d42f4871307ba 0x1a7c1ad86cd0daa 0x2d409c85bc8e27 0x3540c2826b0066) (w 0x167432c85ed057e 0x2bc0ee85cd0b0e 0x1dcc2df8095015a 0x10c40af813502b2)) (q (w 0x19b43d083df07c6 0x1ab436586790d8e 0xa8c1ea835b0cea 0x50434f81e70e26) (w 0xce0bf86cd0cf6 0x1acc07b80e90cb1 0x1b4c2c982bf01aa 0x179c2e385cd0b0e))))) (q (q (q (q (w 0x2dc151856f0b7e 0xdb400b82e2816b 0x1b4c18183a503d2 0x13dc25f856907d6) (w 0x57c0ae86c9088e 0xcc07a80b502ae 0x79c1ea87130a7e 0x1b041ad81410d3e)) (q (w 0x1b2c33d86cd0d5a 0x41cc839f0cf2 0x1d1a000c6b902fe 0x1de41b840178ac6) (w 0x3242f680af0ef6 0x13f433a84510faa 0xce12681f906b6 0x18c205ac0af0ef5))) (q (q (w 0xce42b040e98ac6 0x6841e384db026a 0x1b4c1dd82671006 0x1b3436586c701d2) (w 0xd6c1b8837b0d5a 0xccc1a940e98eb2 0x40407d807a8283 0x604264875a8203)) (q (w 0x1c6c2fe822b045e 0xa8c3ce85cd0b9e 0x40407486d509de 0xb5416d802b0282) (w 0x31416780af06e2 0x19ec1be805906f6 0x19d436386cf0876 0x5fc019869f06b6)))) (q (q (q (w 0x12d2028c62f00a2 0x16bc328833108ca 0xc342bb857905fa 0x71406d80d901ae) (w 0x3e407b822b001e 0x1c6c30c87a90bda 0x174c05680af0b22 0xf8416081350b9a)) (q (w 0x1b542da85e907ba 0x1b3436586790d8e 0x1a7c1ad86750d5a 0x202c3ce40d787aa) (w 0xf5406b84ef0546 0x15c02980d300a2 0x1b1c367843b03c6 0xe6436080330d3e))) (q (q (w 0xeea028c39f02fe 0x1f141e386d31006 0x1b243ac82eb026a 0xb941678605015e) (w 0xdf402c837b018a 0x1b3433d86cb0d8e 0xd6c33a81e30d5a 0x162c06a40578d3e)) (q (w 0x2dc09a85d1012a 0x17a41ee83e10582 0xd6c36686d50b6a 0x142431940598d3e) (w 0xb5c3ca81890aee 0x1c6c395877f08e2 0x1dcc2e685d102ba 0x16427782a30f3a)))))) (q (q (q (q (q (w 0x1440ac805707aa 0xcc0f1843b0d3e 0x1b3c33c86cb0d5a 0xe641cf86c10d8e) (w 0x635c817f0002 0xdfa019c4db0445 0x47c000405185e2 0x15e27886848003)) (q (w 0x8ba02cc3990dc1 0x35e2e680d38e36 0xb3a06cc4ef0e49 0x1ebc16140db814e) (w 0x362074c27908d2 0x5ea06cc5870546 0x406212842103a6 0xb020a0c45d05a5))) (q (q (w 0x57c14b41598b9a 0x6060af877282bb 0x117a0d0c0b702b9 0xd8c16841c58752) (w 0x11e41e5872883cf 0x2b4141822083d3 0xbf61cf86c285a7 0xa9c2a440018002)) (q (w 0x19c21ddc3db0663 0xa84117445d816e 0xc641714465816e 0xf601e816688e3) (w 0x6fc2e684d101a5 0x34e05b82a1021a 0x59e05b82a101f1 0x13c414f81630459)))) (q (q (q (w 0x2e40b28230845b 0x15be2d785ab0aee 0xc9619383250821 0x86040802100fd) (w 0x8aa03fc3dd06f5 0x15ba193c0b70542 0x5bc211456f89e2 0x1b20b7c53f0842)) (q (w 0x6bc014831f01e2 0x14d2036c07b0102 0x134c29240f188e6 0x6be274827508c6) (w 0xbd218fc56909f5 0xdfc269c37d066e 0x123c2a3457986c6 0x11dc0a784068b27))) (q (q (w 0x108408b84228b6b 0x171e1f984068b7f 0x18ce22183f30809 0x194603981cb00f1) (w 0x16fa338c35b06fd 0x98a342c44307e6 0x1394393426389da 0xd6c1b6471387e2)) (q (w 0x1c9e0e5817c8e4b 0x19c23a3c0a90fe1 0x10b41fd475b8192 0x1d24161477387e2) (w 0xfcc271474984f2 0x62e13a818a8eff 0x1e561b6802f06dd 0x18b415e87a70a85))))) (q (q (q (q (w 0x17ac30f85cf0c7a 0xb2c16481ef04ea 0x157a164c2a30a02 0x1ab2165c4a107ce) (w 0x180a2f5c6b7073e 0xcdc1bf461f8b02 0x7bc2b9479d86fa 0xdbc18b83708ae7)) (q (w 0x1e9e402836e8f43 0xdf23d4c2eb0e31 0x35c15f47af87c2 0x7860f082c081af) (w 0x13da3e2c5d70c05 0xaac2b947cf8886 0xdec026837c8557 0x3141768380900b))) (q (q (w 0x202e1ad88049013 0xdfa408c2e10811 0x1c5425a48138096 0x139c16443f987f2) (w 0x7bc151822e8593 0x205622584f68e2b 0x205e30685c90761 0x20660f784e7041d)) (q (w 0xafa40dc4a10abd 0xd7c1b7481d821e 0xb2627782c8903f 0x12223d2c2790f49) (w 0xd844024821836e 0x209622484fc9047 0x12da413c38f0001 0x9d4292482983c6)))) (q (q (q (w 0x20b608d82be9057 0x922417c2f506f5 0xd841be48318532 0x20d62b184fa9067) (w 0xfaa41bc30307d5 0xadc12448398aa2 0x20f613a82be9077 0x79a070c2b101c1)) (q (w 0x79e1c0837d05e2 0x88a41fc03102a5 0x21060fc824d015a 0x210e1af80a70af5) (w 0x68a422c2af0f81 0x14e429a81b704ae 0x7ce0f9820e908f 0x97203fc36100fd))) (q (q (w 0xb5a12ec5010502 0xe7c33c4849898e 0x3b403e46798d02 0x93427e40818102) (w 0x1a060ba87b281db 0x1eea3d9c15105c1 0x944412484b829e 0x213622684fc904b)) (q (w 0xbca427c31905c1 0x214e21188518672 0x13f242ac49b02dd 0x2543f14857849e) (w 0x215622388548fc7 0x216616a809506e1 0x14f242dc03105c1 0xf3c3ac485d88f6))))))) (q (q (q (q (q (q (w 0x2186149826290bf 0x122a3d7c35b0f5d 0x13bc344448b878a 0x1c8e21687228d13) (w 0x1452311c4390c45 0x43c0b345158a1a 0x15e6005857882cf 0x37a12ec4e704b9)) (q (w 0x46c0df40df88a6 0xeee08983ba837f 0x1dda0dcc4e90371 0x77c074477789ca) (w 0x2036218880c81d3 0x19d2391c4ed0e45 0x13a41fe467586be 0x25a431c3f1026e))) (q (q (w 0x16f204bc6790136 0x6f412a80850072 0x8c40c18211041a 0x17242d285810f12) (w 0x19e40af84f103de 0x60c0d3820c8137 0x7bc2d285810136 0x14dc0c1409b82be)) (q (w 0x13c421881bb038e 0x15da0d3c80d02be 0x8c400f8039010a 0x17f438d821107fa) (w 0x13a42cf859d0ec2 0x13c41f885eb03de 0x19e40af8431026e 0x26c00c8210803f)))) (q (q (q (w 0x26e2f581ef0b02 0xb14281835709a9 0xc44259846f0aee 0xfec312801b05ee) (w 0xdc04d860307fa 0x183c00f81850306 0x13a42d785710bbe 0x10c420a832b0bd6)) (q (w 0x69c1f884f102be 0x203422a813703de 0xd6426a401b8cf2 0x176c26a401f8a16) (w 0x16a42ee8505058a 0x69e33c83110bde 0x13542b68355043d 0x6c0d3850b003e))) (q (q (w 0xbdc18884b30352 0x26c30183fd07f6 0x115419585eb09d2 0x61401b8183101a) (w 0x13c40af8431082a 0x61200dc67907e2 0x14f200fc16100a6 0x15a440a40378632)) (q (w 0x84430f83fc80a7 0x1d3c209409b89d2 0xc420082e282c3 0x69e28684e28307) (w 0x49206dc0af01b5 0x152c2714125834a 0xd341a486ce834b 0x71e2b185588377))))) (q (q (q (q (w 0x151a0dcc5fd0371 0x15a427b42138426 0x95633c8518843f 0x15da0adc67902b5) (w 0x19e42d742f78cf2 0xcae33c85b08623 0x15c21a4c6790b55 0x19e42d3434d8cf2)) (q (w 0x66633c819886ab 0x2e21abc6790ea5 0x19e42b740b98cf2 0x7ce33c81f286b3) (w 0x1a2a1fec2a71039 0x13343df4401873e 0x11be2268856882b 0x131c20a81130f35))) (q (q (w 0x135615383db0a8a 0xe3c3ae835b0dd9 0xe8438486e30cca 0xf6c38880a1013a) (w 0x142e26a8095054e 0x197a28cc7590d85 0x146229bc65508de 0x1b4c29b86c1079e)) (q (w 0x66409d81330802 0x3e406e81c90b1e 0xe7c067857301ee 0x28404c809d071e) (w 0x115408983db054e 0x17342c8871b012a 0x1c442a38113057e 0xf6c2a285090c76)))) (q (q (q (w 0x1d1428584d5054e 0x151426384150226 0x215a06ec2a707b6 0x2843cd40f78892) (w 0xecc3af86aa81f3 0x1a8432a836f0eba 0x1e6c04a80a1013a 0x11242df84dd10ae)) (q (w 0x7261cf86c88333 0x13b427786b90332 0x151c24680dd098a 0xa9c08983db082a) (w 0x11561cf86c68333 0x7243428401026e 0x13b435c81990e8a 0x105424680dd098a))) (q (q (w 0x44c1ed82a70a8e 0x666403864281bb 0x37608982a701ba 0x4fe09f82f70b31) (w 0x17d21edc347096d 0x1bd40098009001e 0xd8c060837c896f 0xde18b8036898b)) (q (w 0x14d2108c1370421 0xe6c37144d589b6 0x4ac3d645098746 0x83c00e813e8a17) (w 0x67c148413f841a 0x92c3d545198336 0x5c417884248a6f 0x108c02784208adb)))))) (q (q (q (q (q (w 0x15c60af87888adf 0x15ce0af80b70455 0x20ba2bbc5010e41 0x105a2c7c80b06b6) (w 0x11a41ab41f783ee 0x101c41f840488d3 0x16663b5837c8b23 0x169e37a839f0d99)) (q (w 0x204a2d4c05d0311 0x13c17a45ab809e 0x8bc042813e8b5f 0x5940f78571041e) (w 0x9d43c587a50bfe 0x16042e4850109ce 0x15dc31e871d0c86 0x13a410640858546))) (q (q (w 0xa8c0c0413f826e 0x21627680848b63 0xd62024c04905e9 0x2e41a443598132) (w 0xf6424b85408173 0x16f614e87fc892f 0xbca2edc24b0e19 0x140413145dd809a)) (q (w 0x17be08f883c8bbf 0x183e152829d0621 0x123c312c7e5058d 0x199626784128c77) (w 0x82a33cc48f04c6 0x82a350c13704e6 0x1092366c2710276 0x643c346f582f2)))) (q (q (q (w 0x4cc138820a8033 0x125624a85468e13 0x1c86096812b0481 0x4ce099827d0415) (w 0x54a13ec15f082d 0x169c0d144818902 0x1d3e2d387808347 0xa0a143c5a7050d)) (q (w 0x169c3be42838b4e 0x6ae2d381aa8ea7 0xa2a157c5a7055d 0x169c15d428b8b4e) (w 0x18862d386208577 0x3a004c5a70011 0x169c009400f8b4e 0x4d62d381348027))) (q (q (w 0x211a169c5a705a5 0x169c422477d8b4e 0x142e2d3850a8f03 0x169e00480130b95) (w 0x8323c3c2b90345 0x9ec329478989a2 0x286050869c8f17 0x88a3c4c7890a41)) (q (w 0x14da3d2c12d0252 0xab40d145378292 0x3c00a47ad8566 0x169a3dfc0090026) (w 0x9940d145a7801e 0x2f406185f48fcb 0x1eb408181a2900f 0x203642984248207))))) (q (q (q (q (w 0x3ca409c45b0845 0x158c39e406b80d6 0x1cf60a287ba81e7 0x3823ddc49f0845) (w 0xb82070c1a30f3e 0x175c30e4815862e 0x20762e0822e8c3b 0x1024203802f109d)) (q (w 0x8bc2688542905f 0x124c0b18412845f 0x119e23384688927 0x1d4a234c4ab0ac1) (w 0x7ec0d144ab85c2 0x20f639c82ce83f7 0x9220d8c1b10911 0xa4c2c9483f8566))) (q (q (w 0x7fc3dd81a28527 0x21163d6824909be 0x14342ad833d0c61 0x211e42881008c63) (w 0x120620284810811 0x108a429c04b0849 0x204c2124857894e 0x2400785ec9027)) (q (w 0x142c42b48658026 0x11ec0d1450b8346 0x13060e584c088f7 0xa1c14784a30f01) (w 0x128e0e984c0851f 0xafc260c74b0829 0x19723abc2a30eae 0xa7412a4781822a)))) (q (q (q (w 0x1e1a12ac5450a82 0x1da40d1429d8562 0x216a158c4d70a22 0x135c2028407006e) (w 0x112c23985690fd6 0x151622085c68a83 0x14d2256c4ad0f81 0x12b21e8c47f07a2)) (q (w 0x95c14844ad8c62 0x171e0ba883e8523 0x1d8a170c2e10901 0x13043cd4481822a) (w 0x2441d683648983 0x7fc3c782650123 0xeb6218886284cb 0x15da318c4ef0e29))) (q (q (w 0x13c42b8457789da 0x9f6278827c8ae3 0x38224bc4ed092d 0x139c41540e18506) (w 0x1e1e27287d68e2b 0xa3a249c4f10925 0x114c233428f8aca 0xaee3d282ba88a7)) (q (w 0x19e207cc4eb01f1 0x4dc00d446789da 0x95627682548037 0xf3c11084e106dd) (w 0x1c0a146c28d015a 0x11ea275c43f086e 0xa1c29c853d0a22 0x11ee26d8248850f))))))))) (q (q (q (q (q (q (q (q (w 0x40e3d687ed0205 0x11a2260c4c1057d 0x5ba1f3c3e70572 0x11a61f98443094a) (w 0x90a29ec5690c21 0x2cc318467989be 0x82c09e81f28e07 0x6e20f9c4e90d9a)) (q (w 0xd409341b98ec2 0x9c40e183550b36 0xe3c3f3403584d2 0xf141e585a6824f) (w 0x2941af875c8387 0x1f1c016837484d3 0x4ac122427185be 0x7340d1412d825a))) (q (q (w 0xfcc0a587c6839b 0x9ac13b83108b37 0x169e18982e28623 0x83a366c2a70981) (w 0xe5440041f183e2 0x84627482108f1f 0xb32224c44904a5 0xb64185800f0026)) (q (w 0x7bc232430b85be 0x1f0614786ba88cb 0xb8c015802700f5 0x78c0f286468057) (w 0x191c3fc86948c8f 0xace159847a8c8f 0x82a34ac07100f5 0x9223ebc5f90fc6)))) (q (q (q (w 0xd7427147e38402 0x187e30f820a8fcf 0x1fae1e283cb096d 0x1b223f6c0870161) (w 0x13ae27586cf086a 0xa8c35188070491 0x25c18847f98532 0x5e40618248812f)) (q (w 0x100e20182248623 0x20060a882df0815 0x1b2a3dec5f90f79 0x91a415c6f3073e) (w 0x2bc3f848578b5e 0x218e1ad837a90b7 0x166414c83d50a8d 0x12743134599848e))) (q (q (w 0x219e0f183ba8c4f 0x9121edc43f07b5 0xf8c17a443f83f2 0x5ea434c37d06fe) (w 0x5ee2118421009e 0x1b42155c4ef0555 0x1424360486b8a12 0x21b611e84228a13)) (q (w 0x191608e810f0c89 0xea437c04f0491 0xe74435403b8bfa 0xc06545fd86ce) (w 0x148c263852490d7 0x32406082cc898f 0xfcc22184208a47 0x21ce27087a090e3))))) (q (q (q (q (w 0x3ae07582590529 0x96616782d106f5 0x102214ac27301b9 0x62c37242d18886) (w 0x21de13a80dc90eb 0x114a43cc0dd0cdd 0x1f4a229c5050a06 0x43474505823a)) (q (w 0x4ac09784248fa7 0x4ac006880c90f7 0x4a4203480d825e 0xa843cd487d825e) (w 0x594173841690ff 0xbd41c1416589e2 0x15742af84d90942 0x4bc09487e085cf))) (q (q (w 0x105e1cf867a825f 0x10421ddc48f0775 0x1a0a01ec413007a 0x31c0814413882e) (w 0x7bc13a80d68207 0x1f861f28258882f 0x220625b839f10c9 0x104c1848301060a)) (q (w 0x10840e983f48603 0x179401e41d3884a 0x220e0fc84e28613 0x4a1c8c3910d0d) (w 0xfcc17584e3075e 0x210c1af8260910b 0x144e28987e6910f 0x1f9e2e7871d098d)))) (q (q (q (w 0x131c39dc73b0ced 0xdc2444c27b022a 0x89c0c1c7a10306 0x1e2638e87889117) (w 0x1d8438e87cd027d 0x1e263b08788827f 0x1f3636a839f0df9 0x189a446c39f0da9)) (q (w 0x57c119488f85d6 0x224623a84048467 0xf7c41948938896 0x83426885fe912b) (w 0x180c30085810c6a 0x83627384630ee6 0xd6c018802d06e1 0xe9419b830a805b))) (q (q (w 0x17fe1ad81e706fe 0x18d6210833d06f5 0xe0619c833d0701 0x402407c05d101d) (w 0xf1c004410190a6 0x3f40414853879a 0xfc404d40fd80fa 0x9ec08c82c2912f)) (q (w 0x225e09b88968233 0xc2a168c3f305a1 0xf1c1b7489987be 0xeb40af87669137) (w 0xdba3b3c43107e2 0x1e6a44ec35f014e 0x227e0f78115013a 0x228613d84e70546)))))) (q (q (q (q (q (w 0x782451c8350df5 0x8ec2af41118222 0xbfc18383d283c3 0x188c30e81108abf) (w 0x2296153875e8223 0x16b41eb850704c5 0xd22131c5e30bca 0xe7c34d43098612)) (q (w 0xf5e1f180ca8693 0x79c06280bf04b1 0x141e00180b084b3 0x5862e4860902c1) (w 0x1a722d6c0c704a5 0xbc43ad43498692 0x9f6172827c8bcb 0x150c32181610c7d))) (q (q (w 0x98c01e416189de 0x18263b2872b04c7 0x1084211804f0319 0xdf41d584e2831b) (w 0x138a044c0870112 0xdc41d485ff011a 0xfcc1ad808906de 0x1fc41182f48113)) (q (w 0x160e1518582811b 0x123c3b2872b0c49 0x14ec25d85388bff 0x18fe17f88368c4b) (w 0x128625083e10e85 0x40a34dc441111d 0x11142b641038242 0x304122412187e6)))) (q (q (q (w 0xec30b456d8402 0x1394217862308c6 0x12d63a884b48077 0x202c3ec8087059d) (w 0x18fc171461790c6 0x141e00585068d3b 0x119e2c987f708cd 0x7a20e0c2df0381)) (q (w 0x7542ac41e98aca 0x1d0e286855d0efa 0xd6c3ca86170eb1 0x1df60ea83f48ea3) (w 0x1cf61f984450e79 0x108c0ca84bb0361 0x95c0d681cc832b 0xb6c0318320835b))) (q (q (w 0x88411e857a80c7 0x75412441b183f2 0x10920e6c1750d02 0xd8c00583f310a2) (w 0x95c11c822083ab 0x213c203423983f2 0x99438682190812 0xd7c26c800507e6)) (q (w 0x108a047c08f06c6 0x22c047823903aa 0x304179408f87e6 0x108c124833903ab) (w 0x138c12f800b084a 0x8661f981f9011e 0x21c386821d105d 0x97c10c81b1014e))))) (q (q (q (q (w 0x23c271826104b6 0x20ba047c1f907e6 0x101c0db8225014e 0xfcc0ba81a3029e) (w 0x6c6047801103f2 0x155420384770ef9 0x91427181a3043a 0x21c04581cd0492)) (q (w 0xce4047801103f2 0xfcc0d88423084a 0x101c0db82248117 0xe1437641b7829e) (w 0x8661c686e30df2 0x6dc0d181d50399 0x109421183390116 0x2c008808f0362))) (q (q (w 0x1fc2008c1f907e6 0x1fea045c151105e 0xc1c11281a306ca 0x101c179882f08ee) (w 0x1012047c00302a2 0x11cc1588625102a 0xbbc0e683f50516 0x5e42128423009a)) (q (w 0x6c61f9884b03f2 0x6c42f883890be5 0xbcc21241b18022 0xa2c0ba86810952) (w 0xc0a8882f044a 0x6c60fc83f30362 0x89424482850345 0x101c41782dd036e)))) (q (q (q (w 0xb3c0a8808f0812 0x1084340812b02f2 0x440fc83f30846 0x24414587e4811f) (w 0x69c28684a7055e 0x7e41f9884b0362 0x1ecc2034091811e 0xd9418184890ea6)) (q (w 0x7e41f9879f09c6 0x23c24d80910022 0x53c41781b68123 0x8620d3c1f907e6) (w 0x109439c81b1849a 0x7560fc83f302f2 0x12ec27c83870d0d 0x17cc16681d3080a))) (q (q (w 0x75416783050be2 0x244047801107e6 0x6c40454091834e 0x22e0fc83f30122) (w 0x12a40e685dd0849 0x7e41f9808b02ea 0x3a045c413011e 0x138c1ae830b1122)) (q (w 0xbcc026824904be 0x16d40d181f9083e 0x22c40683f30ed2 0x1f1c166408f893a) (w 0x13e41c840918812 0x5442f985ed0976 0x23c21281790122 0x22c40683f30022))))))) (q (q (q (q (q (q (w 0x5e40488779080a 0x441f9808f084a 0x242047c08b101a 0x10840bc82cf02a2) (w 0x203400883f30846 0x54418041b18116 0x1022048c09103ab 0x138c0a781b706d6)) (q (w 0x92422d8555055e 0x5e4212804d039a 0x440fc83f30122 0x23c0d8808b101a) (w 0x44048408b8362 0x1bd2047c41307e6 0x1274244409185e2 0x8942038009050a))) (q (q (w 0xb34017877905ba 0x754204402f87e6 0x69c0d18775005e 0x1094210887b02ea) (w 0x244047801103f2 0x1222017c3f30116 0x138c0ba87bb0a5e 0x243ba83610346)) (q (w 0x101c41782dd044a 0x69c16781510812 0x244047801103f2 0x22c01782eb07e6) (w 0x4a409788108023 0x2440478011000e 0x117a003c3f30116 0x97c241847f055e)))) (q (q (q (w 0xd843c940118606 0x1c22185fc805f 0x1b441cf86f88117 0x110c0458508811f) (w 0xe8c361408b800e 0x2f4167412f8dda 0x53c3d68249009a 0x1e3a05ec1f902a2)) (q (w 0x110c09780070886 0xc740044175800e 0x69e0e088010752 0x102c1e680bd01c9) (w 0xebc16c801106e6 0x210c4438249110a 0x138c0d382cf0182 0xbc4175835b01b6))) (q (q (w 0xfcc20d808b02ea 0x46003841303f2 0xc7441040bd8b6e 0x54440082250a5a) (w 0x154c3be40db8382 0xe0c2148249067a 0x36a072c0c902f2 0x2f418040db815e)) (q (w 0xd6c27180e501b6 0x1c22081f907e6 0x1e3c09740118022 0x1e00384430022) (w 0x462528513001d 0x7e40d986210575 0x1e003808a817b 0x141a045c30b0809))))) (q (q (q (q (w 0x1384439836d079a 0x6f4187835681b7 0x1d3416182bf0a4a 0xc0c1f440e58e92) (w 0xbd41bf412f85fe 0xaf40d4851e82a3 0x11142cd417584f2 0x6a62208626834f)) (q (w 0x18d2042c2c90109 0x13c43b341b185d6 0x6e0f7801a8383 0x203a0e6c4e70f11) (w 0x10c444b41d5886e 0x8e627685fe8433 0x4fa05ec7a50179 0x115c072413f89ca))) (q (q (w 0x1ec0e7807681cb 0x72c0bd40778106 0x1762041c4c30846 0x2418041cb855e) (w 0x95e2808786839f 0x96e27382810e65 0xb7c05787ef0fd1 0x3c17781a884cb)) (q (w 0x5820d4c3f31126 0x6642c1428b8546 0x207a0ccc1150546 0xe6436242b1814a) (w 0xb3e06482488593 0x7ae0ce819f03d5 0x182c2e48641045d 0x1e6a117c2a30c1a)))) (q (q (q (w 0x12342c1430583de 0x27c00d430f8846 0x168c2e087610422 0x8c400dc5c50c16) (w 0xc8616f87ee8423 0x9e423587e70585 0x79408c427983ba 0xcf63e286768233)) (q (w 0x9b613681f501ad 0x1fa16dc2db06e9 0xd86183867f05ea 0xd961ad8617095d) (w 0x20b21b9c44b0ed9 0xcec02443858546 0xca619484108093 0xcee1f984410b69))) (q (q (w 0x1f2c19784b308d9 0x18dc3888543057a 0x1d842c0872b0b9e 0x14418042bd8b66) (w 0xe1e28a8348865f 0x29605580a50601 0x15c2108c15f0421 0x84200dc1ef0036)) (q (w 0x20ca108c1ef09e2 0x304180438987ba 0xc7422c438d8192 0x10401f82468723) (w 0xebe1ca86e88753 0x1a8c1f4c39f0d3d 0x102e129861a8813 0x406178810100a1)))))) (q (q (q (q (q (w 0x117a208c39f0da5 0x1dfc1be83ab8756 0x148c3bc820106c6 0x6741c782fd0122) (w 0x101c2c881290062 0x11bc3e784bb080a 0xfcc2df800710aa 0x1f4436b41298886)) (q (w 0x24417e437d898a 0x18ca20dc44307e6 0x9c43a782df063a 0x1b02220c44307e6) (w 0x19dc2e9861907b6 0x110434686e103c6 0x12341be841b0602 0x16fc2a5854f08de))) (q (q (w 0x1f3c2b5844307e6 0xe6413a811f0252 0x10441c780070692 0xdf624485908253) (w 0x10940e9823d0701 0x110c1f9861b0b7e 0x1b54433866c87b7 0x8dc44a839f0d16)) (q (w 0x11fc1708009005e 0xbac22d819b0b22 0xfcc2df848d07b6 0x1c23781290886) (w 0x110c17e873f0c36 0x102402c8129024e 0x1f44138830080b3 0x66c2c885270a62)))) (q (q (q (w 0x2441ad81b107ea 0x110c003846f09ee 0x49c17e427187e6 0xb8439f827085c3) (w 0x110c1f985bf00b2 0x4a429e84090252 0xd8c3bf40598812 0xfcc04887790402)) (q (w 0x8f41bf40918886 0x54c01687dc8253 0xb440038633036a 0x116c0cd837c82a7) (w 0xde400481a5005e 0x8dc11e841d05d6 0x110c1f987cf0c36 0x186c436838d000e))) (q (q (w 0x110c1f9838d05ba 0xbc2b541b582a6 0x8de16e8008805f 0x8d4017830b0fb9) (w 0x108c0a987cf0c36 0x110c21082eb02de 0x152c22d402f87e6 0x1644048819b0cae)) (q (w 0x1c22183f3080e 0x43c19842358f9e 0x225437e83d50ce6 0x78c25b83891066) (w 0x8d418c86910dee 0x6d4017848d0702 0xbe204805902a6 0x1fa20a9c4d10f95))))) (q (q (q (q (w 0x1dfa017c059005e 0x79a0dac517074e 0xc404885230756 0x67423b8405080e) (w 0x2461f988550886 0x11d40ff8775096d 0x1a6c04885910346 0xfcc2218769000e)) (q (w 0xbc3f486830a7a 0x102423780590812 0x3dc1cf86a2800f 0x94a017c0f70d3e) (w 0x62c1a44059840e 0x67606280508123 0x1b1a0a9c153041d 0x1d843eb41e78316))) (q (q (w 0xecc09f41ff826e 0xe3c37b41ff83fe 0x9c61cf86ce846b 0x8d637b82350001) (w 0x1bda16ec38d065d 0xb72197c6cf073e 0xcc61e782690f2a 0xe3416e82010fa9)) (q (w 0x1a2c1c5868e86f3 0x1e4401a818886fb 0x173c2cf86770582 0xd60f1843b026e) (w 0x1b020c4c35b0661 0x1b02160c39f0732 0x118400b4331873e 0xd43b181b904ce)))) (q (q (q (w 0x1d8c22a40178876 0xd608f834904e6 0xd40dcc39f0cb1 0x1024126832f000e) (w 0xe0604e81b8806b 0x10241268349006a 0xa643f185ca806b 0x45c0e184c10f2a)) (q (w 0xdfc3ce805107aa 0xa5433585ad0fb2 0x1a642748273013a 0x1c01a86930ca6) (w 0xd6c1268349005e 0xb841608189023e 0x5c22a40358812 0x1ca200bc82b0702))) (q (q (w 0x70c3ca836d08e2 0xd42b180170f52 0xb041ad8189023e 0xcbc0178007081e) (w 0xb84204824d0692 0x1b1c0c586d2802f 0x5c200839f006b 0x1024197824d0692)) (q (w 0x1b6a00bc007005e 0x70e01a839b10ea 0x1daa1c0c02f0801 0x5e616e830102f2) (w 0x1e5412383a51071 0xdfc3ce8379022e 0xd6c27d84fd0fb2 0x5e41b1837885bb)))))))) (q (q (q (q (q (q (q (w 0x3d416e833082f3 0xb7616e866e8663 0x1e543ce83cb0011 0x15aa1c4c6c106b6) (w 0xe2e27d87d907ca 0x70c1d2c0010691 0x5e20e1c3770716 0x70c27e839f0712)) (q (w 0xe6419882dd112a 0x1c00b832f0812 0xb405a41798702 0x70e1bb8000816b) (w 0x1b5414ac2950cb1 0x19b401a88350312 0x70c1a4839f0d82 0x10240bc80c7065e))) (q (q (w 0xe641c08007002e 0x209c1be401785c2 0x5e61e08888806b 0xd6c27e80b506f1) (w 0x70e1cd86d8816b 0x2d63f486c5016a 0xcbc34886ef0122 0x5c003802f0812)) (q (w 0x9cc04e84808123 0x1ba40c4865d05bb 0x1b6404886fb024e 0x102405a83490fb6) (w 0x1a4400386ef065e 0x1b62048c02f002e 0x25405082d50fde 0xd2421d87630f7a)))) (q (q (q (w 0x6243ee40a183c6 0x1ba408a80b58cba 0x2843744189824e 0x9cc05a40a1824e) (w 0x49c37481890142 0x9341a4818b0df6 0x5c37786910122 0x1c0178409065e)) (q (w 0x3f4011805e802f 0x12dc09a806906a2 0xd0442287d900a2 0x75c0ab80c7112a) (w 0x16a40c2864b0ce6 0x173c2cf850507fa 0x1a0c21e805d03fe 0x1bf41ad817f026e))) (q (q (w 0x87c37d82750eda 0x1c37787db0db2 0x1b1400b84470d46 0x3dc348402f8fd2) (w 0x192a017c6a3005e 0x3b41a440518102 0x111c351802f00bf 0x43c366402f802e)) (q (w 0x2461cf802e80d3 0x45c09440a18d3e 0x5a05ac0a1005e 0x214c3ca40ed8c22) (w 0x3f61cc802e81ef 0xecc2f684bd00c5 0x1e34100871f0c92 0x173c31b82490a0a))))) (q (q (q (q (w 0x13043b085810532 0xf5423e80950416 0x22543ec8865026a 0x4dc33680c7108a) (w 0x1a2c25f887704ea 0x93c05a85e50692 0x13941ad84fd049a 0x1b0c33d86c1023e)) (q (w 0x5c22380070d8e 0x3f407680a1005e 0x15a401784110122 0xba003c01701da) (w 0xba003c007071e 0x3b42b38007111a 0x5ac3dd4007802e 0x7bc09b809a802f))) (q (q (w 0x1e741eb8862805f 0x214c16d406385d6 0x9d440c40098012 0x26e14d826c8123) (w 0x217c13480ab0601 0x2d61ea88488143 0xc3a076c3e504b1 0x14ac31681570e56)) (q (w 0x35a07ec5010f1a 0x170c31841178542 0xdfc1ea80b30a8e 0x1dfa094c2a306f6) (w 0x188a0b5c5110406 0x226a08cc1190c3a 0x7ec0d2418586ba 0x1f7c1684189894e)))) (q (q (q (w 0x7ee2b187428317 0x41603982b90209 0xa5a05dc0bb08b9 0x2ee05d82a30c8e) (w 0x9662fa838f0be5 0x1a5a136c4631111 0xe4c37442978f16 0xd601a87e88573)) (q (w 0x2bc1ad837505be 0x227441283010d6a 0xc3e412803485b7 0xcc61ad832f8886) (w 0x2ea1bcc8270801 0x1fa4084807d023e 0x12c0208047025e 0xfd421481570b56))) (q (q (w 0x67c0f5826104be 0xbfc181803708be 0xb8c189831b09c6 0x12bc1b682170436) (w 0x209400387cd0662 0x110c22382db0006 0x154c214403789f6 0x138c01a88630b56)) (q (w 0xc41284af042e 0xdc27d844305b6 0xdc1ad87e8806f 0xde221882506f2) (w 0x106171854f0c7d 0x16ac0ce87250852 0x11e001835b10c6 0xcba03ec82506f1)))))) (q (q (q (q (q (w 0x110c16d8037008e 0x192c1508110806f 0x1bbc37b86731146 0x1002023c6910d8a) (w 0x1ec02380bb8002 0xfc022863f0246 0xddc431837f033a 0x209400384f5065e)) (q (w 0xc4c25780ad088e 0x13741b682e30636 0x110c16d8003006e 0x1bec088864a808f) (w 0x1b1437786f70ce6 0x1ec14c80bb0d22 0x11431f81230ab6 0x218c1bf819d007e))) (q (q (w 0x12bc056882506ee 0x11c29a80350006 0xb8c18983190636 0x135c26e841906da) (w 0x20942238443006e 0x109a01bc2db0006 0x16ac0ce87250082 0xc187835b10c6)) (q (w 0x10601b84f705b6 0x101c29384bb0ad5 0x85c10e81a50efe 0xfcc27e84f706de) (w 0x127418581a8808b 0x13841b58402808f 0xdd410e82d080f7 0xa1403d853a8177)))) (q (q (q (w 0x6dc00881a30ad6 0x11c05d836b05b2 0x11426c84e106ba 0xfcc438841d02ee) (w 0xdc27e84f70082 0x2ea006c2db001a 0xc3a01bc61b0616 0xd7401b804185e2)) (q (w 0xde16d800d05de 0x10616d80410019 0xfcc22180450845 0x3402780370082) (w 0x36406a400d85b6 0x360068348806f 0x1ba2007c00f039d 0x16c01b40418fa6))) (q (q (w 0xfc091806d0c8a 0xf5419a833f07c6 0x2bc30b80b30602 0x3c445879d012a) (w 0xf141e585330082 0x209429f856b024e 0x13ec30d8675000e 0x11627e84470826)) (q (w 0x1bbc32e826d1145 0xecc11a861b073e 0x13f4223861b001a 0x100434840478692) (w 0xd244128047009f 0x49c1ad8040808f 0x209402387cd008a 0x1161a4861b001a))))) (q (q (q (q (w 0x11436288270d15 0x1161a488250c36 0x1bbc32e826d0df5 0x11e02788270dee) (w 0x1914027862f006d 0xfc257806d012a 0xf8c09180cb0006 0x1f341ea8335067e)) (q (w 0x1e743d488630166 0x104007835b05d6 0x11c09383c50796 0x8a441283b30cea) (w 0x6940b74041800e 0x1fac2fa856b03fa 0x8a41ad81b10202 0x99415c8825000e))) (q (q (w 0x1f3c22183f30d8a 0x8543bf40478082 0x14c4319840706d2 0x16e22183f30a52) (w 0x441ae831d0115 0xfcc0a782150312 0x10440bc86588023 0x101c2308271073e)) (q (w 0x1c11488470022 0x16c22183f30826 0x7f43bf40118d0a 0x44405835b0602) (w 0x11c342854f0a96 0x11042b5855f104a 0x13c02087cf00b6 0x8540da4011904a)))) (q (q (q (w 0x21f42a2808b0346 0xfcc223849f0976 0x9ec3e440418676 0x197437d8157022a) (w 0xfcc02086850846 0x157c22383b3000e 0x1dba023c5670f9a 0x45413d805b89ca)) (q (w 0x1c377865d0df6 0x1a5c14b805a80db 0x47c1c780010d26 0x159c3e6804700da) (w 0x114008853d0c22 0xd24412800d0766 0x8412c4001800e 0xdc426e818d0ade))) (q (q (w 0xd3c1a080750056 0x43c08e86730c96 0x4624e82290216 0xccc0cd83910105) (w 0x8624e842102f6 0x894257803106e1 0x99c01084df09ba 0x12dc27280110ede)) (q (w 0x19d403e86ef0df6 0x1c11488250766 0x159c3e6844709fa 0x7143bf40118c22) (w 0x17d40cf81fd06be 0x12dc24e856f02f6 0x111c003822904ca 0x1274020402187e6))))))) (q (q (q (q (q (q (w 0x13f400880210d0a 0x209422386110ace 0x15ac234830a8023 0xfcc22187cf0ea6) (w 0xae1cf866c8043 0x218c25783e310d5 0xd41ad82eb0f3a 0x440108675001e)) (q (w 0xf3c05683c7079a 0x1c114800d0002 0x1b02000c349104a 0xe7c0e1400d8592) (w 0x6000800d801a 0x3e22183f30315 0x227a008c1bb0c99 0x143c3bf402184e6))) (q (q (w 0x11fc375403186ba 0xc610280310116 0x1a7201ac35f02d5 0x1c943ca82cd033a) (w 0x106209835b0ea2 0xfdc093856305fa 0x13ea022c3cf04d2 0x1c11484f70892)) (q (w 0x114023c001040e 0xf2c44040458582 0x840dc405b878a 0x11c2b187cd0546) (w 0x1c00084e9008a 0xaaa036c6d9008b 0x10203ac6430b92 0x8432e8269079e)))) (q (q (q (w 0x158c3f487cd0546 0x13a4022806d008e 0x86000800707ee 0x17d4020c0890615) (w 0x16c09081a70e4a 0x110c30d81b104a6 0x1fa4377835b07e6 0x410380070452)) (q (w 0x1b1c1cf80458826 0x67c005803080db 0xfcc0e983f505e6 0x5c401a85f28063) (w 0xc425488130346 0x81c09380070452 0xfcc29e84130002 0xc60d3873d0886))) (q (q (w 0x16c18080410e49 0xc41ad81b10242 0x186c3428253034e 0x158c03683f30886) (w 0x1c1148045008e 0xc62098001040e 0x8401882c10db1 0x82018c3990043)) (q (w 0x612010c0310fb6 0x6943e64031812a 0xb541d98724806b 0x118c21c84c70eee) (w 0x18dc2dc86010502 0x8437d825b0b02 0x1b14003800103de 0x3b408686728083))))) (q (q (q (q (w 0x1bdc02086ef0882 0x1d842e782810cfe 0x7bc01086fb04b6 0x10634180070002) (w 0x1ba402088a10f99 0x1bec0068001000e 0x11617e80418042 0x153c04488230ef1)) (q (w 0x1a143e7830b080e 0x18cc1f984430882 0x19fc26384610aea 0x19ec12e87cd0f52) (w 0xf042c0839f0c6e 0x40f7825b0502 0x10441ad8021000e 0x3402080450042))) (q (q (w 0xc03180f6801b 0xd6c0038229000a 0x129c00b856a8083 0x1160108410802f) (w 0x22415883cd0025 0xc7439240138602 0x22418587bf0116 0x6c42098013002a)) (q (w 0x110c1f9835b034e 0x80c28540158242 0x12ac2b58483034a 0xd2023c3f30976) (w 0x1d140d182a30406 0x11c2038131028a 0x40f785f106c6 0x5c33e8121000e)))) (q (q (q (w 0x5e01083f30886 0x107c234807f046d 0x9c25d81950ad6 0x52c168800f080e) (w 0xfcc01087cf002e 0xe6427380150886 0x1140008275023e 0x81c114840b0d0a)) (q (w 0x3e00680070002 0x1964314804101d9 0xa8c3e68413073e 0x198a00bc0070452) (w 0x1e9c3e6846306c2 0x1043b784c70cbe 0x1d6425783b30006 0x1e6c2e780950e3a))) (q (q (w 0xb041ad80170bde 0x7bc08f8275001e 0x1142738021000e 0x2062007c001001a) (w 0xf5404a82d70c72 0xd6c0208365095e 0x14040008275000e 0x1a0c36287cd0386)) (q (w 0x21fa00bc0210df6 0x3b404a8673021e 0x1b641ad8041095e 0x197413a80170fb6) (w 0x139c00381ef0d06 0x5e00080210df6 0x10400a81010025 0xfcc003822906b6)))))) (q (q (q (q (q (w 0x5c23481c30886 0x4e32e86830d8a 0xaf42e7863702e9 0xf0c1dc87610b02) (w 0x9d427385eb0e2e 0x56151850109de 0xac412981210599 0x1b6402084fd0e4a)) (q (w 0x1f3407e83b3002a 0x1bcc32e82750026 0x7bc10382290d06 0x8437d84e7000e) (w 0x110c1f983f70002 0x6006800f002e 0x1ba2003c2a1082d 0x4006c6c3073e))) (q (q (w 0x2007c3930003 0x600786c5071e 0x3e369839f0df5 0x1d02009c2510691) (w 0x6ba00ac5df0e5a 0x15da00bc3f1085a 0x8615383fd0e96 0xd60f782a30f35)) (q (w 0x123c27283f107f1 0x1a9c3528797085a 0xd1430440418d52 0x10b43c387310c5a) (w 0xfc4276848f08c6 0x12d413140458a02 0x125c02283bd07da 0x10b41f884ed0bbe)))) (q (q (q (w 0x11624784630a02 0x190c30684ed0c75 0x18e185836c808f 0x95a036c42d0e25) (w 0x11627280450e5a 0x1c9203ac0750d11 0x1f602d807b8616 0xf8438c83390ab1)) (q (w 0x20e056834880ff 0xd22044c4e70af9 0xf74046408b8f72 0x7f41a4408d860e) (w 0x2ee2b382ca815b 0xd2206cc2890691 0x50c1a440ed829a 0x3f6111834881ef))) (q (q (w 0xd22080c3970691 0x9341a441098442 0x4461128348821b 0xd22090c2270691) (w 0x1c3c1a4412f8e5e 0x2c610380b08263 0xd22054c0a90691 0x29c1a440a38146)) (q (w 0x2be0578348814f 0xd220a1c21d0691 0x92c1a44145828e 0x52e0fc8348828f) (w 0xd220a4c1490691 0x1edc1a4414d8f56 0x5ae1418348829f 0xd220b7c77b0691))))) (q (q (q (w 0xaec1a441718366 0x5de3f9834882eb 0xd220bcc6b30691 0x5541a440938126) (w 0x5ee33a834882ab 0xd220c4c2d30691 0x21041a4418b8e8e 0x6561038518831b)) (q (w 0xd220cec5db0691 0x14dc1a440e181c2 0x68e1468348833f 0x1fb20d2c2070521) (w 0x220c1a441a7840e 0x6c644583488353 0x36a0d9c7550691 0x2f41a440db840e))) (q (q (w 0x6d61038506817b 0xd220dbc85b0691 0xcc1a441b9887e 0x6ee35783488067) (w 0x70e1e383cd1101 0x7160f2834b0425 0x173a0aec1e302b9 0x1992044c6770112)) (q (w 0x57c3e441cf8996 0x1d8438e815283a7 0x9cc06b415389ce 0x13440cc41e583de) (w 0x66615184ef01ae 0x5842688817039d 0x7ae0af828a82c3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(3,37783285542285675875000342),(4,8043739796118229385349),(6,1753174),(7,2064508),(8,1080943082923106385),(9,136901614182452),(10,38388006967746293205286972),(11,37783101291044113199169589),(12,10920940888539839766533),(13,3800484176835083935785),(15,10920940922624901677063),(16,4686036006804967096351),(21,10603995166),(22,118211795525765),(23,257522057164172480027539349524),(24,120410818715669),(25,1130504672546816052),(26,38387674687635794681921556),(27,38386863008365906860605448),(28,108203214755541699262603271),(29,37783101291044111924101137),(30,59489565169092874325779411905010057288),(32,4868347826209959081576364662882358),(34,172884213875445638384442215364310881337410),(35,130568674500338612504674366),(36,15436669071),(39,1376296),(40,515036254871729991605453324304),(41,139104932995301),(43,108202698242201285109932073),(44,101717040758837),(45,139103053717710),(47,136904768413748),(49,8449599697538059485390),(52,38387674840760930791579668),(53,56825896815999337094086789),(54,13134644792563942072388),(55,9408857413717297979570),(58,4685968444011242233887),(59,515045321926098099812703469702),(61,8449599697538193727694),(62,9335083945472898539726),(63,9445881522746920943823),(64,62870636581021727692275848),(65,117108525670452),(66,4686036006804967055413),(68,309519165370220336678976094228),(69,1121500773102043188),(70,140203169374423),(71,2031736),(72,1387177408398270484),(73,968361341596360756),(75,32038969464750270773895174),(77,4612217475622701891606),(80,1139528917520195718),(81,86321663205428),(82,117108525670534),(83,117107988783156),(84,86321663090740),(86,12013690932),(87,117107988668468),(88,702643465285042229),(90,1720497661725810743),(92,262463237744594295481530769412),(93,9408961006404130816159),(94,828762946817654836),(105,2535593389368157860159044683292701),(107,35665599345142918205931542),(108,103915459944500),(109,7859236321088033054773),(110,572010483016966175),(111,307042076661112988414421516332),(112,77075441242078467832651828),(113,1139531116677685405),(114,517282369375246291453433196700075840471072),(116,4612208498112744235040),(117,1135028614817218715),(118,95118829854772),(120,9445872513900143747292),(121,1148557009912299708),(123,95119098552372),(124,3136225748696426758176),(126,828760198978109492),(128,828757449729155124),(129,549710363957796167558068674705),(130,77077212143019243320066193),(132,846777896961998900),(134,136901614297140),(136,846774597487591476),(139,35665525535645875243835414),(140,4612194980715517157393),(144,846777896022474804),(146,10773348927599706152964),(147,87),(148,64987511328579828742283317),(150,101167352012950),(151,56825417196149820548546612),(152,6936804526965497307188),(153,11363433064927097757716),(154,8412697199442405212308),(159,126035128835757662777286697),(160,15436906723),(161,101715899752500),(162,92919806599220),(163,101717107875892),(164,125905424130100),(165,12282388532),(166,846777897297674292),(167,1121499673590530100),(168,8486470663288824971398),(169,15385147566804842225684),(170,68915560921586090655162420),(172,226503556464672),(173,2150190453584585897409895756611588),(174,34155954712645874571542550),(176,38387453524891682654838822),(178,108202919607636518232317959),(179,1288081174165708814),(181,851275997957562420),(183,1121496923536261172),(184,828760199582089268),(186,9371774752391269875764),(187,828762948495392820),(188,1139527817807241268),(189,125358620958772),(190,1035923583082487942),(192,257522660298858163390787092488),(193,1049455825259896980),(194,120410818715796),(196,64382089098034530724585524),(197,8449437545957482864692),(198,9187437916044307701812),(202,103915594154037),(204,38387453326706908757991446),(206,855784545856962612),(207,1031427681043161140),(208,31132127499066211769253919),(209,1139527816062410804),(210,860291444220592181),(211,702644564997996597),(212,1126024165750923316),(213,105015844151461),(214,105016045478050),(215,309519165813126866775161995317),(216,70427788251386837885681716),(217,959370087072161844),(218,85771907293237),(219,8449568153646620778548),(220,828762947891413044),(221,990909030104014900),(223,4612235521360111583261),(224,31133566412668951580811305),(225,121510330744989),(226,314470926191642825357856849937),(227,1148557009912447198),(228,15435874401),(229,77380661380303427321823394),(230,15385147558008749203492),(231,13208422760010325221414),(233,314474552710793190325012996128),(234,10920936402533539455012),(240,77380661366792628574019735),(242,35665599322623819349467158),(243,8412278309692216090665),(244,1148557009375371469),(245,38387896273771601955577897),(248,11363716799951167463444),(249,6247244631740855176926266120110086),(251,7261652348470038079608838326902822),(253,9408979025201693687970),(255,1032506372676056076587421311017),(261,1387141674136010772),(262,37783101291044111051563044),(264,3800484172986658922518),(268,31133566403653505653219348),(271,139104932995304),(277,1396149973036613654),(278,1396172513025081391),(279,13245334266954702577686),(281,93696104915636158239940630),(284,124826276857169123924820030),(298,7748194942240954539450896461873196),(312,16107044961),(316,4612140932570307436576),(318,108206203155103788065808425),(323,77380587593326032367927453),(327,77078356138405333248000157),(329,13245334264205454065726),(330,5755956161481202376735),(334,1148522919883980959),(340,37783433390988081404280864),(343,1148522920622260386),(344,120960574529683),(345,9261089779952412516502),(352,1736801),(354,11953868503918762827780),(355,14093884496544566927422),(359,7932955736241568268423),(366,508962286787174429),(368,1753185),(369,125358017388676),(371,5192928280801130306443336580513926),(372,107598124629397786098835497),(378,126457663250566),(379,1823994134176776196),(384,9798992004),(386,35061136435335603819905044),(388,32702415028987521927355516848328005818250493804588),(389,1031444175731146949),(392,8523251546600273862791),(399,139104932995256),(400,1031442526463230085),(402,108203214755541699263078479),(403,170427993604127),(404,886400735498763035597200941135),(405,1842030525603495980),(414,1607847193405104160),(422,1751958533056086060),(426,1769972931565568044),(427,262470492037476332793191841836),(428,3456759802610970293228846919682433648594952196),(441,140204444623077),(450,11806488217657130016797),(451,9408969982263881269300),(454,118209782145156),(466,1026874047126208553),(468,855785096552194183),(470,13134545706772720951337),(471,14362288224),(472,1396185707164614694),(477,4685981958111477760031),(488,9445872513899338244253),(499,1148555357825917087),(500,12214607926),(510,175930383761439),(516,1490998),(520,16912449633),(521,163),(522,1720444882952634419),(523,37783285573811974187515926),(553,37783470270965980770877486),(554,15301640289),(562,1396180759362314271),(563,63477898356985088577031112086896042078),(568,130307430326404),(573,1130507972356915350),(579,5192923331761425261497770068058322),(581,1153060609002791125),(585,108203030288100962167349295),(586,14093884491595489198127),(592,1148557009375387855),(593,9445818463007429484711),(598,77380661434356521609183406),(599,1026937827122905220),(603,119860593524832),(608,314471832295522556093642571796),(611,1711436585126035516),(617,8486470663288355209350),(618,1153060608667254963),(629,131956831232041),(654,14020088509750529458235),(657,7932987261437885997188),(661,314474553190408536241461411878),(672,9335174030110769184956),(675,1720444884026638398),(676,4685968442362444513312),(687,138553297854620),(694,968375087236694163),(697,11437445230550092947487),(698,1080989263283986504),(700,126458266828947),(703,11400650854583918886972),(704,3547445),(705,1720444884832075831),(706,8228216247351033626654),(709,3449113),(710,3514649),(711,1035949974516048078),(713,14093884491596093440062),(714,3547423),(716,945851176566060885467527635054),(720,13171538285660035973180),(721,3481897),(722,3547433),(723,125358352932996),(725,118211594215559),(727,126457663250599),(728,314468205850073573737623715848),(731,118210789040275),(734,1720444884563640379),(739,8523220018653901873302),(740,3547447),(747,3547457),(755,4686035998005652668447),(756,1004420922859913246),(759,1441220606745362485),(762,80273342496864),(764,126034354072493372836585513),(768,3481957),(770,31133566412661804285370376),(773,3481959),(775,1819524075560099884),(777,138548934582325),(779,8191322759755786788996),(780,3481969),(783,1607818055877165076),(788,100066161918015),(789,16643981409),(792,1396185707164639254),(799,139652943683742),(808,52896666541324006669254792),(824,118211795796118),(827,1441214007192395808),(828,1022421581367271574),(842,62870046294216368882516103),(848,11363649242107258052628),(860,2031713),(861,9445872508949925167261),(878,8855473099851636269140),(897,1396198906136027189),(900,1387137825308483604),(906,1711436585126035509),(908,1148536116574019782),(909,3383607),(910,3416445),(912,104465954168995),(913,13208440776058035019846),(914,120960709206212),(915,1035925232349929606),(917,3383679),(922,1148557009912430812),(923,8744711522236567945300),(925,1715933584461996064),(927,140204713124072),(936,999920077985456290),(939,4685896366076239069216),(940,120960709206164),(941,968391031162069127),(942,1139527817807241364),(943,38388006981251042155921440),(944,3416373),(945,34155880916661280966967316),(946,3383655),(950,140204444623080),(951,38388006981251042021662752),(952,309521886338902304169849552916),(953,107598678099293235598630948),(956,108312969494662),(960,10469769249),(961,11363716799950899028004),(962,15385147574505182167100),(966,14020097521899197399100),(970,120960574963845),(972,1400637077774827528),(973,35061136435334504106950676),(974,118211594543254),(976,117112082899092),(977,4612235516959112167456),(979,9298140914980463280276),(982,860288145685758111),(983,1148536116775346326),(984,1157562001888608368),(986,79172421296209),(992,633902378470253114877692625053),(993,117112081981461),(998,2080894),(1000,1126024165952250003),(1004,122060220833942),(1006,1736800),(1008,77076953830054865602134148),(1012,1753184),(1013,1139532216055480416),(1015,118211795779732),(1018,118207567093831),(1020,53803324008028386888515647),(1022,14093884494345342009403),(1023,6494006103054195196039),(1025,138548934672445),(1026,122060220809351),(1027,824246153117728864),(1028,999917328669073543),(1029,122060220833927),(1036,11363757332347545362452),(1037,9445881516150320914622),(1038,15348222528170928521238),(1044,13577312605488242360361),(1045,107),(1048,824256599484973119),(1050,140204713124024),(1053,9408663734191356371094),(1054,60150848751903525773131908),(1055,6752310067929776644246),(1062,136904567095465),(1067,69520835582720337681768598),(1068,117112081784853),(1070,9445872508950931800237),(1071,1139528917520195732),(1072,13245334269153927553118),(1073,122060220833990),(1076,8486470663285670854790),(1077,819742003734659205),(1079,7342659925882862485639),(1083,572025878662783007),(1084,64078898182713123105374261),(1088,14631420108),(1094,17046683745),(1098,120410952949910),(1100,69219231389185426411004063),(1105,1148554806526181472),(1106,38388006981251042021474335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730164,get4 s2730164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x21ba0fcc31507a5 0x37c25c41fd809a 0x3b607681108407 0x1fc03e420581b2) (w 0x84e1528494840f 0xd5426785e30079 0xf627687fd0a86 0x544002c00510d5)) (q (w 0x123c0e241518006 0x12b40ca8538838b 0x218439141958a1a 0x3240b9883e842b) (w 0x1cac0e782c682e7 0x1fba0e7c48f0eca 0x1f0c29042178046 0x67e0cf804e8437))) (q (q (w 0x420a4c149009d 0x73c30a40118f6a 0x123c151815f1052 0x13242688784843b) (w 0x88615f80d70b9e 0x14d2111c84d009d 0x86c40c4225890e 0x86e27387610e3a)) (q (w 0x12da0cbc197009d 0x5aa113c3e307be 0x52c390824102d2 0x55403c4235828e) (w 0x66c038817c80f3 0xadc1f28103020e 0x40e1d786f880e3 0x20ec045819d00e2)))) (q (q (q (w 0x1a0c3258673056e 0x474085814b0cba 0x1c608a810f023e 0x5f40c5807300f1) (w 0x30c0a5823d0e4e 0x1ce40380610152 0x1cc120810d0205 0x1ce06382b70296)) (q (w 0x1cc0a382350261 0x192c3398807056e 0x43c08a80710cba 0x1c6085811d023e) (w 0x1ce08f810f0ce5 0x47c0814079818e 0x30e03880790002 0x40e08d81130c9d))) (q (q (w 0x3b2083c11f0f01 0x19409785f50152 0x5ac08e811f0c96 0x171c41d812b01c2) (w 0x41c03982b70622 0x1c4061810b0296 0x30e08f864a80e3 0x62408f839d0db1)) (q (w 0x52c063812d02ee 0x47c1d740ed80e6 0x6ac3ff40ed81da 0x5ac03285f5029e) (w 0x1eb415680a90146 0x22c0ba824502ee 0x47c0a586830df2 0x1cc07680710216))))) (q (q (q (q (w 0x902032c11d0186 0x1eb40b580250ca2 0x5c408480fd00c2 0x47c34188070152) (w 0x1cc08e80c300ca 0x1a52012c10b0296 0x94083406180ce 0x1961d186c4804b)) (q (w 0x47c08680678df2 0xf844404025804a 0xf3c058407187ba 0x2022051c37106da) (w 0x47406140b187c6 0x3b600085788187 0x22084c0010b1d 0x13bc11740098156))) (q (q (w 0x47613a8152821f 0x13a095c44f009d 0x113402740f781ee 0x4be127804e825b) (w 0x13a098c18f009d 0x51c0274145828a 0x53e0b4804e828f 0x13a0a9c16d009d)) (q (w 0x64c02740138026 0x13e0c8804e82ab 0x11420b4c17f02f9 0x5fc02c416b82fe) (w 0x1f440a9830080b3 0x5b60978679048e 0x5c626d80a90409 0xa7407f80d900d5)))) (q (q (q (w 0x382035c0a901f6 0x2a4080803307ce 0x15401c80d48067 0x162430381bd03e6) (w 0xfc408e82a90f46 0x9d410784d1099a 0x15943e0403989d2 0x11d416c840c80ab)) (q (w 0x54c06482468153 0x19c43ce885681b3 0xa8c00d40fb86b6 0x3fe1d080648037) (w 0x13ea080c2a10609 0x68208ec2470aa2 0x4020bac67300e6 0x4bc351807304ea))) (q (q (w 0xe20bbc67309fa 0x1604231842f00e6 0x4ac37b806d0c06 0x1bc437986b702ee) (w 0xb3a01cc4e90002 0x7040f686a300de 0x1cd437d80390432 0xc2c18c86ef0282)) (q (w 0x254041836d05aa 0xbd425b87a1079a 0x1ebc17283e50b5e 0x1b1437886710fb2) (w 0x1b61ad8001011a 0x10bc1f8802f0071 0xc2c29186ef0d46 0xf3404a836d05aa)))))) (q (q (q (q (q (w 0xf8425b80090f42 0x4378868307ca 0x2ac30b400986b6 0x159c0f084fa805f) (w 0x12bc00281af0dee 0x1bc41fb842f07e2 0x1a01cc6c50002 0xe3435184f100e6)) (q (w 0x19cc01c86ef05be 0x42419c80b30de2 0xecc000886306b6 0x1fbc16a86830ea2) (w 0x1bdc095876c800f 0x10bc1f88211035e 0x1f8435182df0dde 0xb5400380bf018e))) (q (q (w 0x1d441d9802f0fde 0x1bc43418009100a 0xd6c000808d0d8a 0x412003c06d0166) (w 0x384075864b01de 0x136c0b8803b0222 0xb405d85610dee 0xfdc257800500d6)) (q (w 0x1b436286f10d06 0x20c3f782d50a36 0x12dc38c833907c2 0xd6c00381bb079a) (w 0x602004c001011a 0xe6219805d03c6 0xe401dc0130445 0x2fc33980730542)))) (q (q (q (w 0xdcc16f86f70602 0x1bc411480090dde 0x20c3f7806d0d8a 0xf3425b871905da) (w 0x404680070376 0x632004c35b0df2 0x1a8a01cc0c10ef2 0x1c6417680390012)) (q (w 0x20c1e687ef096e 0x404680070376 0x1e37c806d06b6 0x2ac1b683ff08e1) (w 0x1cfc3ae83cf0e6a 0x1b641ad80070df6 0x19437c86c50736 0xd6c10340078fd2))) (q (q (w 0xe626986708013 0x12dc0a881a70f41 0x19c4431871907ca 0x196000808d06b6) (w 0xbfc3d081b505e9 0x1d440e3855e80d7 0x12dc036c3e10672 0x2341ad868300d6)) (q (w 0xdcc37b406f8002 0x175435086ef0cee 0x3542c4858d0ec2 0x9cc03786710166) (w 0x17432e8115013a 0xa842b940ab8d8a 0x161c3ad871b0d46 0x2bc04380d50bea))))) (q (q (q (q (w 0x12dc33987a1012a 0x218c38c80b307ca 0x4378835b0ce2 0x2dc3cc8326810f) (w 0x52c41e40e182be 0x25407086a3021a 0xc1f287a10ce6 0xbd408484b70016)) (q (w 0x21c378835b0d06 0x404686c500ba 0x174055808700da 0x1b1432e81150d06) (w 0x882036c001011a 0x1a8c15084f1016e 0xf942a686730352 0x1bbc0a0861708c6))) (q (q (w 0x4b413d80af0dee 0x13f445187a70ace 0x1a0c009883509f6 0x1bc432e811506b6) (w 0x1dc32540878002 0x1bdc37781f90232 0x159c09680230f2a 0x13f445185f50052)) (q (w 0x48c3d0883509f6 0x12dc09780c90182 0x218c38c806507ca 0x1b4043806f0ce2) (w 0xe8c37c8001011a 0xd6c003865d0d8a 0x17d2003c7dd0fd2 0x55c0fb4023817e)))) (q (q (q (w 0x1cac233859907aa 0x1faa014c48f0eca 0x1fd411c40658f3a 0x61a036c72b0b26) (w 0x8740e782fb0b3a 0x1be0f182a302be 0x1de41e875b0601 0xb6057802d02dd)) (q (w 0x434225817b00ee 0x14aa043c05f0296 0xecc13380fd03da 0xd6c3ac81b10306) (w 0x9ec3ab40ab89fa 0x20c1ea865d020e 0x139405580af0c2e 0x112c37d815f0dde))) (q (q (w 0x1bf427e831f0256 0x1a8c00086f1000e 0x1ba41cd86d9010e 0x1b141d186f90726) (w 0x4e405c40ab8d06 0xec411581d503ea 0x77430685c90b4a 0xfc4302805703b2)) (q (w 0x57c21b805d0546 0x1bbc22580a880af 0x31433882e500ae 0x41c0708673044e) (w 0x29c30b80830602 0x1adc04a8143015e 0x1c37e86f30d06 0xe4c374839b0db2))))))) (q (q (q (q (q (q (w 0x4c02e80010de2 0x74a054c3a30df2 0x1bf432e810704f6 0x165c09240b9800e) (w 0x26c0ee8019069a 0x19cc039817501c2 0x8ac2e285a30de6 0x2c4180401982be)) (q (w 0x75400c80bf0137 0x2cc11585c50b46 0x2e40c284b70f3a 0x1bec28081eb0932) (w 0x1bbc22582df043e 0x1c37e82a309da 0x1bc40af843700ba 0xd6c3d087ef0002))) (q (q (w 0xe6c36c87590766 0xe8c37c83930dd2 0xdec11380048033 0x15c25782e50ce2) (w 0x2a43d0801907ee 0x21c35180ab0026 0x1bf437986830d6e 0xe4c374835b000e)) (q (w 0x4378839b0db2 0x6636283a30df2 0xc0413380af0361 0xd6c05980c50332) (w 0xa4c391405789fa 0x19c43ec82e507aa 0xbe41ea8036810f 0x1c8c249880b012e)))) (q (q (q (w 0x66408780cb02ca 0xfc404380b300ae 0x1bbc0bd865d020e 0x13f42b5812d0346) (w 0xa8c037801309f6 0x1ba437986b70452 0x123c1cd86d90726 0x1bdc21980070dfa)) (q (w 0x1be400086f10032 0x1da00cc6c50746 0x434016838d01da 0x1b6400c86a30296) (w 0xe4c1cd86f90dd2 0x6634186c50746 0x22c014829902b1 0x43401284ed018e))) (q (q (w 0x1e6a012c05f0856 0x33c39587d9016a 0x35c36c85cd0166 0xa8c27780f9057e) (w 0x640f780070dfa 0xde03486728053 0x4aa02bc0c70ce5 0x17e10f831f00b2)) (q (w 0xa42e080d10c61 0x1bec28082750436 0x1c37e822900be 0xe4c374835b0032) (w 0xe8c37c839b0db2 0xd44030406f8d8a 0x1e443487d9044e 0x42c03980c3020e))))) (q (q (q (q (w 0xd6c1d186f90002 0xe4c374839b0db2 0x18603786a30d8a 0x1e633983b31149) (w 0x19c418080c70f2a 0xd6c00386fd0b6e 0xe6c36c83930dd2 0x18403786a30d8a)) (q (w 0x22e00c84e704ea 0x1e743a880c700f1 0x1a0c04582f5066e 0x1be400080070dfa) (w 0xe6c36c835b0746 0x1a8c36283930dd2 0x139c13a806100de 0x89c01b40798032))) (q (q (w 0x1bf432e806b013a 0xd6c0008019000e 0xe6c36c83930dd2 0xf5436283a30df2) (w 0xfac0188068806f 0x6400386fd0ce6 0xf54362839b0db2 0x7b410c812e8063)) (q (w 0xa643fc86ef01f6 0x1c9426082d505b2 0x89c3d083cd012a 0x1e741ea80370062) (w 0x324405875b0b56 0x9d427380790006 0xd6c00c80070dfa 0xe6c36c83930dd2)))) (q (q (q (w 0xe8c37c80010de2 0x18403786a30d8a 0xa1c26a817280d3 0xc5c18c81b507d6) (w 0x28c257879d05c6 0x2c00180c91016 0x122c10f844b06b6 0x19439240798ad2)) (q (w 0xba406a82d50166 0x16e42dd86010b1a 0x28432e809d0d42 0x1bbc02e83f100f2) (w 0x1bec10f844b0256 0x1bc351806100d2 0xd6c00c80070d06 0xe4c374839b0db2))) (q (q (w 0xe8c37c80010de2 0xd6c01c40618d8a 0x162c17c80d48073 0xff42e685d10472) (w 0x1a8c0638673054e 0x41c04e82730052 0x1ba400c86fd0cba 0x1bdc21980070726)) (q (w 0x1be400086f100c2 0xa605986c50746 0x21401080570d45 0xa405086fb04ea) (w 0x6400386fd0072 0xe4c374839b0db2 0xe8c37c80010de2 0x8603086f70d8a)))))) (q (q (q (q (q (w 0x32402681290d45 0xe6c36c835b0032 0x1bdc24783930dd2 0x1bc400386fd00c2) (w 0x1b141d186f90002 0x225433940298042 0x1bbc2e4807d08ca 0x21404380470df6)) (q (w 0x1bf427680190546 0x18437b8433000e 0xd6c3ce80010de2 0x1be4014867105ca) (w 0x1ba41cd86d90746 0x142023c6c50726 0x15241a981c503ae 0x19cc039863f054e))) (q (q (w 0x18437b848f0866 0xf5437880070dfa 0x1241ad879d1016 0xe6c36c80290ce2) (w 0x1be400083930dd2 0x840da86c50746 0x8640b6404d8032 0x85414c84d109fe)) (q (w 0x225403e86ef010e 0xb543ac8095009a 0x6437e80a300b6 0x18437b80010de2) (w 0xf54001800b000e 0xd6c3ce80211016 0x1be4014867105ca 0x1ba41cd86d90746)))) (q (q (q (w 0x11c35186c50726 0x70c44a807a8007 0x5401b80310dde 0xc37d827509ce) (w 0xf5401486710f3a 0x18437b80211016 0x1b64000835b0de2 0xe4c1cd86f90dd2)) (q (w 0x1bf400c86c50746 0x10c3384003800e 0x41ad88690043 0xa406280228053) (w 0x9e01382168047 0x8a010c03f0041 0x1bea011c003004e 0x79420b865d0142))) (q (q (w 0xa9c00086f109da 0x1cc05986fd0ce6 0x8c07680c10d46 0x9c01085f5000e) (w 0xe03380190006 0x15b412181d102d1 0x1f72003c2010182 0x9e3f480238006)) (q (w 0xfea014c26f03e1 0x1684273846b0276 0xc6273827f08d6 0x82a01bc85d0395) (w 0x181c2c085f910b2 0x6e2021c1370c1a 0x11e0a381530192 0xda026c4791101))))) (q (q (q (q (w 0xa3c44083dd0792 0xde2b284a100aa 0x13e11f81ad009d 0x1472028c4cb037d) (w 0xdc32f405584de 0x12c1c140378dfe 0xe84001404b8b5e 0x15e07188808007)) (q (w 0x1860f688310829 0x1ae4032c12b043d 0xc6439a888c80cf 0x1a4038888c80d3) (w 0x1a620987510e4a 0xa8c27f816d0d3d 0x1b1c04382150532 0xdfc172839f0d92))) (q (q (w 0x416c863f018a 0x1be29f83d506b6 0x4a4336833700ad 0x1b2434f848f00ea) (w 0x4b427e812f073e 0xd6c000806f05c6 0x1e54050827100d2 0xb041ad87510e4a)) (q (w 0x104c1d986b900ce 0x7ec1ee804c80af 0x13620984a10e6a 0x1c40ca84850349) (w 0x1cd40fd80f30ac6 0x19e02684130002 0x1e540d381b50071 0xb04034c35b0eb2)))) (q (q (q (w 0x15c35c806f8002 0x2dc08b40578766 0x4bc1c6811c80f7 0x1e5444683e900fb) (w 0x16ac209875106b6 0x2161ad8759014a 0x139c13a81010055 0x21dc015408b80e6)) (q (w 0x1d6404a808b010a 0x22e1cf85e8810b 0x30c04580350081 0x4c409780810022) (w 0x13dc27d85a70092 0x3142b5830b0ce2 0x3d41f283e307be 0x40528021010a))) (q (q (w 0xb541ad87950ea2 0x9d43ac80950e4a 0xe2008c41309ce 0x19541c6807d02a6) (w 0x193c06e81010cd2 0x197a010c0010206 0xf7c334830b002a 0x198c01083e507c6)) (q (w 0x1c9400080110cc2 0x1d441ea835b0f2a 0x139c13a8759012a 0x10441d983c10826) (w 0x77c00e83588023 0x8b43c180910536 0x17242c085ef0586 0x7bc27382750bae)))))))) (q (q (q (q (q (q (q (w 0x1ae400882c0802b 0x13c403d401180ae 0x1db43e6401d83de 0x8635c80110256) (w 0x25408f803507d1 0x1d6409584fd025e 0x8416084e704ea 0x104400886b90766)) (q (w 0x187c1d6401180ae 0xc2c3638021826e 0x1b2436a808d07c2 0x413a8877073e) (w 0x1d6404a802b05aa 0xb0420987510e4a 0xc431e8254806b 0x140421883f103fe))) (q (q (w 0x1ab436486d50d8e 0xf8c1ef830b073e 0x1d4439283d507ca 0xc6209800104ea) (w 0xb9c26c804b08f5 0xadc06380bb0aba 0xb02020c5670002 0xed435c80350062)) (q (w 0xc61d98011077a 0x37a01ac3e31131 0x4cc25c88290922 0x173c2e987610c32) (w 0x9cc0f183470cee 0x80a024c4370236 0x174c3b086190e12 0x20a2025c1e30b9e)))) (q (q (q (w 0x174c02586190922 0xf44038404b886a 0x104c28681fb0ac6 0x1ae400081c880af) (w 0x2543ac82c080e3 0x13a419e877280f7 0x99c36d8113026e 0x3cc02b84610b0a)) (q (w 0x1b84373873503f6 0xecc03d407d8826 0x158c02b822480f7 0x1f4446835b0a1a) (w 0x864268821480af 0x1643ad82e508aa 0x1f6000816b09fa 0xf5403e80350055))) (q (q (w 0xae0f183bb05aa 0x1c943ac80a504e2 0xecc20880570ea2 0x1b4a02bc2c10826) (w 0xedc08d87630092 0x1c143338613077e 0x1b5203ec0570d7a 0x9cc08d87630092)) (q (w 0x1afc38383bf076e 0x403440498cd2 0xd5a040c3b300d3 0xfb410985bd0266) (w 0x12c39587610686 0xb0c3b185cd0b9e 0xefc1db82730236 0x1b8436e865b03c6))))) (q (q (q (q (w 0x13b404086df0d62 0x15c03e80670092 0xc400883b300f6 0xe6403886b90002) (w 0x1b9402686e68093 0x9242ab870a8097 0x99c0f686bb09c6 0x1c02010c0210432)) (q (w 0x5041718021006e 0x112c02c80c90b56 0x13ec16a80950602 0x1d643ca82b109ee) (w 0x12c1ad87510e4a 0x39c25880010f62 0x1cac03040218826 0xeb406485ab0bf6))) (q (q (w 0xb5418086ab0432 0x1e54158801b07aa 0x1b941ad87510e4a 0x1e402f401b8826) (w 0xde20982c10142 0x6a025c0790141 0xecc010853f006e 0xc435c804900f6)) (q (w 0x12a00dc0710022 0x31c15940378826 0x3c4251826710f2 0x1b6c39b85410896) (w 0x15a4143805f006e 0x8429f84b10822 0xc435c80710092 0x104c00d83b30022)))) (q (q (q (w 0x441d9806e8023 0xf9402040118d72 0x461cc80108037 0x8637e83730ddd) (w 0xa8c38d870300d9 0x4600880228063 0x1e000800b000d 0x2e27884930611)) (q (w 0x8e273857f1031 0x10613a84e70edd 0xaba024c3e11035 0x104c0c4404b8826) (w 0x15e2098616809b 0xba030c4130359 0x104c03b402f8826 0x13e209804e80cf))) (q (q (w 0xca036c41300f1 0x16c03140338826 0x18e1ad879d112a 0x1be112807f00b5) (w 0x9cc01885cd0709 0x28406280628063 0x1de09684f680e3 0xb04286835b00dd)) (q (w 0x22037c56300ee 0x1e604680098ac6 0x1ae39283cd00d5 0x19c43d7830b1102) (w 0x1ee000808d06b6 0x1b2403880310cb1 0x1f6367808f0002 0x28436380c5010d)))))) (q (q (q (q (q (w 0xc4336865900fa 0x1b2424780750546 0xc604786cf0002 0x4043829901f5) (w 0x1fe14a866c80fb 0x1f406480c70142 0x1b2409782230d8e 0x79432c407d8002)) (q (w 0x1b1c03180710166 0xa8c018866d085a 0x47c03e869f00ea 0x436484ed091e) (w 0xe7c160808f0d9e 0x1b1c2b580768063 0x1b5401886d3008a 0x1b2c356801106ee))) (q (q (w 0x1b3c04780010d92 0xc8c2294031873e 0xa7c38a85210212 0x7406b86370bd2) (w 0x1a7c0f784f1002a 0x88c03d812f0166 0x436486cb0d5a 0x9d408f84e70a7e)) (q (w 0xb1418683d2803b 0x4bc06c85e1014a 0x1a7c14c81db0656 0x2542f782c30052) (w 0xdc42eb8581002a 0xb5409e86370e4a 0x15d400b820d098e 0x9d4074801d0d8e)))) (q (q (q (w 0x1ab41b3835b023e 0x404686c90d96 0x1bc36984e70d9e 0x23c00880310582) (w 0x9f44314015873e 0x16c2e283e30c16 0x1c405980690466 0x13ac03a866d00c6)) (q (w 0x1b24276848f002a 0xe7c367808f0002 0x19b40638062802f 0x5c34f81e30776) (w 0x5436780010d92 0xdb200bc08f073e 0xf3c01780950056 0xb7432c885f0142))) (q (q (w 0x1b241ad80170d8e 0x1b3c04780150002 0xb0200bc2c1073e 0x23439f816b0012) (w 0x23c00080170daa 0x1e32004c015073e 0x139c08f82750e76 0x5e36986cf0daa)) (q (w 0x56c26582310d3d 0x1542908209071a 0x1c6c38e81cd0642 0x173c04a8099013e) (w 0x3a433b80890b9a 0x1ec059811f04ea 0x436486cb0d5a 0x5c36984e70d9e))))) (q (q (q (q (w 0xb0436986cf03ce 0x441cf80150012 0x2072004c027011e 0xa8c011821b019a) (w 0x7bc28084ef0082 0x7a4440401584ea 0x143d740178942 0x2341ad84af026a)) (q (w 0x8ec3d740058002 0x762b384fb0092 0x1b5436980150d3d 0x1bec00a86a28047) (w 0x4bc011839f0dfa 0x112c1ad84fd00ca 0x220200ac0270582 0x1e7401a81fd01b6))) (q (q (w 0x1f643388039112a 0x19b43af80c70532 0x1b4c43b84e704ea 0x408f839f0daa) (w 0x13f402c821f06b6 0x1aa014c0150896 0x1f643388227006a 0x175c1fe8673018e)) (q (w 0x139c13a85210c6e 0xa437e86fb0a02 0xd6c27e821f00b2 0xb0400a844b0002) (w 0xe7c0114015804e 0xd6c27e8065025e 0x8e01382c10256 0xe4063839f00fd)))) (q (q (q (w 0x402f806d006e 0xbda014c08f0012 0x264307859f003e 0x1dc43af81cd013e) (w 0x10c413c82750a02 0x1b1c369813709d2 0xe7c35686cb0d92 0x8c00a80010052)) (q (w 0x47c008808f0012 0x5601382c1111a 0xfbc31b832501c9 0x17dc2c084cb0a06) (w 0x10c10587710b9e 0x13a41f88275027e 0x1b2436386d3026e 0x254013839f0d5a))) (q (q (w 0x42409a83d500e6 0x16400b801b003a 0xdcc046842b0256 0x41ad876d09f6) (w 0x5416080178ace 0x1f74008808f0012 0x2400a8011002e 0x2601382e1011e)) (q (w 0x22008c14f0481 0x133c19440098742 0x20ac2c1803d0a8e 0xe5436140158546) (w 0x260048026802f 0xe1d18003002d 0x19a00bc0090075 0x4340168007800e))))))) (q (q (q (q (q (w 0x194367401b8296 0x2bc190401d8da2 0x1be400b86b8803f 0x1e2011c003002e) (w 0xc31540298002 0x572001c0030df2 0x18c34f80b30546 0x78c1dd866d004a)) (q (w 0x436a86cf0d92 0xe7c00480530052 0x6c3514025823e 0x1bdc02e81e30b62) (w 0x1b1437e81070de2 0x14c01484eb004a 0xd6c001800102f2 0xe0048023001e))) (q (q (w 0xe00181270019 0x3f2007c39f0de1 0x7a00dc0ad014e 0x3fc047401f8012) (w 0x6e004801a8047 0x5540cb80610751 0x960048153028e 0x70a014c3731119)) (q (w 0xd6c0dd80930136 0xf040e9402b8012 0x19b401588030cb2 0x1a7c364815f0bce) (w 0x146c013839f023e 0x8c00f80170002 0xa4010402d8006 0x86016802307ee)))) (q (q (q (w 0x18a433680b702b9 0xac02b87a68053 0x23408f802907ca 0x146c36a86c50d9e) (w 0x62014c35b0002 0xa60048029073e 0x1022007c00f0d91 0x84000800f0052)) (q (w 0xc00b801f005a 0xe093800d0046 0x67c00d80250601 0x4340a581b70292) (w 0x8c09680090046 0x52c00386c2801f 0x6dc1cf8009021a 0x3c011810d0296))) (q (q (w 0x641c780090006 0x3f2001c2c10012 0x2409040078012 0x5e0048082801f) (w 0x2ba00cc009014d 0x240a5401b8012 0x86004814c803f 0xe92012c009070d)) (q (w 0x2402640298012 0xb600481b28057 0x68a017c0090179 0x2400940318012) (w 0xd600481448027 0x3da01bc009028d 0x2401940398012 0x2600480468067))))) (q (q (q (q (w 0x9a001c003004d 0x6c180403b8732 0xd4003403d8032 0x30401740078036) (w 0x2400383010032 0x3a004c01f006e 0xb4180801b006a 0x4ac00984fc801f)) (q (w 0x4c27d40198046 0x8c29f80190ad6 0xb600184548033 0xcb42ca81670cd9) (w 0x2c32180c507b2 0x9ac3918015001e 0x664087826704ee 0xfc40b080b302c6))) (q (q (w 0x13bc151848f010e 0x1b2c00e86c90cb2 0x10ac27980010d3e 0xc4016811f09fa) (w 0x8c1cf8013001a 0xb0400c800d0012 0x9c0018029004e 0x47c0694009824e)) (q (w 0x943e8400b84f6 0xad4008400d8602 0x32007c037003e 0x13c010400d807a) (w 0x90401f804b0072 0xac0068153048a 0x3c01b801f000e 0xa84028800a800f)))) (q (q (q (w 0x1e9c01981348017 0x2340028183095e 0x1f32002c35b09fa 0x20d4369400d8012) (w 0x3e011800d0026 0x1600180010009 0x34451839f001d 0x17a2007c0230026)) (q (w 0x6c02b86590016 0x139428d8005002e 0xc004869f0d8e 0x8c009800d05c2) (w 0xe7c36086c5001e 0xb02002c03b004e 0x40a0800d000e 0x9c00180050046))) (q (w 0x409380288003 0x270006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h112 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730164 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1277 121),Z2583,Z3780⟩,⟨Z404,Z1519,Z2797,(R Z3999 u112 112)⟩,⟨Z767,(R u101 Z1890 101),(R u57 Z3106 57),Z4147⟩,⟨Z992,(R (R Z2221 u108 108) u123 123),Z3339,Z992⟩⟩,⟨⟨(R u65 Z62 65),(R Z1337 u122 122),(R Z2641 u123 123),Z3835⟩,⟨(R u12 Z475 12),(R u32 Z1559 32),Z2840,Z4054⟩,⟨Z805,Z1957,(R Z3181 u64 64),Z805⟩,⟨(R u85 Z1069 85),(R u44 (R u12 Z2242 12) 44),Z3510,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u123 123),Z2674,Z3884⟩,⟨Z554,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2907,(R Z4103 u100 100)⟩,⟨Z908,Z2009,(R Z3232 u64 64),Z908⟩,⟨(R u21 Z1133 21),Z2345,Z3574,(R u21 Z1133 21)⟩⟩,⟨⟨Z284,(R u85 Z1490 85),Z2753,Z3954⟩,⟨Z647,(R Z1760 u100 100),(R u121 Z2944 121),Z4120⟩,⟨Z946,(R u121 Z2102 121),(R Z3263 u123 123),Z946⟩,⟨(R u32 Z1199 32),Z2425,Z3641,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1296,(R Z2591 u122 122),Z3787⟩,⟨(R u65 Z440 65),Z1543,Z2803,Z4021⟩,⟨Z776,(R u101 Z1898 101),(R u57 Z3118 57),Z4165⟩,⟨(R Z1015 u28 28),(R u44 (R u12 Z2227 12) 44),Z3433,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),Z1341,(R Z2646 u123 123),Z3866⟩,⟨Z502,Z1570,Z2851,Z4061⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3187,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),Z3519,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1393 u123 123),Z2682,(R Z3906 u100 100)⟩,⟨Z558,(R u37 (R u1 Z1677 1) 37),(R u57 Z2918 57),(R Z4107 u100 100)⟩,⟨Z924,Z2029,(R Z3236 u64 64),Z924⟩,⟨(R u21 Z1145 21),Z2365,Z3579,(R u21 Z1145 21)⟩⟩,⟨⟨Z289,(R u32 Z1501 32),Z2768,Z3960⟩,⟨Z677,Z1787,(R u57 Z2955 57),(R Z4124 u112 112)⟩,⟨Z967,Z2148,Z3301,Z967⟩,⟨Z1224,(R Z2429 u112 112),Z3651,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1312 u28 28),Z2615,Z3816⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),Z2812,(R Z4025 u112 112)⟩,⟨(R u32 Z785 32),(R u37 Z1911 37),(R u121 Z3138 121),(R u32 Z785 32)⟩,⟨Z1036,(R u44 Z2231 44),Z3460,Z1036⟩⟩,⟨⟨(R u65 Z71 65),(R Z1365 u28 28),Z2651,Z3875⟩,⟨(R Z506 u76 76),Z1595,Z2859,Z4081⟩,⟨Z883,(R u37 Z1974 37),Z3198,Z883⟩,⟨(R u85 Z1106 85),Z2325,Z3525,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,Z1435,(R Z2696 u100 100),Z3942⟩,⟨(R u44 (R u12 Z572 12) 44),(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),(R Z4111 u100 100)⟩,⟨Z929,Z2053,Z3247,Z929⟩,⟨(R u85 Z1166 85),Z2375,Z3616,(R u85 Z1166 85)⟩⟩,⟨⟨Z331,(R u32 Z1511 32),Z2778,Z3971⟩,⟨Z715,Z1811,(R u57 Z3014 57),(R Z4134 u112 112)⟩,⟨Z972,(R (R Z2167 u108 108) u122 122),Z3319,Z972⟩,⟨(R u57 Z1242 57),(R u57 Z2490 57),Z3668,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,Z2621,Z3829⟩,⟨(R u12 Z462 12),Z1553,Z2824,Z4033⟩,⟨(R u32 Z791 32),(R u101 Z1937 101),Z3155,(R u32 Z791 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 (R u12 Z2236 12) 44),Z3495,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1372,Z2659,Z3880⟩,⟨(R u12 Z520 12),Z1599,(R Z2885 u64 64),(R Z4086 u112 112)⟩,⟨Z899,(R u101 Z1996 101),(R Z3207 u122 122),Z899⟩,⟨Z1128,Z2335,Z3568,Z1128⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),(R Z3949 u100 100)⟩,⟨Z621,Z1755,(R u121 Z2940 121),(R Z4115 u112 112)⟩,⟨Z941,(R u57 Z2083 57),(R Z3258 u123 123),Z941⟩,⟨(R u32 Z1187 32),Z2390,Z3620,(R u32 Z1187 32)⟩⟩,⟨⟨Z400,(R u32 Z1515 32),Z2793,(R Z3993 u100 100)⟩,⟨Z749,(R u44 Z1827 44),(R (R Z3100 u122 122) u123 123),(R Z4138 u112 112)⟩,⟨Z982,Z2211,Z3327,Z982⟩,⟨(R u121 Z1265 121),Z2562,Z3763,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1280 121),Z2586,Z3783⟩,⟨Z405,Z1532,Z2798,(R Z4000 u112 112)⟩,⟨Z773,(R u101 Z1891 101),(R u57 Z3111 57),Z4150⟩,⟨(R Z1011 u28 28),(R Z2222 u123 123),Z3341,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1338 u122 122),(R Z2642 u123 123),Z3841⟩,⟨Z491,(R u32 Z1560 32),Z2841,(R Z4056 u112 112)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),Z1958,(R Z3182 u64 64),(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 (R u12 Z2243 12) 44),Z3512,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1390 u123 123),Z2675,Z3886⟩,⟨Z555,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2908,(R Z4104 u100 100)⟩,⟨Z920,Z2019,(R Z3233 u64 64),Z920⟩,⟨(R u21 Z1140 21),Z2346,Z3575,(R u21 Z1140 21)⟩⟩,⟨⟨Z286,(R u85 Z1493 85),Z2764,Z3957⟩,⟨Z648,(R Z1761 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4121⟩,⟨Z954,(R u121 Z2106 121),Z3291,Z954⟩,⟨(R u32 Z1200 32),Z2426,Z3644,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1309 u28 28),(R Z2592 u122 122),Z3789⟩,⟨(R u65 Z441 65),Z1544,Z2804,(R Z4022 u100 100)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),Z4167⟩,⟨Z1017,(R u44 Z2228 44),Z3434,Z1017⟩⟩,⟨⟨(R u65 Z68 65),(R Z1362 u28 28),Z2647,Z3868⟩,⟨Z503,Z1572,Z2852,Z4063⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z3188,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1103 85),(R u101 Z2316 101),Z3521,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1422,Z2684,(R Z3909 u112 112)⟩,⟨(R Z559 u76 76),(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),(R Z4108 u100 100)⟩,⟨Z925,Z2030,Z3239,Z925⟩,⟨(R u85 Z1156 85),Z2372,Z3613,(R u85 Z1156 85)⟩⟩,⟨⟨Z290,(R u32 Z1503 32),Z2771,Z3963⟩,⟨Z707,Z1808,(R u57 Z2956 57),Z4128⟩,⟨Z969,Z2152,(R (R Z3314 u96 96) u112 112),Z969⟩,⟨(R Z1230 u96 96),(R Z2432 u112 112),Z3661,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1314 u28 28),Z2616,Z3823⟩,⟨Z455,(R Z1549 u96 96),Z2813,Z4026⟩,⟨(R u32 Z787 32),(R u101 Z1932 101),(R u121 Z3143 121),(R u32 Z787 32)⟩,⟨Z1037,(R u44 (R u12 Z2232 12) 44),Z3465,Z1037⟩⟩,⟨⟨Z88,(R Z1366 u28 28),Z2653,Z3876⟩,⟨Z512,Z1596,Z2863,Z4082⟩,⟨Z894,(R u101 Z1985 101),Z3200,Z894⟩,⟨(R u85 Z1107 85),Z2329,Z3563,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1441 u76 76) u96 96),(R u37 (R u21 Z2710 21) 37),Z3943⟩,⟨(R u44 (R u12 Z574 12) 44),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),(R Z4112 u100 100)⟩,⟨Z930,(R (R Z2058 u100 100) u112 112),Z3251,Z930⟩,⟨(R u85 Z1168 85),(R Z2379 u112 112),Z3617,(R u85 Z1168 85)⟩⟩,⟨⟨Z334,(R u32 Z1512 32),Z2790,(R Z3972 u112 112)⟩,⟨Z718,(R Z1813 u100 100),Z3052,(R Z4135 u112 112)⟩,⟨Z979,(R Z2168 u122 122),Z3321,Z979⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),Z3670,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1326,Z2630,Z3830⟩,⟨(R u12 Z470 12),(R u32 Z1554 32),Z2837,(R Z4038 u100 100)⟩,⟨(R u32 Z793 32),(R u101 Z1938 101),Z3158,(R u32 Z793 32)⟩,⟨(R u85 Z1060 85),(R u44 (R u12 Z2238 12) 44),Z3500,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1373,Z2660,Z3881⟩,⟨(R u12 Z522 12),(R Z1603 u96 96),Z2887,Z4098⟩,⟨Z901,(R u101 Z1997 101),(R Z3209 u122 122),Z901⟩,⟨(R u21 Z1130 21),Z2341,Z3569,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z159 12),(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z622,Z1756,(R u121 Z2941 121),Z4116⟩,⟨Z943,(R u121 Z2093 121),(R Z3259 u123 123),Z943⟩,⟨(R u32 Z1191 32),Z2392,Z3632,(R u32 Z1191 32)⟩⟩,⟨⟨Z401,(R u32 Z1516 32),Z2794,(R Z3994 u100 100)⟩,⟨Z756,(R u44 Z1836 44),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4139 u112 112)⟩,⟨Z983,(R (R Z2217 u108 108) u123 123),Z3328,Z983⟩,⟨(R u121 Z1268 121),Z2563,Z3775,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1282,(R Z2588 u122 122),Z3784⟩,⟨(R u1 Z408 1),Z1533,Z2799,Z4008⟩,⟨Z774,(R u101 Z1894 101),(R u57 Z3112 57),Z4163⟩,⟨(R Z1013 u28 28),(R u44 Z2224 44),Z3390,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1339 u122 122),(R Z2644 u123 123),Z3854⟩,⟨Z492,(R u32 Z1562 32),Z2849,Z4057⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R Z3184 u64 64),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3515,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1391 u123 123),Z2677,Z3897⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),(R u57 Z2914 57),(R (R Z4105 u100 100) u112 112)⟩,⟨Z922,Z2025,(R Z3234 u64 64),Z922⟩,⟨(R u21 Z1141 21),Z2361,Z3577,(R u21 Z1141 21)⟩⟩,⟨⟨Z287,Z1496,Z2766,Z3958⟩,⟨(R Z668 u69 69),Z1765,(R u57 Z2951 57),Z4122⟩,⟨Z956,Z2112,Z3292,Z956⟩,⟨(R u32 Z1202 32),Z2427,Z3645,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1310 u28 28),(R Z2593 u122 122),Z3792⟩,⟨(R u65 Z446 65),Z1545,Z2806,Z4023⟩,⟨(R u32 Z780 32),Z1905,(R u121 Z3132 121),(R u32 Z780 32)⟩,⟨Z1020,(R u44 Z2229 44),Z3437,Z1020⟩⟩,⟨⟨(R u65 Z69 65),(R Z1363 u28 28),Z2648,Z3873⟩,⟨Z504,Z1591,Z2855,(R Z4079 u100 100)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3192,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),Z3522,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1424,Z2688,Z3914⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1692 65) 101),(R u57 Z2922 57),(R Z4109 u100 100)⟩,⟨Z926,Z2031,Z3240,Z926⟩,⟨(R u85 Z1157 85),Z2373,Z3614,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1504 32),Z2776,(R Z3969 u100 100)⟩,⟨Z708,Z1809,(R u57 Z3010 57),Z4130⟩,⟨Z970,(R (R Z2164 u108 108) u122 122),Z3317,Z970⟩,⟨Z1235,Z2437,Z3663,Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1316,Z2618,Z3826⟩,⟨Z459,(R Z1550 u96 96),Z2815,Z4030⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 Z1933 101),(R u121 Z3144 121),(R u32 (R u12 Z789 12) 32)⟩,⟨Z1038,(R u44 (R u12 Z2233 12) 44),Z3467,Z1038⟩⟩,⟨⟨(R u1 Z91 1),Z1369,Z2654,Z3877⟩,⟨(R u12 Z515 12),Z1597,(R Z2880 u64 64),Z4084⟩,⟨Z896,(R u101 Z1986 101),(R Z3205 u122 122),Z896⟩,⟨(R u85 Z1109 85),Z2332,Z3564,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨(R (R u12 Z586 12) u28 28),Z1712,(R u57 Z2929 57),(R Z4113 u100 100)⟩,⟨Z932,(R u57 Z2070 57),Z3252,Z932⟩,⟨(R u85 Z1170 85),Z2382,Z3618,(R u85 Z1170 85)⟩⟩,⟨⟨Z335,(R u32 Z1513 32),Z2791,Z3982⟩,⟨Z724,(R Z1814 u100 100),Z3096,(R Z4136 u112 112)⟩,⟨Z980,(R (R Z2169 u108 108) u122 122),Z3322,Z980⟩,⟨(R u57 Z1248 57),Z2537,Z3756,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1328,Z2636,Z3832⟩,⟨(R u12 Z471 12),(R u32 Z1557 32),Z2838,(R Z4041 u112 112)⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1939 101),(R Z3179 u64 64),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u85 Z1062 85),(R u44 (R u12 Z2239 12) 44),Z3508,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1375,Z2663,Z3882⟩,⟨Z550,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2893,Z4099⟩,⟨Z903,(R u101 Z1998 101),(R Z3210 u122 122),Z903⟩,⟨(R u21 Z1131 21),Z2343,Z3570,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z161 12),(R u85 Z1484 85),(R u101 (R u85 Z2745 85) 101),(R Z3952 u112 112)⟩,⟨(R Z643 u5 5),Z1757,(R u121 Z2942 121),Z4117⟩,⟨Z944,(R u121 Z2096 121),(R Z3260 u123 123),Z944⟩,⟨(R u32 Z1193 32),Z2420,Z3635,(R u32 Z1193 32)⟩⟩,⟨⟨Z402,Z1517,Z2795,Z3996⟩,⟨Z759,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4140 u112 112)⟩,⟨Z985,(R (R Z2219 u108 108) u123 123),Z3331,Z985⟩,⟨(R u121 Z1271 121),Z2565,Z3776,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,(R Z2589 u122 122),Z3786⟩,⟨(R u65 Z434 65),Z1536,Z2802,Z4012⟩,⟨Z775,(R u101 Z1895 101),(R u57 Z3117 57),Z4164⟩,⟨(R Z1014 u28 28),(R u44 Z2226 44),Z3432,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1340 u122 122),(R Z2645 u123 123),Z3861⟩,⟨Z495,(R u32 Z1563 32),Z2850,Z4058⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),Z3186,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),(R u101 Z2307 101),Z3517,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1392 u123 123),Z2678,Z3900⟩,⟨Z557,(R u37 (R u1 Z1672 1) 37),(R u57 Z2915 57),(R Z4106 u100 100)⟩,⟨Z923,Z2028,(R Z3235 u64 64),Z923⟩,⟨(R u21 Z1144 21),Z2362,Z3578,(R u21 Z1144 21)⟩⟩,⟨⟨Z288,Z1500,Z2767,Z3959⟩,⟨Z671,Z1775,(R u57 Z2953 57),Z4123⟩,⟨Z962,Z2117,Z3295,Z962⟩,⟨Z1218,Z2428,Z3649,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1311 u28 28),Z2594,Z3810⟩,⟨(R u65 Z447 65),Z1546,Z2811,Z4024⟩,⟨(R u32 (R u12 Z783 12) 32),(R u37 Z1908 37),(R u121 Z3137 121),(R u32 (R u12 Z783 12) 32)⟩,⟨Z1033,(R u44 (R u12 Z2230 12) 44),Z3446,Z1033⟩⟩,⟨⟨(R u65 Z70 65),(R Z1364 u28 28),Z2650,Z3874⟩,⟨Z505,Z1592,Z2856,(R Z4080 u100 100)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z3193,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1105 85),(R u101 Z2322 101),Z3524,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1429,Z2691,Z3940⟩,⟨(R u44 (R u12 Z569 12) 44),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),(R Z4110 u100 100)⟩,⟨Z927,Z2047,Z3245,Z927⟩,⟨(R u85 Z1158 85),Z2374,Z3615,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1507,Z2777,Z3970⟩,⟨Z713,Z1810,(R u57 Z3012 57),(R Z4133 u112 112)⟩,⟨Z971,(R (R Z2166 u108 108) u122 122),Z3318,Z971⟩,⟨(R u57 Z1239 57),(R Z2459 u64 64),Z3665,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z35,Z1317,Z2619,Z3827⟩,⟨(R u12 Z460 12),(R Z1552 u96 96),Z2823,Z4032⟩,⟨(R u12 Z790 12),(R u101 Z1936 101),(R u121 Z3150 121),(R u12 Z790 12)⟩,⟨Z1039,(R u44 Z2235 44),Z3488,Z1039⟩⟩,⟨⟨(R u1 Z92 1),Z1370,Z2657,Z3879⟩,⟨(R u12 Z518 12),Z1598,(R Z2884 u64 64),(R Z4085 u112 112)⟩,⟨Z898,(R u101 Z1995 101),(R Z3206 u122 122),Z898⟩,⟨(R u85 Z1111 85),Z2333,Z3566,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z3948⟩,⟨Z619,Z1734,(R u121 Z2939 121),Z4114⟩,⟨Z936,(R u57 Z2074 57),Z3253,Z936⟩,⟨Z1182,Z2385,Z3619,Z1182⟩⟩,⟨⟨(R Z352 u69 69),(R u32 Z1514 32),Z2792,Z3992⟩,⟨Z747,Z1822,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4137 u112 112)⟩,⟨Z981,Z2170,Z3325,Z981⟩,⟨(R u57 Z1251 57),Z2541,Z3759,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1336 u122 122),Z2639,Z3833⟩,⟨(R u12 Z473 12),(R u32 Z1558 32),Z2839,(R Z4053 u100 100)⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1940 101),(R Z3180 u64 64),(R u32 (R u12 Z796 12) 32)⟩,⟨(R u85 Z1066 85),(R u44 (R u12 Z2241 12) 44),Z3509,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1384,Z2666,Z3883⟩,⟨Z551,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2898,Z4101⟩,⟨Z906,(R u101 Z1999 101),Z3211,Z906⟩,⟨(R u21 Z1132 21),Z2344,Z3572,(R u21 Z1132 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1488 85),(R u101 (R u85 Z2746 85) 101),Z3953⟩,⟨Z645,Z1758,(R u121 Z2943 121),Z4118⟩,⟨Z945,(R u121 Z2100 121),(R Z3262 u123 123),Z945⟩,⟨(R u32 Z1197 32),Z2421,Z3639,(R u32 Z1197 32)⟩⟩,⟨⟨Z403,Z1518,Z2796,Z3998⟩,⟨Z762,(R u101 Z1889 101),Z3105,Z4146⟩,⟨Z989,(R (R Z2220 u108 108) u123 123),Z3333,Z989⟩,⟨(R u121 Z1274 121),Z2579,Z3778,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
